module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2505_03952.V8nConjugacy

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Index-Two Subgroups, Subgroup Classification, and Left Cosets of $V_{8n}$

This module develops index-two parity subgroups, generation criteria for normal subsets,
exhaustive classification of subgroups of orders $2$ and $3$, and explicit left-coset
decompositions in $V_{8n}$ under standard Lean axioms (`arXiv:2505.03952v1`):

* **Index-two subgroups and generation** (`v8nEvenExpASubgroup`, `v8nDiagSubgroup`,
  `closure_v8nX0_eq_top`, `closure_v8nY1_union_v8nZ_eq_top`, `closure_v8nY2_union_v8nZ_eq_top`,
  `closure_v8nY1_union_v8nZPrime_ne_top`, `closure_v8nY2_union_v8nZPrime_ne_top`).
* **Subgroup classification for orders $2$ and $3$** (`eq_of_subgroup_card_two_v8n`,
  `eq_of_subgroup_card_three_v8n`, `v8nCandidateSubgroups`, `natCard_v8nCandidateSubgroups`).
* **Explicit left cosets** (`leftCoset_v8nSubgroupAn`, `leftCoset_v8nSubgroupAnBSq`,
  `leftCoset_v8nSubgroupBSq`, `leftCoset_v8nSubgroupAjB`, `leftCoset_v8nSubgroupAjBCube`):
  explicit two-element left-coset decompositions `(4)`–`(8)` for all order-$2$ subgroups of
  $V_{8n}$.

## Main declarations

* `Papers.arxiv_2505_03952.v8nEvenExpASubgroup`, `Papers.arxiv_2505_03952.v8nDiagSubgroup`,
  `Papers.arxiv_2505_03952.closure_v8nX0_eq_top`,
  `Papers.arxiv_2505_03952.closure_v8nY1_union_v8nZ_eq_top`,
  `Papers.arxiv_2505_03952.closure_v8nY2_union_v8nZ_eq_top`: index-two subgroups and generating
  normal subsets of $V_{8n}$.
* `Papers.arxiv_2505_03952.eq_of_subgroup_card_two_v8n`,
  `Papers.arxiv_2505_03952.eq_of_subgroup_card_three_v8n`: order-$2$ and order-$3$ subgroup
  classifications in $V_{8n}$.
* `Papers.arxiv_2505_03952.v8nCandidateSubgroups`,
  `Papers.arxiv_2505_03952.natCard_v8nCandidateSubgroups`: the $2n + 2$ non-central order-$2$
  subgroups of $V_{8n}$.

## Source correspondence

* Section 3 (`main.tex`, lines 383–405, Theorems 13–14):
  classification of subgroups of order $2$ and $3$ in $V_{8n}$ for odd $n$.
* Section 4 Appendix (`main.tex`, lines 507–550): left coset
  formulas `(4)`–`(8)` for order-$2$ subgroups of $V_{8n}$.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2505_03952

private theorem mod4_cases' (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem mod2_cases' (q : ZMod 2) : q = 0 ∨ q = 1 := by
  rcases q with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; rfl

private theorem exists_v8nElem (n : ℕ) (g : V8nGroup n) :
    ∃ (u : ZMod (2 * n)) (v : ZMod 4), g = v8nElem n u v :=
  v8nGroup_cases (P := fun g => ∃ u v, g = v8nElem n u v) (fun u v => ⟨u, v, rfl⟩) g


/-! ### Index-two subgroups and generation criterion for normal subsets -/

/-- Parity character $\pi_1 : V_{8n} \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ sending
$a^i b^j \mapsto i \bmod 2$. -/
def v8nParityHomA (n : ℕ) : V8nGroup n →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (v8nParity n ((v8nNormalFormEquiv n).symm g).1)
  map_one' := by
    have h1 : (v8nNormalFormEquiv n).symm 1 = (0, 0) := by
      rw [← v8nElem_zero_zero n, ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply]
    rw [h1]; simp
  map_mul' g₁ g₂ := by
    rcases exists_v8nElem n g₁ with ⟨i₁, j₁, rfl⟩
    rcases exists_v8nElem n g₂ with ⟨i₂, j₂, rfl⟩
    rw [v8nElem_mul, ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply,
      ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply,
      ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply, ← ofAdd_add]
    congr 1
    rcases mod2_cases' (v8nMod4Parity j₁) with hj₁ | hj₁ <;> simp [hj₁]

/-- Parity character $\pi_2 : V_{8n} \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ sending
$a^i b^j \mapsto j \bmod 2$. -/
def v8nParityHomB (n : ℕ) : V8nGroup n →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (v8nMod4Parity ((v8nNormalFormEquiv n).symm g).2)
  map_one' := by
    have h1 : (v8nNormalFormEquiv n).symm 1 = (0, 0) := by
      rw [← v8nElem_zero_zero n, ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply]
    rw [h1]; simp
  map_mul' g₁ g₂ := by
    rcases exists_v8nElem n g₁ with ⟨i₁, j₁, rfl⟩
    rcases exists_v8nElem n g₂ with ⟨i₂, j₂, rfl⟩
    rw [v8nElem_mul, ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply,
      ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply,
      ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply, ← ofAdd_add]
    congr 1; simp

/-- Diagonal parity character $\pi_{12}$ mapping $a^i b^j \mapsto (i + j) \bmod 2$. -/
def v8nParityHomDiag (n : ℕ) : V8nGroup n →* Multiplicative (ZMod 2) where
  toFun g := v8nParityHomA n g * v8nParityHomB n g
  map_one' := by simp
  map_mul' g₁ g₂ := by simp only [map_mul]; ac_rfl

/-- The index-two subgroup $\langle a^2, b \rangle = \ker \pi_1 \le V_{8n}$ where $a$-exponent is
even. -/
def v8nEvenExpASubgroup (n : ℕ) : Subgroup (V8nGroup n) := (v8nParityHomA n).ker

/-- The index-two subgroup $\langle a^2, ab \rangle = \ker \pi_{12} \le V_{8n}$ where $i + j$ is
even. -/
def v8nDiagSubgroup (n : ℕ) : Subgroup (V8nGroup n) := (v8nParityHomDiag n).ker

@[simp]
theorem mem_v8nEvenExpASubgroup_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nEvenExpASubgroup n ↔ v8nParity n i = 0 := by
  rw [v8nEvenExpASubgroup, MonoidHom.mem_ker, v8nParityHomA]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem mem_v8nDiagSubgroup_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nDiagSubgroup n ↔ v8nParity n i + v8nMod4Parity j = 0 := by
  rw [v8nDiagSubgroup, MonoidHom.mem_ker, v8nParityHomDiag]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, v8nParityHomA, v8nParityHomB,
    ← v8nNormalFormEquiv_apply, Equiv.symm_apply_apply, ← ofAdd_add]
  rfl

/-- Any subset $X \subseteq V_{8n}$ generating $V_{8n}$ must intersect $X_0 = Y_1 \cup Y_2$. -/
theorem nonempty_inter_v8nX0_of_closure_eq_top {n : ℕ} {X : Set (V8nGroup n)}
    (hgen : Subgroup.closure X = ⊤) :
    (X ∩ v8nX0 n).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : X ⊆ (v8nAbelianMaxSubgroup n : Set (V8nGroup n)) := by
    refine v8nGroup_cases (fun i j hx => ?_)
    rw [SetLike.mem_coe, mem_v8nAbelianMaxSubgroup_iff]
    rcases mod4_cases' j with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have hmem : v8nElem n i 1 ∈ X ∩ v8nX0 n := ⟨hx, (mem_v8nX0_iff n i 1).mpr (Or.inl rfl)⟩
      rw [hemp] at hmem; exact hmem
    · exact Or.inr rfl
    · exfalso
      have hmem : v8nElem n i 3 ∈ X ∩ v8nX0 n := ⟨hx, (mem_v8nX0_iff n i 3).mpr (Or.inr rfl)⟩
      rw [hemp] at hmem; exact hmem
  have hle : Subgroup.closure X ≤ v8nAbelianMaxSubgroup n := (Subgroup.closure_le _).mpr hsub
  rw [hgen] at hle
  have hb : v8nElem n 0 1 ∈ v8nAbelianMaxSubgroup n := hle (Subgroup.mem_top _)
  rw [mem_v8nAbelianMaxSubgroup_iff] at hb
  rcases hb with h | h <;> exact absurd h (by decide)

/-- Any subset $X \subseteq V_{8n}$ generating $V_{8n}$ must contain an element with odd
$a$-exponent (i.e., intersect $Y_1 \cup Z$). -/
theorem nonempty_inter_v8nY1_union_v8nZ_of_closure_eq_top {n : ℕ} {X : Set (V8nGroup n)}
    (hgen : Subgroup.closure X = ⊤) :
    (X ∩ (v8nY1 n ∪ v8nZ n)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : X ⊆ (v8nEvenExpASubgroup n : Set (V8nGroup n)) := by
    refine v8nGroup_cases (fun i j hx => ?_)
    rw [SetLike.mem_coe, mem_v8nEvenExpASubgroup_iff]
    rcases mod2_cases' (v8nParity n i) with hi0 | hi1
    · exact hi0
    · exfalso
      have hyz : v8nElem n i j ∈ v8nY1 n ∪ v8nZ n := by
        rcases mod4_cases' j with rfl | rfl | rfl | rfl
        · exact Or.inr ((mem_v8nZ_iff n i 0).mpr ⟨hi1, Or.inl rfl⟩)
        · exact Or.inl ((mem_v8nY1_iff n i 1).mpr ⟨hi1, Or.inl rfl⟩)
        · exact Or.inr ((mem_v8nZ_iff n i 2).mpr ⟨hi1, Or.inr rfl⟩)
        · exact Or.inl ((mem_v8nY1_iff n i 3).mpr ⟨hi1, Or.inr rfl⟩)
      have hmem : v8nElem n i j ∈ X ∩ (v8nY1 n ∪ v8nZ n) := ⟨hx, hyz⟩
      rw [hemp] at hmem; exact hmem
  have hle : Subgroup.closure X ≤ v8nEvenExpASubgroup n := (Subgroup.closure_le _).mpr hsub
  rw [hgen] at hle
  have ha : v8nElem n 1 0 ∈ v8nEvenExpASubgroup n := hle (Subgroup.mem_top _)
  rw [mem_v8nEvenExpASubgroup_iff, v8nParity_one] at ha
  exact absurd ha (by decide)

/-- Any subset $X \subseteq V_{8n}$ generating $V_{8n}$ must contain an element outside
`v8nDiagSubgroup n` (i.e., intersect $Y_2 \cup Z$). -/
theorem nonempty_inter_v8nY2_union_v8nZ_of_closure_eq_top {n : ℕ} {X : Set (V8nGroup n)}
    (hgen : Subgroup.closure X = ⊤) :
    (X ∩ (v8nY2 n ∪ v8nZ n)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : X ⊆ (v8nDiagSubgroup n : Set (V8nGroup n)) := by
    refine v8nGroup_cases (fun i j hx => ?_)
    rw [SetLike.mem_coe, mem_v8nDiagSubgroup_iff]
    rcases mod2_cases' (v8nParity n i) with hi0 | hi1 <;>
      rcases mod4_cases' j with rfl | rfl | rfl | rfl
    · simp [hi0]
    · exfalso
      have hmem : v8nElem n i 1 ∈ X ∩ (v8nY2 n ∪ v8nZ n) :=
        ⟨hx, Or.inl ((mem_v8nY2_iff n i 1).mpr ⟨hi0, Or.inl rfl⟩)⟩
      rw [hemp] at hmem; exact hmem
    · simp [hi0]
    · exfalso
      have hmem : v8nElem n i 3 ∈ X ∩ (v8nY2 n ∪ v8nZ n) :=
        ⟨hx, Or.inl ((mem_v8nY2_iff n i 3).mpr ⟨hi0, Or.inr rfl⟩)⟩
      rw [hemp] at hmem; exact hmem
    · exfalso
      have hmem : v8nElem n i 0 ∈ X ∩ (v8nY2 n ∪ v8nZ n) :=
        ⟨hx, Or.inr ((mem_v8nZ_iff n i 0).mpr ⟨hi1, Or.inl rfl⟩)⟩
      rw [hemp] at hmem; exact hmem
    · rw [hi1, v8nMod4Parity_one]; decide
    · exfalso
      have hmem : v8nElem n i 2 ∈ X ∩ (v8nY2 n ∪ v8nZ n) :=
        ⟨hx, Or.inr ((mem_v8nZ_iff n i 2).mpr ⟨hi1, Or.inr rfl⟩)⟩
      rw [hemp] at hmem; exact hmem
    · rw [hi1, v8nMod4Parity_three]; decide
  have hle : Subgroup.closure X ≤ v8nDiagSubgroup n := (Subgroup.closure_le _).mpr hsub
  rw [hgen] at hle
  have hb : v8nElem n 0 1 ∈ v8nDiagSubgroup n := hle (Subgroup.mem_top _)
  rw [mem_v8nDiagSubgroup_iff, v8nParity_zero, v8nMod4Parity_one, zero_add] at hb
  exact absurd hb (by decide)

/-- The subgroup generated by $Y_1$ contains $\langle a^2 \rangle$ and $b^2$. -/
theorem v8nEvenASubgroup_le_closure_v8nY1 {n : ℕ} :
    v8nEvenASubgroup n ≤ Subgroup.closure (v8nY1 n) ∧
      v8nElem n 0 2 ∈ Subgroup.closure (v8nY1 n) := by
  have hab : v8nElem n 1 1 ∈ Subgroup.closure (v8nY1 n) :=
    Subgroup.subset_closure ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩)
  have hab3 : v8nElem n 1 3 ∈ Subgroup.closure (v8nY1 n) :=
    Subgroup.subset_closure ((mem_v8nY1_iff n 1 3).mpr ⟨v8nParity_one n, Or.inr rfl⟩)
  have hm1b : v8nElem n (-1) 1 ∈ Subgroup.closure (v8nY1 n) :=
    Subgroup.subset_closure ((mem_v8nY1_iff n (-1) 1).mpr
      ⟨by rw [v8nParity_neg, v8nParity_one], Or.inl rfl⟩)
  have hbsq : v8nElem n 0 2 ∈ Subgroup.closure (v8nY1 n) := by
    have hprod : v8nElem n 1 1 * v8nElem n 1 3 = v8nElem n 0 2 := by
      rw [v8nElem_mul, v8nElem_inj]
      refine ⟨by simp, ?_⟩
      simp only [v8nMod4Parity_one, v8nParity_one, mul_one, v8nHalfTurn_one]; decide
    rw [← hprod]; exact mul_mem hab hab3
  have ha2 : v8nA n ^ 2 ∈ Subgroup.closure (v8nY1 n) := by
    have hprod : v8nElem n 1 1 * v8nElem n (-1) 1 = v8nA n ^ 2 := by
      rw [v8nA_pow, v8nElem_mul, v8nElem_inj]
      refine ⟨?_, ?_⟩
      · simp only [v8nMod4Parity_one, v8nSign_one, neg_neg]; norm_num
      · simp only [v8nMod4Parity_one, v8nParity_neg, v8nParity_one, mul_one, v8nHalfTurn_one]
        decide
    rw [← hprod]; exact mul_mem hab hm1b
  rw [v8nEvenASubgroup_def]
  exact ⟨(Subgroup.zpowers_le).mpr ha2, hbsq⟩

/-- The subgroup generated by $Y_2$ contains $\langle a^2 \rangle$ and $b^2$. -/
theorem v8nEvenASubgroup_le_closure_v8nY2 {n : ℕ} :
    v8nEvenASubgroup n ≤ Subgroup.closure (v8nY2 n) ∧
      v8nElem n 0 2 ∈ Subgroup.closure (v8nY2 n) := by
  have hb : v8nElem n 0 1 ∈ Subgroup.closure (v8nY2 n) :=
    Subgroup.subset_closure ((mem_v8nY2_iff n 0 1).mpr ⟨v8nParity_zero n, Or.inl rfl⟩)
  have ha2b3 : v8nElem n 2 3 ∈ Subgroup.closure (v8nY2 n) :=
    Subgroup.subset_closure ((mem_v8nY2_iff n 2 3).mpr
      ⟨by rw [show (2 : ZMod (2 * n)) = 1 + 1 by ring, v8nParity_add, v8nParity_one]; decide,
       Or.inr rfl⟩)
  have hbsq : v8nElem n 0 2 ∈ Subgroup.closure (v8nY2 n) := by
    have hsq : v8nElem n 0 1 ^ 2 = v8nElem n 0 2 := by
      rw [v8nElem_sq, v8nElem_inj]
      simp only [v8nMod4Parity_one, v8nSign_zero_right, add_zero, v8nParity_zero, mul_zero,
        v8nHalfTurn_zero, true_and]; decide
    rw [← hsq]; exact pow_mem hb 2
  have ha2 : v8nA n ^ 2 ∈ Subgroup.closure (v8nY2 n) := by
    have hprod : v8nElem n 2 3 * v8nElem n 0 1 = v8nA n ^ 2 := by
      rw [v8nA_pow, v8nElem_mul, v8nElem_inj]
      refine ⟨by simp, ?_⟩
      simp only [v8nMod4Parity_three, v8nParity_zero, mul_zero, v8nHalfTurn_zero, add_zero]
      decide
    rw [← hprod]; exact mul_mem ha2b3 hb
  rw [v8nEvenASubgroup_def]
  exact ⟨(Subgroup.zpowers_le).mpr ha2, hbsq⟩

theorem closure_v8nX0_eq_top {n : ℕ} [NeZero n] : Subgroup.closure (v8nX0 n) = ⊤ := by
  rw [eq_top_iff]
  have hY1 : Subgroup.closure (v8nY1 n) ≤ Subgroup.closure (v8nX0 n) :=
    Subgroup.closure_mono (v8nX0_def n ▸ Set.subset_union_left)
  have hY2 : Subgroup.closure (v8nY2 n) ≤ Subgroup.closure (v8nX0 n) :=
    Subgroup.closure_mono (v8nX0_def n ▸ Set.subset_union_right)
  have hb : v8nB n ∈ Subgroup.closure (v8nX0 n) := by
    rw [v8nB_eq_v8nElem]
    exact hY2 (Subgroup.subset_closure ((mem_v8nY2_iff n 0 1).mpr ⟨v8nParity_zero n, Or.inl rfl⟩))
  have ha : v8nA n ∈ Subgroup.closure (v8nX0 n) := by
    have hab : v8nElem n 1 1 ∈ Subgroup.closure (v8nX0 n) :=
      hY1 (Subgroup.subset_closure ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩))
    have hprod : v8nElem n 1 1 * (v8nB n)⁻¹ = v8nA n := by
      rw [v8nB_eq_v8nElem, v8nA_eq_v8nElem, v8nElem_inv, v8nElem_mul, v8nElem_inj]
      refine ⟨by simp, ?_⟩
      simp only [v8nMod4Parity_one, v8nParity_zero, mul_zero, v8nHalfTurn_zero, add_zero,
        v8nSign_zero_right, neg_zero]; decide
    rw [← hprod]; exact mul_mem hab (inv_mem hb)
  refine v8nGroup_cases (fun i j _ => ?_)
  rw [v8nElem_eq_pow_mul_pow]; exact mul_mem (pow_mem ha i.val) (pow_mem hb j.val)

theorem closure_v8nY1_union_v8nZ_eq_top {n : ℕ} [NeZero n] :
    Subgroup.closure (v8nY1 n ∪ v8nZ n) = ⊤ := by
  rw [eq_top_iff]
  have ha : v8nA n ∈ Subgroup.closure (v8nY1 n ∪ v8nZ n) := by
    rw [v8nA_eq_v8nElem]
    exact Subgroup.subset_closure
      (Or.inr ((mem_v8nZ_iff n 1 0).mpr ⟨v8nParity_one n, Or.inl rfl⟩))
  have hab : v8nElem n 1 1 ∈ Subgroup.closure (v8nY1 n ∪ v8nZ n) :=
    Subgroup.subset_closure (Or.inl ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩))
  have hb : v8nB n ∈ Subgroup.closure (v8nY1 n ∪ v8nZ n) := by
    have hprod : (v8nA n)⁻¹ * v8nElem n 1 1 = v8nB n := by
      rw [v8nA_eq_v8nElem, v8nB_eq_v8nElem, v8nElem_inv, v8nElem_mul, v8nElem_inj]; simp
    rw [← hprod]; exact mul_mem (inv_mem ha) hab
  refine v8nGroup_cases (fun i j _ => ?_)
  rw [v8nElem_eq_pow_mul_pow]; exact mul_mem (pow_mem ha i.val) (pow_mem hb j.val)

theorem closure_v8nY2_union_v8nZ_eq_top {n : ℕ} [NeZero n] :
    Subgroup.closure (v8nY2 n ∪ v8nZ n) = ⊤ := by
  rw [eq_top_iff]
  have ha : v8nA n ∈ Subgroup.closure (v8nY2 n ∪ v8nZ n) := by
    rw [v8nA_eq_v8nElem]
    exact Subgroup.subset_closure
      (Or.inr ((mem_v8nZ_iff n 1 0).mpr ⟨v8nParity_one n, Or.inl rfl⟩))
  have hb : v8nB n ∈ Subgroup.closure (v8nY2 n ∪ v8nZ n) := by
    rw [v8nB_eq_v8nElem]
    exact Subgroup.subset_closure
      (Or.inl ((mem_v8nY2_iff n 0 1).mpr ⟨v8nParity_zero n, Or.inl rfl⟩))
  refine v8nGroup_cases (fun i j _ => ?_)
  rw [v8nElem_eq_pow_mul_pow]; exact mul_mem (pow_mem ha i.val) (pow_mem hb j.val)

theorem closure_v8nY1_union_v8nZPrime_eq_v8nDiagSubgroup {n : ℕ} [NeZero n] :
    Subgroup.closure (v8nY1 n ∪ v8nZPrime n) = v8nDiagSubgroup n := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    refine v8nGroup_cases (fun i j hx => ?_)
    rw [SetLike.mem_coe, mem_v8nDiagSubgroup_iff]
    rcases hx with hx1 | hxp
    · rw [mem_v8nY1_iff] at hx1
      rcases hx1 with ⟨hi, rfl | rfl⟩ <;>
        simp only [hi, v8nMod4Parity_one, v8nMod4Parity_three] <;> decide
    · rw [mem_v8nZPrime_iff] at hxp
      rcases hxp with ⟨hi, rfl | rfl, _⟩ <;>
        simp only [hi, v8nMod4Parity_zero, v8nMod4Parity_two] <;> decide
  · have hY1_le : Subgroup.closure (v8nY1 n) ≤ Subgroup.closure (v8nY1 n ∪ v8nZPrime n) :=
      Subgroup.closure_mono Set.subset_union_left
    obtain ⟨heven, hbsq⟩ := v8nEvenASubgroup_le_closure_v8nY1 (n := n)
    have hab : v8nElem n 1 1 ∈ Subgroup.closure (v8nY1 n ∪ v8nZPrime n) :=
      hY1_le (Subgroup.subset_closure ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩))
    have hab3 : v8nElem n 1 3 ∈ Subgroup.closure (v8nY1 n ∪ v8nZPrime n) :=
      hY1_le (Subgroup.subset_closure ((mem_v8nY1_iff n 1 3).mpr ⟨v8nParity_one n, Or.inr rfl⟩))
    refine v8nGroup_cases (fun i j hg => ?_)
    rw [mem_v8nDiagSubgroup_iff] at hg
    rcases mod4_cases' j with rfl | rfl | rfl | rfl
    · rw [v8nMod4Parity_zero, add_zero] at hg
      exact hY1_le (heven ((mem_v8nEvenASubgroup_iff n i 0).mpr ⟨hg, rfl⟩))
    · have hi1 : v8nParity n i = 1 := by
        rcases mod2_cases' (v8nParity n i) with h0 | h1
        · rw [h0, v8nMod4Parity_one, zero_add] at hg; exact absurd hg (by decide)
        · exact h1
      have h_even : v8nParity n (i - 1) = 0 := by
        rw [v8nParity_sub, hi1, v8nParity_one]; decide
      have hdecomp : v8nElem n i 1 = v8nElem n (i - 1) 0 * v8nElem n 1 1 := by
        rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem
        (hY1_le (heven ((mem_v8nEvenASubgroup_iff n (i - 1) 0).mpr ⟨h_even, rfl⟩))) hab
    · rw [v8nMod4Parity_two, add_zero] at hg
      have hdecomp : v8nElem n i 2 = v8nElem n i 0 * v8nElem n 0 2 := by
        rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem (hY1_le (heven ((mem_v8nEvenASubgroup_iff n i 0).mpr ⟨hg, rfl⟩)))
        (hY1_le hbsq)
    · have hi1 : v8nParity n i = 1 := by
        rcases mod2_cases' (v8nParity n i) with h0 | h1
        · rw [h0, v8nMod4Parity_three, zero_add] at hg; exact absurd hg (by decide)
        · exact h1
      have h_even : v8nParity n (i - 1) = 0 := by
        rw [v8nParity_sub, hi1, v8nParity_one]; decide
      have hdecomp : v8nElem n i 3 = v8nElem n (i - 1) 0 * v8nElem n 1 3 := by
        rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem (hY1_le (heven ((mem_v8nEvenASubgroup_iff n (i - 1) 0).mpr ⟨h_even, rfl⟩)))
        hab3

theorem closure_v8nY2_union_v8nZPrime_eq_v8nEvenExpASubgroup {n : ℕ} [NeZero n] :
    Subgroup.closure (v8nY2 n ∪ v8nZPrime n) = v8nEvenExpASubgroup n := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    refine v8nGroup_cases (fun i j hx => ?_)
    rw [SetLike.mem_coe, mem_v8nEvenExpASubgroup_iff]
    rcases hx with hx2 | hxp
    · exact ((mem_v8nY2_iff n i j).mp hx2).1
    · exact ((mem_v8nZPrime_iff n i j).mp hxp).1
  · have hY2_le : Subgroup.closure (v8nY2 n) ≤ Subgroup.closure (v8nY2 n ∪ v8nZPrime n) :=
      Subgroup.closure_mono Set.subset_union_left
    obtain ⟨heven, hbsq⟩ := v8nEvenASubgroup_le_closure_v8nY2 (n := n)
    have hb : v8nElem n 0 1 ∈ Subgroup.closure (v8nY2 n ∪ v8nZPrime n) :=
      hY2_le (Subgroup.subset_closure ((mem_v8nY2_iff n 0 1).mpr ⟨v8nParity_zero n, Or.inl rfl⟩))
    have hb3 : v8nElem n 0 3 ∈ Subgroup.closure (v8nY2 n ∪ v8nZPrime n) :=
      hY2_le (Subgroup.subset_closure ((mem_v8nY2_iff n 0 3).mpr ⟨v8nParity_zero n, Or.inr rfl⟩))
    refine v8nGroup_cases (fun i j hg => ?_)
    rw [mem_v8nEvenExpASubgroup_iff] at hg
    have hai : v8nElem n i 0 ∈ Subgroup.closure (v8nY2 n ∪ v8nZPrime n) :=
      hY2_le (heven ((mem_v8nEvenASubgroup_iff n i 0).mpr ⟨hg, rfl⟩))
    rcases mod4_cases' j with rfl | rfl | rfl | rfl
    · exact hai
    · have hdecomp : v8nElem n i 1 = v8nElem n i 0 * v8nElem n 0 1 := by rw [v8nElem_mul]; simp
      rw [hdecomp]; exact mul_mem hai hb
    · have hdecomp : v8nElem n i 2 = v8nElem n i 0 * v8nElem n 0 2 := by rw [v8nElem_mul]; simp
      rw [hdecomp]; exact mul_mem hai (hY2_le hbsq)
    · have hdecomp : v8nElem n i 3 = v8nElem n i 0 * v8nElem n 0 3 := by rw [v8nElem_mul]; simp
      rw [hdecomp]; exact mul_mem hai hb3

theorem closure_v8nY1_union_v8nZPrime_ne_top (n : ℕ) [NeZero n] :
    Subgroup.closure (v8nY1 n ∪ v8nZPrime n) ≠ ⊤ := by
  rw [closure_v8nY1_union_v8nZPrime_eq_v8nDiagSubgroup]
  intro htop
  have hb : v8nElem n 0 1 ∈ v8nDiagSubgroup n := by rw [htop]; exact Subgroup.mem_top _
  rw [mem_v8nDiagSubgroup_iff, v8nParity_zero, v8nMod4Parity_one, zero_add] at hb
  exact absurd hb (by decide)

theorem closure_v8nY2_union_v8nZPrime_ne_top (n : ℕ) [NeZero n] :
    Subgroup.closure (v8nY2 n ∪ v8nZPrime n) ≠ ⊤ := by
  rw [closure_v8nY2_union_v8nZPrime_eq_v8nEvenExpASubgroup]
  intro htop
  have ha : v8nElem n 1 0 ∈ v8nEvenExpASubgroup n := by rw [htop]; exact Subgroup.mem_top _
  rw [mem_v8nEvenExpASubgroup_iff, v8nParity_one] at ha
  exact absurd ha (by decide)

/-! ### Candidate subgroups of order $2$ and classification of subgroups of orders $2$ and $3$ -/

/-- The order-2 subgroup $\langle a^n \rangle \le V_{8n}$. -/
def v8nSubgroupAn (n : ℕ) : Subgroup (V8nGroup n) :=
  Subgroup.zpowers (v8nElem n n 0)

theorem v8nSubgroupAn_def (n : ℕ) :
    v8nSubgroupAn n = Subgroup.zpowers (v8nElem n n 0) := by rfl

/-- The order-2 subgroup $\langle a^n b^2 \rangle \le V_{8n}$. -/
def v8nSubgroupAnBSq (n : ℕ) : Subgroup (V8nGroup n) :=
  Subgroup.zpowers (v8nElem n n 2)

theorem v8nSubgroupAnBSq_def (n : ℕ) :
    v8nSubgroupAnBSq n = Subgroup.zpowers (v8nElem n n 2) := by rfl

/-- The subgroup $\langle a^j b \rangle \le V_{8n}$ (of order $2$ when $j$ is odd). -/
def v8nSubgroupAjB (n : ℕ) (j : ZMod (2 * n)) : Subgroup (V8nGroup n) :=
  Subgroup.zpowers (v8nElem n j 1)

theorem v8nSubgroupAjB_def (n : ℕ) (j : ZMod (2 * n)) :
    v8nSubgroupAjB n j = Subgroup.zpowers (v8nElem n j 1) := by rfl

/-- The subgroup $\langle a^j b^3 \rangle \le V_{8n}$ (of order $2$ when $j$ is odd). -/
def v8nSubgroupAjBCube (n : ℕ) (j : ZMod (2 * n)) : Subgroup (V8nGroup n) :=
  Subgroup.zpowers (v8nElem n j 3)

theorem v8nSubgroupAjBCube_def (n : ℕ) (j : ZMod (2 * n)) :
    v8nSubgroupAjBCube n j = Subgroup.zpowers (v8nElem n j 3) := by rfl

/-- The carrier of `Subgroup.zpowers g` when `g ^ 2 = 1` is `{1, g}`. -/
theorem coe_zpowers_of_sq_eq_one {G : Type*} [Group G] {g : G} (hsq : g ^ 2 = 1) :
    (Subgroup.zpowers g : Set G) = {1, g} := by
  ext x
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hmod : g ^ k = g ^ (k % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
      rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one]
    rw [hmod]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

theorem coe_v8nSubgroupAn {n : ℕ} (hn : Odd n) :
    (v8nSubgroupAn n : Set (V8nGroup n)) = {1, v8nElem n n 0} :=
  coe_zpowers_of_sq_eq_one ((v8nElem_ne_one_and_sq_eq_one_iff hn n 0).mpr (Or.inl ⟨rfl, rfl⟩)).2

theorem coe_v8nSubgroupAnBSq {n : ℕ} (hn : Odd n) :
    (v8nSubgroupAnBSq n : Set (V8nGroup n)) = {1, v8nElem n n 2} :=
  coe_zpowers_of_sq_eq_one
    ((v8nElem_ne_one_and_sq_eq_one_iff hn n 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).2

theorem coe_v8nSubgroupBSq (n : ℕ) :
    (v8nSubgroupBSq n : Set (V8nGroup n)) = {1, v8nElem n 0 2} := by
  have hsq : v8nElem n 0 2 ^ 2 = 1 := by
    rw [v8nElem_sq, ← v8nElem_zero_zero n, v8nElem_inj]
    simp only [v8nMod4Parity_two, v8nSign_zero_right, add_zero, zero_mul, v8nHalfTurn_zero,
      true_and]
    decide
  rw [v8nSubgroupBSq_def, v8nB_pow]
  exact coe_zpowers_of_sq_eq_one hsq

theorem coe_v8nSubgroupAjB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    (v8nSubgroupAjB n j : Set (V8nGroup n)) = {1, v8nElem n j 1} :=
  coe_zpowers_of_sq_eq_one
    ((v8nElem_ne_one_and_sq_eq_one_iff hn j 1).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hj⟩)))).2

theorem coe_v8nSubgroupAjBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    (v8nSubgroupAjBCube n j : Set (V8nGroup n)) = {1, v8nElem n j 3} :=
  coe_zpowers_of_sq_eq_one
    ((v8nElem_ne_one_and_sq_eq_one_iff hn j 3).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hj⟩)))).2

theorem natCard_v8nSubgroupAn {n : ℕ} (hn : Odd n) : Nat.card (v8nSubgroupAn n) = 2 := by
  have h := (v8nElem_ne_one_and_sq_eq_one_iff hn n 0).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [v8nSubgroupAn, Nat.card_zpowers, orderOf_eq_prime h.2 h.1]

theorem natCard_v8nSubgroupAnBSq {n : ℕ} (hn : Odd n) : Nat.card (v8nSubgroupAnBSq n) = 2 := by
  have h := (v8nElem_ne_one_and_sq_eq_one_iff hn n 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [v8nSubgroupAnBSq, Nat.card_zpowers, orderOf_eq_prime h.2 h.1]

theorem natCard_v8nSubgroupAjB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    Nat.card (v8nSubgroupAjB n j) = 2 := by
  have h := (v8nElem_ne_one_and_sq_eq_one_iff hn j 1).mpr
    (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hj⟩)))
  rw [v8nSubgroupAjB, Nat.card_zpowers, orderOf_eq_prime h.2 h.1]

theorem natCard_v8nSubgroupAjBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    Nat.card (v8nSubgroupAjBCube n j) = 2 := by
  have h := (v8nElem_ne_one_and_sq_eq_one_iff hn j 3).mpr
    (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hj⟩)))
  rw [v8nSubgroupAjBCube, Nat.card_zpowers, orderOf_eq_prime h.2 h.1]

/-- Exhaustive classification of subgroups of order $2$ in $V_{8n}$ ($n$ odd): every subgroup of
cardinality $2$ is one of $\langle a^n \rangle$, $\langle b^2 \rangle$, $\langle a^n b^2 \rangle$,
$\langle a^j b \rangle$ ($j$ odd), or $\langle a^j b^3 \rangle$ ($j$ odd). -/
theorem eq_of_subgroup_card_two_v8n {n : ℕ} (hn : Odd n) {H : Subgroup (V8nGroup n)}
    (hcard : Nat.card H = 2) :
    H = v8nSubgroupAn n ∨
    H = v8nSubgroupBSq n ∨
    H = v8nSubgroupAnBSq n ∨
    (∃ j : ZMod (2 * n), v8nParity n j = 1 ∧ H = v8nSubgroupAjB n j) ∨
    (∃ j : ZMod (2 * n), v8nParity n j = 1 ∧ H = v8nSubgroupAjBCube n j) := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic H := isCyclic_of_prime_card hcard
  obtain ⟨⟨g, hgH⟩, hgen⟩ := hcyc.exists_generator
  have hordH : orderOf (⟨g, hgH⟩ : H) = 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, hcard]
  have hord : orderOf g = 2 := by simpa [Subgroup.orderOf_mk] using hordH
  have hH_eq : H = Subgroup.zpowers g := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · exact (Subgroup.zpowers_le).mpr hgH
  rcases exists_v8nElem n g with ⟨i, j, rfl⟩
  have hinv : v8nElem n i j ≠ 1 ∧ v8nElem n i j ^ 2 = 1 :=
    (mem_v8nOrderTwoSet_iff n _).mp ((mem_v8nOrderTwoSet_iff_orderOf n _).mpr hord)
  rw [v8nElem_ne_one_and_sq_eq_one_iff hn] at hinv
  rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, hi⟩
  · exact Or.inl hH_eq
  · right; left
    rw [hH_eq, v8nSubgroupBSq_def, v8nB_pow]; rfl
  · right; right; left; exact hH_eq
  · right; right; right; left; exact ⟨i, hi, hH_eq⟩
  · right; right; right; right; exact ⟨i, hi, hH_eq⟩

/-- Set of the $2n + 2$ non-central order-$2$ subgroups of $V_{8n}$: $\langle a^n\rangle$,
$\langle a^n b^2\rangle$, $\langle a^j b\rangle$ ($j$ odd), and $\langle a^j b^3\rangle$
($j$ odd). -/
def v8nCandidateSubgroups (n : ℕ) : Set (Subgroup (V8nGroup n)) :=
  {H | H = v8nSubgroupAn n ∨
    H = v8nSubgroupAnBSq n ∨
    (∃ j : ZMod (2 * n), v8nParity n j = 1 ∧ H = v8nSubgroupAjB n j) ∨
    (∃ j : ZMod (2 * n), v8nParity n j = 1 ∧ H = v8nSubgroupAjBCube n j)}

@[simp]
theorem mem_v8nCandidateSubgroups_iff {n : ℕ} {H : Subgroup (V8nGroup n)} :
    H ∈ v8nCandidateSubgroups n ↔
      H = v8nSubgroupAn n ∨
      H = v8nSubgroupAnBSq n ∨
      (∃ j : ZMod (2 * n), v8nParity n j = 1 ∧ H = v8nSubgroupAjB n j) ∨
      (∃ j : ZMod (2 * n), v8nParity n j = 1 ∧ H = v8nSubgroupAjBCube n j) := by rfl

theorem v8nSubgroupBSq_notMem_v8nCandidateSubgroups {n : ℕ} (hn : Odd n) :
    v8nSubgroupBSq n ∉ v8nCandidateSubgroups n := by
  have hn_ne : (n : ZMod (2 * n)) ≠ 0 := fun h0 => by
    have hle := Nat.le_of_dvd hn.pos ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h0)
    have hn_pos := hn.pos; omega
  rintro (h1 | h2 | ⟨j, hj, h3⟩ | ⟨j, hj, h4⟩)
  · have hmem : v8nElem n 0 2 ∈ (v8nSubgroupAn n : Set (V8nGroup n)) := by
      rw [← h1, coe_v8nSubgroupBSq]; exact Or.inr rfl
    rw [coe_v8nSubgroupAn hn, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · have hmem : v8nElem n 0 2 ∈ (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
      rw [← h2, coe_v8nSubgroupBSq]; exact Or.inr rfl
    rw [coe_v8nSubgroupAnBSq hn, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact hn_ne h.symm
  · have hmem : v8nElem n 0 2 ∈ (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
      rw [← h3, coe_v8nSubgroupBSq]; exact Or.inr rfl
    rw [coe_v8nSubgroupAjB hn hj, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · have hmem : v8nElem n 0 2 ∈ (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
      rw [← h4, coe_v8nSubgroupBSq]; exact Or.inr rfl
    rw [coe_v8nSubgroupAjBCube hn hj, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

/-- Every order-$2$ subgroup of $V_{8n}$ ($n$ odd) is either $\langle b^2\rangle$ or belongs to
`v8nCandidateSubgroups n`. -/
theorem mem_v8nCandidateSubgroups_or_eq_bSq_of_card_two {n : ℕ} (hn : Odd n)
    {H : Subgroup (V8nGroup n)} (hcard : Nat.card H = 2) :
    H = v8nSubgroupBSq n ∨ H ∈ v8nCandidateSubgroups n := by
  rcases eq_of_subgroup_card_two_v8n hn hcard with h1 | h2 | h3 | h4 | h5
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Exact cardinality $|`v8nCandidateSubgroups n`| = 2n + 2$ for odd $n$: every involution
$g \ne b^2$ generates a distinct subgroup $\langle g \rangle = \{1, g\}$. -/
theorem natCard_v8nCandidateSubgroups {n : ℕ} (hn : Odd n) :
    Nat.card (v8nCandidateSubgroups n) = 2 * n + 2 := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  let S : Set (V8nGroup n) := v8nOrderTwoSet n \ {v8nElem n 0 2}
  have hb2_mem : v8nElem n 0 2 ∈ v8nOrderTwoSet n :=
    (mem_v8nOrderTwoSet_iff_orderOf n _).mpr (orderOf_v8nElem_zero_two n)
  have hS_card : Nat.card (v8nOrderTwoSet n) = Nat.card S + 1 := by
    have hnot : v8nElem n 0 2 ∉ S := fun h => h.2 rfl
    rw [← Set.insert_sdiff_self_of_mem hb2_mem, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem hnot (Set.toFinite S), ← Nat.card_coe_set_eq]
  rw [natCard_v8nOrderTwoSet hn] at hS_card
  have hf_mem : ∀ g ∈ S, Subgroup.zpowers g ∈ v8nCandidateSubgroups n := by
    intro g ⟨hg2, hgne⟩
    have hcard : Nat.card (Subgroup.zpowers g) = 2 := by
      rw [Nat.card_zpowers]; exact (mem_v8nOrderTwoSet_iff_orderOf n g).mp hg2
    rcases mem_v8nCandidateSubgroups_or_eq_bSq_of_card_two hn hcard with hb | hcand
    · exfalso
      have hg_in : g ∈ (Subgroup.zpowers g : Set (V8nGroup n)) := Subgroup.mem_zpowers g
      rw [hb, coe_v8nSubgroupBSq, Set.mem_insert_iff, Set.mem_singleton_iff] at hg_in
      rcases hg_in with rfl | rfl
      · have h1 := (mem_v8nOrderTwoSet_iff_orderOf n 1).mp hg2
        rw [orderOf_one] at h1; exact absurd h1 (by decide)
      · exact hgne rfl
    · exact hcand
  have hf_inj : ∀ g₁ (h₁ : g₁ ∈ S) g₂ (h₂ : g₂ ∈ S),
      Subgroup.zpowers g₁ = Subgroup.zpowers g₂ → g₁ = g₂ := by
    intro g₁ ⟨h₁, _⟩ g₂ ⟨h₂, _⟩ heq
    rw [mem_v8nOrderTwoSet_iff] at h₁ h₂
    have hcoe := congrArg (fun H : Subgroup (V8nGroup n) => (H : Set (V8nGroup n))) heq
    rw [coe_zpowers_of_sq_eq_one h₁.2, coe_zpowers_of_sq_eq_one h₂.2] at hcoe
    have hg₁_mem : g₁ ∈ ({1, g₂} : Set (V8nGroup n)) := by rw [← hcoe]; exact Or.inr rfl
    rcases hg₁_mem with rfl | rfl
    · exact absurd rfl h₁.1
    · rfl
  have hf_surj : ∀ H ∈ v8nCandidateSubgroups n, ∃ g, ∃ (_ : g ∈ S), Subgroup.zpowers g = H := by
    intro H hH
    have hn_ne : (n : ZMod (2 * n)) ≠ 0 := fun h0 => by
      have hle := Nat.le_of_dvd hn.pos ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h0)
      have hn_pos := hn.pos; omega
    rcases hH with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨v8nElem n n 0, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_v8nOrderTwoSet_iff, v8nElem_ne_one_and_sq_eq_one_iff hn]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [Set.mem_singleton_iff, v8nElem_inj]; rintro ⟨_, h⟩; exact absurd h (by decide)
    · refine ⟨v8nElem n n 2, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_v8nOrderTwoSet_iff, v8nElem_ne_one_and_sq_eq_one_iff hn]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [Set.mem_singleton_iff, v8nElem_inj]; rintro ⟨h, _⟩; exact hn_ne h
    · refine ⟨v8nElem n j 1, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_v8nOrderTwoSet_iff, v8nElem_ne_one_and_sq_eq_one_iff hn]
        exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hj⟩))
      · rw [Set.mem_singleton_iff, v8nElem_inj]; rintro ⟨_, h⟩; exact absurd h (by decide)
    · refine ⟨v8nElem n j 3, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_v8nOrderTwoSet_iff, v8nElem_ne_one_and_sq_eq_one_iff hn]
        exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hj⟩))
      · rw [Set.mem_singleton_iff, v8nElem_inj]; rintro ⟨_, h⟩; exact absurd h (by decide)
  classical
  let e : S ≃ v8nCandidateSubgroups n :=
    Equiv.ofBijective (fun x => ⟨Subgroup.zpowers x.1, hf_mem x.1 x.2⟩)
      ⟨fun a b hab => Subtype.ext (hf_inj a.1 a.2 b.1 b.2 (Subtype.mk.inj hab)),
       fun ⟨H, hH⟩ => by
         obtain ⟨g, hgS, rfl⟩ := hf_surj H hH
         exact ⟨⟨g, hgS⟩, rfl⟩⟩
  rw [← Nat.card_congr e]
  omega

/-- Exhaustive classification of elements and subgroups of order $3$ in $V_{8n}$: every subgroup
$H \le V_{8n}$ of cardinality $3$ satisfies $3 \mid n$ and $H = \langle a^{2n / 3} \rangle$. -/
theorem eq_of_subgroup_card_three_v8n {n : ℕ} [NeZero n] {H : Subgroup (V8nGroup n)}
    (hcard : Nat.card H = 3) :
    3 ∣ n ∧ H = Subgroup.zpowers (v8nA n ^ (2 * n / 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcyc : IsCyclic H := isCyclic_of_prime_card hcard
  obtain ⟨⟨g, hgH⟩, hgen⟩ := hcyc.exists_generator
  have hordH : orderOf (⟨g, hgH⟩ : H) = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, hcard]
  have hord : orderOf g = 3 := by simpa [Subgroup.orderOf_mk] using hordH
  have hdvd_8n : 3 ∣ 8 * n := by
    rw [← natCard_v8nGroup n]
    exact hcard ▸ Subgroup.card_subgroup_dvd_card H
  have hdvd_n : 3 ∣ n :=
    Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 8) hdvd_8n
  refine ⟨hdvd_n, ?_⟩
  rcases exists_v8nElem n g with ⟨i, j, rfl⟩
  have hj0 : j = 0 := by
    rcases mod4_cases' j with rfl | rfl | rfl | rfl
    · rfl
    · have h42 := orderOf_v8nElem_odd_b n i (j := 1) v8nMod4Parity_one
      rw [hord] at h42; split_ifs at h42 <;> exact absurd h42 (by decide)
    · have hcubes : v8nElem n i 2 ^ 3 = 1 := hord ▸ pow_orderOf_eq_one (v8nElem n i 2)
      have h3 : v8nElem n i 2 ^ 3 = v8nElem n i 2 ^ 2 * v8nElem n i 2 := by group
      rw [h3, v8nElem_sq, v8nElem_mul, ← v8nElem_zero_zero n, v8nElem_inj] at hcubes
      have hj_eq := hcubes.2
      simp only [v8nMod4Parity_two, zero_mul, v8nHalfTurn_zero, add_zero,
        show (2 + 2 : ZMod 4) = 0 by decide, v8nMod4Parity_zero] at hj_eq
      exact absurd hj_eq (by decide)
    · have h42 := orderOf_v8nElem_odd_b n i (j := 3) v8nMod4Parity_three
      rw [hord] at h42; split_ifs at h42 <;> exact absurd h42 (by decide)
  subst hj0
  rcases hdvd_n with ⟨m, rfl⟩
  have hm_pos : 0 < m := by
    have hn_pos := Nat.pos_of_ne_zero (NeZero.ne (3 * m)); omega
  have : NeZero (3 * m) := ⟨by omega⟩
  have hdiv : 2 * (3 * m) / 3 = 2 * m := by omega
  let K : Subgroup (V8nGroup (3 * m)) := Subgroup.zpowers (v8nA (3 * m) ^ (2 * (3 * m) / 3))
  have hK_card : Nat.card K = 3 := by
    rw [Nat.card_zpowers, orderOf_pow, orderOf_v8nA, hdiv, Nat.gcd_eq_right ⟨3, by ring⟩,
      show 2 * (3 * m) = 3 * (2 * m) by ring, Nat.mul_div_cancel _ (by omega)]
  have hg_eq : v8nElem (3 * m) i 0 = v8nA (3 * m) ^ i.val := by
    rw [v8nElem_eq_pow_mul_pow, ZMod.val_zero, pow_zero, mul_one]
  have hdvd_i : 2 * m ∣ i.val := by
    let k : ℕ := i.val * 3
    have hpow1 : v8nA (3 * m) ^ k = 1 := by
      dsimp [k]; rw [pow_mul, ← hg_eq]
      exact Eq.trans (congrArg (v8nElem (3 * m) i 0 ^ ·) hord.symm)
        (pow_orderOf_eq_one (v8nElem (3 * m) i 0))
    have h6m : 2 * (3 * m) ∣ k := by
      rw [← orderOf_v8nA (3 * m)]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
    have h6m' : (2 * m) * 3 ∣ i.val * 3 := by
      simpa [k, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h6m
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).mp h6m'
  rcases hdvd_i with ⟨q, hq⟩
  have hg_mem_K : v8nElem (3 * m) i 0 ∈ K := by
    rw [hg_eq, hq, pow_mul, ← hdiv]
    exact pow_mem (Subgroup.mem_zpowers _) q
  have hH_le_K : H ≤ K := by
    intro x hx
    obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
    have hx_eq : x = v8nElem (3 * m) i 0 ^ k := by simpa using (congrArg Subtype.val hk).symm
    rw [hx_eq]; exact zpow_mem hg_mem_K k
  have hK_ncard : (K : Set (V8nGroup (3 * m))).ncard ≤ (H : Set (V8nGroup (3 * m))).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact hK_card.le.trans hcard.symm.le
  exact SetLike.ext' (Set.eq_of_subset_of_ncard_le hH_le_K hK_ncard (Set.toFinite _))

/-! ### Explicit left cosets of order-$2$ subgroups -/

/-- Left coset decomposition for $H = \langle a^n \rangle$:
* $a^i H = \{a^i, a^{i+n}\}$,
* $a^i b H = \{a^i b, a^{i-n} b^3\}$,
* $a^i b^2 H = \{a^i b^2, a^{i+n} b^2\}$,
* $a^i b^3 H = \{a^i b^3, a^{i-n} b\}$. -/
theorem leftCoset_v8nSubgroupAn {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) (k : ZMod 4) :
    v8nElem n i k • (v8nSubgroupAn n : Set (V8nGroup n)) =
      {v8nElem n i k,
       v8nElem n (i + v8nSign (v8nMod4Parity k) (n : ZMod (2 * n)))
         (k + v8nHalfTurn (v8nMod4Parity k))} := by
  rw [coe_v8nSubgroupAn hn, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
    smul_eq_mul, mul_one, v8nElem_mul, v8nParity_natCast_of_odd hn, mul_one, add_zero]

/-- Left coset decomposition for $H = \langle a^n b^2 \rangle$:
* $a^i H = \{a^i, a^{i+n} b^2\}$,
* $a^i b H = \{a^i b, a^{i-n} b\}$,
* $a^i b^2 H = \{a^i b^2, a^{i+n}\}$,
* $a^i b^3 H = \{a^i b^3, a^{i-n} b^3\}$. -/
theorem leftCoset_v8nSubgroupAnBSq {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) (k : ZMod 4) :
    v8nElem n i k • (v8nSubgroupAnBSq n : Set (V8nGroup n)) =
      {v8nElem n i k,
       v8nElem n (i + v8nSign (v8nMod4Parity k) (n : ZMod (2 * n)))
         (k + 2 + v8nHalfTurn (v8nMod4Parity k))} := by
  rw [coe_v8nSubgroupAnBSq hn, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
    smul_eq_mul, mul_one, v8nElem_mul, v8nParity_natCast_of_odd hn, mul_one]

/-- Left coset decomposition for $H = \langle b^2 \rangle$:
* $a^i b^k H = \{a^i b^k, a^i b^{k+2}\}$. -/
theorem leftCoset_v8nSubgroupBSq (n : ℕ) (i : ZMod (2 * n)) (k : ZMod 4) :
    v8nElem n i k • (v8nSubgroupBSq n : Set (V8nGroup n)) =
      {v8nElem n i k, v8nElem n i (k + 2)} := by
  rw [coe_v8nSubgroupBSq n, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
    smul_eq_mul, mul_one, v8nElem_mul]
  simp

/-- Left coset decomposition for $H = \langle a^j b \rangle$ ($j$ odd):
* $a^i H = \{a^i, a^{i+j} b\}$,
* $a^i b H = \{a^i b, a^{i-j}\}$,
* $a^i b^2 H = \{a^i b^2, a^{i+j} b^3\}$,
* $a^i b^3 H = \{a^i b^3, a^{i-j} b^2\}$. -/
theorem leftCoset_v8nSubgroupAjB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) (i : ZMod (2 * n)) (k : ZMod 4) :
    v8nElem n i k • (v8nSubgroupAjB n j : Set (V8nGroup n)) =
      {v8nElem n i k,
       v8nElem n (i + v8nSign (v8nMod4Parity k) j)
         (k + 1 + v8nHalfTurn (v8nMod4Parity k))} := by
  rw [coe_v8nSubgroupAjB hn hj, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
    smul_eq_mul, mul_one, v8nElem_mul, hj, mul_one]

/-- Left coset decomposition for $H = \langle a^j b^3 \rangle$ ($j$ odd):
* $a^i H = \{a^i, a^{i+j} b^3\}$,
* $a^i b H = \{a^i b, a^{i-j} b^2\}$,
* $a^i b^2 H = \{a^i b^2, a^{i+j} b\}$,
* $a^i b^3 H = \{a^i b^3, a^{i-j}\}$. -/
theorem leftCoset_v8nSubgroupAjBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) (i : ZMod (2 * n)) (k : ZMod 4) :
    v8nElem n i k • (v8nSubgroupAjBCube n j : Set (V8nGroup n)) =
      {v8nElem n i k,
       v8nElem n (i + v8nSign (v8nMod4Parity k) j)
         (k + 3 + v8nHalfTurn (v8nMod4Parity k))} := by
  rw [coe_v8nSubgroupAjBCube hn hj, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
    smul_eq_mul, mul_one, v8nElem_mul, hj, mul_one]

end Papers.arxiv_2505_03952
