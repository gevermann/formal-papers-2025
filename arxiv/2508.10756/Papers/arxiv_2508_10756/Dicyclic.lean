module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Marrow,
   "Strong Gelfand Pairs of the Dihedral and Dicyclic Groups",
   arXiv:2508.10756 (v1), https://arxiv.org/abs/2508.10756.
   Original paper copyright (c) 2025 Joseph E. Marrow, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
public import PaperLib.RepresentationTheory.Induction.GelfandPair

import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Strong Gelfand Pairs of Dicyclic Groups (`arXiv:2508.10756v1`)

This module formalizes under standard Lean axioms the dicyclic-group results of Joseph E. Marrow,
*Strong Gelfand Pairs of the Dihedral and Dicyclic Groups* (`arXiv:2508.10756v1`,
`Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex`,
§1 Theorem 1.2, §2 presentation and subgroup preliminaries, and §4 Propositions 4.1–4.5 and
Corollaries 4.4 and 4.6).

In the source paper, the dicyclic group of order $4n$ is presented as
$$\mathrm{Dic}_{4n} = \langle a, b \mid a^n = b^2,\, b^4 = 1,\, b a b^{-1} = a^{-1} \rangle.$$
We model $\mathrm{Dic}_{4n}$ directly on Mathlib's `QuaternionGroup n` (of cardinality $4n$ for
$1 \le n$), identifying the rotation generator $a$ with `QuaternionGroup.a 1` and the non-rotation
generator $b$ with `QuaternionGroup.xa 0`. Strong Gelfand pairs and subgroups are modeled via
`Subgroup.IsStrongGelfandPair` and `Subgroup.IsStrongGelfandSubgroup`.

## Main declarations

* Presentation and generator bridge (§2):
  `Papers.arxiv_2508_10756.a_one_pow_eq_xa_zero_sq`,
  `Papers.arxiv_2508_10756.xa_zero_pow_four`,
  `Papers.arxiv_2508_10756.xa_zero_mul_a_one_mul_inv`,
  `Papers.arxiv_2508_10756.xa_zero_mul_a_one_zpow`,
  `Papers.arxiv_2508_10756.xa_zero_mul_a_one_pow`,
  `Papers.arxiv_2508_10756.closure_a_one_xa_zero`,
  `Papers.arxiv_2508_10756.zpowers_a_one_eq_quaternionRotations`,
  `Papers.arxiv_2508_10756.zpowers_a_one_sq_eq_zpowers_a_two`,
  `Papers.arxiv_2508_10756.zpowers_a_one_sq_eq_commutator`,
  `Papers.arxiv_2508_10756.zpowers_xa_zero_sq_eq_zpowers_a_n`.
* Degenerate abelian case $n = 1$ (§1 & §4):
  `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour`,
  `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour_a`,
  `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour_xa`,
  `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour_symm`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_one`.
* Non-rotation cyclic and dicyclic subgroups (Propositions 4.1 & 4.2):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_xa`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_xa_zero_mul_a_one_zpow`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_xa_zero_mul_a_one_pow`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_of_not_le_quaternionRotations`,
  `Papers.arxiv_2508_10756.isStrongGelfandSubgroup_dicyclicSubgroup`,
  `Papers.arxiv_2508_10756.isStrongGelfandSubgroup_of_mulEquiv_quaternionGroup`.
* Rotation subgroup classification, parity refinement of $\langle a^2 \rangle$, and maximal cyclic
  subgroup (Proposition 4.3 & Corollary 4.4):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_of_le_quaternionRotations_iff`,
  `Papers.arxiv_2508_10756.natCard_zpowers_a_one_sq`,
  `Papers.arxiv_2508_10756.relIndex_zpowers_a_one_sq`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_iff`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_quaternionGroup_two_zpowers_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_quaternionGroup_four_zpowers_sq`,
  `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_a_one_sq`,
  `Papers.arxiv_2508_10756.quaternionGroup_four_zpowers_a_one_sq_witness`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_a_one_sq_of_even`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_of_odd`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionRotations`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one`.
* Exclusion of smaller rotation subgroups and the center (Proposition 4.5 & Corollary 4.6):
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_le_rotations_of_card_lt`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_a_one_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_a_one_ne`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_xa_zero_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_center`.
* Full classification and non-vacuity witnesses (Theorem 1.2):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_imp`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_iff`,
  `Papers.arxiv_2508_10756.quaternionGroup_three_strongGelfand_witness`,
  `Papers.arxiv_2508_10756.quaternionGroup_six_strongGelfand_witness`.

## Source correspondence

All references are to
`Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex`
(`arXiv:2508.10756v1`):

* §1 line 103 & §4 line 400 ($\mathrm{Dic}_4 \cong \mathcal{C}_4$, all subgroups strong Gelfand):
  `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_one`.
* §2 lines 110–113 ($\mathrm{Dic}_{4n}$ presentation):
  `Papers.arxiv_2508_10756.a_one_pow_eq_xa_zero_sq`,
  `Papers.arxiv_2508_10756.xa_zero_pow_four`,
  `Papers.arxiv_2508_10756.xa_zero_mul_a_one_mul_inv`,
  `Papers.arxiv_2508_10756.closure_a_one_xa_zero`.
* Lemma 2.1 (`\label{stack}`, lines 121–123):
  `Subgroup.not_isStrongGelfandPair_of_le` and `Subgroup.not_isStrongGelfandSubgroup_of_le`
  in `PaperLib.RepresentationTheory.Induction.GelfandPair`.
* Lemma 2.3 (`\label{dicsub}`, lines 133–135):
  `QuaternionGroup.isCyclic_or_nonempty_mulEquiv_quaternionGroup` and
  `QuaternionGroup.isCyclic_or_exists_dvd_mulEquiv_quaternionGroup`
  in `PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup`.
* Proposition 4.1 (`\label{dicsmall}`, lines 402–404):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_xa`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_xa_zero_mul_a_one_zpow`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_xa_zero_mul_a_one_pow`.
* Proposition 4.2 (`\label{dicindic}`, lines 498–500):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_of_not_le_quaternionRotations`,
  `Papers.arxiv_2508_10756.isStrongGelfandSubgroup_dicyclicSubgroup`,
  `Papers.arxiv_2508_10756.isStrongGelfandSubgroup_of_mulEquiv_quaternionGroup`.
* Proposition 4.3 (`\label{dicsquare}`, lines 503–505, parity refinement):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_iff`,
  `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_a_one_sq`,
  `Papers.arxiv_2508_10756.quaternionGroup_four_zpowers_a_one_sq_witness`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_a_one_sq_of_even`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_of_odd`.
* Corollary 4.4 (`\label{diccyclic}`, lines 573–575):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionRotations`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one`.
* Proposition 4.5 (`\label{dicnomore}`, lines 578–580):
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_le_rotations_of_card_lt`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_a_one_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_a_one_ne`.
* Corollary 4.6 (`\label{diccenter}`, lines 587–589):
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_xa_zero_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_center`.
* Theorem 1.2 (`\label{dicsgp}`, lines 100–102):
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_imp` (exact forward
  classification) and `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_iff` (sharp
  bidirectional characterization).

## Formalization notes

* **Proposition 4.3 (`\label{dicsquare}`, lines 503–571) — statement discrepancy / parity
  refinement for $\langle a^2 \rangle$**:
  Proposition 4.3 states that $(\mathrm{Dic}_{4n}, \langle a^2 \rangle)$ is a strong Gelfand pair
  for all $n \ge 2$. In fact, $(\mathrm{Dic}_{4n}, \langle a^2 \rangle)$ is a strong Gelfand pair
  if and only if $n$ is odd (`Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_iff`,
  disproved universally in
  `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_a_one_sq`).
  When $n = 2m$ is even, the 2-dimensional irreducible character $\psi_m$ of $\mathrm{Dic}_{4n}$
  satisfies $\psi_m((a^2)^r) = 2(-1)^r$, restricting to twice the order-$2$ linear character
  $\mu_m$ of $\langle a^2 \rangle \cong \mathcal{C}_n$ (in Table 11, line 559
  omits the factor of $2$ in the exponent on $(a^2)^r$, and line 568 overlooks the self-conjugate
  case $j = k = m$).
  At $n = 2$ ($\mathrm{Dic}_8 = Q_8$), $\langle a^2 \rangle = \langle b^2 \rangle = Z(Q_8)$, which
  Corollary 4.6 itself excludes; at $n = 4$ ($\mathrm{Dic}_{16}$), $\langle a^2 \rangle \cong
  \mathcal{C}_4$ is distinct from $\langle b^2 \rangle \cong \mathcal{C}_2$ and still fails to be
  strong Gelfand
  (`Papers.arxiv_2508_10756.not_isStrongGelfandPair_quaternionGroup_two_zpowers_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_quaternionGroup_four_zpowers_sq`,
  `Papers.arxiv_2508_10756.quaternionGroup_four_zpowers_a_one_sq_witness`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_a_one_sq_of_even`). The forward
  implication in Theorem 1.2 (`Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_imp`),
  Corollary 4.4, Proposition 4.5, and Corollary 4.6 all hold as stated for every $n \ge 2$, while
  the converse direction requires `Odd n` on the index-$4$ cyclic subgroup $\langle a^2 \rangle$
  (`Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_iff`).
* **Minor prose/cross-reference slips**:
  Line 499 (Proposition 4.2) and line 593 write "dihedral subgroup" where "dicyclic subgroup"
  $\mathrm{Dic}_{4k} \le \mathrm{Dic}_{4n}$ is intended; line 590 (proof of Corollary 4.6) cites
  Corollary 4.4 (`\ref{diccyclic}`) where Proposition 4.5 (`\ref{dicnomore}`, together with the
  $n = 2$ case above) is used.
-/

public section

namespace Papers.arxiv_2508_10756

open QuaternionGroup

/-! ### 1. Generator & Presentation Bridge (§2, lines 110–113) -/

private lemma a_one_zpow_eq {n : ℕ} (i : ℤ) :
    (a 1 : QuaternionGroup n) ^ i = a (i : ZMod (2 * n)) := by
  cases i with
  | ofNat m => simp
  | negSucc m =>
    rw [zpow_negSucc, a_one_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [a_mul_a, show ((m + 1 : ℕ) : ZMod (2 * n)) + (Int.negSucc m : ZMod (2 * n)) = 0 by
      push_cast; ring, a_zero]

/-- Presentation relation $a^n = b^2$ in `QuaternionGroup n` for $a = \mathrm{a}\ 1$ and
$b = \mathrm{xa}\ 0$. -/
theorem a_one_pow_eq_xa_zero_sq (n : ℕ) :
    (a 1 : QuaternionGroup n) ^ n = (xa 0) ^ 2 := by
  rw [a_one_pow, xa_sq]

/-- Presentation relation $b^4 = 1$ in `QuaternionGroup n` for $b = \mathrm{xa}\ 0$. -/
theorem xa_zero_pow_four (n : ℕ) :
    (xa 0 : QuaternionGroup n) ^ 4 = 1 :=
  xa_pow_four 0

/-- Presentation relation $b a b^{-1} = a^{-1}$ in `QuaternionGroup n` for $a = \mathrm{a}\ 1$
and $b = \mathrm{xa}\ 0$. -/
theorem xa_zero_mul_a_one_mul_inv (n : ℕ) :
    (xa 0 : QuaternionGroup n) * a 1 * (xa 0)⁻¹ = (a 1)⁻¹ :=
  TauCeti.conj_eq_inv_of_notMem_quaternionRotations
    (TauCeti.xa_notMem_quaternionRotations 0) (TauCeti.a_mem_quaternionRotations 1)

/-- In `QuaternionGroup n`, $b a^i = \mathrm{xa}\ i$ for every integer exponent $i \in \mathbb{Z}$,
where $a = \mathrm{a}\ 1$ and $b = \mathrm{xa}\ 0$. -/
theorem xa_zero_mul_a_one_zpow (n : ℕ) (i : ℤ) :
    (xa 0 : QuaternionGroup n) * (a 1) ^ i = xa (i : ZMod (2 * n)) := by
  rw [a_one_zpow_eq, xa_mul_a, zero_add]

/-- In `QuaternionGroup n`, $b a^i = \mathrm{xa}\ i$ for every natural exponent $i \in \mathbb{N}$,
where $a = \mathrm{a}\ 1$ and $b = \mathrm{xa}\ 0$. -/
theorem xa_zero_mul_a_one_pow (n : ℕ) (i : ℕ) :
    (xa 0 : QuaternionGroup n) * (a 1) ^ i = xa (i : ZMod (2 * n)) := by
  rw [a_one_pow, xa_mul_a, zero_add]

/-- For every $n \in \mathbb{N}$, the elements `a 1` and `xa 0` generate `QuaternionGroup n`. -/
theorem closure_a_one_xa_zero (n : ℕ) :
    Subgroup.closure ({a 1, xa 0} : Set (QuaternionGroup n)) = ⊤ := by
  have ha1 : (a 1 : QuaternionGroup n) ∈ Subgroup.closure ({a 1, xa 0} : Set (QuaternionGroup n)) :=
    Subgroup.subset_closure (by simp)
  have hxa0 :
      (xa 0 : QuaternionGroup n) ∈ Subgroup.closure ({a 1, xa 0} : Set (QuaternionGroup n)) :=
    Subgroup.subset_closure (by simp)
  rw [eq_top_iff]
  rintro (i | i) _
  · rw [show (a i : QuaternionGroup n) = (a 1) ^ (ZMod.cast i : ℤ) by
      rw [a_one_zpow_eq, ZMod.intCast_zmod_cast]]
    exact zpow_mem ha1 _
  · rw [show (xa i : QuaternionGroup n) = xa 0 * (a 1) ^ (ZMod.cast i : ℤ) by
      rw [xa_zero_mul_a_one_zpow, ZMod.intCast_zmod_cast]]
    exact mul_mem hxa0 (zpow_mem ha1 _)

/-- The cyclic subgroup generated by `a 1` in `QuaternionGroup n` equals the index-$2$ rotation
subgroup `TauCeti.quaternionRotations n`. -/
theorem zpowers_a_one_eq_quaternionRotations (n : ℕ) :
    Subgroup.zpowers (a 1 : QuaternionGroup n) = TauCeti.quaternionRotations n := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 1)) fun g hg ↦ ?_
  obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hg
  exact Subgroup.mem_zpowers_iff.mpr ⟨ZMod.cast i, by rw [a_one_zpow_eq, ZMod.intCast_zmod_cast]⟩

/-- The subgroup generated by `(a 1) ^ 2` in `QuaternionGroup n` equals `Subgroup.zpowers (a 2)`. -/
theorem zpowers_a_one_sq_eq_zpowers_a_two (n : ℕ) :
    Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2) = Subgroup.zpowers (a 2) := by
  rw [a_one_pow, Nat.cast_ofNat]

/-- The subgroup generated by `(a 1) ^ 2` in `QuaternionGroup n` equals the derived subgroup
`commutator (QuaternionGroup n)`. -/
theorem zpowers_a_one_sq_eq_commutator (n : ℕ) :
    Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2) = commutator (QuaternionGroup n) := by
  rw [zpowers_a_one_sq_eq_zpowers_a_two, commutator_eq_zpowers_a_two]

/-- The subgroup generated by `(xa 0) ^ 2` in `QuaternionGroup n` equals `Subgroup.zpowers (a n)`.
-/
theorem zpowers_xa_zero_sq_eq_zpowers_a_n (n : ℕ) :
    Subgroup.zpowers ((xa 0 : QuaternionGroup n) ^ 2) = Subgroup.zpowers (a n) := by
  rw [xa_sq]

/-! ### 2. Degenerate Abelian Case $n = 1$ (§1 line 103 & §4 line 400) -/

/-- Explicit group isomorphism `QuaternionGroup 1 ≃* Multiplicative (ZMod 4)` sending `a 0 ↦ 0`,
`xa 0 ↦ 1`, `a 1 ↦ 2`, and `xa 1 ↦ 3` (written multiplicatively). -/
def quaternionGroupOneMulEquivZModFour : QuaternionGroup 1 ≃* Multiplicative (ZMod 4) where
  toFun
    | a i => Multiplicative.ofAdd (2 * (i.val : ZMod 4))
    | xa i => Multiplicative.ofAdd (2 * (i.val : ZMod 4) + 1)
  invFun y := (xa 0) ^ (Multiplicative.toAdd y).val
  left_inv g := by
    cases g with
    | a i | xa i => fin_cases i <;> decide
  right_inv y := by fin_cases y <;> decide
  map_mul' g₁ g₂ := by
    cases g₁ with
    | a i | xa i =>
      cases g₂ with
      | a j | xa j => fin_cases i <;> fin_cases j <;> decide

/-- Evaluation of `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour` on a rotation
`a i`. -/
@[simp, grind =]
theorem quaternionGroupOneMulEquivZModFour_a (i : ZMod (2 * 1)) :
    quaternionGroupOneMulEquivZModFour (a i) = Multiplicative.ofAdd (2 * (i.val : ZMod 4)) := by
  rfl

/-- Evaluation of `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour` on a non-rotation
`xa i`. -/
@[simp, grind =]
theorem quaternionGroupOneMulEquivZModFour_xa (i : ZMod (2 * 1)) :
    quaternionGroupOneMulEquivZModFour (xa i) =
      Multiplicative.ofAdd (2 * (i.val : ZMod 4) + 1) := by
  rfl

/-- Inverse evaluation of `Papers.arxiv_2508_10756.quaternionGroupOneMulEquivZModFour`. -/
@[simp, grind =]
theorem quaternionGroupOneMulEquivZModFour_symm (y : Multiplicative (ZMod 4)) :
    quaternionGroupOneMulEquivZModFour.symm y = (xa 0) ^ (Multiplicative.toAdd y).val := by
  rfl

/-- Every subgroup of `QuaternionGroup 1` ($\mathrm{Dic}_4 \cong \mathcal{C}_4$) forms a strong
Gelfand pair. -/
theorem isStrongGelfandPair_quaternionGroup_one (H : Subgroup (QuaternionGroup 1)) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup 1) H := by
  have : IsMulCommutative (QuaternionGroup 1) := commutative_iff.mpr rfl
  exact Subgroup.isStrongGelfandPair_of_isMulCommutative (QuaternionGroup 1) H

/-! ### 3. Non-Rotation Order-4 Cyclic Subgroups (Proposition 4.1, lines 402–404) -/

/-- For every $n \ge 1$ and $j \in \mathbb{Z}/(2n)\mathbb{Z}$, the cyclic subgroup of order $4$
generated by `xa j` forms a strong Gelfand pair with `QuaternionGroup n`. -/
theorem isStrongGelfandPair_zpowers_xa {n : ℕ} (hn : 1 ≤ n) (j : ZMod (2 * n)) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) (Subgroup.zpowers (xa j)) := by
  have : NeZero n := ⟨by omega⟩
  exact Subgroup.isStrongGelfandPair_of_not_le_of_index_two_conj_eq_inv
    (TauCeti.index_quaternionRotations n)
    (TauCeti.xa_notMem_quaternionRotations 0)
    (fun _ hx ↦ TauCeti.conj_eq_inv_of_notMem_quaternionRotations
      (TauCeti.xa_notMem_quaternionRotations 0) hx)
    (fun hle ↦ TauCeti.xa_notMem_quaternionRotations j (hle (Subgroup.mem_zpowers (xa j))))

/-- For $n \ge 2$ and any $i \in \mathbb{Z}$, the cyclic subgroup $\langle b a^i \rangle$ generated
by `xa 0 * a 1 ^ i` forms a strong Gelfand pair with `QuaternionGroup n`. -/
theorem isStrongGelfandPair_zpowers_xa_zero_mul_a_one_zpow {n : ℕ} (hn : 2 ≤ n) (i : ℤ) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) (Subgroup.zpowers (xa 0 * a 1 ^ i)) := by
  rw [xa_zero_mul_a_one_zpow]
  exact isStrongGelfandPair_zpowers_xa (Nat.one_le_of_lt hn) (i : ZMod (2 * n))

/-- Natural-exponent companion to `isStrongGelfandPair_zpowers_xa_zero_mul_a_one_zpow`: for
$n \ge 2$ and $i \in \mathbb{N}$, `(QuaternionGroup n, Subgroup.zpowers (xa 0 * a 1 ^ i))` is a
strong Gelfand pair. -/
theorem isStrongGelfandPair_zpowers_xa_zero_mul_a_one_pow {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) (Subgroup.zpowers (xa 0 * a 1 ^ i)) := by
  rw [xa_zero_mul_a_one_pow]
  exact isStrongGelfandPair_zpowers_xa (Nat.one_le_of_lt hn) (i : ZMod (2 * n))

/-! ### 4. Dicyclic and Non-Rotation Subgroups (Proposition 4.2, lines 498–500) -/

/-- For $n \ge 1$, every subgroup $H \le \mathrm{QuaternionGroup}\ n$ not contained in the cyclic
rotation subgroup `TauCeti.quaternionRotations n` forms a strong Gelfand pair with
`QuaternionGroup n`. -/
theorem isStrongGelfandPair_of_not_le_quaternionRotations {n : ℕ} (hn : 1 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : ¬ H ≤ TauCeti.quaternionRotations n) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) H := by
  have hxa : ∃ j : ZMod (2 * n), xa j ∈ H := by
    by_contra hno
    push Not at hno
    refine hH fun g hg ↦ ?_
    rcases g with i | j
    · exact TauCeti.a_mem_quaternionRotations i
    · exact absurd hg (hno j)
  obtain ⟨j, hj⟩ := hxa
  exact (isStrongGelfandPair_zpowers_xa hn j).mono (Subgroup.zpowers_le.mpr hj)

/-- For $n \ge 2$, any divisor $k \mid n$, and $j \in \mathbb{Z}/(2n)\mathbb{Z}$, the subgroup
`dicyclicSubgroup n k j` is isomorphic to `QuaternionGroup k` and is a strong Gelfand subgroup of
`QuaternionGroup n`. -/
theorem isStrongGelfandSubgroup_dicyclicSubgroup {n k : ℕ} (hn : 2 ≤ n) (hdvd : k ∣ n)
    (j : ZMod (2 * n)) :
    Nonempty (dicyclicSubgroup n k j ≃* QuaternionGroup k) ∧
      (dicyclicSubgroup n k j).IsStrongGelfandSubgroup := by
  refine ⟨⟨dicyclicSubgroupMulEquiv (Nat.zero_lt_of_lt hn) hdvd j⟩, ?_⟩
  rw [Subgroup.isStrongGelfandSubgroup_iff]
  exact isStrongGelfandPair_of_not_le_quaternionRotations (Nat.one_le_of_lt hn)
    (dicyclicSubgroup_not_le_rotations n k j)

/-- For $n \ge 2$ and $k \ge 2$, every subgroup $H \le \mathrm{QuaternionGroup}\ n$ isomorphic to
`QuaternionGroup k` is a strong Gelfand subgroup of `QuaternionGroup n`. -/
theorem isStrongGelfandSubgroup_of_mulEquiv_quaternionGroup {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {H : Subgroup (QuaternionGroup n)} (he : Nonempty (H ≃* QuaternionGroup k)) :
    H.IsStrongGelfandSubgroup := by
  rw [Subgroup.isStrongGelfandSubgroup_iff]
  exact isStrongGelfandPair_of_not_le_quaternionRotations (Nat.one_le_of_lt hn)
    (not_le_rotations_of_mulEquiv_quaternionGroup hk he)

/-! ### 5. Rotation Subgroup Classification & Parity Refinement (Proposition 4.3, lines 503–505) -/

/-- Complete characterization of rotation strong Gelfand pairs in `QuaternionGroup n` ($n \ge 1$):
for $H \le \mathrm{TauCeti.quaternionRotations}\ n$, `(QuaternionGroup n, H)` is a strong Gelfand
pair if and only if $H$ is the full rotation subgroup or $H$ has relative index $2$ in
`TauCeti.quaternionRotations n` and odd cardinality. -/
theorem isStrongGelfandPair_of_le_quaternionRotations_iff {n : ℕ} (hn : 1 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : H ≤ TauCeti.quaternionRotations n) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) H ↔
      H = TauCeti.quaternionRotations n ∨
        (H.relIndex (TauCeti.quaternionRotations n) = 2 ∧ Odd (Nat.card H)) := by
  have : NeZero n := ⟨by omega⟩
  exact Subgroup.isStrongGelfandPair_iff_of_le_cyclic_of_index_two_conj_eq_inv
    (TauCeti.index_quaternionRotations n)
    (TauCeti.xa_notMem_quaternionRotations 0)
    (fun _ hx ↦ TauCeti.conj_eq_inv_of_notMem_quaternionRotations
      (TauCeti.xa_notMem_quaternionRotations 0) hx)
    hH

/-- For $n \ge 1$, the cyclic subgroup generated by `(a 1) ^ 2` in `QuaternionGroup n` has
cardinality $n$. -/
theorem natCard_zpowers_a_one_sq {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)) = n := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_zpowers, orderOf_pow, orderOf_a_one, Nat.gcd_eq_right (dvd_mul_right 2 n),
    Nat.mul_div_right n two_pos]

private lemma card_mul_relIndex_quaternionRotations {n : ℕ}
    {H : Subgroup (QuaternionGroup n)} (hH : H ≤ TauCeti.quaternionRotations n) :
    Nat.card H * H.relIndex (TauCeti.quaternionRotations n) = 2 * n := by
  have hcard : Nat.card ↥(H.subgroupOf (TauCeti.quaternionRotations n)) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv
  have hmul := (H.subgroupOf (TauCeti.quaternionRotations n)).card_mul_index
  rwa [hcard, card_quaternionRotations] at hmul

/-- For $n \ge 1$, the subgroup generated by `(a 1) ^ 2` has relative index $2$ in the rotation
subgroup `TauCeti.quaternionRotations n`. -/
theorem relIndex_zpowers_a_one_sq {n : ℕ} (hn : 1 ≤ n) :
    (Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)).relIndex
      (TauCeti.quaternionRotations n) = 2 := by
  have hle : Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2) ≤ TauCeti.quaternionRotations n := by
    rw [zpowers_a_one_sq_eq_zpowers_a_two]
    exact Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 2)
  have hmul := card_mul_relIndex_quaternionRotations hle
  rw [natCard_zpowers_a_one_sq hn] at hmul
  exact Nat.eq_of_mul_eq_mul_left hn (hmul.trans (mul_comm 2 n))

/-- For $n \ge 1$, `(QuaternionGroup n, Subgroup.zpowers ((a 1) ^ 2))` is a strong Gelfand pair if
and only if $n$ is odd. -/
theorem isStrongGelfandPair_zpowers_a_one_sq_iff {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n)
      (Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)) ↔ Odd n := by
  have hle : Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2) ≤ TauCeti.quaternionRotations n := by
    rw [zpowers_a_one_sq_eq_zpowers_a_two]
    exact Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 2)
  have hne : Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2) ≠ TauCeti.quaternionRotations n := by
    intro heq
    have hcard := congrArg (fun K : Subgroup (QuaternionGroup n) ↦ Nat.card K) heq
    rw [natCard_zpowers_a_one_sq hn, card_quaternionRotations] at hcard
    omega
  rw [isStrongGelfandPair_of_le_quaternionRotations_iff hn hle, relIndex_zpowers_a_one_sq hn,
    natCard_zpowers_a_one_sq hn]
  exact ⟨fun h ↦ (h.resolve_left hne).2, fun hodd ↦ Or.inr ⟨rfl, hodd⟩⟩

/-- Concrete even-parameter counterexample at $n = 2$ ($\mathrm{Dic}_8 = Q_8$): the index-$4$
cyclic subgroup $\langle a^2 \rangle$ does not form a strong Gelfand pair with
`QuaternionGroup 2`. -/
theorem not_isStrongGelfandPair_quaternionGroup_two_zpowers_sq :
    ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup 2)
      (Subgroup.zpowers ((a 1 : QuaternionGroup 2) ^ 2)) := by
  rw [isStrongGelfandPair_zpowers_a_one_sq_iff (by decide)]
  decide

/-- Concrete even-parameter counterexample at $n = 4$ ($\mathrm{Dic}_{16}$, where
$\langle a^2 \rangle \cong \mathcal{C}_4$ is distinct from $\langle b^2 \rangle \cong
\mathcal{C}_2$): `(QuaternionGroup 4, Subgroup.zpowers ((a 1) ^ 2))` is not a strong Gelfand
pair. -/
theorem not_isStrongGelfandPair_quaternionGroup_four_zpowers_sq :
    ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup 4)
      (Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2)) := by
  rw [isStrongGelfandPair_zpowers_a_one_sq_iff (by decide)]
  decide

/-- Refutation of the universal claim that `(QuaternionGroup n, Subgroup.zpowers ((a 1) ^ 2))` is a
strong Gelfand pair for every $n \ge 2$: it fails at $n = 2$. -/
theorem not_forall_isStrongGelfandPair_zpowers_a_one_sq :
    ¬ ∀ n : ℕ, 2 ≤ n →
      Subgroup.IsStrongGelfandPair (QuaternionGroup n)
        (Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)) := by
  intro hall
  exact not_isStrongGelfandPair_quaternionGroup_two_zpowers_sq (hall 2 (by decide))

/-- Non-vacuity and sharpness witness for the $\langle a^2 \rangle$ strong Gelfand criterion at
$n = 4$: `QuaternionGroup 4` satisfies $2 \le 4$ and is noncommutative, the subgroup
$\langle a^2 \rangle$ is nontrivial, distinct from the center, isomorphic to `QuaternionGroup 1`,
and still fails to form a strong Gelfand pair with `QuaternionGroup 4`. -/
theorem quaternionGroup_four_zpowers_a_one_sq_witness :
    2 ≤ (4 : ℕ) ∧
      ¬ IsMulCommutative (QuaternionGroup 4) ∧
      Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) ≠ ⊥ ∧
      Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) ≠ Subgroup.center (QuaternionGroup 4) ∧
      Nonempty (Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) ≃* QuaternionGroup 1) ∧
      ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup 4)
        (Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2)) := by
  have hne_bot : Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) ≠ ⊥ := by
    intro hbot
    have hcard := congrArg (fun K : Subgroup (QuaternionGroup 4) ↦ Nat.card K) hbot
    rw [natCard_zpowers_a_one_sq (by decide), Subgroup.card_bot] at hcard
    omega
  have hne_center :
      Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) ≠ Subgroup.center (QuaternionGroup 4) := by
    intro hcen
    have hcard := congrArg (fun K : Subgroup (QuaternionGroup 4) ↦ Nat.card K) hcen
    rw [natCard_zpowers_a_one_sq (by decide), center_eq_zpowers_a (by decide),
      (natCard_subgroup_eq_two_iff (by decide)).mpr rfl] at hcard
    omega
  have hiso : Nonempty (Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) ≃* QuaternionGroup 1) := by
    let f : QuaternionGroup 1 →* Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2) :=
      { toFun := fun g ↦
          ⟨((a 1 : QuaternionGroup 4) ^ 2) ^
              (Multiplicative.toAdd (quaternionGroupOneMulEquivZModFour g)).val,
            pow_mem (Subgroup.mem_zpowers _) _⟩
        map_one' := by
          ext
          decide
        map_mul' := fun g₁ g₂ ↦ by
          ext
          cases g₁ with
          | a i | xa i =>
            cases g₂ with
            | a j | xa j => fin_cases i <;> fin_cases j <;> decide }
    have hinj : Function.Injective f := by
      intro g₁ g₂ h
      have hval : ((a 1 : QuaternionGroup 4) ^ 2) ^
          (Multiplicative.toAdd (quaternionGroupOneMulEquivZModFour g₁)).val =
          ((a 1 : QuaternionGroup 4) ^ 2) ^
          (Multiplicative.toAdd (quaternionGroupOneMulEquivZModFour g₂)).val :=
        congrArg Subtype.val h
      cases g₁ with
      | a i | xa i =>
        cases g₂ with
        | a j | xa j =>
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)
    classical
    have hcard_eq :
        Fintype.card (QuaternionGroup 1) =
          Fintype.card (Subgroup.zpowers ((a 1 : QuaternionGroup 4) ^ 2)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, QuaternionGroup.card, natCard_zpowers_a_one_sq (by decide)]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  exact ⟨by decide, mt commutative_iff.mp (by decide), hne_bot, hne_center, hiso,
    not_isStrongGelfandPair_quaternionGroup_four_zpowers_sq⟩

/-- For every even $n \ge 2$, the index-$4$ cyclic subgroup $\langle a^2 \rangle$ does not form a
strong Gelfand pair with `QuaternionGroup n`. -/
theorem not_isStrongGelfandPair_zpowers_a_one_sq_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup n)
      (Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)) := by
  rw [isStrongGelfandPair_zpowers_a_one_sq_iff (Nat.one_le_of_lt hn)]
  exact Nat.not_odd_iff_even.mpr heven

/-- Repaired form of the $\langle a^2 \rangle$ strong Gelfand criterion: for every odd $n \ge 2$,
`(QuaternionGroup n, Subgroup.zpowers ((a 1) ^ 2))` is a strong Gelfand pair. -/
theorem isStrongGelfandPair_zpowers_a_one_sq_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n)
      (Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)) :=
  (isStrongGelfandPair_zpowers_a_one_sq_iff (Nat.one_le_of_lt hn)).mpr hodd

/-! ### 6. Maximal Cyclic Rotation Subgroup (Corollary 4.4, lines 573–575) -/

/-- For every $n \ge 1$, the index-$2$ cyclic rotation subgroup `TauCeti.quaternionRotations n`
forms a strong Gelfand pair with `QuaternionGroup n`. -/
theorem isStrongGelfandPair_quaternionRotations {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) (TauCeti.quaternionRotations n) :=
  (isStrongGelfandPair_of_le_quaternionRotations_iff hn le_rfl).mpr (Or.inl rfl)

/-- For every $n \ge 2$, the maximal cyclic subgroup $\langle a \rangle$ generated by `a 1` forms a
strong Gelfand pair with `QuaternionGroup n`. -/
theorem isStrongGelfandPair_zpowers_a_one {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) (Subgroup.zpowers (a 1)) := by
  rw [zpowers_a_one_eq_quaternionRotations]
  exact isStrongGelfandPair_quaternionRotations (Nat.one_le_of_lt hn)

/-! ### 7. Exclusion of Smaller Rotation Subgroups (Proposition 4.5, lines 578–580) -/

/-- For $n \ge 1$, no subgroup $H \le \langle a \rangle$ of cardinality strictly less than $n$ is a
strong Gelfand subgroup of `QuaternionGroup n`. -/
theorem not_isStrongGelfandSubgroup_of_le_rotations_of_card_lt {n : ℕ} (hn : 1 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : H ≤ Subgroup.zpowers (a 1))
    (hcard : Nat.card H < n) : ¬ H.IsStrongGelfandSubgroup := by
  rw [zpowers_a_one_eq_quaternionRotations] at hH
  rw [Subgroup.isStrongGelfandSubgroup_iff, isStrongGelfandPair_of_le_quaternionRotations_iff hn hH]
  have hmul := card_mul_relIndex_quaternionRotations hH
  rintro (rfl | ⟨hrel, -⟩)
  · rw [card_quaternionRotations] at hcard
    omega
  · rw [hrel] at hmul
    omega

/-- For $n \ge 2$, no proper subgroup of $\langle a^2 \rangle$ is a strong Gelfand subgroup of
`QuaternionGroup n`. -/
theorem not_isStrongGelfandSubgroup_of_lt_zpowers_a_one_sq {n : ℕ} (hn : 2 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : H < Subgroup.zpowers ((a 1) ^ 2)) :
    ¬ H.IsStrongGelfandSubgroup := by
  have : NeZero n := ⟨by omega⟩
  let K := Subgroup.zpowers ((a 1 : QuaternionGroup n) ^ 2)
  let H' : Subgroup K := H.subgroupOf K
  have hle : H ≤ Subgroup.zpowers (a 1) :=
    hH.le.trans (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers (a 1)) 2))
  have hcard_H' : Nat.card H' = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH.le).toEquiv
  have hmul : Nat.card H * H'.index = n := by
    have hm := H'.card_mul_index
    rwa [hcard_H', natCard_zpowers_a_one_sq (Nat.one_le_of_lt hn)] at hm
  have hidx_ne_one : H'.index ≠ 1 := by
    intro h1
    have htop : H' = ⊤ := Subgroup.index_eq_one.mp h1
    refine hH.ne (le_antisymm hH.le fun x hx ↦ ?_)
    exact Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : K))
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hlt : Nat.card H < n := by
    rcases hidx : H'.index with _ | _ | m
    · rw [hidx, mul_zero] at hmul; omega
    · exact absurd hidx hidx_ne_one
    · rw [hidx] at hmul
      calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
        _ < Nat.card H * (m + 2) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        _ = n := hmul
  exact not_isStrongGelfandSubgroup_of_le_rotations_of_card_lt (Nat.one_le_of_lt hn) hle hlt

/-- For $n \ge 2$, every proper subgroup $H < \langle a \rangle$ distinct from $\langle a^2 \rangle$
fails to be a strong Gelfand subgroup of `QuaternionGroup n`. -/
theorem not_isStrongGelfandSubgroup_of_lt_zpowers_a_one_ne {n : ℕ} (hn : 2 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : H < Subgroup.zpowers (a 1))
    (hne : H ≠ Subgroup.zpowers ((a 1) ^ 2)) : ¬ H.IsStrongGelfandSubgroup := by
  have : NeZero n := ⟨by omega⟩
  have hle : H ≤ TauCeti.quaternionRotations n := by
    rw [← zpowers_a_one_eq_quaternionRotations]
    exact hH.le
  have hmul := card_mul_relIndex_quaternionRotations hle
  have hrel_ne_one : H.relIndex (TauCeti.quaternionRotations n) ≠ 1 := by
    intro h1
    have htop : H.subgroupOf (TauCeti.quaternionRotations n) = ⊤ := Subgroup.index_eq_one.mp h1
    refine hH.ne (le_antisymm hH.le fun x hx ↦ ?_)
    rw [zpowers_a_one_eq_quaternionRotations] at hx
    exact Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x,
      hx⟩ : TauCeti.quaternionRotations n))
  have hrel_ne_two : H.relIndex (TauCeti.quaternionRotations n) ≠ 2 := by
    intro h2
    rw [h2] at hmul
    have hcard : Nat.card H = n := by omega
    have hHeq := (subgroup_eq_zpowers_a_of_le_rotations (Nat.zero_lt_of_lt hn) hle).2
    rw [hcard, Nat.mul_div_left 2 (Nat.zero_lt_of_lt hn), Nat.cast_ofNat,
      ← zpowers_a_one_sq_eq_zpowers_a_two] at hHeq
    exact hne hHeq
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hrel_ge : 3 ≤ H.relIndex (TauCeti.quaternionRotations n) := by
    rcases hrel : H.relIndex (TauCeti.quaternionRotations n) with _ | _ | _ | m
    · rw [hrel, mul_zero] at hmul; omega
    · exact absurd hrel hrel_ne_one
    · exact absurd hrel hrel_ne_two
    · omega
  have hlt : Nat.card H < n := by
    have h3 : Nat.card H * 3 ≤ 2 * n := by
      calc Nat.card H * 3 ≤ Nat.card H * H.relIndex (TauCeti.quaternionRotations n) :=
            Nat.mul_le_mul_left _ hrel_ge
        _ = 2 * n := hmul
    omega
  exact not_isStrongGelfandSubgroup_of_le_rotations_of_card_lt (Nat.one_le_of_lt hn) hH.le hlt

/-! ### 8. Exclusion of the Central Subgroup $\langle b^2 \rangle$ (Corollary 4.6, lines 587–589) -/

/-- For every $n \ge 2$, the order-$2$ subgroup $\langle b^2 \rangle$ generated by `(xa 0) ^ 2` does
not form a strong Gelfand pair with `QuaternionGroup n`. -/
theorem not_isStrongGelfandPair_zpowers_xa_zero_sq {n : ℕ} (hn : 2 ≤ n) :
    ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup n)
      (Subgroup.zpowers ((xa 0 : QuaternionGroup n) ^ 2)) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [← a_one_pow_eq_xa_zero_sq 2]
    exact not_isStrongGelfandPair_quaternionGroup_two_zpowers_sq
  · rw [zpowers_xa_zero_sq_eq_zpowers_a_n, ← Subgroup.isStrongGelfandSubgroup_iff]
    refine not_isStrongGelfandSubgroup_of_le_rotations_of_card_lt (by omega) ?_ ?_
    · rw [zpowers_a_one_eq_quaternionRotations]
      exact Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations n)
    · rw [(natCard_subgroup_eq_two_iff (by omega)).mpr rfl]
      exact hn3

/-- For every $n \ge 2$, the center of `QuaternionGroup n` does not form a strong Gelfand pair with
`QuaternionGroup n`. -/
theorem not_isStrongGelfandPair_center {n : ℕ} (hn : 2 ≤ n) :
    ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup n) (Subgroup.center (QuaternionGroup n)) := by
  rw [center_eq_zpowers_a hn, ← zpowers_xa_zero_sq_eq_zpowers_a_n]
  exact not_isStrongGelfandPair_zpowers_xa_zero_sq hn

/-! ### 9. Main Classification & Non-Vacuity Witnesses (Theorem 1.2, lines 100–102) -/

private lemma nonRotation_dichotomy {n : ℕ} (hn : 0 < n) {H : Subgroup (QuaternionGroup n)}
    (hH : ¬ H ≤ TauCeti.quaternionRotations n) :
    (∃ i : ℤ, H = Subgroup.zpowers (xa 0 * a 1 ^ i)) ∨
      (∃ k : ℕ, 2 ≤ k ∧ k ∣ n ∧ Nonempty (H ≃* QuaternionGroup k)) := by
  have hspec := subgroup_closure_a_xa hn hH
  set d := Nat.card ↥(H ⊓ TauCeti.quaternionRotations n) / 2
  have hd1 : 1 ≤ d := hspec.1
  have hd : d ∣ n := hspec.2.1
  obtain ⟨j, _, hHeq⟩ := hspec.2.2.2
  rcases eq_or_lt_of_le hd1 with hd_eq | hd2
  · refine Or.inl ⟨ZMod.cast j, ?_⟩
    rw [hHeq, ← hd_eq, dicyclicSubgroup_one_eq_zpowers_xa, xa_zero_mul_a_one_zpow,
      ZMod.intCast_zmod_cast]
  · exact Or.inr ⟨d, hd2, hd,
      ⟨(MulEquiv.subgroupCongr hHeq).trans (dicyclicSubgroupMulEquiv hn hd j)⟩⟩

/-- Forward classification of strong Gelfand pairs of `QuaternionGroup n` for $n \ge 2$: if
`(QuaternionGroup n, H)` is a strong Gelfand pair, then $H$ is either (i) generated by $b a^i$ for
some $i \in \mathbb{Z}$, (ii) isomorphic to `QuaternionGroup k` for some divisor $k \mid n$ with
$2 \le k$, or (iii) cyclic of cardinality $n$ or $2n$. -/
theorem isStrongGelfandPair_quaternionGroup_imp {n : ℕ} (hn : 2 ≤ n)
    {H : Subgroup (QuaternionGroup n)}
    (hGH : Subgroup.IsStrongGelfandPair (QuaternionGroup n) H) :
    (∃ i : ℤ, H = Subgroup.zpowers (xa 0 * a 1 ^ i)) ∨
      (∃ k : ℕ, 2 ≤ k ∧ k ∣ n ∧ Nonempty (H ≃* QuaternionGroup k)) ∨
      (IsCyclic H ∧ (Nat.card H = n ∨ Nat.card H = 2 * n)) := by
  by_cases hle : H ≤ TauCeti.quaternionRotations n
  · refine Or.inr (Or.inr ⟨Subgroup.isCyclic_of_le hle, ?_⟩)
    rcases (isStrongGelfandPair_of_le_quaternionRotations_iff (Nat.one_le_of_lt hn) hle).mp hGH with
      rfl | ⟨hrel, -⟩
    · exact Or.inr (card_quaternionRotations n)
    · have hmul := card_mul_relIndex_quaternionRotations hle
      rw [hrel] at hmul
      exact Or.inl (by omega)
  · rcases nonRotation_dichotomy (Nat.zero_lt_of_lt hn) hle with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-- Bidirectional classification of strong Gelfand pairs of `QuaternionGroup n` for $n \ge 2$:
`(QuaternionGroup n, H)` is a strong Gelfand pair if and only if $H$ is generated by $b a^i$ for
some $i \in \mathbb{Z}$, $H$ is isomorphic to `QuaternionGroup k` for some divisor $k \mid n$ with
$2 \le k$, $H = \langle a \rangle$, or $n$ is odd and $H = \langle a^2 \rangle$. -/
theorem isStrongGelfandPair_quaternionGroup_iff {n : ℕ} (hn : 2 ≤ n)
    (H : Subgroup (QuaternionGroup n)) :
    Subgroup.IsStrongGelfandPair (QuaternionGroup n) H ↔
      (∃ i : ℤ, H = Subgroup.zpowers (xa 0 * a 1 ^ i)) ∨
        (∃ k : ℕ, 2 ≤ k ∧ k ∣ n ∧ Nonempty (H ≃* QuaternionGroup k)) ∨
        H = Subgroup.zpowers (a 1) ∨
        (Odd n ∧ H = Subgroup.zpowers ((a 1) ^ 2)) := by
  constructor
  · intro hGH
    by_cases hle : H ≤ TauCeti.quaternionRotations n
    · rcases (isStrongGelfandPair_of_le_quaternionRotations_iff (Nat.one_le_of_lt hn) hle).mp
        hGH with rfl | ⟨hrel, hodd⟩
      · exact Or.inr (Or.inr (Or.inl (zpowers_a_one_eq_quaternionRotations n).symm))
      · have hmul := card_mul_relIndex_quaternionRotations hle
        rw [hrel] at hmul
        have hcard : Nat.card H = n := by omega
        have hHeq := (subgroup_eq_zpowers_a_of_le_rotations (Nat.zero_lt_of_lt hn) hle).2
        rw [hcard, Nat.mul_div_left 2 (Nat.zero_lt_of_lt hn), Nat.cast_ofNat,
          ← zpowers_a_one_sq_eq_zpowers_a_two] at hHeq
        exact Or.inr (Or.inr (Or.inr ⟨hcard ▸ hodd, hHeq⟩))
    · rcases nonRotation_dichotomy (Nat.zero_lt_of_lt hn) hle with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  · rintro (⟨i, rfl⟩ | ⟨k, hk2, -, he⟩ | rfl | ⟨hodd, rfl⟩)
    · exact isStrongGelfandPair_zpowers_xa_zero_mul_a_one_zpow hn i
    · exact (Subgroup.isStrongGelfandSubgroup_iff _).mp
        (isStrongGelfandSubgroup_of_mulEquiv_quaternionGroup hn hk2 he)
    · exact isStrongGelfandPair_zpowers_a_one hn
    · exact isStrongGelfandPair_zpowers_a_one_sq_of_odd hn hodd

/-- Non-abelian odd-parameter witness on `QuaternionGroup 3` ($\mathrm{Dic}_{12}$): `Dic₁₂` is
noncommutative, $\langle b \rangle$, $\langle a \rangle$ (order $6$), and $\langle a^2 \rangle$
(order $3$) all form strong Gelfand pairs, whereas $\langle b^2 \rangle = Z(\mathrm{Dic}_{12})$
(order $2$) does not. -/
theorem quaternionGroup_three_strongGelfand_witness :
    ¬ IsMulCommutative (QuaternionGroup 3) ∧
      Subgroup.IsStrongGelfandPair (QuaternionGroup 3) (Subgroup.zpowers (xa 0)) ∧
      Subgroup.IsStrongGelfandPair (QuaternionGroup 3) (Subgroup.zpowers (a 1)) ∧
      Subgroup.IsStrongGelfandPair (QuaternionGroup 3) (Subgroup.zpowers ((a 1) ^ 2)) ∧
      ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup 3) (Subgroup.zpowers ((xa 0) ^ 2)) :=
  ⟨mt commutative_iff.mp (by decide),
    isStrongGelfandPair_zpowers_xa (by decide) 0,
    isStrongGelfandPair_zpowers_a_one (by decide),
    isStrongGelfandPair_zpowers_a_one_sq_of_odd (by decide) ⟨1, rfl⟩,
    not_isStrongGelfandPair_zpowers_xa_zero_sq (by decide)⟩

/-- Non-abelian even-parameter witness on `QuaternionGroup 6` ($\mathrm{Dic}_{24}$): `Dic₂₄` is
noncommutative, its proper dicyclic subgroup `dicyclicSubgroup 6 3 0` ($\cong \mathrm{Dic}_{12}$),
$\langle b \rangle$, and $\langle a \rangle$ (order $12$) all form strong Gelfand pairs, whereas the
index-$4$ cyclic subgroup $\langle a^2 \rangle$ (order $6$) does not. -/
theorem quaternionGroup_six_strongGelfand_witness :
    ¬ IsMulCommutative (QuaternionGroup 6) ∧
      Nonempty (dicyclicSubgroup 6 3 0 ≃* QuaternionGroup 3) ∧
      Subgroup.IsStrongGelfandPair (QuaternionGroup 6) (dicyclicSubgroup 6 3 0) ∧
      Subgroup.IsStrongGelfandPair (QuaternionGroup 6) (Subgroup.zpowers (xa 0)) ∧
      Subgroup.IsStrongGelfandPair (QuaternionGroup 6) (Subgroup.zpowers (a 1)) ∧
      ¬ Subgroup.IsStrongGelfandPair (QuaternionGroup 6) (Subgroup.zpowers ((a 1) ^ 2)) := by
  have hdic := isStrongGelfandSubgroup_dicyclicSubgroup (n := 6) (k := 3) (by decide) (by decide) 0
  exact ⟨mt commutative_iff.mp (by decide),
    hdic.1,
    (Subgroup.isStrongGelfandSubgroup_iff _).mp hdic.2,
    isStrongGelfandPair_zpowers_xa (by decide) 0,
    isStrongGelfandPair_zpowers_a_one (by decide),
    not_isStrongGelfandPair_zpowers_a_one_sq_of_even (by decide) ⟨3, rfl⟩⟩

end Papers.arxiv_2508_10756

end
