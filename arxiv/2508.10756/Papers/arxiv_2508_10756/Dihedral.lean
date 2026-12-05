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
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import PaperLib.RepresentationTheory.Induction.GelfandPair

import PaperLib.GroupTheory.PGroup.MaximalClass
import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Strong Gelfand Pairs of Dihedral Groups (`arXiv:2508.10756v1`)

This module formalizes under standard Lean axioms the classification of strong Gelfand pairs of
the finite dihedral groups $\mathrm{D}_{2n}$ (`DihedralGroup n` for $n \ge 1$) from §§1–3 of
Joseph E. Marrow, *Strong Gelfand Pairs of the Dihedral and Dicyclic Groups* (`arXiv:2508.10756v1`,
`Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex`).

In the source presentation
$$\mathrm{D}_{2n} = \langle a, b \mid a^n = b^2 = 1,\; b a b = a^{-1} \rangle,$$
the rotation generator $a$ corresponds to `DihedralGroup.r 1` and the reflection generator $b$
corresponds to `DihedralGroup.sr 0`. Combining the index-two inverted-subgroup strong Gelfand
criteria from `PaperLib.RepresentationTheory.Induction.GelfandPair` with the subgroup lattice and
commutator structure of `DihedralGroup n` from `PaperLib.GroupTheory.SpecificGroups.Dihedral` and
`PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup`, we establish:

1. **Generator presentation and subgroup identifications**: the defining relations on `r 1` and
   `sr 0`, generation of `DihedralGroup n`, `Subgroup.zpowers (r 1) = TauCeti.dihedralRotations n`,
   and `Subgroup.zpowers ((r 1) ^ 2) = Subgroup.zpowers (r 2) = commutator (DihedralGroup n)`.
2. **Small-$n$ abelian cases ($n = 1, 2$)**: `DihedralGroup 1 ≃* Multiplicative (ZMod 2)`,
   `IsKleinFour (DihedralGroup 2)`, and strong Gelfand property for all subgroups at $n = 1, 2$.
3. **Non-rotation subgroups**: every reflection subgroup `Subgroup.zpowers (sr j)` (equivalently
   `Subgroup.zpowers (sr 0 * r 1 ^ i)`) and every dihedral subgroup `dihedralSubgroup n m j`
   ($1 \le m \mid n$) is a strong Gelfand subgroup of `DihedralGroup n` ($n \ge 1$).
4. **Rotation subgroups and parity refinement on $\langle a^2 \rangle$**: a rotation subgroup
   $H \le \mathrm{TauCeti.dihedralRotations}\ n$ ($n \ge 1$) forms a strong Gelfand pair with
   `DihedralGroup n` if and only if either $H = \mathrm{TauCeti.dihedralRotations}\ n$ or
   $[R_n : H] = 2$ and $|H|$ is odd. In particular, when $n = 2m$ ($m \ge 1$),
   $(\mathrm{DihedralGroup}\ n, \langle a^2 \rangle)$ is a strong Gelfand pair if and only if $m$
   is odd, while no proper subgroup of $\langle a \rangle$ (for odd $n \ge 3$) or of
   $\langle a^2 \rangle$ (for even $n \ge 3$) is a strong Gelfand subgroup.
5. **Complete classification and non-abelian witness**: both the paper's forward implication
   `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_imp` and the sharp bidirectional
   classification `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_iff` across all
   $n \ge 1$, together with a concrete non-abelian witness on `DihedralGroup 6` ($\mathrm{D}_{12}$)
   simultaneously realizing all four positive families and refuting the central subgroup
   $\langle r_3 \rangle$.

## Main declarations

* `Papers.arxiv_2508_10756.r_one_pow_self`, `Papers.arxiv_2508_10756.sr_zero_sq`,
  `Papers.arxiv_2508_10756.sr_zero_mul_r_one_mul_sr_zero`,
  `Papers.arxiv_2508_10756.sr_zero_mul_r_one_zpow`,
  `Papers.arxiv_2508_10756.sr_zero_mul_r_one_pow`,
  `Papers.arxiv_2508_10756.closure_r_one_sr_zero`,
  `Papers.arxiv_2508_10756.zpowers_r_one_eq_dihedralRotations`,
  `Papers.arxiv_2508_10756.zpowers_r_two_eq_commutator`,
  `Papers.arxiv_2508_10756.zpowers_r_one_sq_eq_zpowers_r_two`,
  `Papers.arxiv_2508_10756.zpowers_r_one_sq_eq_commutator`: generator presentation and subgroup
  bridges.
* `Papers.arxiv_2508_10756.dihedralGroupOneMulEquivZModTwo`,
  `Papers.arxiv_2508_10756.isKleinFour_dihedralGroup_two`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_one`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_two`: small-$n$ abelian cases
  ($n = 1, 2$).
* `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_sr`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_sr_zero_mul_r_one_zpow`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_sr_zero_mul_r_one_pow`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_of_not_le_dihedralRotations`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_of_mulEquiv_dihedralGroup`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralSubgroup`,
  `Papers.arxiv_2508_10756.exists_subgroup_mulEquiv_dihedralGroup_and_isStrongGelfandPair`:
  reflection and dihedral subgroups.
* `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralRotations`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_of_le_dihedralRotations_iff`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_iff`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_dihedralGroup_four_zpowers_sq`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_r_one_sq_of_even`,
  `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_r_one_sq`,
  `Papers.arxiv_2508_10756.exists_three_le_and_eq_two_mul`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_of_odd`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_of_odd`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_sq_of_even`,
  `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_rotation`: rotation subgroups,
  even-parity counterexamples, and exclusion of smaller cyclic subgroups.
* `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_iff`,
  `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_imp`,
  `Papers.arxiv_2508_10756.dihedralGroup_six_strongGelfand_witness`: bidirectional and forward
  classifications for `DihedralGroup n` ($n \ge 1$) and non-abelian sanity witness on
  `DihedralGroup 6`.

## Source correspondence

* `Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex`
  (`arXiv:2508.10756v1`):
  * Theorem 1.1 (`\label{dsgp}`, lines 95–97):
    `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_imp` (1-to-1 forward
    classification) and `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_iff` (sharp
    bidirectional classification).
  * §2 presentation of $\mathrm{D}_{2n}$ (lines 106–109):
    `Papers.arxiv_2508_10756.r_one_pow_self`, `Papers.arxiv_2508_10756.sr_zero_sq`,
    `Papers.arxiv_2508_10756.sr_zero_mul_r_one_mul_sr_zero`,
    `Papers.arxiv_2508_10756.sr_zero_mul_r_one_zpow`,
    `Papers.arxiv_2508_10756.sr_zero_mul_r_one_pow`,
    `Papers.arxiv_2508_10756.closure_r_one_sr_zero`,
    `Papers.arxiv_2508_10756.zpowers_r_one_eq_dihedralRotations`,
    `Papers.arxiv_2508_10756.zpowers_r_one_sq_eq_commutator`.
  * Lemma 2.1 (`\label{stack}`, lines 121–123): `Subgroup.not_isStrongGelfandPair_of_le` and
    `Subgroup.not_isStrongGelfandSubgroup_of_le`
    (`PaperLib.RepresentationTheory.Induction.GelfandPair`).
  * Lemma 2.2 (`\label{dsub}`, lines 130–132):
    `DihedralGroup.isCyclic_or_nonempty_mulEquiv_dihedralGroup` and
    `DihedralGroup.isCyclic_or_exists_dvd_mulEquiv_dihedralGroup`
    (`PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup`).
  * §3 small-$n$ remarks (line 190): `Papers.arxiv_2508_10756.dihedralGroupOneMulEquivZModTwo`,
    `Papers.arxiv_2508_10756.isKleinFour_dihedralGroup_two`,
    `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_one`,
    `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_two`.
  * Proposition 3.1 (`\label{Dsmall}`, lines 192–194):
    `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_sr_zero_mul_r_one_zpow`,
    `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_sr_zero_mul_r_one_pow`, and
    `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_sr`.
  * Proposition 3.2 (`\label{DinD}`, lines 258–260):
    `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralSubgroup`,
    `Papers.arxiv_2508_10756.exists_subgroup_mulEquiv_dihedralGroup_and_isStrongGelfandPair`,
    `Papers.arxiv_2508_10756.isStrongGelfandPair_of_mulEquiv_dihedralGroup`, and
    `Papers.arxiv_2508_10756.isStrongGelfandPair_of_not_le_dihedralRotations`.
  * Proposition 3.3 (`\label{Dcyclic}`, lines 267–269):
    `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one` and
    `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralRotations`.
  * Corollary 3.4 (`\label{cycsquare}`, lines 334–336):
    `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_iff`,
    `Papers.arxiv_2508_10756.not_isStrongGelfandPair_dihedralGroup_four_zpowers_sq`,
    `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_r_one_sq_of_even`,
    `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_r_one_sq`,
    `Papers.arxiv_2508_10756.exists_three_le_and_eq_two_mul`, and
    `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_of_odd`.
  * Proposition 3.5 (`\label{dnomore}`, lines 338–340):
    `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_of_odd`,
    `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_sq_of_even`, and
    `Papers.arxiv_2508_10756.not_isStrongGelfandSubgroup_of_lt_rotation`.

## Formalization notes

* **Statement discrepancy in Corollary 3.4 (`\label{cycsquare}`, lines 325–336)**:
  Corollary 3.4 states unconditionally for $n \ge 3$ with $n = 2m$ that
  $(\mathrm{D}_{2n}, \langle a^2 \rangle)$ is a strong Gelfand pair, based on line 325 claiming
  $\langle \psi_j \downarrow \langle a^2 \rangle, \mu_k \rangle \le 1$ with value $1$ if $k = j$ or
  $k + j = m$. When $m$ is even ($4 \mid n$), the midpoint two-dimensional irreducible character
  $\psi_{m/2}$ satisfies $j = m - j = m/2$, so its restriction to $\langle a^2 \rangle \cong C_m$
  equals $2 \mu_{m/2}$ and has inner product $2$ with $\mu_{m/2}$. Thus
  $(\mathrm{D}_{2n}, \langle a^2 \rangle)$ is a strong Gelfand pair if and only if $m$ is odd
  (`Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_iff`), failing whenever
  $m \ge 1$ is even (`Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_r_one_sq_of_even`),
  at $n = 4$, $m = 2$
  (`Papers.arxiv_2508_10756.not_isStrongGelfandPair_dihedralGroup_four_zpowers_sq`), and as a
  literal universal statement
  (`Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_r_one_sq`), while holding for
  all odd $m$ (`Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_of_odd`). Note that
  Proposition 3.3 (`Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one`) and the forward
  implication of Theorem 1.1 (`Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_imp`)
  remain valid as stated, while `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_iff`
  records the exact parity refinement on case (iv).
-/

public section

namespace Papers.arxiv_2508_10756

open DihedralGroup

/-! ### 1. Generator Presentation and Canonical Subgroup Identifications -/

section Presentation

/-- In `DihedralGroup n`, the rotation generator `r 1` satisfies `(r 1) ^ n = 1`. -/
theorem r_one_pow_self (n : ℕ) : (r 1 : DihedralGroup n) ^ n = 1 :=
  r_one_pow_n

/-- In `DihedralGroup n`, the reflection generator `sr 0` satisfies `(sr 0) ^ 2 = 1`. -/
theorem sr_zero_sq (n : ℕ) : (sr 0 : DihedralGroup n) ^ 2 = 1 := by
  rw [sq, sr_mul_self]

/-- In `DihedralGroup n`, conjugation of `r 1` by the involution `sr 0` inverts `r 1`:
`sr 0 * r 1 * sr 0 = (r 1)⁻¹`. -/
theorem sr_zero_mul_r_one_mul_sr_zero (n : ℕ) :
    (sr 0 : DihedralGroup n) * r 1 * sr 0 = (r 1)⁻¹ := by
  rw [sr_mul_r, zero_add, sr_mul_sr, zero_sub, inv_r]

/-- Writing reflections in terms of the generators `a = r 1` and `b = sr 0`: for every `i : ℤ`,
`sr 0 * (r 1) ^ i = sr (i : ZMod n)`. -/
theorem sr_zero_mul_r_one_zpow (n : ℕ) (i : ℤ) :
    (sr 0 : DihedralGroup n) * (r 1) ^ i = sr (i : ZMod n) := by
  rw [r_one_zpow, sr_mul_r, zero_add]

/-- Writing reflections in terms of the generators `a = r 1` and `b = sr 0`: for every `i : ℕ`,
`sr 0 * (r 1) ^ i = sr (i : ZMod n)`. -/
theorem sr_zero_mul_r_one_pow (n : ℕ) (i : ℕ) :
    (sr 0 : DihedralGroup n) * (r 1) ^ i = sr (i : ZMod n) := by
  rw [r_one_pow, sr_mul_r, zero_add]

/-- For every `n : ℕ` (including `n = 0`), `DihedralGroup n` is generated by `r 1` and `sr 0`. -/
theorem closure_r_one_sr_zero (n : ℕ) :
    Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup n)) = ⊤ := by
  rw [eq_top_iff]
  have hr1 : (r 1 : DihedralGroup n) ∈ Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup n)) :=
    Subgroup.subset_closure (by simp)
  have hsr0 : (sr 0 : DihedralGroup n) ∈ Subgroup.closure ({r 1, sr 0} : Set (DihedralGroup n)) :=
    Subgroup.subset_closure (by simp)
  rintro (i | i) _
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [← r_one_zpow]
    exact zpow_mem hr1 k
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [← sr_zero_mul_r_one_zpow]
    exact mul_mem hsr0 (zpow_mem hr1 k)

/-- For every `n : ℕ`, the cyclic subgroup generated by `r 1` equals the rotation subgroup
`TauCeti.dihedralRotations n`. -/
theorem zpowers_r_one_eq_dihedralRotations (n : ℕ) :
    Subgroup.zpowers (r 1 : DihedralGroup n) = TauCeti.dihedralRotations n := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 1)) fun g hg ↦ ?_
  obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, r_one_zpow k⟩

/-- For every `n : ℕ`, `Subgroup.zpowers (r 2)` equals `commutator (DihedralGroup n)`. -/
theorem zpowers_r_two_eq_commutator (n : ℕ) :
    Subgroup.zpowers (r 2 : DihedralGroup n) = commutator (DihedralGroup n) :=
  (commutator_eq_zpowers_r_two n).symm

/-- For every `n : ℕ`, `Subgroup.zpowers ((r 1) ^ 2)` equals `Subgroup.zpowers (r 2)`. -/
theorem zpowers_r_one_sq_eq_zpowers_r_two (n : ℕ) :
    Subgroup.zpowers ((r 1 : DihedralGroup n) ^ 2) = Subgroup.zpowers (r 2) := by
  rw [r_pow, one_mul, Nat.cast_ofNat]

/-- For every `n : ℕ`, the cyclic subgroup generated by `(r 1) ^ 2` equals the commutator subgroup
`commutator (DihedralGroup n)`. -/
theorem zpowers_r_one_sq_eq_commutator (n : ℕ) :
    Subgroup.zpowers ((r 1 : DihedralGroup n) ^ 2) = commutator (DihedralGroup n) := by
  rw [zpowers_r_one_sq_eq_zpowers_r_two, zpowers_r_two_eq_commutator]

end Presentation

/-! ### 2. Small-$n$ Abelian Cases ($n = 1, 2$) -/

section SmallCases

/-- Explicit group isomorphism `DihedralGroup 1 ≃* Multiplicative (ZMod 2)` induced by the
reflection parity `TauCeti.dihedralReflectionParity 1`, sending `r 0 ↦ 1` and `sr 0 ↦ ofAdd 1`. -/
def dihedralGroupOneMulEquivZModTwo : DihedralGroup 1 ≃* Multiplicative (ZMod 2) where
  toFun := TauCeti.dihedralReflectionParity 1
  invFun x := if Multiplicative.toAdd x = 0 then 1 else sr 0
  left_inv := by
    rintro (i | i) <;> dsimp only
    · rw [Subsingleton.elim i 0, r_zero, map_one, ite_eq_left toAdd_one]
    · rw [Subsingleton.elim i 0, TauCeti.dihedralReflectionParity_sr, toAdd_ofAdd,
        ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
  right_inv x := by
    fin_cases x <;> dsimp only
    · change TauCeti.dihedralReflectionParity 1 (if (0 : ZMod 2) = 0 then 1 else sr 0) = 1
      rw [ite_eq_left rfl, map_one]
    · change TauCeti.dihedralReflectionParity 1 (if (1 : ZMod 2) = 0 then 1 else sr 0) =
        Multiplicative.ofAdd 1
      rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), TauCeti.dihedralReflectionParity_sr]
  map_mul' := map_mul _

/-- Unfolding equation for `Papers.arxiv_2508_10756.dihedralGroupOneMulEquivZModTwo`. -/
theorem dihedralGroupOneMulEquivZModTwo_def (g : DihedralGroup 1) :
    dihedralGroupOneMulEquivZModTwo g = TauCeti.dihedralReflectionParity 1 g :=
  (rfl)

@[simp, grind =]
theorem dihedralGroupOneMulEquivZModTwo_r (i : ZMod 1) :
    dihedralGroupOneMulEquivZModTwo (r i) = 1 :=
  TauCeti.dihedralReflectionParity_r i

@[simp, grind =]
theorem dihedralGroupOneMulEquivZModTwo_sr (i : ZMod 1) :
    dihedralGroupOneMulEquivZModTwo (sr i) = Multiplicative.ofAdd 1 :=
  TauCeti.dihedralReflectionParity_sr i

@[simp, grind =]
theorem dihedralGroupOneMulEquivZModTwo_symm_apply (x : Multiplicative (ZMod 2)) :
    dihedralGroupOneMulEquivZModTwo.symm x =
      if Multiplicative.toAdd x = 0 then 1 else sr 0 :=
  (rfl)

/-- `DihedralGroup 2` (of order $4$) is a Klein four-group (`IsKleinFour`). -/
theorem isKleinFour_dihedralGroup_two : IsKleinFour (DihedralGroup 2) :=
  inferInstance

/-- Every subgroup `H` of `DihedralGroup 1` ($\mathrm{D}_2 \cong C_2$) forms a strong Gelfand pair
`(DihedralGroup 1, H)`. -/
theorem isStrongGelfandPair_dihedralGroup_one (H : Subgroup (DihedralGroup 1)) :
    Subgroup.IsStrongGelfandPair (DihedralGroup 1) H := by
  have : IsMulCommutative (DihedralGroup 1) := commutative_iff.mpr (Or.inl rfl)
  exact Subgroup.isStrongGelfandPair_of_isMulCommutative (DihedralGroup 1) H

/-- Every subgroup `H` of `DihedralGroup 2` ($\mathrm{D}_4 \cong V_4$) forms a strong Gelfand pair
`(DihedralGroup 2, H)`. -/
theorem isStrongGelfandPair_dihedralGroup_two (H : Subgroup (DihedralGroup 2)) :
    Subgroup.IsStrongGelfandPair (DihedralGroup 2) H := by
  have : IsMulCommutative (DihedralGroup 2) := isKleinFour_dihedralGroup_two.isMulCommutative
  exact Subgroup.isStrongGelfandPair_of_isMulCommutative (DihedralGroup 2) H

end SmallCases

/-! ### 3. Reflection and Dihedral Subgroups -/

section NonRotationStrongGelfand

/-- For every `1 ≤ n` and every `j : ZMod n`, the reflection subgroup `Subgroup.zpowers (sr j)`
forms a strong Gelfand pair with `DihedralGroup n`. -/
theorem isStrongGelfandPair_zpowers_sr {n : ℕ} (hn : 1 ≤ n) (j : ZMod n) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) (Subgroup.zpowers (sr j)) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  refine Subgroup.isStrongGelfandPair_of_not_le_of_index_two_conj_eq_inv
    (TauCeti.index_dihedralRotations n) (TauCeti.sr_notMem_dihedralRotations 0)
    (fun _ hx ↦ TauCeti.conj_eq_inv_of_notMem_dihedralRotations
      (TauCeti.sr_notMem_dihedralRotations 0) hx)
    (fun hle ↦ TauCeti.sr_notMem_dihedralRotations j (hle (Subgroup.mem_zpowers (sr j))))

/-- For every `3 ≤ n` and `i : ℤ`, the reflection subgroup generated by `sr 0 * (r 1) ^ i` forms a
strong Gelfand pair with `DihedralGroup n`. -/
theorem isStrongGelfandPair_zpowers_sr_zero_mul_r_one_zpow {n : ℕ} (hn : 3 ≤ n) (i : ℤ) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) (Subgroup.zpowers (sr 0 * r 1 ^ i)) := by
  rw [sr_zero_mul_r_one_zpow]
  exact isStrongGelfandPair_zpowers_sr (Nat.le_trans (by decide : 1 ≤ 3) hn) (i : ZMod n)

/-- For every `3 ≤ n` and `i : ℕ`, the reflection subgroup generated by `sr 0 * (r 1) ^ i` forms a
strong Gelfand pair with `DihedralGroup n`. -/
theorem isStrongGelfandPair_zpowers_sr_zero_mul_r_one_pow {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) (Subgroup.zpowers (sr 0 * r 1 ^ i)) := by
  rw [sr_zero_mul_r_one_pow]
  exact isStrongGelfandPair_zpowers_sr (Nat.le_trans (by decide : 1 ≤ 3) hn) (i : ZMod n)

/-- For every `1 ≤ n`, every subgroup `H ≤ DihedralGroup n` not contained in the rotation subgroup
`TauCeti.dihedralRotations n` forms a strong Gelfand pair `(DihedralGroup n, H)`. -/
theorem isStrongGelfandPair_of_not_le_dihedralRotations {n : ℕ} (hn : 1 ≤ n)
    {H : Subgroup (DihedralGroup n)} (hH : ¬ H ≤ TauCeti.dihedralRotations n) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) H := by
  have hsr : ∃ j : ZMod n, sr j ∈ H := by
    by_contra hno
    push Not at hno
    refine hH fun g hg ↦ ?_
    rcases g with i | j
    · exact TauCeti.r_mem_dihedralRotations i
    · exact absurd hg (hno j)
  obtain ⟨j, hj⟩ := hsr
  exact (isStrongGelfandPair_zpowers_sr hn j).mono (Subgroup.zpowers_le.mpr hj)

/-- For `1 ≤ n` and `2 ≤ m`, any subgroup `H ≤ DihedralGroup n` isomorphic to `DihedralGroup m`
forms a strong Gelfand pair `(DihedralGroup n, H)`. -/
theorem isStrongGelfandPair_of_mulEquiv_dihedralGroup {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {H : Subgroup (DihedralGroup n)} (he : Nonempty (H ≃* DihedralGroup m)) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) H :=
  isStrongGelfandPair_of_not_le_dihedralRotations hn
    (not_le_rotations_of_mulEquiv_dihedralGroup hm he)

private lemma closure_one_sr_eq_zpowers {n : ℕ} (j : ZMod n) :
    Subgroup.closure ({1, sr j} : Set (DihedralGroup n)) = Subgroup.zpowers (sr j) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
  rw [Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact one_mem _
  · exact Subgroup.mem_zpowers (sr j)

/-- For `3 ≤ n`, `1 ≤ m`, `m ∣ n`, and `j : ZMod n`, `dihedralSubgroup n m j` is isomorphic to
`DihedralGroup m` and forms a strong Gelfand pair with `DihedralGroup n`. -/
theorem isStrongGelfandPair_dihedralSubgroup {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) (hdvd : m ∣ n)
    (j : ZMod n) :
    Nonempty (dihedralSubgroup n m j ≃* DihedralGroup m) ∧
      Subgroup.IsStrongGelfandPair (DihedralGroup n) (dihedralSubgroup n m j) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  let e : dihedralSubgroup n m j ≃* DihedralGroup m := dihedralSubgroupMulEquiv hn0 hdvd j
  refine ⟨⟨e⟩, ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
    have hsub : dihedralSubgroup n 1 (i : ZMod n) = Subgroup.zpowers (sr 0 * r 1 ^ i) := by
      rw [dihedralSubgroup_def, Nat.div_one, ZMod.natCast_self, r_zero, closure_one_sr_eq_zpowers,
        sr_zero_mul_r_one_zpow]
    rw [hsub]
    exact isStrongGelfandPair_zpowers_sr_zero_mul_r_one_zpow hn i
  · exact isStrongGelfandPair_of_mulEquiv_dihedralGroup
      (Nat.le_trans (by decide : 1 ≤ 3) hn) hm2 ⟨e⟩

/-- For `3 ≤ n`, `1 ≤ m`, and `m ∣ n`, there exists a subgroup `H ≤ DihedralGroup n` isomorphic
to `DihedralGroup m` that forms a strong Gelfand pair with `DihedralGroup n`. -/
theorem exists_subgroup_mulEquiv_dihedralGroup_and_isStrongGelfandPair {n m : ℕ}
    (hn : 3 ≤ n) (hm : 1 ≤ m) (hdvd : m ∣ n) :
    ∃ H : Subgroup (DihedralGroup n),
      Nonempty (H ≃* DihedralGroup m) ∧ Subgroup.IsStrongGelfandPair (DihedralGroup n) H :=
  ⟨dihedralSubgroup n m 0, isStrongGelfandPair_dihedralSubgroup hn hm hdvd 0⟩

end NonRotationStrongGelfand

/-! ### 4. Rotation Subgroups, Parity Refinement on $\langle a^2 \rangle$, and Proper Subgroups -/

section RotationStrongGelfand

/-- For every `1 ≤ n` and every rotation subgroup `H ≤ TauCeti.dihedralRotations n`,
`(DihedralGroup n, H)` is a strong Gelfand pair if and only if either
`H = TauCeti.dihedralRotations n` or `H` has relative index `2` in `TauCeti.dihedralRotations n`
and odd cardinality. -/
theorem isStrongGelfandPair_of_le_dihedralRotations_iff {n : ℕ} (hn : 1 ≤ n)
    {H : Subgroup (DihedralGroup n)} (hH : H ≤ TauCeti.dihedralRotations n) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) H ↔
      H = TauCeti.dihedralRotations n ∨
        (H.relIndex (TauCeti.dihedralRotations n) = 2 ∧ Odd (Nat.card H)) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  exact Subgroup.isStrongGelfandPair_iff_of_le_cyclic_of_index_two_conj_eq_inv
    (TauCeti.index_dihedralRotations n) (TauCeti.sr_notMem_dihedralRotations 0)
    (fun _ hx ↦ TauCeti.conj_eq_inv_of_notMem_dihedralRotations
      (TauCeti.sr_notMem_dihedralRotations 0) hx)
    hH

/-- For every `1 ≤ n`, the full rotation subgroup `TauCeti.dihedralRotations n` forms a strong
Gelfand pair with `DihedralGroup n`. -/
theorem isStrongGelfandPair_dihedralRotations {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) (TauCeti.dihedralRotations n) :=
  (isStrongGelfandPair_of_le_dihedralRotations_iff hn le_rfl).mpr (Or.inl rfl)

/-- For every `3 ≤ n`, the maximal cyclic subgroup `Subgroup.zpowers (r 1)` forms a strong Gelfand
pair with `DihedralGroup n`. -/
theorem isStrongGelfandPair_zpowers_r_one {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) (Subgroup.zpowers (r 1)) := by
  rw [zpowers_r_one_eq_dihedralRotations]
  exact isStrongGelfandPair_dihedralRotations (Nat.le_trans (by decide : 1 ≤ 3) hn)

private lemma index_eq_four_of_relIndex_dihedralRotations_eq_two {n : ℕ}
    {H : Subgroup (DihedralGroup n)} (hHR : H ≤ TauCeti.dihedralRotations n)
    (hrel : H.relIndex (TauCeti.dihedralRotations n) = 2) :
    H.index = 4 := by
  have hrm := Subgroup.relIndex_mul_index hHR
  rw [hrel, TauCeti.index_dihedralRotations] at hrm
  omega

/-- Exact parity criterion for the index-four square-rotation subgroup when `n = 2 * m` (`1 ≤ m`):
`(DihedralGroup n, Subgroup.zpowers ((r 1) ^ 2))` is a strong Gelfand pair if and only if `Odd m`.
-/
theorem isStrongGelfandPair_zpowers_r_one_sq_iff {n m : ℕ} (hm : 1 ≤ m) (hnm : n = 2 * m) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n)
      (Subgroup.zpowers ((r 1 : DihedralGroup n) ^ 2)) ↔ Odd m := by
  subst hnm
  have hHR : Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2) ≤
      TauCeti.dihedralRotations (2 * m) := by
    rw [zpowers_r_one_sq_eq_zpowers_r_two]
    exact Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 2)
  have hcardH : Nat.card (Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2)) = m := by
    rw [zpowers_r_one_sq_eq_commutator, natCard_commutator_mul_two]
  have hne : Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2) ≠
      TauCeti.dihedralRotations (2 * m) := by
    intro hEq
    have hcardEq : Nat.card (Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2)) =
        Nat.card (TauCeti.dihedralRotations (2 * m)) :=
      congrArg (fun K : Subgroup _ ↦ Nat.card K) hEq
    rw [hcardH, TauCeti.card_dihedralRotations] at hcardEq
    omega
  have hrel : (Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2)).relIndex
      (TauCeti.dihedralRotations (2 * m)) = 2 := by
    have hidx : (Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2)).index = 4 := by
      rw [zpowers_r_one_sq_eq_commutator]
      exact index_commutator_of_even (even_two_mul m)
    have hmul := Subgroup.relIndex_mul_index hHR
    rw [TauCeti.index_dihedralRotations, hidx] at hmul
    omega
  rw [isStrongGelfandPair_of_le_dihedralRotations_iff (by omega : 1 ≤ 2 * m) hHR, hrel, hcardH]
  exact ⟨fun h ↦ (h.resolve_left hne).2, fun hodd ↦ Or.inr ⟨rfl, hodd⟩⟩

/-- Concrete counterexample at `n = 4 = 2 * 2`: `(DihedralGroup 4, Subgroup.zpowers ((r 1) ^ 2))`
is not a strong Gelfand pair. -/
theorem not_isStrongGelfandPair_dihedralGroup_four_zpowers_sq :
    ¬ Subgroup.IsStrongGelfandPair (DihedralGroup 4)
      (Subgroup.zpowers ((r 1 : DihedralGroup 4) ^ 2)) := by
  rw [isStrongGelfandPair_zpowers_r_one_sq_iff (m := 2) (by decide) rfl]
  decide

/-- Whenever `1 ≤ m`, `n = 2 * m`, and `Even m` (so `4 ∣ n`),
`(DihedralGroup n, Subgroup.zpowers ((r 1) ^ 2))` is not a strong Gelfand pair. -/
theorem not_isStrongGelfandPair_zpowers_r_one_sq_of_even {n m : ℕ} (hm : 1 ≤ m) (hnm : n = 2 * m)
    (heven : Even m) :
    ¬ Subgroup.IsStrongGelfandPair (DihedralGroup n)
      (Subgroup.zpowers ((r 1 : DihedralGroup n) ^ 2)) := by
  rw [isStrongGelfandPair_zpowers_r_one_sq_iff hm hnm]
  exact Nat.not_odd_iff_even.mpr heven

/-- Literal refutation of the unrefined universal statement claiming that
`(DihedralGroup n, Subgroup.zpowers ((r 1) ^ 2))` is a strong Gelfand pair for every `3 ≤ n` with
`n = 2 * m`, witnessed at `n = 4`, `m = 2`. -/
theorem not_forall_isStrongGelfandPair_zpowers_r_one_sq :
    ¬ ∀ (n m : ℕ), 3 ≤ n → n = 2 * m →
      Subgroup.IsStrongGelfandPair (DihedralGroup n)
        (Subgroup.zpowers ((r 1 : DihedralGroup n) ^ 2)) := by
  intro hall
  exact not_isStrongGelfandPair_dihedralGroup_four_zpowers_sq (hall 4 2 (by decide) rfl)

/-- Non-vacuity witness for the standing hypotheses `3 ≤ n` and `n = 2 * m` (realized by
`n = 4`, `m = 2`). -/
theorem exists_three_le_and_eq_two_mul :
    ∃ n m : ℕ, 3 ≤ n ∧ n = 2 * m :=
  ⟨4, 2, by decide, rfl⟩

/-- Repaired square-rotation strong Gelfand criterion: for `3 ≤ n`, `n = 2 * m`, and `Odd m`,
`(DihedralGroup n, Subgroup.zpowers ((r 1) ^ 2))` is a strong Gelfand pair. -/
theorem isStrongGelfandPair_zpowers_r_one_sq_of_odd {n m : ℕ} (hn : 3 ≤ n) (hnm : n = 2 * m)
    (hodd : Odd m) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n)
      (Subgroup.zpowers ((r 1 : DihedralGroup n) ^ 2)) := by
  have hm : 1 ≤ m := by omega
  exact (isStrongGelfandPair_zpowers_r_one_sq_iff hm hnm).mpr hodd

/-- When `3 ≤ n` and `Odd n`, no proper subgroup `H < Subgroup.zpowers (r 1)` of `DihedralGroup n`
is a strong Gelfand subgroup. -/
theorem not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {H : Subgroup (DihedralGroup n)} (hH : H < Subgroup.zpowers (r 1)) :
    ¬ H.IsStrongGelfandSubgroup := by
  rw [zpowers_r_one_eq_dihedralRotations] at hH
  rw [Subgroup.isStrongGelfandSubgroup_iff,
    isStrongGelfandPair_of_le_dihedralRotations_iff (Nat.le_trans (by decide : 1 ≤ 3) hn) hH.le]
  rintro (hEq | ⟨hrel, -⟩)
  · exact hH.ne hEq
  · have hmul : Nat.card H * H.index = 2 * n := by
      simpa only [nat_card] using H.card_mul_index
    rw [index_eq_four_of_relIndex_dihedralRotations_eq_two hH.le hrel] at hmul
    have heven : Even n := ⟨Nat.card H, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- When `3 ≤ n` and `Even n`, no proper subgroup `H < Subgroup.zpowers ((r 1) ^ 2)` of
`DihedralGroup n` is a strong Gelfand subgroup. -/
theorem not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_sq_of_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) {H : Subgroup (DihedralGroup n)}
    (hH : H < Subgroup.zpowers ((r 1) ^ 2)) :
    ¬ H.IsStrongGelfandSubgroup := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm1 : 1 ≤ m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  set S : Subgroup (DihedralGroup (2 * m)) :=
    Subgroup.zpowers ((r 1 : DihedralGroup (2 * m)) ^ 2) with hS_def
  set R : Subgroup (DihedralGroup (2 * m)) :=
    TauCeti.dihedralRotations (2 * m) with hR_def
  have hSR : S ≤ R := by
    rw [hS_def, zpowers_r_one_sq_eq_zpowers_r_two]
    exact Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 2)
  have hHR : H ≤ R := hH.le.trans hSR
  have hcardS : Nat.card S = m := by
    rw [hS_def, zpowers_r_one_sq_eq_commutator, natCard_commutator_mul_two]
  rw [Subgroup.isStrongGelfandSubgroup_iff,
    isStrongGelfandPair_of_le_dihedralRotations_iff (by omega : 1 ≤ 2 * m) hHR]
  rintro (hEq | ⟨hrel, -⟩)
  · rw [← hR_def] at hEq
    have hRS : R ≤ S := hEq ▸ hH.le
    have hdvd : Nat.card R ∣ Nat.card S := Subgroup.card_dvd_of_le hRS
    rw [hR_def, TauCeti.card_dihedralRotations, hcardS] at hdvd
    have hle := Nat.le_of_dvd hm1 hdvd
    omega
  · have hmul := H.card_mul_index
    rw [index_eq_four_of_relIndex_dihedralRotations_eq_two hHR hrel, nat_card] at hmul
    have hcardH : Nat.card H = m := by omega
    exact hH.ne (Subgroup.eq_of_le_of_card_ge hH.le (by rw [hcardS, hcardH]))

/-- Combined proper-rotation-subgroup exclusion for every `3 ≤ n`: when `Odd n`, no proper subgroup
of `Subgroup.zpowers (r 1)` is a strong Gelfand subgroup; when `Even n`, no proper subgroup of
`Subgroup.zpowers ((r 1) ^ 2)` is a strong Gelfand subgroup. -/
theorem not_isStrongGelfandSubgroup_of_lt_rotation {n : ℕ} (hn : 3 ≤ n) :
    (Odd n → ∀ H : Subgroup (DihedralGroup n),
        H < Subgroup.zpowers (r 1) → ¬ H.IsStrongGelfandSubgroup) ∧
      (Even n → ∀ H : Subgroup (DihedralGroup n),
        H < Subgroup.zpowers ((r 1) ^ 2) → ¬ H.IsStrongGelfandSubgroup) :=
  ⟨fun hodd _ hH ↦ not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_of_odd hn hodd hH,
    fun heven _ hH ↦ not_isStrongGelfandSubgroup_of_lt_zpowers_r_one_sq_of_even hn heven hH⟩

end RotationStrongGelfand

/-! ### 5. Complete Classification and Non-Abelian Witness on `DihedralGroup 6` -/

section Classification

/-- **Complete bidirectional classification of strong Gelfand pairs of `DihedralGroup n`
($n \ge 1$):** `(DihedralGroup n, H)` is a strong Gelfand pair if and only if `H` is
(i) a reflection subgroup `Subgroup.zpowers (sr 0 * r 1 ^ i)`,
(ii) a non-cyclic dihedral subgroup isomorphic to `DihedralGroup m` for some `2 ≤ m` dividing `n`,
(iii) the maximal cyclic rotation subgroup `Subgroup.zpowers (r 1)`, or
(iv) when `n = 2 * m` with `Odd m`, the index-four cyclic subgroup `Subgroup.zpowers ((r 1) ^ 2)`.
-/
theorem isStrongGelfandPair_dihedralGroup_iff {n : ℕ} (hn : 1 ≤ n)
    (H : Subgroup (DihedralGroup n)) :
    Subgroup.IsStrongGelfandPair (DihedralGroup n) H ↔
      (∃ i : ℤ, H = Subgroup.zpowers (sr 0 * r 1 ^ i)) ∨
        (∃ m : ℕ, 2 ≤ m ∧ m ∣ n ∧ Nonempty (H ≃* DihedralGroup m)) ∨
        H = Subgroup.zpowers (r 1) ∨
        ((∃ m : ℕ, n = 2 * m ∧ Odd m) ∧ H = Subgroup.zpowers ((r 1) ^ 2)) := by
  constructor
  · intro hGH
    by_cases hHR : H ≤ TauCeti.dihedralRotations n
    · rcases (isStrongGelfandPair_of_le_dihedralRotations_iff hn hHR).mp hGH with
        hEq | ⟨hrel, hodd⟩
      · exact Or.inr (Or.inr (Or.inl (hEq.trans (zpowers_r_one_eq_dihedralRotations n).symm)))
      · right; right; right
        set m := Nat.card H
        have hm1 : 1 ≤ m := hodd.pos
        have hmul := H.card_mul_index
        rw [index_eq_four_of_relIndex_dihedralRotations_eq_two hHR hrel, nat_card] at hmul
        have hnm : n = 2 * m := by omega
        obtain ⟨_, hHeq⟩ := subgroup_eq_zpowers_r_of_le_rotations hn hHR
        have hdiv : n / m = 2 := by rw [hnm, Nat.mul_div_cancel _ hm1]
        rw [hdiv, Nat.cast_ofNat, ← zpowers_r_one_sq_eq_zpowers_r_two] at hHeq
        exact ⟨⟨m, hnm, hodd⟩, hHeq⟩
    · have hspec := subgroup_closure_r_sr hn hHR
      set d := Nat.card ↥(H ⊓ TauCeti.dihedralRotations n)
      have hd : d ∣ n := hspec.1
      obtain ⟨j, _, hHeq⟩ := hspec.2
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
      rcases eq_or_lt_of_le hd1 with hd_eq | hd2
      · left
        obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
        refine ⟨i, ?_⟩
        rw [hHeq, ← hd_eq, Nat.div_one, ZMod.natCast_self, r_zero, closure_one_sr_eq_zpowers,
          sr_zero_mul_r_one_zpow]
      · right; left
        exact ⟨d, hd2, hd, ⟨(MulEquiv.subgroupCongr hHeq).trans (dihedralSubgroupMulEquiv hn hd j)⟩⟩
  · rintro (⟨i, rfl⟩ | ⟨m, hm2, -, he⟩ | rfl | ⟨⟨m, hnm, hodd⟩, rfl⟩)
    · rw [sr_zero_mul_r_one_zpow]
      exact isStrongGelfandPair_zpowers_sr hn (i : ZMod n)
    · exact isStrongGelfandPair_of_mulEquiv_dihedralGroup hn hm2 he
    · rw [zpowers_r_one_eq_dihedralRotations]
      exact isStrongGelfandPair_dihedralRotations hn
    · exact (isStrongGelfandPair_zpowers_r_one_sq_iff hodd.pos hnm).mpr hodd

/-- **Forward classification of strong Gelfand pairs of `DihedralGroup n` ($n \ge 1$):** if
`(DihedralGroup n, H)` is a strong Gelfand pair, then `H` is (i) a reflection subgroup, (ii) a
dihedral subgroup `≃* DihedralGroup m` (`2 ≤ m`, `m ∣ n`), (iii) the maximal cyclic subgroup
`Subgroup.zpowers (r 1)`, or (iv) when `Even n`, the index-four cyclic subgroup
`Subgroup.zpowers ((r 1) ^ 2)`. -/
theorem isStrongGelfandPair_dihedralGroup_imp {n : ℕ} (hn : 1 ≤ n)
    {H : Subgroup (DihedralGroup n)} (hGH : Subgroup.IsStrongGelfandPair (DihedralGroup n) H) :
    (∃ i : ℤ, H = Subgroup.zpowers (sr 0 * r 1 ^ i)) ∨
      (∃ m : ℕ, 2 ≤ m ∧ m ∣ n ∧ Nonempty (H ≃* DihedralGroup m)) ∨
      H = Subgroup.zpowers (r 1) ∨
      (Even n ∧ H = Subgroup.zpowers ((r 1) ^ 2) ∧ IsCyclic H ∧ H.index = 4) := by
  rcases (isStrongGelfandPair_dihedralGroup_iff hn H).mp hGH with
    h1 | h2 | h3 | ⟨⟨m, hnm, -⟩, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · right; right; right
    have heven : Even n := ⟨m, by omega⟩
    refine ⟨heven, rfl, Subgroup.isCyclic_zpowers _, ?_⟩
    rw [zpowers_r_one_sq_eq_commutator]
    exact index_commutator_of_even heven

/-- Non-vacuity witness on the non-abelian dihedral group `DihedralGroup 6` ($\mathrm{D}_{12}$,
$n = 6 = 2 \cdot 3$):
1. `DihedralGroup 6` is non-abelian;
2. `(DihedralGroup 6, Subgroup.zpowers (sr 0))` is a strong Gelfand pair (reflection case);
3. `dihedralSubgroup 6 3 0` is isomorphic to `DihedralGroup 3`, non-cyclic, and forms a strong
   Gelfand pair with `DihedralGroup 6` (dihedral subgroup case);
4. `(DihedralGroup 6, Subgroup.zpowers (r 1))` is a strong Gelfand pair (maximal cyclic case);
5. `Subgroup.zpowers ((r 1) ^ 2)` is nontrivial of index `4` and forms a strong Gelfand pair with
   `DihedralGroup 6` (even-$n$ index-four cyclic case with $m = 3$ odd);
6. the central order-two subgroup `Subgroup.zpowers (r 3) = Subgroup.center (DihedralGroup 6)` is
   not a strong Gelfand subgroup. -/
theorem dihedralGroup_six_strongGelfand_witness :
    ¬ IsMulCommutative (DihedralGroup 6) ∧
      Subgroup.IsStrongGelfandPair (DihedralGroup 6) (Subgroup.zpowers (sr 0)) ∧
      (Nonempty (dihedralSubgroup 6 3 0 ≃* DihedralGroup 3) ∧
        ¬ IsCyclic (dihedralSubgroup 6 3 0) ∧
        Subgroup.IsStrongGelfandPair (DihedralGroup 6) (dihedralSubgroup 6 3 0)) ∧
      Subgroup.IsStrongGelfandPair (DihedralGroup 6) (Subgroup.zpowers (r 1)) ∧
      (Subgroup.zpowers ((r 1 : DihedralGroup 6) ^ 2) ≠ ⊥ ∧
        (Subgroup.zpowers ((r 1 : DihedralGroup 6) ^ 2)).index = 4 ∧
        Subgroup.IsStrongGelfandPair (DihedralGroup 6)
          (Subgroup.zpowers ((r 1 : DihedralGroup 6) ^ 2))) ∧
      (Subgroup.center (DihedralGroup 6) = Subgroup.zpowers (r 3) ∧
        ¬ Subgroup.IsStrongGelfandPair (DihedralGroup 6) (Subgroup.zpowers (r 3))) := by
  refine ⟨not_commutative (by decide) (by decide),
    isStrongGelfandPair_zpowers_sr (by decide) 0, ?_,
    isStrongGelfandPair_zpowers_r_one (by decide), ?_, ?_⟩
  · have hpair := isStrongGelfandPair_dihedralSubgroup (n := 6) (m := 3)
      (by decide) (by decide) (by decide) 0
    refine ⟨hpair.1, fun hcyc ↦ ?_, hpair.2⟩
    obtain ⟨e⟩ := hpair.1
    exact not_isCyclic_of_two_le (d := 3) (by decide) (isCyclic_of_surjective _ e.surjective)
  · refine ⟨?_, ?_, isStrongGelfandPair_zpowers_r_one_sq_of_odd (m := 3) (by decide) rfl ⟨1, rfl⟩⟩
    · rw [ne_eq, Subgroup.zpowers_eq_bot]
      decide
    · rw [zpowers_r_one_sq_eq_commutator]
      exact index_commutator_of_even (by decide)
  · refine ⟨?_, ?_⟩
    · simpa using center_eq_closure_of_even_ne_two (n := 6) (by decide) (by decide)
    · have hle : Subgroup.zpowers (r 3 : DihedralGroup 6) ≤ TauCeti.dihedralRotations 6 :=
        Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 3)
      rw [isStrongGelfandPair_of_le_dihedralRotations_iff (by decide) hle]
      have hcard : Nat.card (Subgroup.zpowers (r 3 : DihedralGroup 6)) = 2 := by
        rw [Nat.card_zpowers, orderOf_r]
        decide
      rintro (hEq | ⟨-, hodd⟩)
      · have hcardEq : Nat.card (Subgroup.zpowers (r 3 : DihedralGroup 6)) =
            Nat.card (TauCeti.dihedralRotations 6) :=
          congrArg (fun K : Subgroup _ ↦ Nat.card K) hEq
        rw [hcard, TauCeti.card_dihedralRotations] at hcardEq
        omega
      · rw [hcard] at hodd
        exact (by decide : ¬ Odd 2) hodd

end Classification

end Papers.arxiv_2508_10756

end
