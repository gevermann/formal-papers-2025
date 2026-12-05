module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2511_13439.DihedralWidth

import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Losslessness, Meet-Irreducible Subgroups, and Transfer Width of Dicyclic and Quaternion Groups

Losslessness, subgroup-lattice meet formulas, dihedral-quotient order isomorphisms,
meet-irreducible subgroup classification, explicit minimal generating sets, and transfer width of
dicyclic and generalized quaternion groups `QuaternionGroup n`, proved under standard Lean axioms.

## Main declarations & source correspondence

Formalizes results from `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
(arXiv:2511.13439v2):
- Losslessness (line 183) & subgroup structure: `normal_of_le_quaternionRotations`,
  `subgroup_eq_zpowers_a_of_le_quaternionRotations`, `zpowers_a_div_le_iff`, `zpowers_a_div_inf`,
  `ker_toDihedralHom_le_of_not_le_rotations`, `exists_normalizer_conj_eq_quaternionGroup`,
  `isLossless_quaternionGroup`, `isCyclic_or_nonempty_mulEquiv_quaternionGroup`.
- `\label{thm: dicyclic width}` (lines 885–890, 950–975): `nonRotationSubgroupOrderIso`,
  `zpowers_a_div_inf_comap_dihedralSubgroup`, `zpowers_a_two_pow_mul_inf_comap_dihedralSubgroup`,
  `infIrred_iff_map_toDihedralHom_of_not_le_rotations`, `infIrred_quaternionRotations`,
  `infIrred_iff_of_le_quaternionRotations`, `card_infIrred_orbits_quaternionGroup`,
  `transferWidth_quaternionGroup`, `transferWidth_quaternionGroup_of_eq_two_pow_mul_prod`,
  `dicyclicMinimalGeneratingSet`, `isMinimalGeneratingSet_top_dicyclicMinimalGeneratingSet`.
- $\mathrm{Dic}_{18}$ example (lines 894–948): `isMeetIrreducible_zpowers_a_four_eighteen`,
  `transferWidth_quaternionGroup_eighteen`, `dicEighteen_five_classes_not_generate_top`.

## Formalization Notes

- In the worked example on $\mathrm{Dic}_{18}$
  (`Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`, lines 894–948,
  arXiv:2511.13439v2), line 945 lists five meet-irreducible subgroup classes
  ($\mathrm{Dic}_{3^2}$, $\mathrm{Dic}_{3^2}$, $C_{2^2 \cdot 3^2}$, $\mathrm{Dic}_{2 \cdot 3}$,
  and $\mathrm{Dic}_2$), omitting the odd-order cyclic subgroup
  $C_{3^2} = C_9 = \langle a^4 \rangle$. For $18 = 2^1 \cdot 3^2$, `\label{thm: dicyclic width}`
  gives $w(\mathrm{Dic}_{18}) = 6$ (`transferWidth_quaternionGroup_eighteen`);
  `isMeetIrreducible_zpowers_a_four_eighteen` proves that $C_9$ is meet-irreducible, and
  `dicEighteen_five_classes_not_generate_top` proves that all conjugates of the five listed
  classes fail to generate $C_9 \to \mathrm{Dic}_{18}$ or $\top$.
-/

public section

namespace Papers.arxiv_2511_13439

open QuaternionGroup
open scoped Pointwise

/-! ### 1. Rotation Subgroups, Quotient Order Isomorphisms, Losslessness, and Dichotomy -/

private lemma a_pow_nat {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (a i : QuaternionGroup n) ^ k = a (i * (k : ZMod (2 * n))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
private lemma exists_xa_mem_of_not_le_rotations {n : ℕ} {H : Subgroup (QuaternionGroup n)}
    (hH : ¬ H ≤ TauCeti.quaternionRotations n) : ∃ j : ZMod (2 * n), xa j ∈ H := by
  obtain ⟨g, hgH, hgR⟩ := IsConcreteLE.not_le_iff_exists.mp hH
  rcases g with i | j; exacts [absurd (TauCeti.a_mem_quaternionRotations i) hgR, ⟨j, hgH⟩]
private lemma orderOf_a_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ 2 * n) :
    orderOf (a ((2 * n / d : ℕ) : ZMod (2 * n))) = d := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← a_one_pow, orderOf_pow, orderOf_a_one, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd (by omega)]

/-- Every subgroup of `TauCeti.quaternionRotations n` is normal in `QuaternionGroup n`. -/
theorem normal_of_le_quaternionRotations {n : ℕ} {H : Subgroup (QuaternionGroup n)}
    (hH : H ≤ TauCeti.quaternionRotations n) : H.Normal := by
  refine ⟨fun h hh g ↦ ?_⟩; rcases TauCeti.mem_quaternionRotations_iff.mp (hH hh) with ⟨i, rfl⟩
  cases g with
  | a j =>
    have hj : (a j : QuaternionGroup n)⁻¹ = a (-j) :=
      inv_eq_of_mul_eq_one_right (by rw [a_mul_a, add_neg_cancel, a_zero])
    rwa [hj, a_mul_a, a_mul_a, add_neg_cancel_comm]
  | xa j =>
    rw [TauCeti.conj_eq_inv_of_notMem_quaternionRotations
      (TauCeti.xa_notMem_quaternionRotations j) (TauCeti.a_mem_quaternionRotations i)]
    exact H.inv_mem hh

/-- Every subgroup `H ≤ TauCeti.quaternionRotations n` (`0 < n`) has order dividing `2 * n` and
equals `Subgroup.zpowers (a ((2 * n / Nat.card H : ℕ) : ZMod (2 * n)))`. -/
theorem subgroup_eq_zpowers_a_of_le_quaternionRotations {n : ℕ} (hn : 0 < n)
    {H : Subgroup (QuaternionGroup n)} (hH : H ≤ TauCeti.quaternionRotations n) :
    Nat.card H ∣ 2 * n ∧
      H = Subgroup.zpowers (a ((2 * n / Nat.card H : ℕ) : ZMod (2 * n))) := by
  have : NeZero n := ⟨hn.ne'⟩; let A := TauCeti.quaternionRotations n
  have hdvd : Nat.card H ∣ 2 * n := by
    have hd := (H.subgroupOf A).card_subgroup_dvd_card
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv, card_quaternionRotations] at hd
  let Z := Subgroup.zpowers (a ((2 * n / Nat.card H : ℕ) : ZMod (2 * n)))
  have hZ : Z ≤ A := Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)
  have hsubEq : H.subgroupOf A = Z.subgroupOf A := IsCyclic.subgroup_eq_iff_card_eq.mpr (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ).toEquiv, Nat.card_zpowers,
      orderOf_a_div hn hdvd])
  exact ⟨hdvd, (Subgroup.map_subgroupOf_eq_of_le hH).symm.trans
    ((congrArg (Subgroup.map A.subtype) hsubEq).trans (Subgroup.map_subgroupOf_eq_of_le hZ))⟩

/-- For `0 < n` and `d₁, d₂ ∣ 2 * n`, `zpowers (a (2 * n / d₁)) ≤ zpowers (a (2 * n / d₂))`
iff `d₁ ∣ d₂`. -/
theorem zpowers_a_div_le_iff {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ 2 * n) (hd₂ : d₂ ∣ 2 * n) :
    Subgroup.zpowers (a ((2 * n / d₁ : ℕ) : ZMod (2 * n))) ≤
        Subgroup.zpowers (a ((2 * n / d₂ : ℕ) : ZMod (2 * n))) ↔ d₁ ∣ d₂ := by
  have : NeZero n := ⟨hn.ne'⟩
  simpa only [a_one_pow] using zpowers_pow_div_le_iff orderOf_a_one (by omega) hd₁ hd₂
private lemma zpowers_a_div_self {n : ℕ} (hn : 0 < n) :
    Subgroup.zpowers (a ((2 * n / (2 * n) : ℕ) : ZMod (2 * n))) =
      TauCeti.quaternionRotations n := by
  have h := (subgroup_eq_zpowers_a_of_le_quaternionRotations hn le_rfl).2
  rwa [card_quaternionRotations, eq_comm] at h

/-- For `0 < n` and `d₁, d₂ ∣ 2 * n`, the meet of two cyclic rotation subgroups is
`zpowers (a (2 * n / Nat.gcd d₁ d₂))`. -/
theorem zpowers_a_div_inf {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ 2 * n) (hd₂ : d₂ ∣ 2 * n) :
    Subgroup.zpowers (a ((2 * n / d₁ : ℕ) : ZMod (2 * n))) ⊓
        Subgroup.zpowers (a ((2 * n / d₂ : ℕ) : ZMod (2 * n))) =
      Subgroup.zpowers (a ((2 * n / Nat.gcd d₁ d₂ : ℕ) : ZMod (2 * n))) := by
  have hg : Nat.gcd d₁ d₂ ∣ 2 * n := (Nat.gcd_dvd_left d₁ d₂).trans hd₁
  refine le_antisymm ?_ (le_inf ((zpowers_a_div_le_iff hn hg hd₁).mpr (Nat.gcd_dvd_left _ _))
    ((zpowers_a_div_le_iff hn hg hd₂).mpr (Nat.gcd_dvd_right _ _)))
  have hle_rot : Subgroup.zpowers (a ((2 * n / d₁ : ℕ) : ZMod (2 * n))) ⊓
      Subgroup.zpowers (a ((2 * n / d₂ : ℕ) : ZMod (2 * n))) ≤ TauCeti.quaternionRotations n :=
    inf_le_left.trans (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _))
  have hrot := subgroup_eq_zpowers_a_of_le_quaternionRotations hn hle_rot
  rw [hrot.2, zpowers_a_div_le_iff hn hrot.1 hg]
  exact Nat.dvd_gcd ((zpowers_a_div_le_iff hn hrot.1 hd₁).mp (hrot.2 ▸ inf_le_left))
    ((zpowers_a_div_le_iff hn hrot.1 hd₂).mp (hrot.2 ▸ inf_le_right))
/-- Every non-rotation subgroup `H ≤ QuaternionGroup n` contains `(toDihedralHom n).ker`. -/
theorem ker_toDihedralHom_le_of_not_le_rotations {n : ℕ} {H : Subgroup (QuaternionGroup n)}
    (hH : ¬ H ≤ TauCeti.quaternionRotations n) : (toDihedralHom n).ker ≤ H := by
  obtain ⟨j, hjH⟩ := exists_xa_mem_of_not_le_rotations hH
  rw [ker_toDihedralHom, Subgroup.zpowers_le, ← xa_sq j, sq]; exact mul_mem hjH hjH
private lemma map_toDihedralHom_not_le_rotations {n : ℕ} {H : Subgroup (QuaternionGroup n)}
    (hH : ¬ H ≤ TauCeti.quaternionRotations n) :
    ¬ H.map (toDihedralHom n) ≤ TauCeti.dihedralRotations n := by
  obtain ⟨j, hjH⟩ := exists_xa_mem_of_not_le_rotations hH
  exact fun hle ↦ TauCeti.sr_notMem_dihedralRotations (ZMod.castHom (dvd_mul_left n 2) (ZMod n) j)
    (hle (by rw [← toDihedralHom_xa n j]; exact ⟨xa j, hjH, rfl⟩))
private lemma comap_toDihedralHom_not_le_rotations {n : ℕ} {K : Subgroup (DihedralGroup n)}
    (hK : ¬ K ≤ TauCeti.dihedralRotations n) :
    ¬ K.comap (toDihedralHom n) ≤ TauCeti.quaternionRotations n := by
  obtain ⟨g, hgK, hgR⟩ := IsConcreteLE.not_le_iff_exists.mp hK; rcases g with i | j
  · exact absurd (TauCeti.r_mem_dihedralRotations i) hgR
  · obtain ⟨j', hj'⟩ := ZMod.castHom_surjective (dvd_mul_left n 2) j
    exact fun hle ↦ TauCeti.xa_notMem_quaternionRotations j'
      (hle (by rw [Subgroup.mem_comap, toDihedralHom_xa, hj']; exact hgK))

/-- Order isomorphism between non-rotation subgroups of `QuaternionGroup n` and non-rotation
subgroups of `DihedralGroup n` induced by `toDihedralHom n`. -/
noncomputable def nonRotationSubgroupOrderIso (n : ℕ) :
    {H : Subgroup (QuaternionGroup n) // ¬ H ≤ TauCeti.quaternionRotations n} ≃o
      {K : Subgroup (DihedralGroup n) // ¬ K ≤ TauCeti.dihedralRotations n} where
  toFun H := ⟨H.1.map (toDihedralHom n), map_toDihedralHom_not_le_rotations H.2⟩
  invFun K := ⟨K.1.comap (toDihedralHom n), comap_toDihedralHom_not_le_rotations K.2⟩
  left_inv H := Subtype.ext <| Subgroup.comap_map_eq_self <|
    ker_toDihedralHom_le_of_not_le_rotations H.2
  right_inv K := Subtype.ext <| Subgroup.map_comap_eq_self_of_surjective
    (toDihedralHom_surjective n) K.1
  map_rel_iff' {H₁ H₂} := ⟨fun hle ↦ by
    change H₁.1 ≤ H₂.1
    rw [← Subgroup.comap_map_eq_self (ker_toDihedralHom_le_of_not_le_rotations H₁.2),
      ← Subgroup.comap_map_eq_self (ker_toDihedralHom_le_of_not_le_rotations H₂.2)]
    exact Subgroup.comap_mono hle, fun hle ↦ Subgroup.map_mono hle⟩

/-- Forward evaluation of `nonRotationSubgroupOrderIso`. -/
@[simp, grind =] theorem nonRotationSubgroupOrderIso_apply (n : ℕ)
    (H : {H : Subgroup (QuaternionGroup n) // ¬ H ≤ TauCeti.quaternionRotations n}) :
    (nonRotationSubgroupOrderIso n H : Subgroup (DihedralGroup n)) =
      H.1.map (toDihedralHom n) := by simp [nonRotationSubgroupOrderIso]

/-- Inverse evaluation of `nonRotationSubgroupOrderIso`. -/
@[simp, grind =] theorem nonRotationSubgroupOrderIso_symm_apply (n : ℕ)
    (K : {K : Subgroup (DihedralGroup n) // ¬ K ≤ TauCeti.dihedralRotations n}) :
    ((nonRotationSubgroupOrderIso n).symm K : Subgroup (QuaternionGroup n)) =
      K.1.comap (toDihedralHom n) := by simp [nonRotationSubgroupOrderIso]
private lemma map_toDihedralHom_conjAct_smul {n : ℕ} (g : QuaternionGroup n)
    (H : Subgroup (QuaternionGroup n)) :
    (ConjAct.toConjAct g • H).map (toDihedralHom n) =
      ConjAct.toConjAct (toDihedralHom n g) • H.map (toDihedralHom n) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul]
  constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exacts [⟨toDihedralHom n x, ⟨x, hx, rfl⟩, by simp only [map_mul, map_inv]⟩,
    ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp only [map_mul, map_inv]⟩]
private lemma comap_toDihedralHom_conjAct_smul {n : ℕ} (g : QuaternionGroup n)
    (K : Subgroup (DihedralGroup n)) :
    (ConjAct.toConjAct (toDihedralHom n g) • K).comap (toDihedralHom n) =
      ConjAct.toConjAct g • K.comap (toDihedralHom n) := by
  ext x; rw [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_comap, ConjAct.smul_def,
    ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct,
    ConjAct.ofConjAct_toConjAct, map_mul, map_mul, map_inv]; simp only [inv_inv]
private lemma mem_orbit_iff_map_toDihedralHom_of_ker_le {n : ℕ}
    {H₁ H₂ : Subgroup (QuaternionGroup n)}
    (h₁ : (toDihedralHom n).ker ≤ H₁) (h₂ : (toDihedralHom n).ker ≤ H₂) :
    H₁ ∈ MulAction.orbit (ConjAct (QuaternionGroup n)) H₂ ↔
      H₁.map (toDihedralHom n) ∈
        MulAction.orbit (ConjAct (DihedralGroup n)) (H₂.map (toDihedralHom n)) := by
  simp only [MulAction.mem_orbit_iff]; constructor
  · rintro ⟨g, rfl⟩; induction g using ConjAct.rec with | h g =>
    exact ⟨ConjAct.toConjAct (toDihedralHom n g), (map_toDihedralHom_conjAct_smul g H₂).symm⟩
  · rintro ⟨g', hg'⟩; induction g' using ConjAct.rec with | h g' =>
    obtain ⟨g, rfl⟩ := toDihedralHom_surjective n g'
    have hcom := congrArg (Subgroup.comap (toDihedralHom n)) hg'
    rw [comap_toDihedralHom_conjAct_smul, Subgroup.comap_map_eq_self h₂,
      Subgroup.comap_map_eq_self h₁] at hcom
    exact ⟨ConjAct.toConjAct g, hcom⟩

/-- Normalizer conjugation witness for `K ≤ H` and `ConjAct.toConjAct g • K ≤ H` in
`QuaternionGroup n` (`0 < n`). -/
theorem exists_normalizer_conj_eq_quaternionGroup {n : ℕ} (hn : 0 < n)
    ⦃K H : Subgroup (QuaternionGroup n)⦄ (g : QuaternionGroup n)
    (hKH : K ≤ H) (hg : ConjAct.toConjAct g • K ≤ H) :
    ∃ h ∈ Subgroup.normalizer (H : Set (QuaternionGroup n)),
      ConjAct.toConjAct h • K = ConjAct.toConjAct g • K := by
  by_cases hK : K ≤ TauCeti.quaternionRotations n
  · refine ⟨1, (Subgroup.normalizer (H : Set (QuaternionGroup n))).one_mem, ?_⟩
    rw [ConjAct.toConjAct_one, one_smul, (normal_of_le_quaternionRotations hK).conjAct]
  · have hnorm' := normalizer_dihedral_of_not_le_rotations hn (toDihedralHom n g)
      (map_toDihedralHom_not_le_rotations hK) (Subgroup.map_mono hKH)
      (by rw [← map_toDihedralHom_conjAct_smul]; exact Subgroup.map_mono hg)
    refine ⟨g, ?_, rfl⟩; rw [← Subgroup.conjAct_pointwise_smul_iff] at hnorm' ⊢
    have hcom := congrArg (Subgroup.comap (toDihedralHom n)) hnorm'
    have hkerH := (ker_toDihedralHom_le_of_not_le_rotations hK).trans hKH
    rwa [comap_toDihedralHom_conjAct_smul, Subgroup.comap_map_eq_self hkerH] at hcom

/-- Every finite dicyclic / generalized quaternion group `QuaternionGroup n` (`0 < n`) is
lossless. -/
theorem isLossless_quaternionGroup {n : ℕ} (hn : 0 < n) : IsLossless (QuaternionGroup n) := by
  rw [isLossless_iff]; exact exists_normalizer_conj_eq_quaternionGroup hn
private lemma comap_dihedralSubgroup_inf_rotations {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (j : ZMod n) :
    (DihedralGroup.dihedralSubgroup n d j).comap (toDihedralHom n) ⊓
        TauCeti.quaternionRotations n =
      Subgroup.zpowers (a ((2 * n / (2 * d) : ℕ) : ZMod (2 * n))) := by
  rw [Nat.mul_div_mul_left n d (by decide)]
  refine le_antisymm ?_
    (le_inf ?_ (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)))
  · intro g hg; rw [Subgroup.mem_inf] at hg; obtain ⟨hg1, hg2⟩ := hg; rcases g with i | i
    · rw [Subgroup.mem_comap, toDihedralHom_a,
        DihedralGroup.mem_dihedralSubgroup_r_iff hn hd] at hg1
      have : NeZero (2 * n) := ⟨by omega⟩; have : NeZero n := ⟨hn.ne'⟩
      rw [← ZMod.natCast_zmod_val i, map_natCast, ZMod.castHom_apply,
        ZMod.cast_natCast (Nat.div_dvd_of_dvd hd), ZMod.natCast_eq_zero_iff] at hg1
      obtain ⟨k, hk⟩ := hg1; exact Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), by
        rw [zpow_natCast, a_pow_nat, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩
    · exact absurd hg2 (TauCeti.xa_notMem_quaternionRotations i)
  · rw [Subgroup.zpowers_le, Subgroup.mem_comap, toDihedralHom_a, map_natCast]
    exact DihedralGroup.r_div_mem_dihedralSubgroup n d j

/-- Every subgroup of `QuaternionGroup n` (`0 < n`) is either cyclic or isomorphic to
`QuaternionGroup d` for some divisor `d ∣ n` with `2 ≤ d`. -/
theorem isCyclic_or_nonempty_mulEquiv_quaternionGroup {n : ℕ} (hn : 0 < n)
    (H : Subgroup (QuaternionGroup n)) :
    IsCyclic H ∨ ∃ d, d ∣ n ∧ 2 ≤ d ∧ Nonempty (QuaternionGroup d ≃* H) := by
  by_cases hR : H ≤ TauCeti.quaternionRotations n
  · exact Or.inl (Subgroup.isCyclic_of_le hR)
  · have hkerH := ker_toDihedralHom_le_of_not_le_rotations hR
    let hspec := DihedralGroup.subgroup_closure_r_sr hn (map_toDihedralHom_not_le_rotations hR)
    set d := Nat.card ↥(H.map (toDihedralHom n) ⊓ TauCeti.dihedralRotations n); have hd := hspec.1
    obtain ⟨j₀, hj₀, hKeq⟩ := hspec.2; rw [← DihedralGroup.dihedralSubgroup_def] at hKeq
    have hHeq : H = (DihedralGroup.dihedralSubgroup n d j₀).comap (toDihedralHom n) := by
      rw [← hKeq, Subgroup.comap_map_eq_self hkerH]
    let j : ZMod (2 * n) := (j₀.val : ZMod (2 * n))
    let c : QuaternionGroup n := a ((n / d : ℕ) : ZMod (2 * n)); let x : QuaternionGroup n := xa j
    have : NeZero n := ⟨hn.ne'⟩; have : NeZero (2 * n) := ⟨by omega⟩
    have hxH : x ∈ H := by
      rwa [hHeq, Subgroup.mem_comap, toDihedralHom_xa, map_natCast, ZMod.natCast_zmod_val, ← hKeq]
    have hcH : c ∈ H := by
      rw [hHeq, Subgroup.mem_comap, toDihedralHom_a, map_natCast]
      exact DihedralGroup.r_div_mem_dihedralSubgroup n d j₀
    have ha_mem : ∀ i : ZMod (2 * n), ∀ hiH : a i ∈ H,
        (⟨a i, hiH⟩ : H) ∈ Subgroup.closure ({⟨c, hcH⟩, ⟨x, hxH⟩} : Set H) := fun i hiH ↦ by
      have hinf : a i ∈ (DihedralGroup.dihedralSubgroup n d j₀).comap (toDihedralHom n) ⊓
          TauCeti.quaternionRotations n := ⟨hHeq ▸ hiH, TauCeti.a_mem_quaternionRotations i⟩
      rw [comap_dihedralSubgroup_inf_rotations hn hd j₀,
        Nat.mul_div_mul_left n d (by decide)] at hinf
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hinf
      exact (Subtype.ext hk : (⟨c, hcH⟩ : H) ^ k = ⟨a i, hiH⟩) ▸
        zpow_mem (Subgroup.subset_closure (by simp)) k
    have hH_gen : Subgroup.closure ({⟨c, hcH⟩, ⟨x, hxH⟩} : Set H) = ⊤ := by
      refine eq_top_iff.mpr fun ⟨g, hg⟩ _ ↦ ?_; rcases g with i | i
      · exact ha_mem i hg
      · have hdiff : a (i - j) ∈ H := (H.mul_mem_cancel_left hxH).mp
          (by change xa j * a (i - j) ∈ H; rwa [xa_mul_a, add_sub_cancel])
        exact (Subtype.ext (by change xa j * a (i - j) = xa i; rw [xa_mul_a, add_sub_cancel]) :
          (⟨x, hxH⟩ : H) * ⟨a (i - j), hdiff⟩ = ⟨xa i, hg⟩) ▸
          mul_mem (Subgroup.subset_closure (by simp)) (ha_mem (i - j) hdiff)
    have hc_ord : orderOf (⟨c, hcH⟩ : H) = 2 * d := by
      rw [Subgroup.orderOf_mk]; dsimp only [c]
      rw [← Nat.mul_div_mul_left n d (by decide : 0 < 2)]
      exact orderOf_a_div hn (mul_dvd_mul_left 2 hd)
    have hxq : (⟨x, hxH⟩ : H) ^ 2 = (⟨c, hcH⟩ : H) ^ d := Subtype.ext
      (by change (xa j) ^ 2 = c ^ d; rw [xa_sq, a_pow_nat, ← Nat.cast_mul, Nat.div_mul_cancel hd])
    have hconj : (⟨x, hxH⟩ : H) * ⟨c, hcH⟩ * (⟨x, hxH⟩ : H)⁻¹ = (⟨c, hcH⟩ : H)⁻¹ :=
      Subtype.ext (TauCeti.conj_eq_inv_of_notMem_quaternionRotations
        (TauCeti.xa_notMem_quaternionRotations j) (TauCeti.a_mem_quaternionRotations _))
    have hx_notMem : (⟨x, hxH⟩ : H) ∉ Subgroup.zpowers (⟨c, hcH⟩ : H) := fun ⟨k, hk⟩ ↦ by
      have hval : c ^ k = xa j := congrArg Subtype.val hk
      exact TauCeti.xa_notMem_quaternionRotations j
        (hval ▸ zpow_mem (TauCeti.a_mem_quaternionRotations _) k)
    have heq := nonempty_liftMulEquiv hc_ord hxq hconj hx_notMem hH_gen
    have := Nat.pos_of_dvd_of_pos hd hn; by_cases hd1 : d = 1
    · rw [hd1] at heq; have := quaternionGroup_one_isCyclic
      exact Or.inl (isCyclic_of_surjective heq.some heq.some.surjective)
    · exact Or.inr ⟨d, hd, by omega, heq⟩

/-! ### 2. Cyclic-Dicyclic Meet Formulas and Meet-Irreducible Classification -/

/-- For `0 < n`, `d₁ ∣ 2 * n`, and `d₂ ∣ n`, the meet of the cyclic rotation subgroup of order
`d₁` and the pullback of `DihedralGroup.dihedralSubgroup n d₂ j` has order
`Nat.gcd d₁ (2 * d₂)`. -/
theorem zpowers_a_div_inf_comap_dihedralSubgroup {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ 2 * n)
    (hd₂ : d₂ ∣ n) (j : ZMod n) :
    Subgroup.zpowers (a ((2 * n / d₁ : ℕ) : ZMod (2 * n))) ⊓
        (DihedralGroup.dihedralSubgroup n d₂ j).comap (toDihedralHom n) =
      Subgroup.zpowers (a ((2 * n / Nat.gcd d₁ (2 * d₂) : ℕ) : ZMod (2 * n))) := by
  rw [← inf_eq_left.mpr (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _) :
      Subgroup.zpowers (a ((2 * n / d₁ : ℕ) : ZMod (2 * n))) ≤ TauCeti.quaternionRotations n),
    inf_assoc, inf_comm (TauCeti.quaternionRotations n),
    comap_dihedralSubgroup_inf_rotations hn hd₂ j,
    zpowers_a_div_inf hn hd₁ (mul_dvd_mul_left 2 hd₂)]

/-- Cyclic-dicyclic meet formula in `QuaternionGroup n` (`0 < n`) for `C_{2^ℓ q}` and
`Dic_{2^k q}`, where `q = n / 2 ^ n.factorization 2` is the odd part of `n`. -/
theorem zpowers_a_two_pow_mul_inf_comap_dihedralSubgroup {n ℓ k : ℕ} (hn : 0 < n)
    (hℓ : ℓ ≤ n.factorization 2 + 1) (hk : k ≤ n.factorization 2) (j : ZMod n) :
    Subgroup.zpowers (a ((2 * n / (2 ^ ℓ * (n / 2 ^ n.factorization 2)) : ℕ) : ZMod (2 * n))) ⊓
        (DihedralGroup.dihedralSubgroup n (2 ^ k * (n / 2 ^ n.factorization 2)) j).comap
          (toDihedralHom n) =
      if k + 1 ≤ ℓ then Subgroup.zpowers
          (a ((2 * n / (2 ^ (k + 1) * (n / 2 ^ n.factorization 2)) : ℕ) : ZMod (2 * n)))
      else Subgroup.zpowers
          (a ((2 * n / (2 ^ ℓ * (n / 2 ^ n.factorization 2)) : ℕ) : ZMod (2 * n))) := by
  set m := n.factorization 2; set q := n / 2 ^ m
  have hmul : 2 ^ m * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hd₁ : 2 ^ ℓ * q ∣ 2 * n := by
    rw [← hmul, show 2 * (2 ^ m * q) = 2 ^ (m + 1) * q by rw [pow_succ']; ring]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hℓ) q
  rw [zpowers_a_div_inf_comap_dihedralSubgroup hn hd₁
      (hmul ▸ mul_dvd_mul_right (Nat.pow_dvd_pow 2 hk) q) j,
    show 2 * (2 ^ k * q) = 2 ^ (k + 1) * q by rw [pow_succ']; ring, Nat.gcd_mul_right,
    show Nat.gcd (2 ^ ℓ) (2 ^ (k + 1)) = 2 ^ min ℓ (k + 1) by
      rcases le_total ℓ (k + 1) with h | h
      exacts [by rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 h)],
        by rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 h)]]]
  split_ifs with hkle <;> [rw [min_eq_right hkle]; rw [min_eq_left (by omega)]]

private lemma infIrred_iff_map_toDihedralHom_of_ker_le {n : ℕ} {H : Subgroup (QuaternionGroup n)}
    (hker : (toDihedralHom n).ker ≤ H)
    (hfactor : ∀ B C : Subgroup (QuaternionGroup n), B ⊓ C = H →
      (toDihedralHom n).ker ≤ B ∧ (toDihedralHom n).ker ≤ C) :
    InfIrred H ↔ InfIrred (H.map (toDihedralHom n)) := by
  have hsurj := toDihedralHom_surjective n
  have hmax : ¬ IsMax H ↔ ¬ IsMax (H.map (toDihedralHom n)) := by
    simp only [isMax_iff_eq_top, not_iff_not]
    exact ⟨fun ht ↦ ht ▸ Subgroup.map_top_of_surjective _ hsurj,
      fun ht ↦ by rw [← Subgroup.comap_map_eq_self hker, ht, Subgroup.comap_top]⟩
  refine ⟨fun hinf ↦ ⟨hmax.mp hinf.1, fun B' C' hBC' ↦ ?_⟩,
    fun hinf ↦ ⟨hmax.mpr hinf.1, fun B C hBC ↦ ?_⟩⟩
  · rcases hinf.2 (by rw [← Subgroup.comap_inf, hBC', Subgroup.comap_map_eq_self hker] :
        B'.comap (toDihedralHom n) ⊓ C'.comap (toDihedralHom n) = H) with hB | hC
    exacts [Or.inl (by rw [← Subgroup.map_comap_eq_self_of_surjective hsurj B', hB]),
      Or.inr (by rw [← Subgroup.map_comap_eq_self_of_surjective hsurj C', hC])]
  · obtain ⟨hBker, hCker⟩ := hfactor B C hBC
    have hmap : B.map (toDihedralHom n) ⊓ C.map (toDihedralHom n) = H.map (toDihedralHom n) :=
      Subgroup.comap_injective hsurj (by
        rw [Subgroup.comap_inf, Subgroup.comap_map_eq_self hBker,
          Subgroup.comap_map_eq_self hCker, Subgroup.comap_map_eq_self hker, hBC])
    rcases hinf.2 hmap with hB | hC
    exacts [Or.inl (by rw [← Subgroup.comap_map_eq_self hBker, ← Subgroup.comap_map_eq_self hker,
      hB]), Or.inr (by rw [← Subgroup.comap_map_eq_self hCker, ← Subgroup.comap_map_eq_self hker,
      hC])]

/-- For a non-rotation subgroup `H` of `QuaternionGroup n`, `H` is meet-irreducible iff its image
under `toDihedralHom n` is meet-irreducible in `DihedralGroup n`. -/
theorem infIrred_iff_map_toDihedralHom_of_not_le_rotations {n : ℕ}
    {H : Subgroup (QuaternionGroup n)} (hH : ¬ H ≤ TauCeti.quaternionRotations n) :
    InfIrred H ↔ InfIrred (H.map (toDihedralHom n)) :=
  infIrred_iff_map_toDihedralHom_of_ker_le (ker_toDihedralHom_le_of_not_le_rotations hH)
    fun _ _ hBC ↦
    ⟨ker_toDihedralHom_le_of_not_le_rotations fun hle ↦ hH ((hBC ▸ inf_le_left).trans hle),
      ker_toDihedralHom_le_of_not_le_rotations fun hle ↦ hH ((hBC ▸ inf_le_right).trans hle)⟩

/-- The index-`2` rotation subgroup `TauCeti.quaternionRotations n` is meet-irreducible in
`QuaternionGroup n`. -/
theorem infIrred_quaternionRotations (n : ℕ) : InfIrred (TauCeti.quaternionRotations n) := by
  refine infIrred_of_lt_of_forall_gt_le (lt_top_iff_ne_top.mpr fun htop ↦
    TauCeti.xa_notMem_quaternionRotations 0 (htop ▸ Subgroup.mem_top (xa 0))) fun M hM ↦ ?_
  obtain ⟨j, hjM⟩ := exists_xa_mem_of_not_le_rotations fun hle ↦ hM.not_ge hle
  refine top_le_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_); rcases x with i | k
  · exact hM.le (TauCeti.a_mem_quaternionRotations i)
  · exact (by rw [xa_mul_a, add_sub_cancel] : xa j * a (k - j) = xa k) ▸
      mul_mem hjM (hM.le (TauCeti.a_mem_quaternionRotations (k - j)))

/-- Classification of meet-irreducible rotation subgroups of `QuaternionGroup n` (`2 ≤ n`):
`H ≤ TauCeti.quaternionRotations n` is meet-irreducible iff `H = TauCeti.quaternionRotations n` or
`H` is the odd-part cyclic subgroup of order `n / 2 ^ n.factorization 2`. -/
theorem infIrred_iff_of_le_quaternionRotations {n : ℕ} (hn : 2 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : H ≤ TauCeti.quaternionRotations n) :
    InfIrred H ↔
      H = TauCeti.quaternionRotations n ∨
        H = Subgroup.zpowers (a ((2 * n / (n / 2 ^ n.factorization 2) : ℕ) : ZMod (2 * n))) := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩; set m := n.factorization 2; set q := n / 2 ^ m
  have hmul : 2 ^ m * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hq_dvd : q ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)
  have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun h2 ↦
    Nat.not_dvd_ordCompl Nat.prime_two hn0.ne' (even_iff_two_dvd.mp h2)
  have h2q_dvd : 2 * q ∣ 2 * n := mul_dvd_mul_left 2 hq_dvd
  have hq_2n : q ∣ 2 * n := hq_dvd.trans (dvd_mul_left n 2)
  let A := TauCeti.quaternionRotations n
  let Cq := Subgroup.zpowers (a ((2 * n / q : ℕ) : ZMod (2 * n)))
  let C2q := Subgroup.zpowers (a ((2 * n / (2 * q) : ℕ) : ZMod (2 * n)))
  have hcard_z : ∀ {d : ℕ}, d ∣ 2 * n →
      Nat.card (Subgroup.zpowers (a ((2 * n / d : ℕ) : ZMod (2 * n)))) = d := fun hd ↦ by
    rw [Nat.card_zpowers, orderOf_a_div hn0 hd]
  have hdvd_q_of_odd : ∀ {d : ℕ}, d ∣ 2 * n → ¬ 2 ∣ d → d ∣ q := fun hd h2d ↦
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_right (m + 1)).dvd_of_dvd_mul_left
      (by rwa [pow_succ', mul_assoc, hmul])
  constructor
  · intro hinf; obtain ⟨hd, hHeq⟩ := subgroup_eq_zpowers_a_of_le_quaternionRotations hn0 hH
    set d := Nat.card H; by_contra hnot; push Not at hnot
    have hd_ne_2n : d ≠ 2 * n := fun heq ↦ hnot.1 (by rw [hHeq, heq, zpowers_a_div_self hn0])
    have hd_ne_q : d ≠ q := fun heq ↦ hnot.2 (by rw [hHeq, heq])
    by_cases h2d : 2 ∣ d
    · have hd2_dvd : d / 2 ∣ n := by
        obtain ⟨k, hk⟩ := h2d; rw [hk, Nat.mul_div_cancel_left _ (by decide)]
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (hk ▸ hd)
      let C := (DihedralGroup.dihedralSubgroup n (d / 2) 0).comap (toDihedralHom n)
      have hinf_eq : A ⊓ C = H := by
        change TauCeti.quaternionRotations n ⊓ C = H
        rw [← zpowers_a_div_self hn0, zpowers_a_div_inf_comap_dihedralSubgroup hn0 (dvd_refl _)
          hd2_dvd 0, Nat.mul_div_cancel' h2d, Nat.gcd_eq_right hd, ← hHeq]
      rcases hinf.2 hinf_eq with hA | hC
      · exact hd_ne_2n (by change Nat.card H = 2 * n; rw [← hA, card_quaternionRotations])
      · rw [← hC] at hH
        exact comap_toDihedralHom_not_le_rotations
          (DihedralGroup.dihedralSubgroup_not_le_rotations n (d / 2) 0) hH
    · have hd_dvd_q : d ∣ q := hdvd_q_of_odd hd h2d
      have h2d_dvd : 2 * d ∣ 2 * n := (mul_dvd_mul_left 2 hd_dvd_q).trans h2q_dvd
      let C2d := Subgroup.zpowers (a ((2 * n / (2 * d) : ℕ) : ZMod (2 * n)))
      have hgcd : Nat.gcd q (2 * d) = d := Nat.dvd_antisymm
        (((hq_odd.of_dvd_nat (Nat.gcd_dvd_left _ _)).coprime_two_right).dvd_of_dvd_mul_left
          (Nat.gcd_dvd_right q (2 * d))) (Nat.dvd_gcd hd_dvd_q (dvd_mul_left d 2))
      rcases hinf.2 (by rw [zpowers_a_div_inf hn0 hq_2n h2d_dvd, hgcd, ← hHeq] : Cq ⊓ C2d = H)
        with h1 | h2
      · exact hd_ne_q (by change Nat.card H = q; rw [← h1, hcard_z hq_2n])
      · have : 0 < d := Nat.card_pos
        have : 2 * d = d := by change 2 * d = Nat.card H; rw [← h2, hcard_z h2d_dvd]
        omega
  · rintro (rfl | rfl)
    · exact infIrred_quaternionRotations n
    · have hlt : Cq < C2q := lt_of_le_of_ne
        ((zpowers_a_div_le_iff hn0 hq_2n h2q_dvd).mpr (dvd_mul_left q 2)) fun heq ↦ by
          have hc : Nat.card Cq = Nat.card C2q := by rw [heq]
          rw [hcard_z hq_2n, hcard_z h2q_dvd] at hc
          have := Nat.pos_of_dvd_of_pos hq_dvd hn0; omega
      refine infIrred_of_lt_of_forall_gt_le hlt fun M hM ↦ ?_
      obtain ⟨hdMA, hMA_eq⟩ := subgroup_eq_zpowers_a_of_le_quaternionRotations hn0
        (inf_le_right : M ⊓ A ≤ A)
      have hq_dvd_MA : q ∣ Nat.card ↥(M ⊓ A) := hcard_z hq_2n ▸ Subgroup.card_dvd_of_le
        (le_inf hM.le (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)) :
          Cq ≤ M ⊓ A)
      have h2_dvd_MA : 2 ∣ Nat.card ↥(M ⊓ A) := by
        by_cases hMA : M ≤ A
        · by_contra h2; refine hM.not_ge ?_; rw [← inf_eq_left.mpr hMA, hMA_eq]
          exact (zpowers_a_div_le_iff hn0 hdMA hq_2n).mpr (hdvd_q_of_odd hdMA h2)
        · have h := Subgroup.card_dvd_of_le
            (le_inf (ker_toDihedralHom n ▸ ker_toDihedralHom_le_of_not_le_rotations hMA)
              (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations n)) :
              Subgroup.zpowers (a n) ≤ M ⊓ A)
          rwa [Nat.card_zpowers, (QuaternionGroup.orderOf_eq_two_iff hn0.ne').mpr rfl] at h
      exact (hMA_eq ▸ (zpowers_a_div_le_iff hn0 h2q_dvd hdMA).mpr
        (hq_odd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd h2_dvd_MA hq_dvd_MA) :
          C2q ≤ M ⊓ A).trans inf_le_left

/-! ### 3. Transfer Width, Minimal Generating Set, and Worked Example $\mathrm{Dic}_{18}$ -/

private noncomputable def dicyclicInfIrredRep {n : ℕ} (hn : 2 ≤ n) :
    Bool ⊕ ((p : ↑n.primeFactors) × Fin (n.factorization p.1) × Fin (if p.1 = 2 then 2 else 1)) →
      {H : Subgroup (QuaternionGroup n) // InfIrred H}
  | Sum.inl true => ⟨TauCeti.quaternionRotations n, infIrred_quaternionRotations n⟩
  | Sum.inl false =>
      ⟨Subgroup.zpowers (a ((2 * n / (n / 2 ^ n.factorization 2) : ℕ) : ZMod (2 * n))),
        (infIrred_iff_of_le_quaternionRotations hn
          (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _))).mpr (Or.inr rfl)⟩
  | Sum.inr x => ⟨(dihedralNonRotRep n x).comap (toDihedralHom n), by
      obtain ⟨hx1, hx2⟩ := dihedralNonRotRep_mem (by omega) x
      rwa [infIrred_iff_map_toDihedralHom_of_not_le_rotations
        (comap_toDihedralHom_not_le_rotations hx2),
        Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective n)]⟩
private lemma dicyclicInfIrredRep_orbit_surj {n : ℕ} (hn : 2 ≤ n)
    {H : Subgroup (QuaternionGroup n)} (hH : InfIrred H) :
    ∃ i, MulAction.orbit (ConjAct (QuaternionGroup n)) (dicyclicInfIrredRep hn i).1 =
      MulAction.orbit (ConjAct (QuaternionGroup n)) H := by
  by_cases hR : H ≤ TauCeti.quaternionRotations n
  · rcases (infIrred_iff_of_le_quaternionRotations hn hR).mp hH with rfl | rfl
    exacts [⟨Sum.inl true, rfl⟩, ⟨Sum.inl false, rfl⟩]
  · obtain ⟨x, hx⟩ := dihedralNonRotRep_surj (by omega)
      ((infIrred_iff_map_toDihedralHom_of_not_le_rotations hR).mp hH)
      (map_toDihedralHom_not_le_rotations hR)
    refine ⟨Sum.inr x, ?_⟩; dsimp only [dicyclicInfIrredRep]
    rwa [MulAction.orbit_eq_iff, mem_orbit_iff_map_toDihedralHom_of_ker_le
      (Subgroup.ker_le_comap _ _) (ker_toDihedralHom_le_of_not_le_rotations hR),
      Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective n),
      ← MulAction.orbit_eq_iff]
private lemma dicyclicInfIrredRep_orbit_inj {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective
      (fun i ↦ MulAction.orbit (ConjAct (QuaternionGroup n)) (dicyclicInfIrredRep hn i).1) := by
  have hn0 : 0 < n := by omega
  let A := TauCeti.quaternionRotations n
  let Cq := Subgroup.zpowers (a ((2 * n / (n / 2 ^ n.factorization 2) : ℕ) : ZMod (2 * n)))
  have hrot_ne : ∀ (b : Bool) (x),
      MulAction.orbit (ConjAct (QuaternionGroup n)) (dicyclicInfIrredRep hn (Sum.inl b)).1 ≠
        MulAction.orbit (ConjAct (QuaternionGroup n)) (dicyclicInfIrredRep hn (Sum.inr x)).1 :=
    fun b x h ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (h.symm ▸ MulAction.mem_orbit_self _)
      have hle : (dicyclicInfIrredRep hn (Sum.inl b)).1 ≤ A := by
        cases b; exacts [Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _), le_rfl]
      exact comap_toDihedralHom_not_le_rotations (dihedralNonRotRep_mem hn0 x).2 <| by
        change (dicyclicInfIrredRep hn (Sum.inr x)).1 ≤ TauCeti.quaternionRotations n
        rw [← hg, ← (TauCeti.quaternionRotations_normal n).conjAct g]
        exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hle
  have hACq : MulAction.orbit (ConjAct (QuaternionGroup n)) A ≠
      MulAction.orbit (ConjAct (QuaternionGroup n)) Cq := fun h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (h.symm ▸ MulAction.mem_orbit_self _)
    have hcard : Nat.card ↥(g • A) = Nat.card Cq := by rw [hg]
    rw [← Nat.card_congr (Subgroup.equivSMul g A).toEquiv, card_quaternionRotations,
      Nat.card_zpowers, orderOf_a_div hn0
        ((Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)).trans (dvd_mul_left n 2))] at hcard
    have := Nat.div_le_self n (2 ^ n.factorization 2); omega
  rintro (b₁ | x₁) (b₂ | x₂) h
  · cases b₁ <;> cases b₂; exacts [rfl, absurd h.symm hACq, absurd h hACq, rfl]
  · exact absurd h (hrot_ne b₁ x₂)
  · exact absurd h.symm (hrot_ne b₂ x₁)
  · refine congrArg Sum.inr (dihedralNonRotRep_inj hn0 ?_); dsimp only [dicyclicInfIrredRep] at h
    have hmem' := MulAction.mem_orbit_iff.mp (h ▸ MulAction.mem_orbit_self _)
    rwa [← MulAction.mem_orbit_iff, mem_orbit_iff_map_toDihedralHom_of_ker_le
        (Subgroup.ker_le_comap _ _) (Subgroup.ker_le_comap _ _),
      Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective n),
      Subgroup.map_comap_eq_self_of_surjective (toDihedralHom_surjective n),
      ← MulAction.orbit_eq_iff] at hmem'

/-- For `2 ≤ n`, the number of `ConjAct`-orbits of meet-irreducible subgroups of
`QuaternionGroup n` equals `2 * n.factorization 2 + 2 + ∑ p ∈ n.primeFactors.erase 2,
n.factorization p`. -/
theorem card_infIrred_orbits_quaternionGroup {n : ℕ} (hn : 2 ≤ n) :
    Nat.card ((fun H : Subgroup (QuaternionGroup n) ↦
        MulAction.orbit (ConjAct (QuaternionGroup n)) H) '' {H | InfIrred H}) =
      2 * n.factorization 2 + 2 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p := by
  rw [natCard_image_orbit_eq _ (fun i ↦ (dicyclicInfIrredRep hn i).1)
    (fun i ↦ (dicyclicInfIrredRep hn i).2) (fun _ hH ↦ dicyclicInfIrredRep_orbit_surj hn hH)
    (dicyclicInfIrredRep_orbit_inj hn), Nat.card_sum, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, dihedralNonRotIndex_card]; omega

/-- **Width of dicyclic and generalized quaternion groups**: for `2 ≤ n`,
`transferWidth (QuaternionGroup n)` equals
`2 * n.factorization 2 + 2 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p`. -/
theorem transferWidth_quaternionGroup {n : ℕ} (hn : 2 ≤ n) :
    transferWidth (QuaternionGroup n) =
      2 * n.factorization 2 + 2 + ∑ p ∈ n.primeFactors.erase 2, n.factorization p := by
  have : NeZero n := ⟨by omega⟩
  rw [transferWidth_eq_card_infIrred_orbits, card_infIrred_orbits_quaternionGroup hn]

/-- Indexed prime-factorization formula for `transferWidth (QuaternionGroup n)` (`2 ≤ n`). -/
theorem transferWidth_quaternionGroup_of_eq_two_pow_mul_prod {n m k : ℕ} {p : Fin k → ℕ}
    {i : Fin k → ℕ} (hn : 2 ≤ n) (hp_inj : Function.Injective p)
    (hp_prime : ∀ ℓ, (p ℓ).Prime ∧ p ℓ ≠ 2) (hfac : n = 2 ^ m * ∏ ℓ : Fin k, p ℓ ^ i ℓ) :
    transferWidth (QuaternionGroup n) = 2 * m + 2 + ∑ ℓ : Fin k, i ℓ := by
  have ⟨hm, hsum⟩ := factorization_two_pow_mul_prod hp_inj hp_prime hfac
  rw [transferWidth_quaternionGroup hn, hm, hsum]

/-- Explicit minimal generating set of `(⊤ : TransferSystem (QuaternionGroup n))`, consisting of
`(TauCeti.quaternionRotations n, ⊤)`, `(C_q, ⊤)` for `q = n / 2 ^ n.factorization 2`, and
`((dihedralNonRotRep n x).comap (toDihedralHom n), ⊤)`. -/
noncomputable def dicyclicMinimalGeneratingSet (n : ℕ) :
    Set (Subgroup (QuaternionGroup n) × Subgroup (QuaternionGroup n)) :=
  insert (TauCeti.quaternionRotations n, ⊤) <|
    insert (Subgroup.zpowers (a ((2 * n / (n / 2 ^ n.factorization 2) : ℕ) : ZMod (2 * n))), ⊤) <|
      Set.range fun x ↦
        ((dihedralNonRotRep n x).comap (toDihedralHom n), (⊤ : Subgroup (QuaternionGroup n)))

/-- Definitional equation for `dicyclicMinimalGeneratingSet`. -/
theorem dicyclicMinimalGeneratingSet_def (n : ℕ) :
    dicyclicMinimalGeneratingSet n = insert (TauCeti.quaternionRotations n, ⊤)
      (insert (Subgroup.zpowers (a ((2 * n / (n / 2 ^ n.factorization 2) : ℕ) : ZMod (2 * n))), ⊤)
        (Set.range fun x ↦ ((dihedralNonRotRep n x).comap (toDihedralHom n),
          (⊤ : Subgroup (QuaternionGroup n))))) := by rfl

/-- For `2 ≤ n`, `dicyclicMinimalGeneratingSet n` is a minimal generating set for
`(⊤ : TransferSystem (QuaternionGroup n))`. -/
theorem isMinimalGeneratingSet_top_dicyclicMinimalGeneratingSet {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : TransferSystem (QuaternionGroup n)).IsMinimalGeneratingSet
      (dicyclicMinimalGeneratingSet n) := by
  have : NeZero n := ⟨by omega⟩
  let q := fun i ↦ (Quotient.mk'' (dicyclicInfIrredRep hn i) :
    MulAction.orbitRel.Quotient (ConjAct (QuaternionGroup n))
      {H : Subgroup (QuaternionGroup n) // InfIrred H})
  have hq_inj : Function.Injective q := fun i₁ i₂ h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.eq''.mp h)
    exact dicyclicInfIrredRep_orbit_inj hn (MulAction.orbit_eq_iff.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, congrArg Subtype.val hg⟩))
  have hq_surj : Function.Surjective q := fun c ↦ by
    obtain ⟨⟨H, hH⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i, hi⟩ := dicyclicInfIrredRep_orbit_surj hn hH
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp hi)
    exact ⟨i, Quotient.eq''.mpr (MulAction.mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩)⟩
  let e := Equiv.ofBijective q ⟨hq_inj, hq_surj⟩
  have hmin := TransferSystem.isMinimalGeneratingSet_top_of_infIrred_rep
    (fun c ↦ (dicyclicInfIrredRep hn (e.symm c)).1)
    (fun c ↦ ⟨(dicyclicInfIrredRep hn (e.symm c)).2, e.apply_symm_apply c⟩)
  have hset : (Set.range fun c ↦
      ((dicyclicInfIrredRep hn (e.symm c)).1, (⊤ : Subgroup (QuaternionGroup n)))) =
      dicyclicMinimalGeneratingSet n := by
    ext p; rw [dicyclicMinimalGeneratingSet_def, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_range, Set.mem_range]; refine ⟨fun ⟨c, hp⟩ ↦ ?_, ?_⟩
    · subst hp; rcases e.symm c with (_ | _) | x
      exacts [Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr ⟨x, rfl⟩)]
    · rintro (rfl | rfl | ⟨x, rfl⟩)
      exacts [⟨e (Sum.inl true), by rw [e.symm_apply_apply]; rfl⟩,
        ⟨e (Sum.inl false), by rw [e.symm_apply_apply]; rfl⟩,
        ⟨e (Sum.inr x), by rw [e.symm_apply_apply]; rfl⟩]
  rwa [hset] at hmin

/-! ### 4. Worked Example and Source Counterexample for $\mathrm{Dic}_{18}$ -/

private lemma eighteen_factorization :
    (18 : ℕ).factorization 2 = 1 ∧
      ∑ p ∈ (18 : ℕ).primeFactors.erase 2, (18 : ℕ).factorization p = 2 := by
  let p : Fin 1 → ℕ := fun _ ↦ 3; let i : Fin 1 → ℕ := fun _ ↦ 2
  have h := factorization_two_pow_mul_prod (n := 18) (m := 1) (k := 1) (p := p) (i := i)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ ⟨by decide, by decide⟩)
    (by rw [Fin.prod_univ_one]; norm_num [p, i])
  exact ⟨h.1, by rw [h.2, Fin.sum_univ_one]⟩
private lemma infIrred_zpowers_a_four_eighteen :
    InfIrred (Subgroup.zpowers (a (4 : ZMod 36) : QuaternionGroup 18)) := by
  rw [infIrred_iff_of_le_quaternionRotations (by decide)
    (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)), eighteen_factorization.1]
  exact Or.inr rfl

/-- In `QuaternionGroup 18` ($\mathrm{Dic}_{18}$), the cyclic subgroup
`C_9 = Subgroup.zpowers (a 4)` is meet-irreducible. -/
theorem isMeetIrreducible_zpowers_a_four_eighteen :
    IsMeetIrreducible (Subgroup.zpowers (QuaternionGroup.a (4 : ZMod 36) : QuaternionGroup 18)) :=
  isMeetIrreducible_iff_infIrred.mpr infIrred_zpowers_a_four_eighteen

/-- The transfer width of `QuaternionGroup 18` ($\mathrm{Dic}_{18}$, $18 = 2^1 \cdot 3^2$)
equals `6`. -/
theorem transferWidth_quaternionGroup_eighteen : transferWidth (QuaternionGroup 18) = 6 := by
  rw [transferWidth_quaternionGroup (by decide), eighteen_factorization.1,
    eighteen_factorization.2]

/-- In `QuaternionGroup 18` ($\mathrm{Dic}_{18}$), the transfer system generated by all
conjugates of the five subgroup classes `C_{36}`, both classes of `Dic_9`, `Dic_6`, and `Dic_2`
omits `Subgroup.zpowers (a 4) → ⊤` and is strictly smaller than `⊤`. -/
theorem dicEighteen_five_classes_not_generate_top :
    let S₅ : Set (Subgroup (QuaternionGroup 18) × Subgroup (QuaternionGroup 18)) :=
      {e | ∃ (g : QuaternionGroup 18) (H : Subgroup (QuaternionGroup 18)),
        H ∈ ({TauCeti.quaternionRotations 18,
          (DihedralGroup.dihedralSubgroup 18 9 0).comap (QuaternionGroup.toDihedralHom 18),
          (DihedralGroup.dihedralSubgroup 18 9 1).comap (QuaternionGroup.toDihedralHom 18),
          (DihedralGroup.dihedralSubgroup 18 6 0).comap (QuaternionGroup.toDihedralHom 18),
          (DihedralGroup.dihedralSubgroup 18 2 0).comap (QuaternionGroup.toDihedralHom 18)} :
          Set (Subgroup (QuaternionGroup 18))) ∧ e = (ConjAct.toConjAct g • H, ⊤)}
    ¬ (TransferSystem.generate S₅).rel
        (Subgroup.zpowers (QuaternionGroup.a (4 : ZMod 36))) ⊤ ∧
      TransferSystem.generate S₅ ≠ ⊤ := by
  intro S₅
  have hC9_card : Nat.card (Subgroup.zpowers (a (4 : ZMod 36) : QuaternionGroup 18)) = 9 := by
    change Nat.card (Subgroup.zpowers (a ((2 * 18 / 9 : ℕ) : ZMod (2 * 18)))) = 9
    rw [Nat.card_zpowers, orderOf_a_div (by decide) (by decide)]
  have hcom : ∀ K : Subgroup (DihedralGroup 18), 2 ∣ Nat.card (K.comap (toDihedralHom 18)) :=
    fun K ↦ (by rw [ker_toDihedralHom, Nat.card_zpowers]; exact
      (QuaternionGroup.orderOf_eq_two_iff (by decide)).mpr rfl :
        Nat.card (toDihedralHom 18).ker = 2) ▸
      Subgroup.card_dvd_of_le (Subgroup.ker_le_comap (toDihedralHom 18) K)
  let T : TransferSystem (QuaternionGroup 18) :=
    { rel := fun A B ↦
        A ≤ B ∧ (mkConjClass A = mkConjClass (Subgroup.zpowers (a (4 : ZMod 36))) → B = A)
      le_of_rel := fun h ↦ h.1, refl := fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩
      trans := fun hAB hBC ↦ ⟨hAB.1.trans hBC.1, fun hA ↦
        have hBA := hAB.2 hA; (hBC.2 (hBA ▸ hA)).trans hBA⟩
      conj := fun g hAB ↦ ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hAB.1, fun hA ↦
        congrArg (ConjAct.toConjAct g • ·)
          (hAB.2 (by rwa [ConjClass.mkConjClass_toConjAct_smul] at hA))⟩
      restrict := fun {A B L} hAB hLB ↦ ⟨inf_le_right, fun hinf ↦ by
        obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hinf.symm
        rcases (hg ▸ infIrred_conjAct_smul (ConjAct.toConjAct g)
          infIrred_zpowers_a_four_eighteen).2 rfl with hEq | hEq
        exacts [(inf_of_le_right ((hAB.2 (by rw [hEq, hinf])) ▸ hLB)).symm, hEq]⟩ }
  have hle : TransferSystem.generate S₅ ≤ T := by
    refine TransferSystem.generate_le_iff.mpr ?_; rintro _ ⟨g, H, hH, rfl⟩ _
    refine ⟨le_top, fun hcls ↦ ?_⟩; rw [ConjClass.mkConjClass_toConjAct_smul] at hcls
    have hcard : Nat.card H = 9 := (ConjClass.card_eq_of_mkConjClass_eq hcls).trans hC9_card
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hH
    have h2 : 2 ∣ Nat.card H := by
      rcases hH with rfl | rfl | rfl | rfl | rfl
      exacts [by rw [card_quaternionRotations]; decide, hcom _, hcom _, hcom _, hcom _]
    exact absurd (hcard ▸ h2 : 2 ∣ 9) (by decide)
  have hnot_rel : ¬ (TransferSystem.generate S₅).rel (Subgroup.zpowers (a (4 : ZMod 36))) ⊤ :=
    fun hrel ↦ infIrred_zpowers_a_four_eighteen.1
      (((hle (Subgroup.zpowers (a (4 : ZMod 36))) ⊤ hrel).2 rfl) ▸ isMax_top)
  exact ⟨hnot_rel, fun htop ↦ hnot_rel (htop ▸ le_top)⟩

end Papers.arxiv_2511_13439
