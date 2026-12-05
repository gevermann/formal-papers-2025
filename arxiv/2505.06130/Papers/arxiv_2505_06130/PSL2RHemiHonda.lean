module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Papers.arxiv_2505_06130.Defs
public import Papers.arxiv_2505_06130.MultiplierSubgroups
public import Papers.arxiv_2505_06130.PSL2RMultipliers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_06130.PSL2RConjugacy
import Papers.arxiv_2505_06130.PSL2RElliptic
import Papers.arxiv_2505_06130.PSL2ROrevkovThompson

/-!
# Full Multiplier Set, Hemi-Burnside Failure, and Honda / Quasi-Honda Properties of `PSL(2, ℝ)`

This module completes Section 3 (`main.tex` lines 329–332 and 470–514) of Daan Heus, *"Powers of
commutators in infinite groups"* (`arXiv:2505.06130v1`), extending `simplexMultipliers k l m ⊆
{1, -1}` to all parameter orders `k, l, m ≥ 2` with `(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1`,
deducing implication `(2) ⇒ (3)` of Theorem 1.2, disproving the hemi-Burnside property of
`PSL(2, ℝ)` when `(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`, and proving that `PSL(2, ℝ)` is Honda and
quasi-Honda.

## Main declarations

* `Papers.«arxiv-2505.06130».burnsideMultipliers_psl2r_eq_pair`: full determination
  `burnsideMultipliers PSL(2, ℝ) k l m = {1, -1}` in the hyperbolic regime.
* `Papers.«arxiv-2505.06130».one_le_sum_inv_or_eq_pm_one_of_isParamsQuasiBurnside_psl2r`:
  implication `(2) ⇒ (3)` of Theorem 1.2.
* `Papers.«arxiv-2505.06130».hemiBurnsideMultipliers`,
  `Papers.«arxiv-2505.06130».hemiBurnsideMultipliers_def`,
  `Papers.«arxiv-2505.06130».mem_hemiBurnsideMultipliers_iff`,
  `Papers.«arxiv-2505.06130».not_mem_hemiBurnsideMultipliers_psl2r`,
  `Papers.«arxiv-2505.06130».exists_mul_eq_not_hemiBurnside_psl2r`: failure of the hemi-Burnside
  property in `PSL(2, ℝ)` whenever `(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`.
* `Papers.«arxiv-2505.06130».isHonda_psl2r`,
  `Papers.«arxiv-2505.06130».isQuasiHonda_psl2r`: `PSL(2, ℝ)` is Honda and quasi-Honda.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* `\label{Proposition: If r in Mklm, then r in pm 1}` (`main.tex:329`):
  `burnsideMultipliers_psl2r_eq_pair`.
* `\label{introduction theorem qB}`, `(2) ⇒ (3)` (`main.tex:470`):
  `one_le_sum_inv_or_eq_pm_one_of_isParamsQuasiBurnside_psl2r`.
* `\label{Proposition: PSL not hemi-Burnside}` (`main.tex:477`): `hemiBurnsideMultipliers`,
  `not_mem_hemiBurnsideMultipliers_psl2r`, `exists_mul_eq_not_hemiBurnside_psl2r`.
* `\label{Proposition: PSL2R Honda and quasi-Honda}` (`main.tex:503`): `isHonda_psl2r`,
  `isQuasiHonda_psl2r`.
-/

public section

namespace Papers.arxiv_2505_06130

open scoped MatrixGroups commutatorElement

/-! ### Symmetry of `IsParamsQuasiBurnside` and Full Determination of `M_{PSL(2, ℝ)}` -/

private lemma unitsMap_val_eq_of_eq {N₁ N₂ : ℕ} (h : N₁ = N₂) (r : (ZMod N₁)ˣ) :
    (ZMod.unitsMap (dvd_of_eq h.symm) r : ZMod N₂).val = (r : ZMod N₁).val := by
  subst h; simp

private lemma isParamsQuasiBurnside_swap12 {G : Type*} [Group G] {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} (h : IsParamsQuasiBurnside G k l m r) :
    IsParamsQuasiBurnside G l k m (ZMod.unitsMap (by rw [Nat.lcm_comm k l]) r) := by
  intro x y z hxyz hxl hyk hzm
  rw [unitsMap_val_eq_of_eq (by rw [Nat.lcm_comm k l] :
    Nat.lcm (Nat.lcm k l) m = Nat.lcm (Nat.lcm l k) m) r]
  let N₁ := Nat.lcm (Nat.lcm k l) m
  have hmul' : (x * y * x⁻¹) * x = z := by rw [← hxyz]; group
  have hconj_k : (x * y * x⁻¹) ^ k = 1 := by rw [conj_pow, hyk, mul_one, mul_inv_cancel]
  obtain ⟨a', b', c', habc, hca, hcb, hcc⟩ := h (x * y * x⁻¹) x z hmul' hconj_k hxl hzm
  refine ⟨b', b'⁻¹ * a' * b', c', by rw [← habc]; group, hcb, ?_, hcc⟩
  have ha_pow : IsConj a' (x * y ^ (r : ZMod N₁).val * x⁻¹) := by
    simpa only [conj_pow] using hca
  obtain ⟨g, hg⟩ := isConj_iff.mp ha_pow
  refine isConj_iff.mpr ⟨x⁻¹ * g * b', ?_⟩
  calc (x⁻¹ * g * b') * (b'⁻¹ * a' * b') * (x⁻¹ * g * b')⁻¹
      = x⁻¹ * (g * a' * g⁻¹) * x := by group
    _ = x⁻¹ * (x * y ^ (r : ZMod N₁).val * x⁻¹) * x := by rw [hg]
    _ = y ^ (r : ZMod N₁).val := by group

private theorem lcm_lcm_dvd_swap12 (a b c : ℕ) :
    Nat.lcm (Nat.lcm a b) c ∣ Nat.lcm (Nat.lcm b a) c := by
  rw [Nat.lcm_comm a b]

private theorem lcm_lcm_dvd_swap23 (a b c : ℕ) :
    Nat.lcm (Nat.lcm a b) c ∣ Nat.lcm (Nat.lcm a c) b := by
  rw [Nat.lcm_assoc, Nat.lcm_comm b c, ← Nat.lcm_assoc]

private lemma isParamsQuasiBurnside_swap23 {G : Type*} [Group G] {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} (h : IsParamsQuasiBurnside G k l m r) :
    IsParamsQuasiBurnside G k m l (ZMod.unitsMap (lcm_lcm_dvd_swap23 k m l) r) := by
  have h12 := isParamsQuasiBurnside_swap12 h
  intro x y z hxyz hxk hym hzl
  rw [unitsMap_val_eq_of_eq (Nat.dvd_antisymm (lcm_lcm_dvd_swap23 k l m)
    (lcm_lcm_dvd_swap23 k m l)) r]
  have hmul' : z⁻¹ * x = y⁻¹ := by rw [← hxyz]; group
  obtain ⟨z'', x', y'', hzx, hcz, hcx, hcy⟩ := h12 z⁻¹ x y⁻¹ hmul'
    (by rw [inv_pow, hzl, inv_one]) hxk (by rw [inv_pow, hym, inv_one])
  rw [unitsMap_val_eq_of_eq (Nat.dvd_antisymm (lcm_lcm_dvd_swap12 k l m)
    (lcm_lcm_dvd_swap12 l k m)) r] at hcz hcx hcy
  refine ⟨x', y''⁻¹, z''⁻¹, by rw [← hzx]; group, hcx, ?_, ?_⟩
  · rw [inv_pow] at hcy
    obtain ⟨g, hg⟩ := isConj_iff.mp hcy
    exact isConj_iff.mpr ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩
  · rw [inv_pow] at hcz
    obtain ⟨g, hg⟩ := isConj_iff.mp hcz
    exact isConj_iff.mpr ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩

/-- If `2 ≤ k, l, m` and `(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1`, then
`burnsideMultipliers PSL(2, ℝ) k l m = {1, -1}`. -/
theorem burnsideMultipliers_psl2r_eq_pair {k l m : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (hsum : (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1) :
    burnsideMultipliers PSL(2, ℝ) k l m = {1, -1} := by
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hr
    have hqB : IsParamsQuasiBurnside PSL(2, ℝ) k l m r :=
      isParamsQuasiBurnside_iff_mem_burnsideMultipliers.mpr hr
    by_cases hm_max : max k l ≤ m
    · rw [burnsideMultipliers_psl2r_eq_simplexMultipliers hk hl hm] at hr
      exact simplexMultipliers_subset_pair_of_max_le hk hl hm_max hsum hr
    · by_cases hkl : k ≤ l
      · have hl_max : max k m ≤ l := max_le hkl (by omega)
        let r' := ZMod.unitsMap (lcm_lcm_dvd_swap23 k m l) r
        have hr'_mem : r' ∈ simplexMultipliers k m l := by
          rw [← burnsideMultipliers_psl2r_eq_simplexMultipliers hk hm hl,
            ← isParamsQuasiBurnside_iff_mem_burnsideMultipliers]
          exact isParamsQuasiBurnside_swap23 hqB
        have hr'_pair :=
          simplexMultipliers_subset_pair_of_max_le hk hm hl_max (by linarith) hr'_mem
        have hback : ZMod.unitsMap (lcm_lcm_dvd_swap23 k l m) r' = r := by
          dsimp only [r']
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
          exact DFunLike.congr_fun (ZMod.unitsMap_self _) r
        rcases hr'_pair with h1 | hneg1
        · left; rw [← hback, h1, map_one]
        · right; rw [← hback, hneg1]
          exact Units.ext (by
            rw [ZMod.unitsMap_val, ← ZMod.castHom_apply, Units.val_neg, Units.val_one,
              map_neg, map_one, Units.val_neg, Units.val_one]
            exact lcm_lcm_dvd_swap23 k l m)
      · have hk_max : max l m ≤ k := max_le (by omega) (by omega)
        let r₁ := ZMod.unitsMap (lcm_lcm_dvd_swap12 l k m) r
        let r₂ := ZMod.unitsMap (lcm_lcm_dvd_swap23 l m k) r₁
        have hr₂_mem : r₂ ∈ simplexMultipliers l m k := by
          rw [← burnsideMultipliers_psl2r_eq_simplexMultipliers hl hm hk,
            ← isParamsQuasiBurnside_iff_mem_burnsideMultipliers]
          exact isParamsQuasiBurnside_swap23 (isParamsQuasiBurnside_swap12 hqB)
        have hr₂_pair :=
          simplexMultipliers_subset_pair_of_max_le hl hm hk_max (by linarith) hr₂_mem
        have hback₁ : ZMod.unitsMap (lcm_lcm_dvd_swap23 l k m) r₂ = r₁ := by
          dsimp only [r₂]
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
          exact DFunLike.congr_fun (ZMod.unitsMap_self _) r₁
        have hback : ZMod.unitsMap (lcm_lcm_dvd_swap12 k l m) r₁ = r := by
          dsimp only [r₁]
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
          exact DFunLike.congr_fun (ZMod.unitsMap_self _) r
        rcases hr₂_pair with h1 | hneg1
        · left; rw [← hback, ← hback₁, h1, map_one, map_one]
        · right; rw [← hback, ← hback₁, hneg1]
          exact Units.ext (by
            rw [ZMod.unitsMap_val, ZMod.unitsMap_val, ← ZMod.castHom_apply, ← ZMod.castHom_apply,
              Units.val_neg, Units.val_one, map_neg, map_one, map_neg, map_one,
              Units.val_neg, Units.val_one]
            · exact lcm_lcm_dvd_swap23 l k m
            · exact lcm_lcm_dvd_swap12 k l m)
  · rintro (rfl | rfl)
    · rw [burnsideMultipliers_eq_quasiBurnsideMultipliers, SetLike.mem_coe]
      exact (quasiBurnsideMultipliers PSL(2, ℝ) k l m).one_mem
    · rw [burnsideMultipliers_eq_quasiBurnsideMultipliers, SetLike.mem_coe]
      exact neg_one_mem_quasiBurnsideMultipliers PSL(2, ℝ) k l m

/-! ### Implication `(2) ⇒ (3)` of Theorem 1.2, Hemi-Burnside Failure, and Honda / Quasi-Honda -/

/-- Implication `(2) ⇒ (3)` of Theorem 1.2: if `PSL(2, ℝ)` is `(k, l, m, r)`-quasi-Burnside
(`2 ≤ k, l, m`), then `(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ≥ 1` or `r = 1` or `r = -1`. -/
theorem one_le_sum_inv_or_eq_pm_one_of_isParamsQuasiBurnside_psl2r {k l m : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ)
    (h : IsParamsQuasiBurnside PSL(2, ℝ) k l m r) :
    (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1 := by
  rcases lt_or_ge ((1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m) 1 with hlt | hge
  · have hr : r ∈ burnsideMultipliers PSL(2, ℝ) k l m :=
      isParamsQuasiBurnside_iff_mem_burnsideMultipliers.mp h
    rw [burnsideMultipliers_psl2r_eq_pair hk hl hm hlt, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    exact Or.inr hr
  · exact Or.inl hge

/-- The hemi-Burnside multiplier set `N_G` of units `r ∈ (ZMod (Nat.lcm k m))ˣ` sending every
`(C, D, E) ∈ burnsideClassTriples G k k m` to `(C^(-r), C^r, E^r)`. -/
@[expose] def hemiBurnsideMultipliers (G : Type*) [Group G] (k m : ℕ) :
    Set (ZMod (Nat.lcm k m))ˣ :=
  {r | ∀ C D E : ConjClasses G, (C, D, E) ∈ burnsideClassTriples G k k m →
    (conjClassPowUnit C (-r), conjClassPowUnit C r, conjClassPowUnit E r) ∈
      burnsideClassTriples G k k m}

/-- Unfolding lemma for `hemiBurnsideMultipliers`. -/
theorem hemiBurnsideMultipliers_def (G : Type*) [Group G] (k m : ℕ) :
    hemiBurnsideMultipliers G k m =
      {r | ∀ C D E : ConjClasses G, (C, D, E) ∈ burnsideClassTriples G k k m →
        (conjClassPowUnit C (-r), conjClassPowUnit C r, conjClassPowUnit E r) ∈
          burnsideClassTriples G k k m} := rfl

@[simp] theorem mem_hemiBurnsideMultipliers_iff {G : Type*} [Group G] {k m : ℕ}
    {r : (ZMod (Nat.lcm k m))ˣ} :
    r ∈ hemiBurnsideMultipliers G k m ↔
      ∀ C D E : ConjClasses G, (C, D, E) ∈ burnsideClassTriples G k k m →
        (conjClassPowUnit C (-r), conjClassPowUnit C r, conjClassPowUnit E r) ∈
          burnsideClassTriples G k k m := Iff.rfl

private lemma exists_mul_eq_not_conj_of_not_mem_hemiBurnsideMultipliers {G : Type*} [Group G]
    {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    {r : (ZMod (Nat.lcm k m))ˣ} (hr : r ∉ hemiBurnsideMultipliers G k m) :
    ∃ x y z : G, x * y = z ∧ x ^ k = 1 ∧ y ^ k = 1 ∧ z ^ m = 1 ∧
      ¬ ∃ x' x'' z' : G, x' * x'' = z' ∧
        IsConj x' (x ^ (r : ZMod (Nat.lcm k m)).val)⁻¹ ∧
        IsConj x'' (x ^ (r : ZMod (Nat.lcm k m)).val) ∧
        IsConj z' (z ^ (r : ZMod (Nat.lcm k m)).val) := by
  let N := Nat.lcm k m
  have hN : N ≠ 0 := Nat.lcm_ne_zero hk hm
  have : NeZero N := ⟨hN⟩
  rw [mem_hemiBurnsideMultipliers_iff] at hr
  push Not at hr
  obtain ⟨C, D, E, hCDE, hnot⟩ := hr
  obtain ⟨⟨x, hxC, y, hyD, e, heE, hxye⟩, hCk, hDk, hEm⟩ := hCDE
  have hCeq : C = ConjClasses.mk x := (ConjClasses.mem_carrier_iff_mk_eq.mp hxC).symm
  have hEeq : E = ConjClasses.mk e := (ConjClasses.mem_carrier_iff_mk_eq.mp heE).symm
  have hxk : x ^ k = 1 := (hCk hxC).1
  have hyk : y ^ k = 1 := (hDk hyD).1
  have hem : e ^ m = 1 := (hEm heE).1
  refine ⟨x, y, e⁻¹, eq_inv_of_mul_eq_one_left hxye, hxk, hyk, by rw [inv_pow, hem, inv_one], ?_⟩
  rintro ⟨x', x'', z', hmul, hcx', hcx'', hcz'⟩
  have hneg_pow : x ^ ((-r : (ZMod N)ˣ) : ZMod N).val = (x ^ (r : ZMod N).val)⁻¹ := by
    rw [pow_zmod_val_eq_of_pow_eq_one (Nat.dvd_lcm_left k m) hN hxk
      (z := -((r : ZMod N).val : ℤ))
      (by push_cast; rw [ZMod.natCast_zmod_val]),
      zpow_neg, zpow_natCast]
  have hx'_mem : x' ∈ (conjClassPowUnit C (-r)).carrier := by
    rw [hCeq, conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
      ConjClasses.mk_eq_mk_iff_isConj, hneg_pow]
    exact hcx'.symm
  have hx''_mem : x'' ∈ (conjClassPowUnit C r).carrier := by
    rw [hCeq, conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact hcx''.symm
  have hz'_mem : (z')⁻¹ ∈ (conjClassPowUnit E r).carrier := by
    rw [hEeq, conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
      ConjClasses.mk_eq_mk_iff_isConj]
    rw [inv_pow] at hcz'
    obtain ⟨g, hg⟩ := isConj_iff.mp hcz'
    exact (isConj_iff.mpr ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩).symm
  exact hnot ⟨⟨x', hx'_mem, x'', hx''_mem, (z')⁻¹, hz'_mem, by rw [← hmul, mul_inv_cancel]⟩,
    conjClassPowUnit_carrier_subset_torsionSubsetNonOne (Nat.dvd_lcm_left k m) hCk (-r),
    conjClassPowUnit_carrier_subset_torsionSubsetNonOne (Nat.dvd_lcm_left k m) hCk r,
    conjClassPowUnit_carrier_subset_torsionSubsetNonOne (Nat.dvd_lcm_right k m) hEm r⟩

/-- If `2 ≤ k`, `2 ≤ m`, and `(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`, then no unit
`r : (ZMod (Nat.lcm k m))ˣ` lies in `hemiBurnsideMultipliers PSL(2, ℝ) k m`. -/
theorem not_mem_hemiBurnsideMultipliers_psl2r {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1)
    (r : (ZMod (Nat.lcm k m))ˣ) :
    r ∉ hemiBurnsideMultipliers PSL(2, ℝ) k m := by
  let N := Nat.lcm k m
  have hN : N ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have : NeZero N := ⟨hN⟩
  intro hr
  let a : AddCircle (1 : ℚ) := (((1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ))
  let c : AddCircle (1 : ℚ) := (((1 : ℚ) / m : ℚ) : AddCircle (1 : ℚ))
  have ha_mem : a ∈ circleTorsionSubgroup k := div_nat_mem_circleTorsionSubgroup 1 k
  have hc_mem : c ∈ circleTorsionSubgroup m := div_nat_mem_circleTorsionSubgroup 1 m
  have ha_ne : a ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mpr
    ((ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < k)).mpr (by omega))
  have hc_ne : c ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mpr
    ((ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < m)).mpr (by omega))
  have haac : (pslRotClass (ratCircleToRealCircle a), pslRotClass (ratCircleToRealCircle a),
      pslRotClass (ratCircleToRealCircle c)) ∈ burnsideClassTriples PSL(2, ℝ) k k m := by
    rw [mem_burnsideClassTriples_psl2r_iff]
    refine ⟨⟨ha_mem, ha_mem, hc_mem⟩, ?_⟩
    have hsum1 : (1 : ℚ) / k + (1 : ℚ) / k + (1 : ℚ) / m ≤ 1 := by
      linarith [show (2 : ℚ) / k = 1 / k + 1 / k by ring]
    have hico_one : ∀ d : ℕ, 1 < d →
        (AddCircle.equivIco (1 : ℝ) 0
          (ratCircleToRealCircle (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) : ℝ) = (1 : ℝ) / d :=
      fun d hd ↦ by simpa using equivIco_ratCircleToRealCircle_div_nat (c := 1) (m := d) hd
    rcases lt_or_eq_of_le hsum1 with hlt | heq
    · left
      rw [Set.mem_preimage, ratTorusTorsionToReal_apply, Set.mem_union]
      dsimp only [a, c]
      left
      rw [mem_openSimplexTorus_iff, hico_one k (by omega), hico_one m (by omega)]
      have hltR := (Rat.cast_lt (K := ℝ)).mpr hlt
      push_cast at hltR
      exact ⟨mt ratCircleToRealCircle_eq_zero_iff.mp ha_ne,
        mt ratCircleToRealCircle_eq_zero_iff.mp ha_ne,
        mt ratCircleToRealCircle_eq_zero_iff.mp hc_ne, hltR⟩
    · right
      rw [mem_zeroSumNonzeroTriples_iff]
      refine ⟨ha_ne, ha_ne, hc_ne, ?_⟩
      dsimp only [a, c]
      rw [← AddCircle.coe_add, ← AddCircle.coe_add, heq]
      simp
  have himg := mem_hemiBurnsideMultipliers_iff.mp hr _ _ _ haac
  have hneg_class : conjClassPowUnit (pslRotClass (ratCircleToRealCircle a)) (-r) =
      pslRotClass (ratCircleToRealCircle (-((r : ZMod N).val • a))) := by
    rw [conjClassPowUnit_pslRotClass, unit_val_nsmul_neg_eq (Nat.dvd_lcm_left k m) hN r ha_mem]
  rw [hneg_class, conjClassPowUnit_pslRotClass, conjClassPowUnit_pslRotClass,
    mem_burnsideClassTriples_psl2r_iff] at himg
  let u : AddCircle (1 : ℚ) := (r : ZMod N).val • a
  let w : AddCircle (1 : ℚ) := (r : ZMod N).val • c
  have hu_ne : u ≠ 0 :=
    mt (unit_val_nsmul_eq_zero_iff (Nat.dvd_lcm_left k m) r ha_mem).mp ha_ne
  have hw_ne : w ≠ 0 :=
    mt (unit_val_nsmul_eq_zero_iff (Nat.dvd_lcm_right k m) r hc_mem).mp hc_ne
  have hu'_ne : ratCircleToRealCircle u ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hu_ne
  have hw'_ne : ratCircleToRealCircle w ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hw_ne
  have hw_mem := equivIco_mem_Ioo_of_ne_zero hw'_ne
  have hsum_tri : (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle (-u)) : ℝ) +
      (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle u) : ℝ) +
      (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle w) : ℝ) =
      1 + (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle w) : ℝ) := by
    rw [map_neg, equivIco_neg_real hu'_ne]
    ring
  rcases himg.2 with (hS | hnegS) | hT
  · rw [ratTorusTorsionToReal_apply] at hS
    dsimp only at hS
    obtain ⟨_, _, _, hlt⟩ := mem_openSimplexTorus_iff.mp hS
    linarith [hw_mem.1]
  · rw [ratTorusTorsionToReal_apply] at hnegS
    dsimp only at hnegS
    obtain ⟨_, _, _, hgt⟩ := mem_neg_openSimplexTorus_iff.mp hnegS
    linarith [hw_mem.2]
  · obtain ⟨_, _, _, hzero⟩ := mem_zeroSumNonzeroTriples_iff.mp hT
    dsimp only at hzero
    have hzero' : ratCircleToRealCircle (-u) + ratCircleToRealCircle u +
        ratCircleToRealCircle w = 0 := by rw [← map_add, ← map_add, hzero, map_zero]
    rcases (sum_equivIco_eq_one_or_two_iff (by simpa using hu'_ne) hu'_ne hw'_ne).mpr hzero' with
      h1 | h2 <;> linarith [hw_mem.1, hw_mem.2]

/-- `PSL(2, ℝ)` is not `(k, k, m, r)`-hemi-Burnside whenever `2 ≤ k`, `2 ≤ m`, and
`(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`. -/
theorem exists_mul_eq_not_hemiBurnside_psl2r {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1)
    (r : (ZMod (Nat.lcm k m))ˣ) :
    ∃ x y z : PSL(2, ℝ), x * y = z ∧ x ^ k = 1 ∧ y ^ k = 1 ∧ z ^ m = 1 ∧
      ¬ ∃ x' x'' z' : PSL(2, ℝ), x' * x'' = z' ∧
        IsConj x' (x ^ (r : ZMod (Nat.lcm k m)).val)⁻¹ ∧
        IsConj x'' (x ^ (r : ZMod (Nat.lcm k m)).val) ∧
        IsConj z' (z ^ (r : ZMod (Nat.lcm k m)).val) :=
  exists_mul_eq_not_conj_of_not_mem_hemiBurnsideMultipliers (by omega) (by omega)
    (not_mem_hemiBurnsideMultipliers_psl2r hk hm hsum r)

/-- `PSL(2, ℝ)` is Honda (`\label{Proposition: PSL2R Honda and quasi-Honda}`). -/
theorem isHonda_psl2r : IsHonda PSL(2, ℝ) := fun r _ _ z _ _ ↦
  exists_commutatorElement_eq (z ^ r)

/-- `PSL(2, ℝ)` is quasi-Honda (`\label{Proposition: PSL2R Honda and quasi-Honda}`). -/
theorem isQuasiHonda_psl2r : IsQuasiHonda PSL(2, ℝ) := by
  intro r x u z hxz hx hz
  by_cases hord : orderOf x = 0 ∨ orderOf z = 0
  · obtain ⟨w, hw⟩ := exists_commutatorElement_eq_of_orderOf_eq_zero hord hxz hx hz
    exact ⟨w, hw ▸ IsConj.refl _⟩
  push Not at hord
  rcases hord with ⟨hox, hoz⟩
  by_cases hz1 : z = 1
  · subst hz1
    exact ⟨1, by simp⟩
  have hx1 : x ≠ 1 := fun h ↦ hz1 (by simp [← hxz, h])
  have hxfin : IsOfFinOrder x := orderOf_pos_iff.mp (Nat.pos_of_ne_zero hox)
  have hzfin : IsOfFinOrder z := orderOf_pos_iff.mp (Nat.pos_of_ne_zero hoz)
  let Cx : {C : ConjClasses PSL(2, ℝ) // ∃ g ∈ C.carrier, IsOfFinOrder g} :=
    ⟨ConjClasses.mk x, x, ConjClasses.mem_carrier_mk, hxfin⟩
  let Cz : {C : ConjClasses PSL(2, ℝ) // ∃ g ∈ C.carrier, IsOfFinOrder g} :=
    ⟨ConjClasses.mk z, z, ConjClasses.mem_carrier_mk, hzfin⟩
  let a : AddCircle (1 : ℚ) := pslRotClassRatEquiv.symm Cx
  let c : AddCircle (1 : ℚ) := pslRotClassRatEquiv.symm Cz
  have ha_eq : pslRotClass (ratCircleToRealCircle a) = ConjClasses.mk x :=
    pslRotClassRatEquiv_symm_apply_eq Cx
  have hc_eq : pslRotClass (ratCircleToRealCircle c) = ConjClasses.mk z :=
    pslRotClassRatEquiv_symm_apply_eq Cz
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero, pslRotClass_zero, ConjClasses.one_eq_mk_one,
      ConjClasses.mk_eq_mk_iff_isConj] at ha_eq
    exact hx1 (isConj_one_right.mp ha_eq)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, pslRotClass_zero, ConjClasses.one_eq_mk_one,
      ConjClasses.mk_eq_mk_iff_isConj] at hc_eq
    exact hz1 (isConj_one_right.mp hc_eq)
  have ha'_ne : ratCircleToRealCircle a ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp ha_ne
  have hc'_ne : ratCircleToRealCircle c ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hc_ne
  have hx_mem : x ∈ (pslRotClass (ratCircleToRealCircle a)).carrier := by
    rw [ha_eq]; exact ConjClasses.mem_carrier_mk
  have hy_mem : u * x⁻¹ * u⁻¹ ∈ (pslRotClass (ratCircleToRealCircle (-a))).carrier := by
    rw [map_neg, pslRotClass_def, pslRot_neg, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj]
    rw [pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj] at ha_eq
    have hconj_ux : IsConj (u * x⁻¹ * u⁻¹) x⁻¹ :=
      isConj_iff.mpr ⟨u⁻¹, by simp [mul_assoc]⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp ha_eq.symm
    exact hconj_ux.trans (isConj_iff.mpr ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩)
  have hz_mem : z⁻¹ ∈ (pslRotClass (ratCircleToRealCircle (-c))).carrier := by
    rw [map_neg, pslRotClass_def, pslRot_neg, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj]
    rw [pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj] at hc_eq
    obtain ⟨g, hg⟩ := isConj_iff.mp hc_eq.symm
    exact isConj_iff.mpr ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩
  have hprod : x * (u * x⁻¹ * u⁻¹) * z⁻¹ = 1 := by
    rw [← hxz, commutatorElement_def]; group
  have hnot := (one_mem_prod_pslRotClass_iff ha'_ne (by simpa using ha'_ne)
    (by simpa using hc'_ne)).mp ⟨x, hx_mem, u * x⁻¹ * u⁻¹, hy_mem, z⁻¹, hz_mem, hprod⟩
  simp only [map_neg, equivIco_neg_real ha'_ne, equivIco_neg_real hc'_ne] at hnot
  have hc_mem := equivIco_mem_Ioo_of_ne_zero hc'_ne
  exfalso
  apply hnot
  constructor <;> linarith [hc_mem.1, hc_mem.2]

end Papers.arxiv_2505_06130
