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
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2505_06130.Defs
public import Papers.arxiv_2505_06130.MultiplierSubgroups
public import Papers.arxiv_2505_06130.PSL2RConjugacy
public import Papers.arxiv_2505_06130.PSL2RElliptic

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_06130.PSL2ROrevkovThompson

/-!
# Burnside Multipliers of `PSL(2, ℝ)`

This module formalizes the Section 3 Burnside-multiplier computation (`main.tex` lines 313–469)
of Daan Heus, *"Powers of commutators in infinite groups"* (`arXiv:2505.06130v1`), establishing
the simplex characterization `burnsideMultipliers PSL(2, ℝ) k l m = simplexMultipliers k l m` and
proving `simplexMultipliers k l m ⊆ {1, -1}` in the hyperbolic regime `max k l ≤ m` with
`(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1`.

## Main declarations

* `Papers.«arxiv-2505.06130».circleTorsionSubgroup`,
  `Papers.«arxiv-2505.06130».torusTorsionSubgroup`,
  `Papers.«arxiv-2505.06130».openSimplexTorus`,
  `Papers.«arxiv-2505.06130».ratTorusTorsionToReal`,
  `Papers.«arxiv-2505.06130».zeroSumNonzeroTriples`,
  `Papers.«arxiv-2505.06130».simplexMultipliers`: torsion subgroups `H`, open simplex `S`,
  antidiagonal `T`, and simplex multiplier set `M`.
* `Papers.«arxiv-2505.06130».circleTorsionClassEquiv`,
  `Papers.«arxiv-2505.06130».torusTorsionClassEquiv`,
  `Papers.«arxiv-2505.06130».torusTorsionClassEquiv_nsmul`: equivariant bijection between `H`
  and `(PSL(2, ℝ)[k] / ∼) × (PSL(2, ℝ)[l] / ∼) × (PSL(2, ℝ)[m] / ∼)`.
* `Papers.«arxiv-2505.06130».burnsideClassTriplesPSL2REquiv`: characterization of
  `burnsideClassTriples PSL(2, ℝ) k l m` and bijection onto `H ∩ (S ∪ -S ∪ T)`.
* `Papers.«arxiv-2505.06130».burnsideMultipliers_psl2r_eq_simplexMultipliers`,
  `Papers.«arxiv-2505.06130».card_fiber_openSimplexTorus`,
  `Papers.«arxiv-2505.06130».unitsMap_eq_one_of_mem_simplexMultipliers`,
  `Papers.«arxiv-2505.06130».unit_eq_one_of_Icc_mul_eq`,
  `Papers.«arxiv-2505.06130».simplexMultipliers_subset_pair_of_max_le`: determination of
  `simplexMultipliers k l m` in the ordered hyperbolic case `max k l ≤ m`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* `main.tex:313-317`: `circleTorsionSubgroup`, `torusTorsionSubgroup`, `openSimplexTorus`,
  `ratTorusTorsionToReal`, `simplexMultipliers`.
* `\label{Lemma: bijection H, PSLk/sim}` (`main.tex:347`): `circleTorsionClassEquiv`,
  `torusTorsionClassEquiv`, `torusTorsionClassEquiv_nsmul`.
* `\label{Lemma: BPSL2R}` (`main.tex:380`): `zeroSumNonzeroTriples`,
  `mem_burnsideClassTriples_psl2r_iff`, `burnsideClassTriplesPSL2REquiv`.
* `\label{Proposition: klmr-Burnside if and only if r in Mklm}` (`main.tex:327`):
  `burnsideMultipliers_psl2r_eq_simplexMultipliers`.
* `\label{lemma: ceiling}` (`main.tex:397`, with repaired denominator `b * m / l` in place of the
  source misprint `b * m / k`): `card_fiber_openSimplexTorus`.
* `\label{Proposition r equiv 1 mod lcm(k,m)}` (`main.tex:407`):
  `unitsMap_eq_one_of_mem_simplexMultipliers`.
* `\label{Lemma: 1<c<m-2}` (`main.tex:431`): `unit_eq_one_of_Icc_mul_eq`.
* `\label{Proposition: If r in Mklm, then r in pm 1}` (`main.tex:329`, ordered case
  `max k l ≤ m`): `simplexMultipliers_subset_pair_of_max_le`.
-/

public section

namespace Papers.arxiv_2505_06130

open scoped Pointwise MatrixGroups commutatorElement

/-! ### Torsion Subgroups, Simplex `S`, Antidiagonal `T`, and Multiplier Sets -/

/-- The `k`-torsion subgroup `{a ∈ ℚ / ℤ | k • a = 0}` of `AddCircle (1 : ℚ)`. -/
@[expose] def circleTorsionSubgroup (k : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {a : AddCircle (1 : ℚ) | k • a = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change k • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    have ha' : k • a = 0 := ha
    exact add_right_cancel (b := k • a)
      (by rw [← nsmul_add, neg_add_cancel, nsmul_zero, zero_add, ha'])

/-- Unfolding lemma for `circleTorsionSubgroup`. -/
theorem circleTorsionSubgroup_def (k : ℕ) :
    (circleTorsionSubgroup k : Set (AddCircle (1 : ℚ))) = {a : AddCircle (1 : ℚ) | k • a = 0} :=
  rfl

@[simp] theorem mem_circleTorsionSubgroup_iff {k : ℕ} {a : AddCircle (1 : ℚ)} :
    a ∈ circleTorsionSubgroup k ↔ k • a = 0 := Iff.rfl

/-- For `1 ≤ k`, `circleTorsionSubgroup k` coincides with the cyclic subgroup generated by
`1 / k`. -/
theorem circleTorsionSubgroup_eq_zmultiples {k : ℕ} (hk : 1 ≤ k) :
    circleTorsionSubgroup k = AddSubgroup.zmultiples (((k : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  ext a
  rw [mem_circleTorsionSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
  induction a using QuotientAddGroup.induction_on with | _ q =>
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff, nsmul_eq_mul]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_one] at hn
    refine ⟨n, ?_⟩
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    congr 1
    calc (n : ℚ) * (k : ℚ)⁻¹ = ((k : ℚ) * q) * (k : ℚ)⁻¹ := by rw [hn]
      _ = q * (k : ℚ) * (k : ℚ)⁻¹ := by ring
      _ = q := mul_inv_cancel_right₀ hk0 q
  · rintro ⟨n, hn⟩
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← sub_eq_zero, ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff] at hn
    obtain ⟨m, hm⟩ := hn
    rw [zsmul_one] at hm
    refine ⟨n - m * (k : ℤ), ?_⟩
    rw [zsmul_one]
    push_cast
    have hq : q = (n : ℚ) * (k : ℚ)⁻¹ - (m : ℚ) := by linarith
    rw [hq]
    field_simp

/-- Every rational fraction `n / k` lies in `circleTorsionSubgroup k`. -/
theorem div_nat_mem_circleTorsionSubgroup (n k : ℕ) :
    (((n : ℚ) / k : ℚ) : AddCircle (1 : ℚ)) ∈ circleTorsionSubgroup k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [mem_circleTorsionSubgroup_iff, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mpr ⟨n, by simp⟩

/-- Elements of `circleTorsionSubgroup k` (`1 ≤ k`) are uniquely represented by `c / k` with
`c < k`. -/
theorem mem_circleTorsionSubgroup_iff_exists_lt {k : ℕ} (hk : 1 ≤ k) (a : AddCircle (1 : ℚ)) :
    a ∈ circleTorsionSubgroup k ↔ ∃ c : ℕ, c < k ∧ (((c : ℚ) / k : ℚ) : AddCircle (1 : ℚ)) = a := by
  constructor
  · intro ha
    set q : ℚ := (AddCircle.equivIco (1 : ℚ) 0 a).1
    have hq_mem : q ∈ Set.Ico (0 : ℚ) (0 + 1) := (AddCircle.equivIco (1 : ℚ) 0 a).2
    have hq_coe : (q : AddCircle (1 : ℚ)) = a := AddCircle.coe_equivIco
    rw [mem_circleTorsionSubgroup_iff, ← hq_coe, ← AddCircle.coe_nsmul,
      AddCircle.coe_eq_zero_iff, nsmul_eq_mul] at ha
    obtain ⟨n, hn⟩ := ha
    rw [zsmul_one] at hn
    have hk0 : (0 : ℚ) < k := by positivity
    have hn_nonneg : (0 : ℤ) ≤ n := by
      exact_mod_cast (hn.symm ▸ mul_nonneg hk0.le hq_mem.1 : (0 : ℚ) ≤ (n : ℚ))
    have hn_lt : n < (k : ℤ) := by
      have hmul : (n : ℚ) < (k : ℚ) := by
        calc (n : ℚ) = (k : ℚ) * q := hn
          _ < (k : ℚ) * 1 := mul_lt_mul_of_pos_left (by linarith [hq_mem.2]) hk0
          _ = (k : ℚ) := mul_one _
      exact_mod_cast hmul
    refine ⟨n.toNat, by omega, ?_⟩
    rw [← hq_coe]
    congr 1
    rw [← Int.cast_natCast n.toNat, Int.ofNat_toNat, max_eq_left hn_nonneg,
      div_eq_iff hk0.ne', mul_comm, hn]
  · rintro ⟨c, _, rfl⟩
    exact div_nat_mem_circleTorsionSubgroup c k

private lemma div_nat_coe_inj {k c₁ c₂ : ℕ} (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (heq : (((c₁ : ℚ) / k : ℚ) : AddCircle (1 : ℚ)) = (((c₂ : ℚ) / k : ℚ) : AddCircle (1 : ℚ))) :
    c₁ = c₂ := by
  have hk0 : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  have h1 : (c₁ : ℚ) / k ∈ Set.Ico (0 : ℚ) (0 + 1) :=
    ⟨div_nonneg (Nat.cast_nonneg c₁) hk0.le, by rw [zero_add, div_lt_one hk0]; exact_mod_cast hc₁⟩
  have h2 : (c₂ : ℚ) / k ∈ Set.Ico (0 : ℚ) (0 + 1) :=
    ⟨div_nonneg (Nat.cast_nonneg c₂) hk0.le, by rw [zero_add, div_lt_one hk0]; exact_mod_cast hc₂⟩
  have hval := congrArg (fun x : AddCircle (1 : ℚ) ↦ (AddCircle.equivIco (1 : ℚ) 0 x).1) heq
  rw [AddCircle.equivIco_coe_eq h1, AddCircle.equivIco_coe_eq h2] at hval
  exact_mod_cast (div_left_inj₀ hk0.ne').mp hval

/-- The product subgroup `H = (1/k ℤ / ℤ) × (1/l ℤ / ℤ) × (1/m ℤ / ℤ)` inside `(ℚ / ℤ)³`. -/
@[expose] def torusTorsionSubgroup (k l m : ℕ) :
    AddSubgroup (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) :=
  (circleTorsionSubgroup k).prod ((circleTorsionSubgroup l).prod (circleTorsionSubgroup m))

@[simp] theorem mem_torusTorsionSubgroup_iff {k l m : ℕ}
    {p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)} :
    p ∈ torusTorsionSubgroup k l m ↔ k • p.1 = 0 ∧ l • p.2.1 = 0 ∧ m • p.2.2 = 0 :=
  Iff.rfl

/-- The open simplex `S = {(x, y, z) ∈ ℝ³ | 0 < x, 0 < y, 0 < z, x + y + z < 1}` projected to
`(ℝ / ℤ)³`. -/
@[expose] def openSimplexTorus :
    Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  (fun p : ℝ × ℝ × ℝ ↦
    ((p.1 : AddCircle (1 : ℝ)), (p.2.1 : AddCircle (1 : ℝ)), (p.2.2 : AddCircle (1 : ℝ)))) ''
    {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}

/-- Canonical coordinatewise embedding `(ℚ / ℤ)³ →+ (ℝ / ℤ)³`. -/
@[expose] noncomputable def ratTorusTorsionToReal :
    (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) →+
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  ratCircleToRealCircle.prodMap (ratCircleToRealCircle.prodMap ratCircleToRealCircle)

@[simp, grind =] theorem ratTorusTorsionToReal_apply
    (p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) :
    ratTorusTorsionToReal p =
      (ratCircleToRealCircle p.1, ratCircleToRealCircle p.2.1, ratCircleToRealCircle p.2.2) :=
  rfl

theorem ratTorusTorsionToReal_injective : Function.Injective ratTorusTorsionToReal := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2', h3'⟩ := Prod.mk.inj h2
  exact Prod.ext (ratCircleToRealCircle_injective h1)
    (Prod.ext (ratCircleToRealCircle_injective h2') (ratCircleToRealCircle_injective h3'))

/-- The antidiagonal subset `T = {(a, b, c) ∈ ((ℚ / ℤ) \ {0})³ | a + b + c = 0}`. -/
@[expose] def zeroSumNonzeroTriples :
    Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) :=
  {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 = 0}

/-- Unfolding lemma for `zeroSumNonzeroTriples`. -/
theorem zeroSumNonzeroTriples_def :
    zeroSumNonzeroTriples = {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 = 0} :=
  rfl

@[simp] theorem mem_zeroSumNonzeroTriples_iff
    {p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)} :
    p ∈ zeroSumNonzeroTriples ↔ p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 = 0 :=
  Iff.rfl

/-- The simplex multiplier set `M` of units `r ∈ (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ` preserving
`H ∩ (S ∪ -S)`. -/
@[expose] def simplexMultipliers (k l m : ℕ) : Set (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ :=
  {r | ((fun p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ) ↦
      (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p) ''
      ((torusTorsionSubgroup k l m :
          Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
        (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus)))) =
    ((torusTorsionSubgroup k l m :
        Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
      (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus)))}

/-! ### Simplex Representatives and Equivariant Bijections in `PSL(2, ℝ)` -/

/-- For a nonzero element `a : AddCircle (1 : ℝ)`, the `[0, 1)` representative of `-a` equals
`1` minus the `[0, 1)` representative of `a`. -/
theorem equivIco_neg_real {a : AddCircle (1 : ℝ)} (ha : a ≠ 0) :
    (AddCircle.equivIco (1 : ℝ) 0 (-a) : ℝ) = 1 - (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) := by
  have hmem := equivIco_mem_Ioo_of_ne_zero ha
  set α : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).1
  have h1α : 1 - α ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hcoe : ((1 - α : ℝ) : AddCircle (1 : ℝ)) = -a := by
    have ha_coe : (α : AddCircle (1 : ℝ)) = a := AddCircle.coe_equivIco
    rw [show (1 - α : ℝ) = -α + 1 by ring, AddCircle.coe_add_period, AddCircle.coe_neg, ha_coe]
  rw [← hcoe]
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq h1α)

/-- Characterization of membership in `openSimplexTorus`. -/
theorem mem_openSimplexTorus_iff {a b c : AddCircle (1 : ℝ)} :
    (a, b, c) ∈ openSimplexTorus ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
        (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) + (AddCircle.equivIco (1 : ℝ) 0 b : ℝ) +
          (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) < 1 := by
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨hx, hy, hz, hsum⟩, hp⟩
    obtain ⟨rfl, hp2⟩ := Prod.mk.inj hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2
    have hxIco : x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hx.le, by linarith⟩
    have hyIco : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy.le, by linarith⟩
    have hzIco : z ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hz.le, by linarith⟩
    have hα : (AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) : ℝ) = x :=
      congrArg Subtype.val (AddCircle.equivIco_coe_eq hxIco)
    have hβ : (AddCircle.equivIco (1 : ℝ) 0 (y : AddCircle (1 : ℝ)) : ℝ) = y :=
      congrArg Subtype.val (AddCircle.equivIco_coe_eq hyIco)
    have hγ : (AddCircle.equivIco (1 : ℝ) 0 (z : AddCircle (1 : ℝ)) : ℝ) = z :=
      congrArg Subtype.val (AddCircle.equivIco_coe_eq hzIco)
    have h0_ico : (AddCircle.equivIco (1 : ℝ) 0 (0 : AddCircle (1 : ℝ)) : ℝ) = 0 := by
      rw [← AddCircle.coe_zero, AddCircle.equivIco_coe_eq ⟨le_rfl, by norm_num⟩]
    rw [hα, hβ, hγ]
    refine ⟨?_, ?_, ?_, hsum⟩
    · intro h0; rw [h0, h0_ico] at hα; linarith
    · intro h0; rw [h0, h0_ico] at hβ; linarith
    · intro h0; rw [h0, h0_ico] at hγ; linarith
  · rintro ⟨ha, hb, hc, hsum⟩
    refine ⟨((AddCircle.equivIco (1 : ℝ) 0 a : ℝ), (AddCircle.equivIco (1 : ℝ) 0 b : ℝ),
        (AddCircle.equivIco (1 : ℝ) 0 c : ℝ)),
      ⟨(equivIco_mem_Ioo_of_ne_zero ha).1, (equivIco_mem_Ioo_of_ne_zero hb).1,
        (equivIco_mem_Ioo_of_ne_zero hc).1, hsum⟩, ?_⟩
    simp [AddCircle.coe_equivIco]

/-- Characterization of membership in `-openSimplexTorus`. -/
theorem mem_neg_openSimplexTorus_iff {a b c : AddCircle (1 : ℝ)} :
    (a, b, c) ∈ -openSimplexTorus ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
        2 < (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) + (AddCircle.equivIco (1 : ℝ) 0 b : ℝ) +
          (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) := by
  change (-a, -b, -c) ∈ openSimplexTorus ↔ _
  rw [mem_openSimplexTorus_iff]
  simp only [ne_eq, neg_eq_zero]
  constructor
  · rintro ⟨ha, hb, hc, hsum⟩
    rw [equivIco_neg_real ha, equivIco_neg_real hb, equivIco_neg_real hc] at hsum
    exact ⟨ha, hb, hc, by linarith⟩
  · rintro ⟨ha, hb, hc, hsum⟩
    refine ⟨ha, hb, hc, ?_⟩
    rw [equivIco_neg_real ha, equivIco_neg_real hb, equivIco_neg_real hc]
    linarith

/-- For three nonzero elements `a, b, c : AddCircle (1 : ℝ)`, `a + b + c = 0` holds if and only if
the sum of their `[0, 1)` representatives is `1` or `2`. -/
theorem sum_equivIco_eq_one_or_two_iff {a b c : AddCircle (1 : ℝ)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((AddCircle.equivIco (1 : ℝ) 0 a : ℝ) + (AddCircle.equivIco (1 : ℝ) 0 b : ℝ) +
        (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) = 1 ∨
      (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) + (AddCircle.equivIco (1 : ℝ) 0 b : ℝ) +
        (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) = 2) ↔ a + b + c = 0 := by
  have ha_mem := equivIco_mem_Ioo_of_ne_zero ha
  have hb_mem := equivIco_mem_Ioo_of_ne_zero hb
  have hc_mem := equivIco_mem_Ioo_of_ne_zero hc
  set α : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).1
  set β : ℝ := (AddCircle.equivIco (1 : ℝ) 0 b).1
  set γ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 c).1
  have hcoe : ((α + β + γ : ℝ) : AddCircle (1 : ℝ)) = a + b + c := by
    simp [α, β, γ, AddCircle.coe_equivIco]
  rw [← hcoe, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro (h1 | h2)
    · exact ⟨1, by rw [zsmul_one, Int.cast_one, h1]⟩
    · exact ⟨2, by rw [zsmul_one, Int.cast_ofNat, h2]⟩
  · rintro ⟨n, hn⟩
    rw [zsmul_one] at hn
    have hgt0 : (0 : ℤ) < n := by
      exact_mod_cast (hn.symm ▸ by linarith [ha_mem.1, hb_mem.1, hc_mem.1] : (0 : ℝ) < (n : ℝ))
    have hlt3 : n < (3 : ℤ) := by
      exact_mod_cast (hn.symm ▸ by linarith [ha_mem.2, hb_mem.2, hc_mem.2] : (n : ℝ) < (3 : ℝ))
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · exact Or.inl (by simpa using hn.symm)
    · exact Or.inr (by simpa using hn.symm)

/-- Bijection between `circleTorsionSubgroup k` (`1 ≤ k`) and conjugacy classes in `PSL(2, ℝ)`
contained in `torsionSubset PSL(2, ℝ) k`. -/
noncomputable def circleTorsionClassEquiv {k : ℕ} (hk : 1 ≤ k) :
    circleTorsionSubgroup k ≃
      {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) k} :=
  Equiv.ofBijective
    (fun a ↦ ⟨pslRotClass (ratCircleToRealCircle a.1), fun g hg ↦ by
      rw [mem_torsionSubset_iff, ← zpow_natCast]
      have ha' : (k : ℤ) • a.1 = 0 := by rw [natCast_zsmul]; exact a.2
      exact (zsmul_eq_zero_iff_forall_zpow_eq_one.mp ha') g hg⟩)
    ⟨fun a b h ↦ Subtype.ext <| ratCircleToRealCircle_injective <|
        pslRotClass_eq_iff.mp (congrArg Subtype.val h),
     fun ⟨C, hCk⟩ ↦ by
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
      have hgk : g ^ k = 1 := hCk ConjClasses.mem_carrier_mk
      have hgfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hgk⟩
      obtain ⟨a, ha, _⟩ := existsUnique_pslRotClass_eq_of_isOfFinOrder hgfin
      have hak : a ∈ circleTorsionSubgroup k := by
        rw [mem_circleTorsionSubgroup_iff]
        have ha' : (k : ℤ) • a = 0 :=
          zsmul_eq_zero_iff_forall_zpow_eq_one.mpr fun x hx ↦ by
            rw [ha] at hx; rw [zpow_natCast]; exact hCk hx
        rwa [natCast_zsmul] at ha'
      exact ⟨⟨a, hak⟩, Subtype.ext ha⟩⟩

/-- Equivariant bijection between `torusTorsionSubgroup k l m` (`1 ≤ k, l, m`) and triples of
torsion conjugacy classes in `PSL(2, ℝ)[k] × PSL(2, ℝ)[l] × PSL(2, ℝ)[m]`. -/
noncomputable def torusTorsionClassEquiv {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    torusTorsionSubgroup k l m ≃
      {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) k} ×
      {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) l} ×
      {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) m} :=
  (Equiv.subtypeProdEquivProd).trans
    ((circleTorsionClassEquiv hk).prodCongr
      ((Equiv.subtypeProdEquivProd).trans
        ((circleTorsionClassEquiv hl).prodCongr (circleTorsionClassEquiv hm))))

/-- Powering `pslRotClass (ratCircleToRealCircle a)` by a unit `r : (ZMod N)ˣ` scales `a` by
`(r : ZMod N).val`. -/
theorem conjClassPowUnit_pslRotClass (a : AddCircle (1 : ℚ)) {N : ℕ} (r : (ZMod N)ˣ) :
    conjClassPowUnit (pslRotClass (ratCircleToRealCircle a)) r =
      pslRotClass (ratCircleToRealCircle ((r : ZMod N).val • a)) := by
  rw [pslRotClass_def, conjClassPowUnit_mk, ← pslRot_nsmul, ← map_nsmul, pslRotClass_def]

/-- `torusTorsionClassEquiv` intertwines `(r : ZMod N).val • ·` with `conjClassPowUnit · r`. -/
theorem torusTorsionClassEquiv_nsmul {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (p : torusTorsionSubgroup k l m) (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) :
    let n := (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val
    let e := torusTorsionClassEquiv hk hl hm
    (conjClassPowUnit (e p).1.1 r, conjClassPowUnit (e p).2.1.1 r,
        conjClassPowUnit (e p).2.2.1 r) =
      ((e ⟨n • p.1, (torusTorsionSubgroup k l m).nsmul_mem p.2 n⟩).1.1,
        (e ⟨n • p.1, (torusTorsionSubgroup k l m).nsmul_mem p.2 n⟩).2.1.1,
        (e ⟨n • p.1, (torusTorsionSubgroup k l m).nsmul_mem p.2 n⟩).2.2.1) := by
  dsimp only [torusTorsionClassEquiv, circleTorsionClassEquiv, Equiv.subtypeProdEquivProd,
    Equiv.coe_trans, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply]
  exact Prod.ext (conjClassPowUnit_pslRotClass p.1.1 r)
    (Prod.ext (conjClassPowUnit_pslRotClass p.1.2.1 r)
      (conjClassPowUnit_pslRotClass p.1.2.2 r))

private lemma pslRotClass_carrier_subset_torsionSubsetNonOne_iff {k : ℕ} (a : AddCircle (1 : ℚ)) :
    (pslRotClass (ratCircleToRealCircle a)).carrier ⊆ torsionSubsetNonOne PSL(2, ℝ) k ↔
      k • a = 0 ∧ a ≠ 0 := by
  constructor
  · intro hsub
    have hmem : pslRot (ratCircleToRealCircle a) ∈
        (pslRotClass (ratCircleToRealCircle a)).carrier := by
      rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk
    obtain ⟨hk, hne⟩ := mem_torsionSubsetNonOne_iff.mp (hsub hmem)
    rw [← pslRot_nsmul, ← map_nsmul, pslRot_eq_one_iff, ratCircleToRealCircle_eq_zero_iff] at hk
    rw [ne_eq, pslRot_eq_one_iff, ratCircleToRealCircle_eq_zero_iff] at hne
    exact ⟨hk, hne⟩
  · rintro ⟨hk, hne⟩ g hg
    rw [mem_torsionSubsetNonOne_iff]
    refine ⟨?_, ?_⟩
    · rw [← zpow_natCast]
      exact (zsmul_eq_zero_iff_forall_zpow_eq_one.mp (by exact_mod_cast hk : (k : ℤ) • a = 0)) g hg
    · rintro rfl
      rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_one_right, pslRot_eq_one_iff, ratCircleToRealCircle_eq_zero_iff] at hg
      exact hne hg

/-- Characterization of `(C_a, C_b, C_c) ∈ burnsideClassTriples PSL(2, ℝ) k l m` via
`H ∩ (S ∪ -S ∪ T)`. -/
theorem mem_burnsideClassTriples_psl2r_iff {k l m : ℕ} (a b c : AddCircle (1 : ℚ)) :
    (pslRotClass (ratCircleToRealCircle a), pslRotClass (ratCircleToRealCircle b),
        pslRotClass (ratCircleToRealCircle c)) ∈ burnsideClassTriples PSL(2, ℝ) k l m ↔
      (a, b, c) ∈
        (torusTorsionSubgroup k l m :
            Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
          (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus) ∪
            zeroSumNonzeroTriples) := by
  rw [mem_burnsideClassTriples_iff, pslRotClass_carrier_subset_torsionSubsetNonOne_iff,
    pslRotClass_carrier_subset_torsionSubsetNonOne_iff,
    pslRotClass_carrier_subset_torsionSubsetNonOne_iff]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_torusTorsionSubgroup_iff, Set.mem_union,
    Set.mem_preimage, ratTorusTorsionToReal_apply, mem_zeroSumNonzeroTriples_iff]
  constructor
  · rintro ⟨hprod, ⟨hk, ha⟩, ⟨hl, hb⟩, ⟨hm, hc⟩⟩
    refine ⟨⟨hk, hl, hm⟩, ?_⟩
    have ha' : ratCircleToRealCircle a ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp ha
    have hb' : ratCircleToRealCircle b ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hb
    have hc' : ratCircleToRealCircle c ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hc
    have hnot := (one_mem_prod_pslRotClass_iff ha' hb' hc').mp hprod
    set s : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle a) : ℝ) +
      (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle b) : ℝ) +
      (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle c) : ℝ)
    rcases lt_trichotomy s 1 with hlt1 | heq1 | hgt1
    · exact Or.inl (Or.inl (mem_openSimplexTorus_iff.mpr ⟨ha', hb', hc', hlt1⟩))
    · refine Or.inr ⟨ha, hb, hc, ratCircleToRealCircle_injective ?_⟩
      rw [map_add, map_add, map_zero]
      exact (sum_equivIco_eq_one_or_two_iff ha' hb' hc').mp (Or.inl heq1)
    · have hge2 : 2 ≤ s := by
        by_contra hlt2
        exact hnot ⟨hgt1, not_le.mp hlt2⟩
      rcases eq_or_lt_of_le hge2 with heq2 | hgt2
      · refine Or.inr ⟨ha, hb, hc, ratCircleToRealCircle_injective ?_⟩
        rw [map_add, map_add, map_zero]
        exact (sum_equivIco_eq_one_or_two_iff ha' hb' hc').mp (Or.inr heq2.symm)
      · exact Or.inl (Or.inr (mem_neg_openSimplexTorus_iff.mpr ⟨ha', hb', hc', hgt2⟩))
  · rintro ⟨⟨hk, hl, hm⟩, hS | hT⟩
    · rcases hS with hS | hnegS
      · obtain ⟨ha', hb', hc', hsum⟩ := mem_openSimplexTorus_iff.mp hS
        have ha : a ≠ 0 := mt (fun h ↦ by simp [h]) ha'
        have hb : b ≠ 0 := mt (fun h ↦ by simp [h]) hb'
        have hc : c ≠ 0 := mt (fun h ↦ by simp [h]) hc'
        refine ⟨(one_mem_prod_pslRotClass_iff ha' hb' hc').mpr fun ⟨h1, _⟩ ↦ by linarith,
          ⟨hk, ha⟩, ⟨hl, hb⟩, ⟨hm, hc⟩⟩
      · obtain ⟨ha', hb', hc', hsum⟩ := mem_neg_openSimplexTorus_iff.mp hnegS
        have ha : a ≠ 0 := mt (fun h ↦ by simp [h]) ha'
        have hb : b ≠ 0 := mt (fun h ↦ by simp [h]) hb'
        have hc : c ≠ 0 := mt (fun h ↦ by simp [h]) hc'
        refine ⟨(one_mem_prod_pslRotClass_iff ha' hb' hc').mpr fun ⟨_, h2⟩ ↦ by linarith,
          ⟨hk, ha⟩, ⟨hl, hb⟩, ⟨hm, hc⟩⟩
    · obtain ⟨ha, hb, hc, habc⟩ := hT
      have ha' : ratCircleToRealCircle a ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp ha
      have hb' : ratCircleToRealCircle b ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hb
      have hc' : ratCircleToRealCircle c ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hc
      have habc' : ratCircleToRealCircle a + ratCircleToRealCircle b +
          ratCircleToRealCircle c = 0 := by rw [← map_add, ← map_add, habc, map_zero]
      rcases (sum_equivIco_eq_one_or_two_iff ha' hb' hc').mpr habc' with h1 | h2
      · refine ⟨(one_mem_prod_pslRotClass_iff ha' hb' hc').mpr fun ⟨hlo, _⟩ ↦ by linarith,
          ⟨hk, ha⟩, ⟨hl, hb⟩, ⟨hm, hc⟩⟩
      · refine ⟨(one_mem_prod_pslRotClass_iff ha' hb' hc').mpr fun ⟨_, hhi⟩ ↦ by linarith,
          ⟨hk, ha⟩, ⟨hl, hb⟩, ⟨hm, hc⟩⟩

/-- Bijection between `burnsideClassTriples PSL(2, ℝ) k l m` (`1 ≤ k, l, m`) and
`H ∩ (S ∪ -S ∪ T)`. -/
noncomputable def burnsideClassTriplesPSL2REquiv {k l m : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    burnsideClassTriples PSL(2, ℝ) k l m ≃
      ↥((torusTorsionSubgroup k l m :
          Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
        (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus) ∪
          zeroSumNonzeroTriples)) :=
  Equiv.ofBijective
    (fun t ↦ ⟨((torusTorsionClassEquiv hk hl hm).symm
        (⟨t.1.1, fun g hg ↦ (t.2.2.1 hg).1⟩, ⟨t.1.2.1, fun g hg ↦ (t.2.2.2.1 hg).1⟩,
          ⟨t.1.2.2, fun g hg ↦ (t.2.2.2.2 hg).1⟩)).1, by
      set e := torusTorsionClassEquiv hk hl hm
      let x : {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) k} ×
          {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) l} ×
          {C : ConjClasses PSL(2, ℝ) // C.carrier ⊆ torsionSubset PSL(2, ℝ) m} :=
        (⟨t.1.1, fun g hg ↦ (t.2.2.1 hg).1⟩, ⟨t.1.2.1, fun g hg ↦ (t.2.2.2.1 hg).1⟩,
          ⟨t.1.2.2, fun g hg ↦ (t.2.2.2.2 hg).1⟩)
      have hx_apply := e.apply_symm_apply x
      have hc1 : pslRotClass (ratCircleToRealCircle (e.symm x).1.1) = t.1.1 :=
        congrArg Subtype.val (congrArg Prod.fst hx_apply)
      have hc2 : pslRotClass (ratCircleToRealCircle (e.symm x).1.2.1) = t.1.2.1 :=
        congrArg Subtype.val (congrArg (fun u ↦ u.2.1) hx_apply)
      have hc3 : pslRotClass (ratCircleToRealCircle (e.symm x).1.2.2) = t.1.2.2 :=
        congrArg Subtype.val (congrArg (fun u ↦ u.2.2) hx_apply)
      rw [← mem_burnsideClassTriples_psl2r_iff, hc1, hc2, hc3]
      exact t.2⟩)
    ⟨fun t₁ t₂ h ↦ by
      dsimp only at h
      have heq := congrArg (torusTorsionClassEquiv hk hl hm) (Subtype.ext (Subtype.mk.inj h))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at heq
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (congrArg Prod.fst heq))
        (Prod.ext (congrArg Subtype.val (congrArg (fun u ↦ u.2.1) heq))
          (congrArg Subtype.val (congrArg (fun u ↦ u.2.2) heq)))),
     fun ⟨p, hp⟩ ↦ by
      have ht : (pslRotClass (ratCircleToRealCircle p.1), pslRotClass (ratCircleToRealCircle p.2.1),
          pslRotClass (ratCircleToRealCircle p.2.2)) ∈ burnsideClassTriples PSL(2, ℝ) k l m :=
        (mem_burnsideClassTriples_psl2r_iff p.1 p.2.1 p.2.2).mpr hp
      refine ⟨⟨_, ht⟩, Subtype.ext ?_⟩
      set e := torusTorsionClassEquiv hk hl hm
      have h1 : (⟨pslRotClass (ratCircleToRealCircle p.1), fun g hg ↦ (ht.2.1 hg).1⟩,
          ⟨pslRotClass (ratCircleToRealCircle p.2.1), fun g hg ↦ (ht.2.2.1 hg).1⟩,
          ⟨pslRotClass (ratCircleToRealCircle p.2.2), fun g hg ↦ (ht.2.2.2 hg).1⟩) =
          e ⟨p, hp.1⟩ := rfl
      change (e.symm _).1 = p
      rw [h1, e.symm_apply_apply]⟩

/-- Evaluation of `burnsideClassTriplesPSL2REquiv` on a triple of conjugacy classes. -/
theorem burnsideClassTriplesPSL2REquiv_apply {k l m : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (t : burnsideClassTriples PSL(2, ℝ) k l m) :
    (burnsideClassTriplesPSL2REquiv hk hl hm t).1 =
      ((torusTorsionClassEquiv hk hl hm).symm
        (⟨t.1.1, fun _ hg ↦ (t.2.2.1 hg).1⟩, ⟨t.1.2.1, fun _ hg ↦ (t.2.2.2.1 hg).1⟩,
          ⟨t.1.2.2, fun _ hg ↦ (t.2.2.2.2 hg).1⟩)).1 := by
  simp [burnsideClassTriplesPSL2REquiv]; rfl

/-! ### Determination of `burnsideMultipliers PSL(2, ℝ) k l m` -/

private lemma unit_val_nsmul_inv_eq {N d : ℕ} (hd : d ∣ N) (r : (ZMod N)ˣ)
    {a : AddCircle (1 : ℚ)} (ha : d • a = 0) :
    ((r⁻¹ : (ZMod N)ˣ) : ZMod N).val • ((r : ZMod N).val • a) = a := by
  by_cases hN : N = 0
  · rw [unit_val_of_eq_zero hN r⁻¹, unit_val_of_eq_zero hN r, one_nsmul, one_nsmul]
  · have : NeZero N := ⟨hN⟩
    have hinv : ((r⁻¹ : (ZMod N)ˣ) : ZMod N) * (r : ZMod N) = 1 := by simp
    have hcast : ((((r⁻¹ : (ZMod N)ˣ) : ZMod N).val * (r : ZMod N).val : ℕ) : ZMod d) =
        ((1 : ℕ) : ZMod d) := by
      rw [Nat.cast_mul, ← ZMod.cast_natCast hd, ZMod.natCast_zmod_val,
        ← ZMod.cast_natCast hd, ZMod.natCast_zmod_val, ← ZMod.cast_mul hd, hinv,
        ZMod.cast_one, Nat.cast_one]
      exact hd
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcast
    rw [← mul_nsmul', ← Nat.div_add_mod (((r⁻¹ : (ZMod N)ˣ) : ZMod N).val * (r : ZMod N).val) d,
      hcast, add_nsmul, mul_comm d _, mul_nsmul', ha, smul_zero, zero_add]
    conv_rhs => rw [← one_nsmul a, ← Nat.div_add_mod 1 d, add_nsmul, mul_comm d _, mul_nsmul',
      ha, smul_zero, zero_add]

/-- Scaling a `d`-torsion element `a` by `(-r).val` equals `- (r.val • a)` whenever `d ∣ N`
and `N ≠ 0`. -/
theorem unit_val_nsmul_neg_eq {N d : ℕ} (hd : d ∣ N) (hN : N ≠ 0) (r : (ZMod N)ˣ)
    {a : AddCircle (1 : ℚ)} (ha : d • a = 0) :
    ((-r : (ZMod N)ˣ) : ZMod N).val • a = -((r : ZMod N).val • a) := by
  have : NeZero N := ⟨hN⟩
  have hcast : ((((-r : (ZMod N)ˣ) : ZMod N).val + (r : ZMod N).val : ℕ) : ZMod d) =
      ((0 : ℕ) : ZMod d) := by
    rw [Nat.cast_add, ← ZMod.cast_natCast hd, ZMod.natCast_zmod_val,
      ← ZMod.cast_natCast hd, ZMod.natCast_zmod_val, ← ZMod.cast_add hd, Units.val_neg,
      neg_add_cancel, ZMod.cast_zero, Nat.cast_zero]
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcast
  have hsum0 : (((-r : (ZMod N)ˣ) : ZMod N).val + (r : ZMod N).val) • a = 0 := by
    rw [← Nat.div_add_mod (((-r : (ZMod N)ˣ) : ZMod N).val + (r : ZMod N).val) d, hcast,
      Nat.zero_mod, add_zero, mul_comm d _, mul_nsmul', ha, smul_zero]
  rw [add_nsmul] at hsum0
  exact eq_neg_of_add_eq_zero_left hsum0

/-- Scaling a `d`-torsion element `a` by `r.val` vanishes if and only if `a = 0` when `d ∣ N`. -/
theorem unit_val_nsmul_eq_zero_iff {N d : ℕ} (hd : d ∣ N) (r : (ZMod N)ˣ)
    {a : AddCircle (1 : ℚ)} (ha : d • a = 0) :
    (r : ZMod N).val • a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by rw [← unit_val_nsmul_inv_eq hd r ha, h, smul_zero], fun h ↦ by rw [h, smul_zero]⟩

private lemma unit_val_nsmul_torus_inv {k l m : ℕ}
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ)
    {p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)}
    (hp : p ∈ torusTorsionSubgroup k l m) :
    ((r⁻¹ : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) : ZMod (Nat.lcm (Nat.lcm k l) m)).val •
      ((r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p) = p := by
  obtain ⟨hk, hl, hm⟩ := mem_torusTorsionSubgroup_iff.mp hp
  exact Prod.ext
    (unit_val_nsmul_inv_eq (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) r hk)
    (Prod.ext
      (unit_val_nsmul_inv_eq (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) r hl)
      (unit_val_nsmul_inv_eq (Nat.dvd_lcm_right _ m) r hm))

private lemma unit_val_nsmul_torus_neg {k l m : ℕ}
    (hN : Nat.lcm (Nat.lcm k l) m ≠ 0)
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ)
    {p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)}
    (hp : p ∈ torusTorsionSubgroup k l m) :
    ((-r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p =
      -((r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p) := by
  obtain ⟨hk, hl, hm⟩ := mem_torusTorsionSubgroup_iff.mp hp
  exact Prod.ext
    (unit_val_nsmul_neg_eq (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hN r hk)
    (Prod.ext
      (unit_val_nsmul_neg_eq (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hN r hl)
      (unit_val_nsmul_neg_eq (Nat.dvd_lcm_right _ m) hN r hm))

private lemma unit_val_nsmul_torus_injective {k l m : ℕ}
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) :
    Function.Injective (fun p : torusTorsionSubgroup k l m ↦
      (⟨(r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p.1,
        (torusTorsionSubgroup k l m).nsmul_mem p.2 _⟩ : torusTorsionSubgroup k l m)) := by
  intro p q h
  have h1 := congrArg (fun x : torusTorsionSubgroup k l m ↦
    ((r⁻¹ : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) : ZMod (Nat.lcm (Nat.lcm k l) m)).val • x.1) h
  dsimp only at h1
  rw [unit_val_nsmul_torus_inv r p.2, unit_val_nsmul_torus_inv r q.2] at h1
  exact Subtype.ext h1

private instance instFiniteCircleTorsionSubgroup {k : ℕ} [NeZero k] :
    Finite (circleTorsionSubgroup k) :=
  Finite.of_surjective
    (fun i : Fin k ↦ (⟨(((i.1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
      div_nat_mem_circleTorsionSubgroup i.1 k⟩ : circleTorsionSubgroup k))
    (fun a ↦ by
      obtain ⟨c, hc, hca⟩ := (mem_circleTorsionSubgroup_iff_exists_lt (NeZero.one_le) a.1).mp a.2
      exact ⟨⟨c, hc⟩, Subtype.ext hca⟩)

private instance instFiniteTorusTorsionSubgroup {k l m : ℕ} [NeZero k] [NeZero l] [NeZero m] :
    Finite (torusTorsionSubgroup k l m) :=
  Finite.of_equiv (circleTorsionSubgroup k × circleTorsionSubgroup l × circleTorsionSubgroup m)
    ((Equiv.subtypeProdEquivProd.trans
      ((Equiv.refl _).prodCongr Equiv.subtypeProdEquivProd)).symm)

/-- Equivalent inclusion characterization of `r ∈ simplexMultipliers k l m`. -/
theorem mem_simplexMultipliers_iff_forall {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} :
    r ∈ simplexMultipliers k l m ↔
      ∀ p ∈ (torusTorsionSubgroup k l m :
          Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
          (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus)),
        (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p ∈
          (torusTorsionSubgroup k l m :
            Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
            (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus)) := by
  let N := Nat.lcm (Nat.lcm k l) m
  let S₀ : Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) :=
    (torusTorsionSubgroup k l m :
        Set (AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) ∩
      (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus))
  change ((fun p ↦ (r : ZMod N).val • p) '' S₀ = S₀) ↔ ∀ p ∈ S₀, (r : ZMod N).val • p ∈ S₀
  constructor
  · intro heq p hp
    rw [← heq]
    exact Set.mem_image_of_mem _ hp
  · intro hsub
    by_cases hN : N = 0
    · have hval : (r : ZMod N).val = 1 := unit_val_of_eq_zero hN r
      simp [hval]
    · have : NeZero k := ⟨fun h ↦ hN (by simp [N, h])⟩
      have : NeZero l := ⟨fun h ↦ hN (by simp [N, h])⟩
      have : NeZero m := ⟨fun h ↦ hN (by simp [N, h])⟩
      let f : torusTorsionSubgroup k l m → torusTorsionSubgroup k l m := fun p ↦
        ⟨(r : ZMod N).val • p.1, (torusTorsionSubgroup k l m).nsmul_mem p.2 _⟩
      have hbij : Function.Bijective f :=
        Finite.injective_iff_bijective.mp (unit_val_nsmul_torus_injective r)
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr hsub) (fun p hp ↦ ?_)
      obtain ⟨q, hq⟩ := hbij.2 ⟨p, hp.1⟩
      have hiter : ∀ n : ℕ, (f^[n] ⟨p, hp.1⟩).1 ∈ S₀ := fun n ↦
        Nat.rec hp (fun n ih ↦ by rw [Function.iterate_succ_apply']; exact hsub _ ih) n
      let e : Equiv.Perm (torusTorsionSubgroup k l m) := Equiv.ofBijective f hbij
      have hord : 0 < orderOf e := (isOfFinOrder_of_finite e).orderOf_pos
      have he_pow : (e ^ orderOf e) q = q := by rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
      have hf_pow : f^[orderOf e] q = q := by
        dsimp only [e] at he_pow
        simpa only [Equiv.Perm.coe_pow, Equiv.coe_ofBijective] using he_pow
      have hshift : f^[orderOf e] q = f^[orderOf e - 1] ⟨p, hp.1⟩ := by
        conv_lhs => rw [← Nat.sub_add_cancel hord, Function.iterate_succ_apply, hq]
      exact ⟨q.1, by rw [← hf_pow, hshift]; exact hiter (orderOf e - 1), congrArg Subtype.val hq⟩

private lemma disjoint_simplex_zeroSumNonzeroTriples :
    Disjoint
      (ratTorusTorsionToReal ⁻¹' (openSimplexTorus ∪ -openSimplexTorus))
      zeroSumNonzeroTriples := by
  rw [Set.disjoint_left]
  rintro ⟨a, b, c⟩ hS hT
  obtain ⟨ha, hb, hc, habc⟩ := mem_zeroSumNonzeroTriples_iff.mp hT
  have ha' : ratCircleToRealCircle a ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp ha
  have hb' : ratCircleToRealCircle b ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hb
  have hc' : ratCircleToRealCircle c ≠ 0 := mt ratCircleToRealCircle_eq_zero_iff.mp hc
  have habc' : ratCircleToRealCircle a + ratCircleToRealCircle b +
      ratCircleToRealCircle c = 0 := by rw [← map_add, ← map_add, habc, map_zero]
  have h12 := (sum_equivIco_eq_one_or_two_iff ha' hb' hc').mpr habc'
  rcases hS with hS | hnegS
  · rw [ratTorusTorsionToReal_apply] at hS
    obtain ⟨_, _, _, hlt⟩ := mem_openSimplexTorus_iff.mp hS
    rcases h12 with h1 | h2 <;> linarith
  · rw [ratTorusTorsionToReal_apply] at hnegS
    obtain ⟨_, _, _, hgt⟩ := mem_neg_openSimplexTorus_iff.mp hnegS
    rcases h12 with h1 | h2 <;> linarith

private lemma nsmul_mem_zeroSumNonzeroTriples_iff {k l m : ℕ}
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ)
    {p : AddCircle (1 : ℚ) × AddCircle (1 : ℚ) × AddCircle (1 : ℚ)}
    (hp : p ∈ torusTorsionSubgroup k l m) :
    (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • p ∈ zeroSumNonzeroTriples ↔
      p ∈ zeroSumNonzeroTriples := by
  obtain ⟨hk, hl, hm⟩ := mem_torusTorsionSubgroup_iff.mp hp
  have hdvd0 : ∀ {d : ℕ} {x : AddCircle (1 : ℚ)},
      d ∣ Nat.lcm (Nat.lcm k l) m → d • x = 0 → Nat.lcm (Nat.lcm k l) m • x = 0 :=
    fun ⟨t, ht⟩ hx ↦ by rw [ht, mul_comm, mul_nsmul', hx, smul_zero]
  have hN1 := hdvd0 (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hk
  have hN2 := hdvd0 (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hl
  have hN3 := hdvd0 (Nat.dvd_lcm_right (Nat.lcm k l) m) hm
  have hNsum : (Nat.lcm (Nat.lcm k l) m) • (p.1 + p.2.1 + p.2.2) = 0 := by
    simp only [nsmul_add, hN1, hN2, hN3, add_zero]
  simp only [mem_zeroSumNonzeroTriples_iff, Prod.smul_fst, Prod.smul_snd, ne_eq,
    unit_val_nsmul_eq_zero_iff dvd_rfl r hN1, unit_val_nsmul_eq_zero_iff dvd_rfl r hN2,
    unit_val_nsmul_eq_zero_iff dvd_rfl r hN3, ← nsmul_add,
    unit_val_nsmul_eq_zero_iff dvd_rfl r hNsum]

/-- `M_{PSL(2, ℝ)} = M`: for `2 ≤ k, l, m`, `burnsideMultipliers PSL(2, ℝ) k l m` equals
`simplexMultipliers k l m`. -/
theorem burnsideMultipliers_psl2r_eq_simplexMultipliers {k l m : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m) :
    burnsideMultipliers PSL(2, ℝ) k l m = simplexMultipliers k l m := by
  ext r
  rw [mem_burnsideMultipliers_iff, mem_simplexMultipliers_iff_forall]
  let e := burnsideClassTriplesPSL2REquiv (by omega : 1 ≤ k) (by omega : 1 ≤ l) (by omega : 1 ≤ m)
  constructor
  · intro h p hp
    have hpB : (pslRotClass (ratCircleToRealCircle p.1), pslRotClass (ratCircleToRealCircle p.2.1),
        pslRotClass (ratCircleToRealCircle p.2.2)) ∈ burnsideClassTriples PSL(2, ℝ) k l m :=
      (mem_burnsideClassTriples_psl2r_iff p.1 p.2.1 p.2.2).mpr ⟨hp.1, Or.inl hp.2⟩
    have hrB := h _ _ _ hpB
    rw [conjClassPowUnit_pslRotClass, conjClassPowUnit_pslRotClass, conjClassPowUnit_pslRotClass,
      mem_burnsideClassTriples_psl2r_iff] at hrB
    refine ⟨hrB.1, hrB.2.resolve_right fun hT ↦ ?_⟩
    exact Set.disjoint_left.mp disjoint_simplex_zeroSumNonzeroTriples hp.2
      ((nsmul_mem_zeroSumNonzeroTriples_iff r hp.1).mp hT)
  · intro h C D E hCDE
    obtain ⟨⟨p, hp⟩, hpeq⟩ := e.symm.surjective ⟨(C, D, E), hCDE⟩
    have hCDE_eq : (C, D, E) = (pslRotClass (ratCircleToRealCircle p.1),
        pslRotClass (ratCircleToRealCircle p.2.1), pslRotClass (ratCircleToRealCircle p.2.2)) := by
      have hv := congrArg Subtype.val hpeq
      let fT := torusTorsionClassEquiv (by omega : 1 ≤ k) (by omega : 1 ≤ l) (by omega : 1 ≤ m)
      have happ : (⟨(e.symm ⟨p, hp⟩).1.1, fun g hg ↦ ((e.symm ⟨p, hp⟩).2.2.1 hg).1⟩,
          ⟨(e.symm ⟨p, hp⟩).1.2.1, fun g hg ↦ ((e.symm ⟨p, hp⟩).2.2.2.1 hg).1⟩,
          ⟨(e.symm ⟨p, hp⟩).1.2.2, fun g hg ↦ ((e.symm ⟨p, hp⟩).2.2.2.2 hg).1⟩) =
          fT ⟨p, hp.1⟩ := by
        have happ0 := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
        dsimp only [e] at happ0
        rw [burnsideClassTriplesPSL2REquiv_apply] at happ0
        have h1 := congrArg fT (Subtype.ext (a2 := ⟨p, hp.1⟩) happ0)
        rwa [Equiv.apply_symm_apply] at h1
      exact hv.symm.trans (Prod.ext
        (congrArg Subtype.val (congrArg Prod.fst happ))
        (Prod.ext
          (congrArg Subtype.val (congrArg (fun u ↦ u.2.1) happ))
          (congrArg Subtype.val (congrArg (fun u ↦ u.2.2) happ))))
    have hC_eq : C = pslRotClass (ratCircleToRealCircle p.1) := congrArg Prod.fst hCDE_eq
    have hD_eq : D = pslRotClass (ratCircleToRealCircle p.2.1) :=
      congrArg (fun u ↦ u.2.1) hCDE_eq
    have hE_eq : E = pslRotClass (ratCircleToRealCircle p.2.2) :=
      congrArg (fun u ↦ u.2.2) hCDE_eq
    rw [hC_eq, hD_eq, hE_eq, conjClassPowUnit_pslRotClass, conjClassPowUnit_pslRotClass,
      conjClassPowUnit_pslRotClass, mem_burnsideClassTriples_psl2r_iff]
    rcases hp.2 with hS | hT
    · have hrS := h p ⟨hp.1, hS⟩
      exact ⟨hrS.1, Or.inl hrS.2⟩
    · exact ⟨(torusTorsionSubgroup k l m).nsmul_mem hp.1 _,
        Or.inr ((nsmul_mem_zeroSumNonzeroTriples_iff r hp.1).mpr hT)⟩

/-- For `c < m`, the `[0, 1)` representative of the image of `c / m` in `AddCircle (1 : ℝ)` is
`(c : ℝ) / m`. -/
theorem equivIco_ratCircleToRealCircle_div_nat {c m : ℕ} (hcm : c < m) :
    (AddCircle.equivIco (1 : ℝ) 0
      (ratCircleToRealCircle (((c : ℚ) / m : ℚ) : AddCircle (1 : ℚ))) : ℝ) = (c : ℝ) / m := by
  have hm0 : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hmem : (c : ℚ) / m ∈ Set.Ico (0 : ℚ) (0 + 1) :=
    ⟨div_nonneg (Nat.cast_nonneg c) hm0.le, by rw [zero_add, div_lt_one hm0]; exact_mod_cast hcm⟩
  rw [equivIco_ratCircleToRealCircle, AddCircle.equivIco_coe_eq hmem, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_natCast]

/-- For `c < m`, the image of `c / m` in `AddCircle (1 : ℝ)` is nonzero if and only if `0 < c`. -/
theorem ratCircleToRealCircle_div_nat_ne_zero_iff {c m : ℕ} (hcm : c < m) :
    ratCircleToRealCircle (((c : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) ≠ 0 ↔ 0 < c := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [ne_eq, ratCircleToRealCircle_eq_zero_iff]
  constructor
  · intro hne
    by_contra hc0
    have hc : c = 0 := by omega
    subst hc
    simp at hne
  · intro hc0 h0
    have hval := congrArg (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) 0 x).1)
      (congrArg ratCircleToRealCircle h0)
    have h0_ico : (AddCircle.equivIco (1 : ℝ) 0 (0 : AddCircle (1 : ℝ)) : ℝ) = 0 := by
      have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      rw [← AddCircle.coe_zero, AddCircle.equivIco_coe_eq h0mem]
    rw [equivIco_ratCircleToRealCircle_div_nat hcm, map_zero, h0_ico] at hval
    have : (0 : ℝ) < (c : ℝ) / m := div_pos (Nat.cast_pos.mpr hc0) hm0
    linarith

/-- Fiber cardinality formula in `openSimplexTorus` (`\label{lemma: ceiling}`, with repaired
denominator `b * m / l`). -/
theorem card_fiber_openSimplexTorus {k l m a b : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (ha0 : 0 < a) (hak : a < k) (hb0 : 0 < b) (hbl : b < l)
    (hab : (a : ℚ) / k + (b : ℚ) / l < 1) :
    Nat.card {z : circleTorsionSubgroup m |
      (ratCircleToRealCircle (((a : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle (((b : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle z.1) ∈ openSimplexTorus} =
      (Int.ceil ((m : ℚ) - (a : ℚ) * m / k - (b : ℚ) * m / l) - 1).toNat := by
  let t : ℚ := (m : ℚ) - (a : ℚ) * m / k - (b : ℚ) * m / l
  have hm0 : (0 : ℚ) < m := by positivity
  have ht_pos : 0 < t := by
    have hmul : ((a : ℚ) / k + (b : ℚ) / l) * m < 1 * m := mul_lt_mul_of_pos_right hab hm0
    dsimp only [t]
    linarith [show ((a : ℚ) / k + (b : ℚ) / l) * m = (a : ℚ) * m / k + (b : ℚ) * m / l by ring]
  have ht_lt_m : t < (m : ℚ) := by
    have h1 : 0 < (a : ℚ) * m / k := by positivity
    have h2 : 0 < (b : ℚ) * m / l := by positivity
    dsimp only [t]; linarith
  have hceil_pos : (0 : ℤ) < Int.ceil t := Int.ceil_pos.mpr ht_pos
  have ha_ne : ratCircleToRealCircle (((a : ℚ) / k : ℚ) : AddCircle (1 : ℚ)) ≠ 0 :=
    (ratCircleToRealCircle_div_nat_ne_zero_iff hak).mpr ha0
  have hb_ne : ratCircleToRealCircle (((b : ℚ) / l : ℚ) : AddCircle (1 : ℚ)) ≠ 0 :=
    (ratCircleToRealCircle_div_nat_ne_zero_iff hbl).mpr hb0
  have hcond : ∀ c : ℕ, c < m →
      ((ratCircleToRealCircle (((a : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
        ratCircleToRealCircle (((b : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
        ratCircleToRealCircle (((c : ℚ) / m : ℚ) : AddCircle (1 : ℚ))) ∈ openSimplexTorus ↔
        0 < c ∧ (c : ℚ) < t) := by
    intro c hcm
    rw [mem_openSimplexTorus_iff, equivIco_ratCircleToRealCircle_div_nat hak,
      equivIco_ratCircleToRealCircle_div_nat hbl, equivIco_ratCircleToRealCircle_div_nat hcm,
      ratCircleToRealCircle_div_nat_ne_zero_iff hcm]
    simp only [ha_ne, hb_ne, ne_eq, not_false_eq_true, true_and, and_congr_right_iff]
    intro _
    have hR : ((a : ℝ) / k + (b : ℝ) / l + (c : ℝ) / m < 1) ↔
        ((a : ℚ) / k + (b : ℚ) / l + (c : ℚ) / m < 1) := by
      rw [← Rat.cast_lt (K := ℝ)]; push_cast; rfl
    rw [hR]
    constructor
    · intro hlt
      have hmul := mul_lt_mul_of_pos_right hlt hm0
      have heq : ((a : ℚ) / k + (b : ℚ) / l + (c : ℚ) / m) * m =
          (a : ℚ) * m / k + (b : ℚ) * m / l + (c : ℚ) := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hm0.ne']
        ring
      dsimp only [t]; linarith
    · intro hct
      have hlt : ((a : ℚ) / k + (b : ℚ) / l + (c : ℚ) / m) * m < 1 * m := by
        have heq : ((a : ℚ) / k + (b : ℚ) / l + (c : ℚ) / m) * m =
            (a : ℚ) * m / k + (b : ℚ) * m / l + (c : ℚ) := by
          rw [add_mul, add_mul, div_mul_cancel₀ _ hm0.ne']
          ring
        dsimp only [t] at hct; linarith
      exact lt_of_mul_lt_mul_right hlt hm0.le
  let e : {z : circleTorsionSubgroup m |
      (ratCircleToRealCircle (((a : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle (((b : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle z.1) ∈ openSimplexTorus} ≃ Fin (Int.ceil t - 1).toNat :=
    { toFun := fun ⟨z, hz⟩ ↦ by
        let hEx := (mem_circleTorsionSubgroup_iff_exists_lt (by omega : 1 ≤ m) z.1).mp z.2
        let c := hEx.choose
        have hcm : c < m := hEx.choose_spec.1
        have hcz : (((c : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) = z.1 := hEx.choose_spec.2
        have hz' : (ratCircleToRealCircle (((a : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
            ratCircleToRealCircle (((b : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
            ratCircleToRealCircle z.1) ∈ openSimplexTorus := hz
        rw [← hcz] at hz'
        have hc0 : 0 < c := ((hcond c hcm).mp hz').1
        have hct : (c : ℚ) < t := ((hcond c hcm).mp hz').2
        have hc_ceil : (c : ℤ) < Int.ceil t := Int.lt_ceil.mpr hct
        exact ⟨c - 1, by omega⟩
      invFun := fun i ↦ by
        have hi_lt : ((i.1 + 1 : ℕ) : ℤ) < Int.ceil t := by omega
        have hct : ((i.1 + 1 : ℕ) : ℚ) < t := Int.lt_ceil.mp hi_lt
        have hcm : i.1 + 1 < m := by exact_mod_cast hct.trans ht_lt_m
        exact ⟨⟨((((i.1 + 1 : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ)),
            div_nat_mem_circleTorsionSubgroup (i.1 + 1) m⟩,
          (hcond (i.1 + 1) hcm).mpr ⟨by omega, by exact_mod_cast hct⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        let hEx := (mem_circleTorsionSubgroup_iff_exists_lt (by omega : 1 ≤ m) z.1).mp z.2
        let c := hEx.choose
        have hcm : c < m := hEx.choose_spec.1
        have hcz : (((c : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) = z.1 := hEx.choose_spec.2
        have hz' : (ratCircleToRealCircle (((a : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
            ratCircleToRealCircle (((b : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
            ratCircleToRealCircle z.1) ∈ openSimplexTorus := hz
        rw [← hcz] at hz'
        have hc0 : 0 < c := ((hcond c hcm).mp hz').1
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        change ((((c - 1 + 1 : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) = z.1
        rw [Nat.sub_add_cancel hc0, hcz]
      right_inv := fun i ↦ by
        ext
        dsimp only
        have hi_lt : ((i.1 + 1 : ℕ) : ℤ) < Int.ceil t := by omega
        have hct : ((i.1 + 1 : ℕ) : ℚ) < t := Int.lt_ceil.mp hi_lt
        have hcm : i.1 + 1 < m := by exact_mod_cast hct.trans ht_lt_m
        have hspec := ((mem_circleTorsionSubgroup_iff_exists_lt (by omega : 1 ≤ m)
          ((((i.1 + 1 : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ))).mp
          (div_nat_mem_circleTorsionSubgroup (i.1 + 1) m)).choose_spec
        have hceq : ((mem_circleTorsionSubgroup_iff_exists_lt (by omega : 1 ≤ m)
            ((((i.1 + 1 : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ))).mp
            (div_nat_mem_circleTorsionSubgroup (i.1 + 1) m)).choose = i.1 + 1 :=
          div_nat_coe_inj hspec.1 hcm hspec.2
        rw [hceq, Nat.add_sub_cancel] }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma unit_val_nsmul_one_div {d N : ℕ} (hd : d ∣ N) (hN0 : N ≠ 0) (hd2 : 2 ≤ d)
    (r : (ZMod N)ˣ) :
    (r : ZMod N).val • (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) =
      ((((ZMod.unitsMap hd r : (ZMod d)ˣ) : ZMod d).val : ℚ) / (d : ℚ) : AddCircle (1 : ℚ)) := by
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  have : NeZero N := ⟨hN0⟩
  let u := ((ZMod.unitsMap hd r : (ZMod d)ˣ) : ZMod d).val
  have hcast : ((r : ZMod N).val : ZMod d) = (u : ZMod d) := by
    dsimp only [u]
    rw [← ZMod.cast_natCast hd, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hd,
      ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcast
  have htor := div_nat_mem_circleTorsionSubgroup 1 d
  rw [mem_circleTorsionSubgroup_iff] at htor
  simp only [Nat.cast_one] at htor
  have h1 : (r : ZMod N).val • (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) =
      ((r : ZMod N).val % d) • (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) := by
    conv_lhs => rw [← Nat.div_add_mod (r : ZMod N).val d]
    rw [add_nsmul, mul_comm d _, mul_nsmul', htor, smul_zero, zero_add]
  have h2 : u • (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) =
      (u % d) • (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) := by
    conv_lhs => rw [← Nat.div_add_mod u d]
    rw [add_nsmul, mul_comm d _, mul_nsmul', htor, smul_zero, zero_add]
  rw [h1, hcast, ← h2, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]

private lemma unitsMap_val_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) (u : (ZMod d)ˣ) :
    0 < ((u : ZMod d).val) := by
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have hu0 : (u : ZMod d) = 0 := by rw [← ZMod.natCast_zmod_val (u : ZMod d), h0, Nat.cast_zero]
  have h10 : (1 : ZMod d) = 0 := by
    calc (1 : ZMod d) = (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) := by simp
      _ = 0 := by rw [hu0, zero_mul]
  exact absurd h10 one_ne_zero

private lemma unitsMap_pair_injective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Injective (fun u : (ZMod (Nat.lcm a b))ˣ ↦
      (ZMod.unitsMap (Nat.dvd_lcm_left a b) u, ZMod.unitsMap (Nat.dvd_lcm_right a b) u)) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (by omega) (by omega)⟩
  intro u v huv
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp huv
  dsimp only at h1 h2
  have hcast1 :
      ((u : ZMod (Nat.lcm a b)).val : ZMod a) = ((v : ZMod (Nat.lcm a b)).val : ZMod a) := by
    rw [← ZMod.cast_natCast (Nat.dvd_lcm_left a b), ZMod.natCast_zmod_val,
      ← ZMod.cast_natCast (Nat.dvd_lcm_left a b), ZMod.natCast_zmod_val,
      ← ZMod.unitsMap_val (Nat.dvd_lcm_left a b), ← ZMod.unitsMap_val (Nat.dvd_lcm_left a b), h1]
  have hcast2 :
      ((u : ZMod (Nat.lcm a b)).val : ZMod b) = ((v : ZMod (Nat.lcm a b)).val : ZMod b) := by
    rw [← ZMod.cast_natCast (Nat.dvd_lcm_right a b), ZMod.natCast_zmod_val,
      ← ZMod.cast_natCast (Nat.dvd_lcm_right a b), ZMod.natCast_zmod_val,
      ← ZMod.unitsMap_val (Nat.dvd_lcm_right a b), ← ZMod.unitsMap_val (Nat.dvd_lcm_right a b), h2]
  rw [ZMod.natCast_eq_natCast_iff] at hcast1 hcast2
  have hlcm := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hcast1, hcast2⟩
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlcm
  exact Units.ext hlcm

/-- If `r ∈ simplexMultipliers k l m` maps `(1/k, 1/l, z) ∈ H ∩ S` into `H ∩ S` and
`max k l ≤ m` (with `(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1`), then `r ≡ 1 [MOD lcm k l]`. -/
theorem unitsMap_eq_one_of_mem_simplexMultipliers {k l m : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : max k l ≤ m)
    (hsum : (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1)
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ}
    (_hr : r ∈ simplexMultipliers k l m)
    (hS : ∀ z ∈ circleTorsionSubgroup m,
      (ratCircleToRealCircle (((1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle (((1 : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle z) ∈ openSimplexTorus →
      (ratCircleToRealCircle ((r : ZMod (Nat.lcm (Nat.lcm k l) m)).val •
         (((1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ))),
       ratCircleToRealCircle ((r : ZMod (Nat.lcm (Nat.lcm k l) m)).val •
         (((1 : ℚ) / l : ℚ) : AddCircle (1 : ℚ))),
       ratCircleToRealCircle ((r : ZMod (Nat.lcm (Nat.lcm k l) m)).val • z)) ∈
         openSimplexTorus) :
    ZMod.unitsMap (Nat.dvd_lcm_left (Nat.lcm k l) m) r = 1 := by
  let N := Nat.lcm (Nat.lcm k l) m
  have hN0 : N ≠ 0 := Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)) (by omega)
  have hk_dvd : k ∣ N := dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left (Nat.lcm k l) m)
  have hl_dvd : l ∣ N := dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left (Nat.lcm k l) m)
  have hm_dvd : m ∣ N := Nat.dvd_lcm_right (Nat.lcm k l) m
  have hm2 : 2 ≤ m := le_trans hk (le_trans (le_max_left k l) hm)
  have : NeZero k := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  have : Fact (1 < l) := ⟨by omega⟩
  let rk : ℕ := ((ZMod.unitsMap hk_dvd r : (ZMod k)ˣ) : ZMod k).val
  let rl : ℕ := ((ZMod.unitsMap hl_dvd r : (ZMod l)ˣ) : ZMod l).val
  have hrk_pos : 0 < rk := unitsMap_val_pos_of_two_le hk _
  have hrl_pos : 0 < rl := unitsMap_val_pos_of_two_le hl _
  have hrk_lt : rk < k := ZMod.val_lt _
  have hrl_lt : rl < l := ZMod.val_lt _
  have hico_one : ∀ d : ℕ, 1 < d →
      (AddCircle.equivIco (1 : ℝ) 0
        (ratCircleToRealCircle (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) : ℝ) =
      (1 : ℝ) / d := fun d hd ↦ by
    simpa using equivIco_ratCircleToRealCircle_div_nat (c := 1) (m := d) hd
  have h1m_in : (ratCircleToRealCircle (((1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
      ratCircleToRealCircle (((1 : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
      ratCircleToRealCircle (((1 : ℚ) / m : ℚ) : AddCircle (1 : ℚ))) ∈ openSimplexTorus := by
    rw [mem_openSimplexTorus_iff, hico_one k (by omega), hico_one l (by omega),
      hico_one m (by omega)]
    refine ⟨(ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < k)).mpr (by omega),
      (ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < l)).mpr (by omega),
      (ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < m)).mpr (by omega), ?_⟩
    have h1 := (Rat.cast_lt (K := ℝ)).mpr hsum
    push_cast at h1
    exact h1
  have hr1m := hS (((1 : ℚ) / m : ℚ) : AddCircle (1 : ℚ))
    (div_nat_mem_circleTorsionSubgroup 1 m) h1m_in
  rw [unit_val_nsmul_one_div hk_dvd hN0 hk r, unit_val_nsmul_one_div hl_dvd hN0 hl r] at hr1m
  have hrk_rl_sum : (rk : ℚ) / k + (rl : ℚ) / l < 1 := by
    rw [mem_openSimplexTorus_iff, equivIco_ratCircleToRealCircle_div_nat hrk_lt,
      equivIco_ratCircleToRealCircle_div_nat hrl_lt] at hr1m
    have hpos_z : 0 < (AddCircle.equivIco (1 : ℝ) 0
        (ratCircleToRealCircle ((r : ZMod N).val •
          (((1 : ℚ) / m : ℚ) : AddCircle (1 : ℚ)))) : ℝ) :=
      (equivIco_mem_Ioo_of_ne_zero hr1m.2.2.1).1
    have hltR : (rk : ℝ) / k + (rl : ℝ) / l < 1 := by linarith [hr1m.2.2.2]
    exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hltR)
  let F₁ := {z : circleTorsionSubgroup m |
    (ratCircleToRealCircle ((((1 : ℕ) : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
     ratCircleToRealCircle ((((1 : ℕ) : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
     ratCircleToRealCircle z.1) ∈ openSimplexTorus}
  let F₂ := {z : circleTorsionSubgroup m |
    (ratCircleToRealCircle (((rk : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
     ratCircleToRealCircle (((rl : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
     ratCircleToRealCircle z.1) ∈ openSimplexTorus}
  let φ : F₁ → F₂ := fun ⟨z, hz⟩ ↦
    ⟨⟨(r : ZMod N).val • z.1, (circleTorsionSubgroup m).nsmul_mem z.2 _⟩, by
      have hz' : (ratCircleToRealCircle (((1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
          ratCircleToRealCircle (((1 : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
          ratCircleToRealCircle z.1) ∈ openSimplexTorus := by
        change (ratCircleToRealCircle ((((1 : ℕ) : ℚ) / k : ℚ) : AddCircle (1 : ℚ)),
          ratCircleToRealCircle ((((1 : ℕ) : ℚ) / l : ℚ) : AddCircle (1 : ℚ)),
          ratCircleToRealCircle z.1) ∈ openSimplexTorus at hz
        rwa [Nat.cast_one] at hz
      have h := hS z.1 z.2 hz'
      rwa [unit_val_nsmul_one_div hk_dvd hN0 hk r, unit_val_nsmul_one_div hl_dvd hN0 hl r] at h⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    have hval := congrArg (fun x : F₂ ↦ ((r⁻¹ : (ZMod N)ˣ) : ZMod N).val • x.1.1) heq
    dsimp only [φ] at hval
    rw [unit_val_nsmul_inv_eq hm_dvd r (mem_circleTorsionSubgroup_iff.mp z₁.2),
      unit_val_nsmul_inv_eq hm_dvd r (mem_circleTorsionSubgroup_iff.mp z₂.2)] at hval
    exact Subtype.ext (Subtype.ext hval)
  have hcard_le : Nat.card F₁ ≤ Nat.card F₂ := Nat.card_le_card_of_injective φ hφ_inj
  rw [card_fiber_openSimplexTorus hk hl hm2 (by omega) (by omega) (by omega) (by omega)
      (by linarith [show (0 : ℚ) < (1 : ℚ) / m by positivity]),
    card_fiber_openSimplexTorus hk hl hm2 hrk_pos hrk_lt hrl_pos hrl_lt hrk_rl_sum] at hcard_le
  let t : ℚ := (m : ℚ) - (1 : ℚ) * m / k - (1 : ℚ) * m / l
  let u : ℚ := (m : ℚ) - (rk : ℚ) * m / k - (rl : ℚ) * m / l
  have ht_gt_one : 1 < t := by
    have hmul := mul_lt_mul_of_pos_right hsum (by positivity : (0 : ℚ) < m)
    have heq : ((1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m) * m =
        (1 : ℚ) * m / k + (1 : ℚ) * m / l + 1 := by
      rw [add_mul, add_mul, one_div_mul_cancel (by positivity : (m : ℚ) ≠ 0)]; ring
    dsimp only [t]; linarith
  have hceil_t_ge : 2 ≤ Int.ceil t := by
    have : (1 : ℤ) < Int.ceil t := Int.lt_ceil.mpr ht_gt_one; omega
  have hu_le_t : u ≤ t := by
    have h1 : (1 : ℚ) * m / k ≤ (rk : ℚ) * m / k := by gcongr; exact_mod_cast hrk_pos
    have h2 : (1 : ℚ) * m / l ≤ (rl : ℚ) * m / l := by gcongr; exact_mod_cast hrl_pos
    dsimp only [t, u]; linarith
  have hceil_eq : Int.ceil t = Int.ceil u := by
    have hle1 : Int.ceil u ≤ Int.ceil t := Int.ceil_mono hu_le_t
    change (Int.ceil t - 1).toNat ≤ (Int.ceil u - 1).toNat at hcard_le; omega
  have hlt1 : t - u < 1 := by
    have hceil_lt : ((Int.ceil t : ℤ) : ℚ) < u + 1 := hceil_eq ▸ Int.ceil_lt_add_one u
    linarith [Int.le_ceil t]
  have hrk1 : rk = 1 := by
    by_contra hne
    have hge2 : (2 : ℚ) ≤ rk := by exact_mod_cast (show 2 ≤ rk by omega)
    have h1 : (1 : ℚ) ≤ (m : ℚ) / k :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast le_trans (le_max_left k l) hm)
    have h2 : 0 ≤ ((rl : ℚ) - 1) * m / l := by
      have : (1 : ℚ) ≤ rl := by exact_mod_cast hrl_pos
      positivity
    have hdiff : 1 ≤ t - u := by
      have heq : t - u = ((rk : ℚ) - 1) * ((m : ℚ) / k) + ((rl : ℚ) - 1) * m / l := by
        dsimp only [t, u]; ring
      nlinarith
    linarith
  have hrl1 : rl = 1 := by
    by_contra hne
    have hge2 : (2 : ℚ) ≤ rl := by exact_mod_cast (show 2 ≤ rl by omega)
    have h1 : (1 : ℚ) ≤ (m : ℚ) / l :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast le_trans (le_max_right k l) hm)
    have h2 : 0 ≤ ((rk : ℚ) - 1) * m / k := by
      have : (1 : ℚ) ≤ rk := by exact_mod_cast hrk_pos
      positivity
    have hdiff : 1 ≤ t - u := by
      have heq : t - u = ((rk : ℚ) - 1) * m / k + ((rl : ℚ) - 1) * ((m : ℚ) / l) := by
        dsimp only [t, u]; ring
      nlinarith
    linarith
  have huk1 : ZMod.unitsMap hk_dvd r = 1 :=
    Units.ext (ZMod.val_injective k (by rw [Units.val_one, ZMod.val_one]; exact hrk1))
  have hul1 : ZMod.unitsMap hl_dvd r = 1 :=
    Units.ext (ZMod.val_injective l (by rw [Units.val_one, ZMod.val_one]; exact hrl1))
  apply unitsMap_pair_injective (by omega : 1 ≤ k) (by omega : 1 ≤ l)
  rw [Prod.ext_iff]; dsimp only
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
    map_one, map_one]
  exact ⟨huk1, hul1⟩

/-- If `3 ≤ m`, `1 ≤ c ≤ m - 2`, and `{1, ..., c} ≡ {r, 2r, ..., cr} (mod m)` for `r : (ZMod m)ˣ`,
then `r = 1`. -/
theorem unit_eq_one_of_Icc_mul_eq {m c : ℕ} (hm : 3 ≤ m) (hc1 : 1 ≤ c) (hcm : c ≤ m - 2)
    (r : (ZMod m)ˣ)
    (hset : {((i : ℤ) : ZMod m) | i ∈ Finset.Icc 1 c} =
      {((i : ℤ) : ZMod m) * (r : ZMod m) | i ∈ Finset.Icc 1 c}) :
    r = 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  let A : ℕ → Set (ZMod m) := fun d ↦ {((i : ℤ) : ZMod m) | i ∈ Finset.Icc 1 d}
  have hA_mul : ∀ d : ℕ, 1 ≤ d → d ≤ m - 2 →
      (· * (r : ZMod m)) '' A d = A d →
      (· * (r : ZMod m)) '' A (m - (d + 1)) = A (m - (d + 1)) := by
    intro d hd1 hdm hAd
    let B : Set (ZMod m) := {((j : ℤ) : ZMod m) | j ∈ Finset.Icc (d + 1) (m - 1)}
    have hdisj : Disjoint (A d) B := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      rw [Finset.mem_Icc] at hi hj
      have hval := congrArg ZMod.val hji
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have hunion : A d ∪ B = {x : ZMod m | x ≠ 0} := by
      ext x
      simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, Finset.mem_Icc, ne_eq]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> intro h0 <;>
        · have hval := congrArg ZMod.val h0
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            ZMod.val_zero] at hval
          omega
      · intro hx
        have hpos : 0 < x.val :=
          Nat.pos_of_ne_zero fun h0 ↦ hx (ZMod.val_injective m (by simp [h0]))
        have hlt : x.val < m := ZMod.val_lt x
        by_cases hle : x.val ≤ d
        · exact Or.inl ⟨x.val, ⟨hpos, hle⟩, by simp⟩
        · exact Or.inr ⟨x.val, ⟨by omega, by omega⟩, by simp⟩
    have hB_mul : (· * (r : ZMod m)) '' B = B := by
      have hnz : (· * (r : ZMod m)) '' {x : ZMod m | x ≠ 0} = {x : ZMod m | x ≠ 0} := by
        ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨by rintro ⟨y, hy, rfl⟩; simp [hy], fun hx ↦
          ⟨x * ((r⁻¹ : (ZMod m)ˣ) : ZMod m), by simp [hx], by simp [mul_assoc]⟩⟩
      have hB_eq : B = {x : ZMod m | x ≠ 0} \ A d := by
        rw [← hunion, Set.union_sdiff_cancel_left hdisj.le_bot]
      have hinj : Function.Injective (· * (r : ZMod m)) := fun x y h ↦ by
        simpa [mul_assoc] using congrArg (· * ((r⁻¹ : (ZMod m)ˣ) : ZMod m)) h
      rw [hB_eq, Set.image_sdiff hinj, hnz, hAd]
    have hneg_B : Neg.neg '' B = A (m - (d + 1)) := by
      ext x
      simp only [Set.mem_image, B, A, Set.mem_ofPred_eq, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨m - j, ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega),
          ZMod.natCast_self, zero_sub]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨(((m - i : ℕ) : ℤ) : ZMod m), ⟨m - i, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega),
          ZMod.natCast_self, zero_sub, neg_neg]
    rw [← hneg_B, ← Set.image_comp,
      show ((· * (r : ZMod m)) ∘ Neg.neg : ZMod m → ZMod m) = Neg.neg ∘ (· * (r : ZMod m)) by
        ext x; simp [neg_mul],
      Set.image_comp, hB_mul]
  let c' : ℕ := if 2 * c < m then c else m - (c + 1)
  have hc'_bounds : 1 ≤ c' ∧ 2 * c' < m := by
    dsimp only [c']
    split_ifs with hlt <;> omega
  have hc'_mul : (· * (r : ZMod m)) '' A c' = A c' := by
    have hAc : (· * (r : ZMod m)) '' A c = A c := by
      ext x
      simp only [Set.mem_image, A, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact (Set.ext_iff.mp hset (((i : ℤ) : ZMod m) * (r : ZMod m))).mpr ⟨i, hi, rfl⟩
      · intro hx
        obtain ⟨i, hi, rfl⟩ := (Set.ext_iff.mp hset x).mp hx
        exact ⟨((i : ℤ) : ZMod m), ⟨i, hi, rfl⟩, rfl⟩
    dsimp only [c']
    split_ifs with hlt
    · exact hAc
    · exact hA_mul c hc1 hcm hAc
  by_contra hr1
  let r₀ : ℕ := (r : ZMod m).val
  have hr₀_pos : 0 < r₀ := unitsMap_val_pos_of_two_le (by omega) r
  have hr₀_lt : r₀ < m := ZMod.val_lt _
  have hr₀_ge2 : 2 ≤ r₀ := by
    by_contra hlt2
    have hr₀1 : r₀ = 1 := by omega
    apply hr1
    apply Units.ext
    apply ZMod.val_injective
    rw [Units.val_one, ZMod.val_one]
    exact hr₀1
  have hr₀_mem : (r : ZMod m) ∈ A c' := by
    rw [← hc'_mul]
    exact ⟨((1 : ℤ) : ZMod m), ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hc'_bounds.1⟩, rfl⟩, by simp⟩
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := hr₀_mem
  rw [Finset.mem_Icc] at hi₀
  have hr₀_le_c' : r₀ ≤ c' := by
    have hval := congrArg ZMod.val hi₀_eq
    rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    dsimp only [r₀]; omega
  let d : ℕ := c' / r₀
  have hd_mul_le : d * r₀ ≤ c' := Nat.div_mul_le_self c' r₀
  have hd_lt_c' : d < c' := by
    have : d * 2 ≤ d * r₀ := Nat.mul_le_mul_left d hr₀_ge2
    omega
  have hc'_lt_succ : c' < (d + 1) * r₀ := by
    have hrem := Nat.mod_lt c' hr₀_pos
    have hdiv := Nat.div_add_mod c' r₀
    dsimp only [d] at hdiv ⊢
    nlinarith
  have hsucc_lt_m : (d + 1) * r₀ < m := by
    have : (d + 1) * r₀ = d * r₀ + r₀ := by ring
    omega
  have hsucc_mem : (((d + 1 : ℕ) : ℤ) : ZMod m) * (r : ZMod m) ∈ A c' := by
    rw [← hc'_mul]
    exact ⟨(((d + 1 : ℕ) : ℤ) : ZMod m),
      ⟨d + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos d, Nat.succ_le_of_lt hd_lt_c'⟩, rfl⟩, rfl⟩
  obtain ⟨j, hj, hj_eq⟩ := hsucc_mem
  rw [Finset.mem_Icc] at hj
  have hj_val := congrArg ZMod.val hj_eq
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.val_natCast, ZMod.val_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : j < m), Nat.mod_eq_of_lt (by omega : d + 1 < m),
    Nat.mod_eq_of_lt hsucc_lt_m] at hj_val
  omega

/-- If `2 ≤ k, l`, `max k l ≤ m`, and `(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1`, then any
simplex multiplier `r ∈ simplexMultipliers k l m` satisfies `r = 1 ∨ r = -1`. -/
theorem simplexMultipliers_subset_pair_of_max_le {k l m : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : max k l ≤ m)
    (hsum : (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m < 1)
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ}
    (hr : r ∈ simplexMultipliers k l m) :
    r = 1 ∨ r = -1 := by
  let N := Nat.lcm (Nat.lcm k l) m
  have hN0 : N ≠ 0 := Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)) (by omega)
  have hm2 : 2 ≤ m := le_trans hk (le_trans (le_max_left k l) hm)
  have hm4 : 4 ≤ m := by
    by_contra hm3
    have hk3 : k ≤ 3 := le_trans (le_max_left k l) (by omega)
    have hl3 : l ≤ 3 := le_trans (le_max_right k l) (by omega)
    have h1 : (1 : ℚ) / 3 ≤ (1 : ℚ) / k :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk3)
    have h2 : (1 : ℚ) / 3 ≤ (1 : ℚ) / l :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl3)
    have h3 : (1 : ℚ) / 3 ≤ (1 : ℚ) / m :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show m ≤ 3 by omega))
    linarith
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨hN0⟩
  have : Fact (1 < k) := ⟨by omega⟩
  have : Fact (1 < l) := ⟨by omega⟩
  let x₀ : AddCircle (1 : ℚ) := (((1 : ℚ) / k : ℚ) : AddCircle (1 : ℚ))
  let y₀ : AddCircle (1 : ℚ) := (((1 : ℚ) / l : ℚ) : AddCircle (1 : ℚ))
  have hx₀ : x₀ ∈ circleTorsionSubgroup k := div_nat_mem_circleTorsionSubgroup 1 k
  have hy₀ : y₀ ∈ circleTorsionSubgroup l := div_nat_mem_circleTorsionSubgroup 1 l
  have hr_forall := mem_simplexMultipliers_iff_forall.mp hr
  have hneg_mem : -r ∈ simplexMultipliers k l m := by
    rw [← burnsideMultipliers_psl2r_eq_simplexMultipliers hk hl hm2,
      burnsideMultipliers_eq_quasiBurnsideMultipliers, SetLike.mem_coe, neg_eq_neg_one_mul]
    refine (quasiBurnsideMultipliers PSL(2, ℝ) k l m).mul_mem
      (neg_one_mem_quasiBurnsideMultipliers PSL(2, ℝ) k l m) ?_
    rwa [← SetLike.mem_coe, ← burnsideMultipliers_eq_quasiBurnsideMultipliers,
      burnsideMultipliers_psl2r_eq_simplexMultipliers hk hl hm2]
  have hex_sign : ∃ r' : (ZMod N)ˣ, (r' = r ∨ r' = -r) ∧ r' ∈ simplexMultipliers k l m ∧
      ∀ z ∈ circleTorsionSubgroup m,
        (ratCircleToRealCircle x₀, ratCircleToRealCircle y₀, ratCircleToRealCircle z) ∈
          openSimplexTorus →
        (ratCircleToRealCircle ((r' : ZMod N).val • x₀),
         ratCircleToRealCircle ((r' : ZMod N).val • y₀),
         ratCircleToRealCircle ((r' : ZMod N).val • z)) ∈ openSimplexTorus := by
    by_cases hneg_ex : ∃ z₀ ∈ circleTorsionSubgroup m,
        (ratCircleToRealCircle x₀, ratCircleToRealCircle y₀, ratCircleToRealCircle z₀) ∈
          openSimplexTorus ∧
        (ratCircleToRealCircle ((r : ZMod N).val • x₀),
         ratCircleToRealCircle ((r : ZMod N).val • y₀),
         ratCircleToRealCircle ((r : ZMod N).val • z₀)) ∈ -openSimplexTorus
    · obtain ⟨z₀, hz₀m, hz₀S, hz₀_negS⟩ := hneg_ex
      obtain ⟨_, _, _, hgt2⟩ := mem_neg_openSimplexTorus_iff.mp hz₀_negS
      have hγ₀_lt : (AddCircle.equivIco (1 : ℝ) 0
          (ratCircleToRealCircle ((r : ZMod N).val • z₀)) : ℝ) < 1 :=
        (AddCircle.equivIco (1 : ℝ) 0 _).2.2.trans_eq (zero_add 1)
      refine ⟨-r, Or.inr rfl, hneg_mem, fun z hzm hzS ↦ ?_⟩
      have hrp := (hr_forall (x₀, y₀, z) ⟨⟨hx₀, hy₀, hzm⟩, Or.inl hzS⟩).2
      change ((-r : (ZMod N)ˣ) : ZMod N).val • (x₀, y₀, z) ∈
        ratTorusTorsionToReal ⁻¹' openSimplexTorus
      rw [unit_val_nsmul_torus_neg hN0 r ⟨hx₀, hy₀, hzm⟩, Set.mem_preimage, map_neg]
      change -(ratTorusTorsionToReal ((r : ZMod N).val • (x₀, y₀, z))) ∈ openSimplexTorus
      rcases hrp with hS' | hnegS'
      · simp only [ratTorusTorsionToReal_apply, Prod.smul_mk] at hS'
        obtain ⟨_, _, _, hlt1⟩ := mem_openSimplexTorus_iff.mp hS'
        have hγ_pos : 0 ≤ (AddCircle.equivIco (1 : ℝ) 0
            (ratCircleToRealCircle ((r : ZMod N).val • z)) : ℝ) :=
          (AddCircle.equivIco (1 : ℝ) 0 _).2.1
        exfalso; linarith
      · exact hnegS'
    · push Not at hneg_ex
      exact ⟨r, Or.inl rfl, hr, fun z hzm hzS ↦
        (hr_forall (x₀, y₀, z) ⟨⟨hx₀, hy₀, hzm⟩, Or.inl hzS⟩).2.resolve_right
          (hneg_ex z hzm hzS)⟩
  obtain ⟨r', hr'_sign, hr'_mem, hr'_S⟩ := hex_sign
  have hkl_one := unitsMap_eq_one_of_mem_simplexMultipliers hk hl hm hsum hr'_mem hr'_S
  have hk_dvd : k ∣ N := dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left (Nat.lcm k l) m)
  have hl_dvd : l ∣ N := dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left (Nat.lcm k l) m)
  have hm_dvd : m ∣ N := Nat.dvd_lcm_right (Nat.lcm k l) m
  have hxk_one : ZMod.unitsMap hk_dvd r' = 1 := by
    rw [show ZMod.unitsMap hk_dvd = (ZMod.unitsMap (Nat.dvd_lcm_left k l)).comp
      (ZMod.unitsMap (Nat.dvd_lcm_left (Nat.lcm k l) m)) from (ZMod.unitsMap_comp _ _).symm,
      MonoidHom.comp_apply, hkl_one, map_one]
  have hyl_one : ZMod.unitsMap hl_dvd r' = 1 := by
    rw [show ZMod.unitsMap hl_dvd = (ZMod.unitsMap (Nat.dvd_lcm_right k l)).comp
      (ZMod.unitsMap (Nat.dvd_lcm_left (Nat.lcm k l) m)) from (ZMod.unitsMap_comp _ _).symm,
      MonoidHom.comp_apply, hkl_one, map_one]
  have hx₀_fix : (r' : ZMod N).val • x₀ = x₀ := by
    dsimp only [x₀]
    rw [unit_val_nsmul_one_div hk_dvd hN0 hk r', hxk_one, Units.val_one, ZMod.val_one, Nat.cast_one]
  have hy₀_fix : (r' : ZMod N).val • y₀ = y₀ := by
    dsimp only [y₀]
    rw [unit_val_nsmul_one_div hl_dvd hN0 hl r', hyl_one, Units.val_one, ZMod.val_one, Nat.cast_one]
  let t : ℚ := (m : ℚ) - (1 : ℚ) * m / k - (1 : ℚ) * m / l
  let c : ℕ := (Int.ceil t - 1).toNat
  let q : (ZMod m)ˣ := ZMod.unitsMap hm_dvd r'
  have ht_gt_one : 1 < t := by
    have hmul := mul_lt_mul_of_pos_right hsum (by positivity : (0 : ℚ) < m)
    have heq : ((1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m) * m =
        (1 : ℚ) * m / k + (1 : ℚ) * m / l + 1 := by
      rw [add_mul, add_mul, one_div_mul_cancel (by positivity : (m : ℚ) ≠ 0)]; ring
    dsimp only [t]; linarith
  have ht_lt_m_sub_one : t < (m : ℚ) - 1 := by
    have hk_le_m : (k : ℚ) ≤ m := by exact_mod_cast le_trans (le_max_left k l) hm
    have h1 : (1 : ℚ) ≤ (1 : ℚ) * m / k := by
      rw [one_mul]; exact (one_le_div (by positivity)).mpr hk_le_m
    have h2 : 0 < (1 : ℚ) * m / l := by positivity
    dsimp only [t]; linarith
  have hc1 : 1 ≤ c := by
    have : (1 : ℤ) < Int.ceil t := Int.lt_ceil.mpr ht_gt_one; dsimp only [c]; omega
  have hcm : c ≤ m - 2 := by
    have hceil_le : Int.ceil t ≤ (m - 1 : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast ht_lt_m_sub_one.le)
    dsimp only [c]; omega
  have hico_one : ∀ d : ℕ, 1 < d →
      (AddCircle.equivIco (1 : ℝ) 0
        (ratCircleToRealCircle (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) : ℝ) = (1 : ℝ) / d :=
    fun d hd ↦ by simpa using equivIco_ratCircleToRealCircle_div_nat (c := 1) (m := d) hd
  have hiff_mem_S : ∀ i : ℕ, i < m →
      ((ratCircleToRealCircle x₀, ratCircleToRealCircle y₀,
        ratCircleToRealCircle (((i : ℚ) / m : ℚ) : AddCircle (1 : ℚ))) ∈ openSimplexTorus ↔
        i ∈ Finset.Icc 1 c) := by
    intro i him; dsimp only [x₀, y₀]
    rw [mem_openSimplexTorus_iff, hico_one k (by omega), hico_one l (by omega),
      equivIco_ratCircleToRealCircle_div_nat him, ratCircleToRealCircle_div_nat_ne_zero_iff him,
      Finset.mem_Icc, show ((1 : ℝ) / k + (1 : ℝ) / l + (i : ℝ) / m < 1) ↔
        ((1 : ℚ) / k + (1 : ℚ) / l + (i : ℚ) / m < 1) from by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; rfl]
    have hk_ne := (ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < k)).mpr (by omega)
    have hl_ne := (ratCircleToRealCircle_div_nat_ne_zero_iff (by omega : 1 < l)).mpr (by omega)
    have hm0 : (0 : ℚ) < m := by positivity
    have heq : ((1 : ℚ) / k + (1 : ℚ) / l + (i : ℚ) / m) * m =
        (1 : ℚ) * m / k + (1 : ℚ) * m / l + (i : ℚ) := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hm0.ne']; ring
    constructor
    · rintro ⟨_, _, hi0, hlt⟩
      have hmul := mul_lt_mul_of_pos_right hlt hm0
      have hi_ceil : (i : ℤ) < Int.ceil t := Int.lt_ceil.mpr
        (by push_cast; dsimp only [t]; linarith [hmul, heq, one_mul (m : ℚ)])
      dsimp only [c]; omega
    · rintro ⟨hi1, hic⟩
      have hc_eq : (c : ℤ) = Int.ceil t - 1 := by dsimp only [c]; omega
      have hlt_ceil : (i : ℤ) < Int.ceil t := by
        have := Int.ofNat_le.mpr hic; omega
      have hit : (i : ℚ) < t := by
        have h1 := Int.lt_ceil.mp hlt_ceil; push_cast at h1; exact h1
      have hmul : ((1 : ℚ) / k + (1 : ℚ) / l + (i : ℚ) / m) * m < 1 * m := by
        dsimp only [t] at hit; linarith [heq, one_mul (m : ℚ)]
      exact ⟨hk_ne, hl_ne, Nat.pos_of_ne_zero (by omega), lt_of_mul_lt_mul_right hmul hm0.le⟩
  have hmul_sub : ∀ i ∈ Finset.Icc 1 c,
      ((i : ℤ) : ZMod m) * (q : ZMod m) ∈ {((j : ℤ) : ZMod m) | j ∈ Finset.Icc 1 c} := by
    intro i hi
    have hi_bounds := Finset.mem_Icc.mp hi; have him : i < m := by omega
    have hrzS := hr'_S (((i : ℚ) / m : ℚ) : AddCircle (1 : ℚ))
      (div_nat_mem_circleTorsionSubgroup i m) ((hiff_mem_S i him).mpr hi)
    rw [hx₀_fix, hy₀_fix] at hrzS
    let j : ℕ := (i * (q : ZMod m).val) % m; have hjm : j < m := Nat.mod_lt _ (by omega)
    have hrz_eq : (r' : ZMod N).val • (((i : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) =
        (((j : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) := by
      have hcast : (((r' : ZMod N).val * i : ℕ) : ZMod m) = (j : ZMod m) := by
        dsimp only [j, q]
        rw [Nat.cast_mul, ← ZMod.cast_natCast hm_dvd, ZMod.natCast_zmod_val,
          ← ZMod.unitsMap_val hm_dvd, ZMod.natCast_mod, Nat.cast_mul, mul_comm,
          ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcast
      have htor := div_nat_mem_circleTorsionSubgroup 1 m
      rw [mem_circleTorsionSubgroup_iff] at htor; simp only [Nat.cast_one] at htor
      have hdiv_eq : ∀ n : ℕ, (((n : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) =
          n • (((1 : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) := fun n ↦ by
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
      rw [hdiv_eq i, hdiv_eq j, ← mul_nsmul', ← Nat.div_add_mod ((r' : ZMod N).val * i) m, hcast]
      conv_rhs => rw [← Nat.div_add_mod j m]
      rw [add_nsmul, add_nsmul, mul_comm m _, mul_nsmul', mul_comm m _, mul_nsmul',
        htor, smul_zero, smul_zero, zero_add]
    rw [hrz_eq] at hrzS
    refine ⟨j, (hiff_mem_S j hjm).mp hrzS, ?_⟩
    dsimp only [j, q]
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, mul_comm]
  have hset_eq : {((i : ℤ) : ZMod m) | i ∈ Finset.Icc 1 c} =
      {((i : ℤ) : ZMod m) * (q : ZMod m) | i ∈ Finset.Icc 1 c} := by
    let F₁ : Finset (ZMod m) := (Finset.Icc 1 c).image (fun i : ℕ ↦ ((i : ℤ) : ZMod m))
    let F₂ : Finset (ZMod m) :=
      (Finset.Icc 1 c).image (fun i : ℕ ↦ ((i : ℤ) : ZMod m) * (q : ZMod m))
    have hF₂_sub : F₂ ⊆ F₁ := by
      rintro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases hmul_sub i hi with ⟨j, hj, hji⟩; exact Finset.mem_image.mpr ⟨j, hj, hji⟩
    have hcard : F₁.card ≤ F₂.card := by
      refine le_trans Finset.card_image_le
        (ge_of_eq (Finset.card_image_of_injOn fun i hi j hj h ↦ ?_))
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have h' := congrArg (· * ((q⁻¹ : (ZMod m)ˣ) : ZMod m)) h
      simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
        Int.cast_natCast] at h'
      have hval := congrArg ZMod.val h'
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < m),
        Nat.mod_eq_of_lt (by omega : j < m)] at hval
    have hF_eq : F₁ = F₂ := (Finset.eq_of_subset_of_card_le hF₂_sub hcard).symm
    ext x; simpa [F₁, F₂] using Finset.ext_iff.mp hF_eq x
  have hq_one : q = 1 := unit_eq_one_of_Icc_mul_eq (by omega) hc1 hcm q hset_eq
  have hr'_one : r' = 1 := by
    apply unitsMap_pair_injective (Nat.lcm_pos (by omega) (by omega)) (by omega : 1 ≤ m)
    rw [Prod.ext_iff]; dsimp only; rw [map_one, map_one]; exact ⟨hkl_one, hq_one⟩
  rcases hr'_sign with rfl | rfl
  · exact Or.inl hr'_one
  · exact Or.inr (neg_eq_iff_eq_neg.mp hr'_one)

end Papers.arxiv_2505_06130
