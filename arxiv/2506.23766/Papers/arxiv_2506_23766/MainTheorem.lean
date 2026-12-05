module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766 (v2), https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.IntegralBasis
public import Papers.arxiv_2506_23766.TorusOrbits
public import Papers.arxiv_2506_23766.CarefreeLocal
public import Papers.arxiv_2506_23766.PureQuarticIso
public import Papers.arxiv_2506_23766.CarefreeBoxes
public import Papers.arxiv_2506_23766.TorusMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Distribution Theorem for Shapes of Pure Quartic Number Fields

This file assembles Theorem 1.4 (`Main theorem`) of Das–Kala–Mukhopadhyay–Ray
(`arXiv:2506.23766v2`) from the Funakura integral basis and discriminant formula
(`IntegralBasis.lean`), the `GL_3(ℤ)` torus-orbit shape parametrization (`TorusOrbits.lean`),
the local CRT fiber counts and odd-prime Euler constant (`CarefreeLocal.lean`), the analytic
carefree sieve and box inclusion–exclusion (`CarefreeSieve.lean`, `CarefreeBoxes.lean`), the 2D
Dirac-product measure `hatMu` (`TorusMeasure.lean`), and the field isomorphism classification
(`PureQuarticIso.lean`).

## Main declarations

* `Papers.arxiv_2506_23766.discAbs`, `discAbs_eq_abs_discr`, `discAbs_le_iff`: discriminant
  magnitude formula and threshold equivalence `|Δ_m| ≤ X ↔ |a| b^(2/3) c ≤ 2^(-r_*/3) X^(1/3)`.
* `Papers.arxiv_2506_23766.countingTripleSetIoc`, `countingTripleSetClosed`,
  `main_theorem_triples_Ioc`, `main_theorem_triples_closed`: Theorem 1.4 for `(i')–(iv')`
  normal-form triples across all five Funakura types and both signs `±m > 0`.
* `Papers.arxiv_2506_23766.typeIsoDensity`, `psiIsoTrue`, `psiIsoTrue_sub_eq_sum_Ioc`,
  `countingFunakuraSetIoc`, `countingFunakuraSetClosed`, `isoClassBoxSetIoc`,
  `isoClassBoxSetClosed`, `main_theorem_isoClasses_Ioc`, `main_theorem_isoClasses_closed`:
  Theorem 1.4 for genuine field isomorphism classes `PureQuarticIsoClass`, including the small
  even-`a` Type II contribution.
* `Papers.arxiv_2506_23766.integral_ratio_mul_psi`, `integral_ratio_mul_psi_eq`: reduced 1D
  `x₁`-integral identity for the Theorem 1.4 constant (`Apr_14.tex:447`).
* `Papers.arxiv_2506_23766.integral_hatMu_typeIsoDensity_Icc_Ioc`,
  `integral_hatMu_typeIsoDensity_Ico_Ioc`, `main_theorem_triples_Ioc_hatMu`,
  `main_theorem_triples_Ico_Ioc_hatMu`, `main_theorem_triples_closed_hatMu`,
  `main_theorem_isoClasses_Ioc_hatMu`, `main_theorem_isoClasses_Ico_Ioc_hatMu`,
  `main_theorem_isoClasses_closed_hatMu`: full 2D Dirac-product measure `hatMu` integral
  formulations of Theorem 1.4 (`Apr_14.tex:434-467`).
* `Papers.arxiv_2506_23766.mem_canonicalTorusOrbit_of_mem_countingTripleSetIoc`: torus-orbit
  shape membership for every counted triple.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Theorem 1.4 (`Apr_14.tex:434-467`) and Proof of Theorem 1.4 (`Apr_14.tex:1409-1427`) of
  `Apr_14.tex` (`arXiv:2506.23766v2`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2506_23766

/-! ### Section 1: Discriminant threshold and Theorem 1.4 for normal-form triples -/

/-- Absolute value formula for the discriminant of a pure quartic field of type `t`:
`|Δ_m| = 2^(r_*) * |a|^3 * b^2 * c^3`. -/
def discAbs (t : QuarticType) (a b c : ℤ) : ℝ :=
  (2 : ℝ) ^ discTwoExp t * |(a : ℝ)| ^ 3 * (b : ℝ) ^ 2 * (c : ℝ) ^ 3

/-- Definitional unfolding of `discAbs`. -/
theorem discAbs_def (t : QuarticType) (a b c : ℤ) :
    discAbs t a b c = (2 : ℝ) ^ discTwoExp t * |(a : ℝ)| ^ 3 * (b : ℝ) ^ 2 * (c : ℝ) ^ 3 := by
  rfl

/-- By Corollary 3.2, `|discr (PureQuarticField (tripleValue a b c))| = discAbs t a b c` for
every Funakura-normal triple `(a, b, c)`. -/
theorem discAbs_eq_abs_discr {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    |(NumberField.discr (PureQuarticField (tripleValue a b c)) : ℝ)| =
      discAbs (quarticTypeOf (tripleValue a b c)) a b c := by
  have hT := ((isFunakuraNormal_iff a b c).mp hF).1
  rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, hb, hc, _, _, _⟩
  rw [discr_pureQuarticField_of_isFunakuraNormal hF, discAbs_def]
  push_cast
  have hb0 : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hc0 : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  simp only [abs_mul, abs_neg, abs_pow, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    abs_of_pos hb0, abs_of_pos hc0]

/-- Threshold equivalence: `discAbs t a b c ≤ X ↔ |a| * b^(2/3) * c ≤ 2^(-r_*/3) * X^(1/3)`. -/
theorem discAbs_le_iff (t : QuarticType) {a b c : ℤ} {X : ℝ}
    (hX : 0 < X) (hb : 0 < b) (hc : 0 < c) :
    discAbs t a b c ≤ X ↔
      |(a : ℝ)| * (b : ℝ) ^ ((2 : ℝ) / 3) * (c : ℝ) ≤
        (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have _hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ discTwoExp t := by positivity
  have hlhs_nn : 0 ≤ |(a : ℝ)| * (b : ℝ) ^ ((2 : ℝ) / 3) * (c : ℝ) := by positivity
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3) := by positivity
  have hlhs_cube : (|(a : ℝ)| * (b : ℝ) ^ ((2 : ℝ) / 3) * (c : ℝ)) ^ 3 =
      |(a : ℝ)| ^ 3 * (b : ℝ) ^ 2 * (c : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((b : ℝ) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul hbR.le]
    norm_num
  have hrhs_cube : ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)) ^ 3 =
      ((2 : ℝ) ^ discTwoExp t)⁻¹ * X := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (X ^ _) 3, ← Real.rpow_mul hX.le]
    have hexp : -(discTwoExp t : ℝ) / 3 * (3 : ℕ) = -((discTwoExp t : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [← pow_le_pow_iff_left₀ hlhs_nn hrhs_nn (by decide : 3 ≠ 0), hlhs_cube, hrhs_cube,
    discAbs_def, mul_assoc ((2 : ℝ) ^ discTwoExp t), mul_assoc ((2 : ℝ) ^ discTwoExp t)]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr h2pos.le)
    simpa [← mul_assoc, h2pos.ne'] using hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h h2pos.le
    simpa [← mul_assoc, h2pos.ne'] using hmul

/-- Normal-form triples `(a, b, c)` of type `t` and sign `pos` with `discAbs t a b c ≤ X`,
`|a| / c ∈ [R₁', R₁]`, and `b ∈ (R₂', R₂]`. -/
def countingTripleSetIoc (t : QuarticType) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ) :
    Set (ℤ × ℤ × ℤ) :=
  { u | IsLargeACNormal u.1 u.2.1 u.2.2 ∧
        ¬ (8 : ℤ) ∣ tripleValue u.1 u.2.1 u.2.2 ∧
        (if pos then 0 < u.1 else u.1 < 0) ∧
        quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
        discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
        R₁' ≤ |(u.1 : ℝ)| / (u.2.2 : ℝ) ∧ |(u.1 : ℝ)| / (u.2.2 : ℝ) ≤ R₁ ∧
        R₂' < (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ }

/-- Membership characterization for `countingTripleSetIoc`. -/
@[simp]
theorem mem_countingTripleSetIoc_iff (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (u : ℤ × ℤ × ℤ) :
    u ∈ countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X ↔
      IsLargeACNormal u.1 u.2.1 u.2.2 ∧ ¬ (8 : ℤ) ∣ tripleValue u.1 u.2.1 u.2.2 ∧
      (if pos then 0 < u.1 else u.1 < 0) ∧ quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
      discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
      R₁' ≤ |(u.1 : ℝ)| / (u.2.2 : ℝ) ∧ |(u.1 : ℝ)| / (u.2.2 : ℝ) ≤ R₁ ∧
      R₂' < (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ := by
  rfl

/-- Normal-form triples `(a, b, c)` of type `t` and sign `pos` with `discAbs t a b c ≤ X`,
`|a| / c ∈ [R₁', R₁]`, and `b ∈ [R₂', R₂]`. -/
def countingTripleSetClosed (t : QuarticType) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ) :
    Set (ℤ × ℤ × ℤ) :=
  { u | IsLargeACNormal u.1 u.2.1 u.2.2 ∧ ¬ (8 : ℤ) ∣ tripleValue u.1 u.2.1 u.2.2 ∧
        (if pos then 0 < u.1 else u.1 < 0) ∧ quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
        discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
        R₁' ≤ |(u.1 : ℝ)| / (u.2.2 : ℝ) ∧ |(u.1 : ℝ)| / (u.2.2 : ℝ) ≤ R₁ ∧
        R₂' ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ }

/-- Membership characterization for `countingTripleSetClosed`. -/
@[simp]
theorem mem_countingTripleSetClosed_iff (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (u : ℤ × ℤ × ℤ) :
    u ∈ countingTripleSetClosed t pos R₁' R₁ R₂' R₂ X ↔
      IsLargeACNormal u.1 u.2.1 u.2.2 ∧ ¬ (8 : ℤ) ∣ tripleValue u.1 u.2.1 u.2.2 ∧
      (if pos then 0 < u.1 else u.1 < 0) ∧ quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
      discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
      R₁' ≤ |(u.1 : ℝ)| / (u.2.2 : ℝ) ∧ |(u.1 : ℝ)| / (u.2.2 : ℝ) ≤ R₁ ∧
      R₂' ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ := by
  rfl

private lemma tendsto_discThreshold_atTop (t : QuarticType) :
    Tendsto (fun X : ℝ ↦ (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3))
      atTop atTop :=
  Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (by positivity))

private lemma ncard_biUnion_finset_eq {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hEq : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x := by ext y; simp
    have hdisj' : Disjoint (f a) (⋃ x ∈ t, f x) := by
      rw [Set.disjoint_iUnion_right]; intro x; rw [Set.disjoint_iUnion_right]; intro hxt
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxt)) (fun h ↦ hat (h ▸ hxt))
    rw [hEq, Set.ncard_union_eq hdisj' (hfin a (Finset.mem_insert_self a t))
      (t.finite_toSet.biUnion fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))]
    congr 1; exact ih (hdisj.subset (by simp)) (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))

private def boxSlice (strictB : Bool) (τ : ZMod 32) (N R₁' R₁ R₂' R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  if strictB then carefreeBoxSetIoc τ N R₁' R₁ R₂' R₂
  else carefreeBoxSetClosed τ N R₁' R₁ R₂' R₂

private lemma mem_boxSlice_iff (strictB : Bool) (τ : ZMod 32) (N R₁' R₁ R₂' R₂ : ℝ)
    (u : ℤ × ℤ × ℤ) :
    u ∈ boxSlice strictB τ N R₁' R₁ R₂' R₂ ↔
      1 ≤ (u.1 : ℝ) ∧ 1 ≤ (u.2.1 : ℝ) ∧ 1 ≤ (u.2.2 : ℝ) ∧
      (u.1 : ℝ) * (u.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (u.2.2 : ℝ) ≤ N ∧
      R₁' ≤ (u.1 : ℝ) / (u.2.2 : ℝ) ∧ (u.1 : ℝ) / (u.2.2 : ℝ) ≤ R₁ ∧
      (if strictB then R₂' < (u.2.1 : ℝ) else R₂' ≤ (u.2.1 : ℝ)) ∧ (u.2.1 : ℝ) ≤ R₂ ∧
      IsCarefree u.1.natAbs u.2.1.natAbs u.2.2.natAbs ∧
      (u.1.natAbs : ZMod 32) * (u.2.1.natAbs : ZMod 32) ^ 2 *
        (u.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  cases strictB <;> simp [boxSlice]

private lemma finite_boxSlice (strictB : Bool) (τ : ZMod 32) (N : ℝ) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') : (boxSlice strictB τ N R₁' R₁ R₂' R₂).Finite := by
  cases strictB
  · exact finite_carefreeBoxSetClosed τ N hR₁'
  · exact finite_carefreeBoxSetIoc τ N hR₁'

private lemma tendsto_boxSlice_div (strictB : Bool) (τ : ZMod 32) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    let Bset : Finset ℕ := if strictB then Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊ else Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊
    Tendsto (fun M : ℝ ↦ ((boxSlice strictB τ M R₁' R₁ R₂' R₂).ncard : ℝ) / M) atTop
      (nhds ((carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
        ∑ b ∈ Bset, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) := by
  cases strictB
  · exact tendsto_carefreeBoxSetClosed_div τ hR₁' hR₁ hR₂' hR₂
  · exact tendsto_carefreeBoxSetIoc_div τ hR₁' hR₁ hR₂' hR₂

private def countingTripleSlice (strictB : Bool) (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) : Set (ℤ × ℤ × ℤ) :=
  if strictB then countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X
  else countingTripleSetClosed t pos R₁' R₁ R₂' R₂ X

private lemma mem_countingTripleSlice_iff (strictB : Bool) (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (u : ℤ × ℤ × ℤ) :
    u ∈ countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X ↔
      IsLargeACNormal u.1 u.2.1 u.2.2 ∧ ¬ (8 : ℤ) ∣ tripleValue u.1 u.2.1 u.2.2 ∧
      (if pos then 0 < u.1 else u.1 < 0) ∧ quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
      discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
      R₁' ≤ |(u.1 : ℝ)| / (u.2.2 : ℝ) ∧ |(u.1 : ℝ)| / (u.2.2 : ℝ) ≤ R₁ ∧
      (if strictB then R₂' < (u.2.1 : ℝ) else R₂' ≤ (u.2.1 : ℝ)) ∧ (u.2.1 : ℝ) ≤ R₂ := by
  cases strictB <;> simp [countingTripleSlice]

private lemma isCarefree_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c) :
    IsCarefree a.natAbs b.natAbs c.natAbs := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, hsb, hsc, hab, hbc, hca, _, _, _, _, _⟩
  exact (isCarefree_iff_squarefree_coprime _ _ _).mpr
    ⟨Int.squarefree_natAbs.mpr hsa, Int.squarefree_natAbs.mpr hsb, Int.squarefree_natAbs.mpr hsc,
      Int.isCoprime_iff_nat_coprime.mp hab, Int.isCoprime_iff_nat_coprime.mp hbc,
      Int.isCoprime_iff_nat_coprime.mp hca⟩

private lemma not_eight_dvd_of_mem_typeResidues {m : ℤ} {t : QuarticType}
    (hm : (m : ZMod 32) ∈ typeResidues t) : ¬ (8 : ℤ) ∣ m := by
  rw [mem_typeResidues_iff] at hm; intro h8; apply hm.1
  have hv : (((m : ZMod 32).val : ℤ)) = m % 32 := by simpa using ZMod.val_intCast m (n := 32)
  have hZ : (m % 32) % 8 = 0 := by
    rw [Int.emod_emod_of_dvd m (by decide : (8 : ℤ) ∣ 32)]; exact Int.emod_eq_zero_of_dvd h8
  rw [← hv] at hZ; exact_mod_cast hZ

private lemma countingTripleSlice_ncard_bounds (strictB : Bool) (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (hR₁' : 1 ≤ R₁') (hX : 0 < X) :
    let N := (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)
    let S : Finset (ZMod 32) := if pos then typeResidues t else (typeResidues t).image Neg.neg
    let U := ⋃ τ ∈ S, boxSlice strictB τ N R₁' R₁ R₂' R₂
    (countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).Finite ∧
      (countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard ≤ U.ncard ∧
      U.ncard ≤ (countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard + (⌊R₂⌋₊ + 1) := by
  intro N S U
  let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun u ↦ (if pos then u.1 else -u.1, u.2.1, u.2.2)
  have hφ_inv : ∀ u, φ (φ u) = u := fun ⟨a, b, c⟩ ↦ by cases pos <;> simp [φ]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hφ_inv
  have hfinU : U.Finite := S.finite_toSet.biUnion fun τ _ ↦ finite_boxSlice strictB τ N hR₁'
  have hsub_img : φ '' countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X ⊆ U := by
    rintro _ ⟨⟨a, b, c⟩, hu, rfl⟩
    rcases (mem_countingTripleSlice_iff strictB t pos R₁' R₁ R₂' R₂ X _).mp hu with
      ⟨hL, h8, hsign, htype, hdisc, hr1, hr2, hb_lo, hb_hi⟩
    have hT := ((isLargeACNormal_iff a b c).mp hL).1
    rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, hb, hc, _, _, _⟩
    have hnat_a : (if pos then a else -a).natAbs = a.natAbs := by cases pos <;> simp
    have haR : ((if pos then a else -a : ℤ) : ℝ) = |(a : ℝ)| := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg] at hsign ⊢
        exact (abs_of_neg (Int.cast_lt_zero.mpr hsign)).symm
      · simp only [↓reduceIte] at hsign ⊢; exact (abs_of_pos (Int.cast_pos.mpr hsign)).symm
    let τ : ZMod 32 := (a.natAbs : ZMod 32) * (b.natAbs : ZMod 32) ^ 2 * (c.natAbs : ZMod 32) ^ 3
    have hτS : τ ∈ S := by
      have hres := (mem_typeResidues_iff_of_not_eight_dvd h8 t).mpr htype
      rw [tripleValue_def] at hres
      cases pos
      · simp only [S, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
        simp only [Bool.false_eq_true, ↓reduceIte] at hsign
        refine ⟨-τ, ?_, neg_neg τ⟩
        have htv : ((a * b ^ 2 * c ^ 3 : ℤ) : ZMod 32) = -τ := by
          rw [show a = -(a.natAbs : ℤ) by omega, show b = (b.natAbs : ℤ) by omega,
            show c = (c.natAbs : ℤ) by omega]; push_cast; simp [τ]
        exact htv ▸ hres
      · simp only [S, ↓reduceIte]; simp only [↓reduceIte] at hsign
        have htv : ((a * b ^ 2 * c ^ 3 : ℤ) : ZMod 32) = τ := by
          rw [show a = (a.natAbs : ℤ) by omega, show b = (b.natAbs : ℤ) by omega,
            show c = (c.natAbs : ℤ) by omega]; push_cast; simp [τ]
        exact htv ▸ hres
    refine Set.mem_biUnion hτS ((mem_boxSlice_iff strictB τ N R₁' R₁ R₂' R₂ _).mpr ?_)
    refine ⟨by exact_mod_cast (show (1 : ℤ) ≤ if pos then a else -a by
        cases pos <;> simp at hsign ⊢ <;> omega),
      by exact_mod_cast (show (1 : ℤ) ≤ b by omega),
      by exact_mod_cast (show (1 : ℤ) ≤ c by omega),
      by rw [haR]; exact (discAbs_le_iff t hX hb hc).mp hdisc, haR ▸ hr1, haR ▸ hr2,
      hb_lo, hb_hi, hnat_a ▸ isCarefree_of_isTripleNorm hT, by simp [φ, hnat_a, τ]⟩
  let E : Set (ℤ × ℤ × ℤ) := { u ∈ U | u.1 = 1 ∧ u.2.2 = 1 }
  have hU_sub : U ⊆ (φ '' countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X) ∪ E := by
    intro ⟨a, b, c⟩ hu
    by_cases h11 : a = 1 ∧ c = 1
    · exact Or.inr ⟨hu, h11⟩
    · left; refine ⟨φ (a, b, c), ?_, hφ_inv (a, b, c)⟩
      rcases Set.mem_iUnion₂.mp hu with ⟨τ, hτS, hbox⟩
      rcases (mem_boxSlice_iff strictB τ N R₁' R₁ R₂' R₂ _).mp hbox with
        ⟨ha1, hb1, hc1, hprod, hr1, hr2, hb_lo, hb_hi, hcf, hτeq⟩
      have ha_pos : 0 < a := by exact_mod_cast (show (0 : ℝ) < (a : ℝ) by linarith)
      have hb_pos : 0 < b := by exact_mod_cast (show (0 : ℝ) < (b : ℝ) by linarith)
      have hc_pos : 0 < c := by exact_mod_cast (show (0 : ℝ) < (c : ℝ) by linarith)
      have ha_eq : a = (a.natAbs : ℤ) := by omega
      have hb_eq : b = (b.natAbs : ℤ) := by omega
      have hc_eq : c = (c.natAbs : ℤ) := by omega
      have hca_le : c.natAbs ≤ a.natAbs := by
        have hleZ : c ≤ a := by exact_mod_cast (one_le_div (by linarith)).mp (hR₁'.trans hr1)
        omega
      have hT : IsTripleNorm (if pos then a else -a) b c := by
        have ha' : 0 < a.natAbs := Int.natAbs_pos.mpr ha_pos.ne'
        have hb' : 0 < b.natAbs := Int.natAbs_pos.mpr hb_pos.ne'
        have hc' : 0 < c.natAbs := Int.natAbs_pos.mpr hc_pos.ne'
        cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ha_eq, hb_eq, hc_eq]
          exact (isTripleNorm_neg_natCast_iff ha' hb' hc').mpr
            ⟨hcf, fun ⟨_h1, _, _h2⟩ ↦ h11 ⟨by omega, by omega⟩⟩
        · simp only [↓reduceIte]; rw [ha_eq, hb_eq, hc_eq]
          exact (isTripleNorm_natCast_iff ha' hb' hc').mpr
            ⟨hcf, fun ⟨_h1, _h2⟩ ↦ h11 ⟨by omega, by omega⟩⟩
      have hL : IsLargeACNormal (if pos then a else -a) b c :=
        (isLargeACNormal_iff _ _ _).mpr ⟨hT, by
          cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte]; intro h1; exact h11 ⟨h1, by omega⟩,
          by cases pos <;> simpa using hca_le⟩
      have htv_mod : (tripleValue (if pos then a else -a) b c : ZMod 32) ∈ typeResidues t := by
        rw [tripleValue_def]
        have hca : (a : ZMod 32) = (a.natAbs : ZMod 32) := by
          conv_lhs => rw [ha_eq]; exact Int.cast_natCast _
        have hcb : (b : ZMod 32) = (b.natAbs : ZMod 32) := by
          conv_lhs => rw [hb_eq]; exact Int.cast_natCast _
        have hcc : (c : ZMod 32) = (c.natAbs : ZMod 32) := by
          conv_lhs => rw [hc_eq]; exact Int.cast_natCast _
        cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [S, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hτS
          rcases hτS with ⟨τ₀, hτ₀, rfl⟩
          have hcast : ((-a * b ^ 2 * c ^ 3 : ℤ) : ZMod 32) = τ₀ := by
            push_cast; rw [hca, hcb, hcc]
            have hneg : -(a.natAbs : ZMod 32) * (b.natAbs : ZMod 32) ^ 2 *
                (c.natAbs : ZMod 32) ^ 3 =
                -((a.natAbs : ZMod 32) * (b.natAbs : ZMod 32) ^ 2 *
                  (c.natAbs : ZMod 32) ^ 3) := by ring
            rw [hneg, hτeq, neg_neg]
          exact hcast.symm ▸ hτ₀
        · simp only [↓reduceIte]; simp only [S, ↓reduceIte] at hτS
          have hcast : ((a * b ^ 2 * c ^ 3 : ℤ) : ZMod 32) = τ := by
            push_cast; rw [hca, hcb, hcc]; exact hτeq
          exact hcast.symm ▸ hτS
      have h8 := not_eight_dvd_of_mem_typeResidues htv_mod
      have habs : |((if pos then a else -a : ℤ) : ℝ)| = (a : ℝ) := by
        cases pos <;> simp [abs_of_pos (show (0 : ℝ) < (a : ℝ) by linarith)]
      refine (mem_countingTripleSlice_iff strictB t pos R₁' R₁ R₂' R₂ X _).mpr
        ⟨hL, h8, by cases pos <;> simp [φ] <;> omega,
          (mem_typeResidues_iff_of_not_eight_dvd h8 t).mp htv_mod,
          (discAbs_le_iff t hX hb_pos hc_pos).mpr (by rw [habs]; exact hprod),
          by rw [habs]; exact hr1, by rw [habs]; exact hr2, hb_lo, hb_hi⟩
  have hE_le : E.ncard ≤ ⌊R₂⌋₊ + 1 := by
    let g : ℤ × ℤ × ℤ → ℕ := fun u ↦ u.2.1.natAbs
    have hfinE : E.Finite := hfinU.subset fun _ h ↦ h.1
    have hmaps : Set.MapsTo g E ((Finset.Icc 1 ⌊R₂⌋₊ : Finset ℕ) : Set ℕ) := by
      intro ⟨a, b, c⟩ hE
      rcases Set.mem_iUnion₂.mp hE.1 with ⟨_, _, hbox⟩
      rw [mem_boxSlice_iff] at hbox
      have hb_pos : 0 < b := by exact_mod_cast (show (0 : ℝ) < (b : ℝ) by linarith [hbox.2.1])
      have hb_cast : (b.natAbs : ℝ) = (b : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb_pos.le]
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Int.natAbs_pos.mpr hb_pos.ne', Nat.le_floor (hb_cast.symm ▸ hbox.2.2.2.2.2.2.2.1)⟩
    have hinj : Set.InjOn g E := by
      intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
      rcases Set.mem_iUnion₂.mp h₁.1 with ⟨_, _, hb₁⟩
      rcases Set.mem_iUnion₂.mp h₂.1 with ⟨_, _, hb₂⟩
      rw [mem_boxSlice_iff] at hb₁ hb₂
      have hb₁p : 0 < b₁ := by exact_mod_cast (show (0 : ℝ) < (b₁ : ℝ) by linarith [hb₁.2.1])
      have hb₂p : 0 < b₂ := by exact_mod_cast (show (0 : ℝ) < (b₂ : ℝ) by linarith [hb₂.2.1])
      have : b₁ = b₂ := by simp only [g] at heq; omega
      exact Prod.ext (h₁.2.1.trans h₂.2.1.symm) (Prod.ext this (h₁.2.2.trans h₂.2.2.symm))
    calc E.ncard = hfinE.toFinset.card := Set.ncard_eq_toFinset_card _ hfinE
      _ ≤ (Finset.Icc 1 ⌊R₂⌋₊).card := Finset.card_le_card_of_injOn g
          (fun x hx ↦ hmaps (hfinE.mem_toFinset.mp hx))
          (fun x hx y hy hxy ↦ hinj (hfinE.mem_toFinset.mp hx) (hfinE.mem_toFinset.mp hy) hxy)
      _ ≤ ⌊R₂⌋₊ + 1 := by simp
  have himg_card : (φ '' countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard =
      (countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard :=
    Set.ncard_image_of_injective _ hφ_inj
  refine ⟨(hfinU.subset hsub_img).of_finite_image hφ_inj.injOn,
    himg_card ▸ Set.ncard_le_ncard hsub_img hfinU, ?_⟩
  have h1 := Set.ncard_le_ncard hU_sub
    ((hfinU.subset hsub_img).union (hfinU.subset fun _ h ↦ h.1))
  have h2 := Set.ncard_union_le (φ '' countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X) E
  rw [himg_card] at h2; omega

private lemma tendsto_finset_sum_real {α β : Type*} {l : Filter α} (s : Finset β)
    (f : β → α → ℝ) (g : β → ℝ) (hf : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (nhds (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_countingTripleSlice_div (strictB : Bool) (t : QuarticType) (pos : Bool)
    {R₁' R₁ R₂' R₂ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    let Bset : Finset ℕ := if strictB then Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊ else Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊
    Tendsto
      (fun X : ℝ ↦
        ((countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Bset, typeDensity t b * alphaTrue b)) := by
  intro Bset
  let N : ℝ → ℝ := fun X ↦ (2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)
  let S : Finset (ZMod 32) := if pos then typeResidues t else (typeResidues t).image Neg.neg
  have hsum_tendsto := tendsto_finset_sum_real S
    (fun τ M ↦ ((boxSlice strictB τ M R₁' R₁ R₂' R₂).ncard : ℝ) / M)
    (fun τ ↦ (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
      ∑ b ∈ Bset, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)
    fun τ _ ↦ tendsto_boxSlice_div strictB τ hR₁' hR₁ hR₂' hR₂
  have hlim_eq :
      (∑ τ ∈ S, (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
          ∑ b ∈ Bset, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) =
      (carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Bset, typeDensity t b * alphaTrue b := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ b ∈ Bset, ∑ τ ∈ S, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b =
        (1024 : ℝ) * (typeDensity t b * alphaTrue b) := fun b _ ↦ by
      rw [← Finset.sum_mul, typeDensity_def]
      have hS_sum : ∑ τ ∈ S, (nCarefreeCountPerB τ b : ℝ) =
          ∑ τ ∈ typeResidues t, (nCarefreeCountPerB τ b : ℝ) := by
        cases pos
        · simp only [S, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_image (fun x _ y _ h ↦ neg_inj.mp h)]
          exact Finset.sum_congr rfl fun τ _ ↦ by rw [nCarefreeCountPerB_neg]
        · rfl
      rw [hS_sum]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; ring
  rw [hlim_eq] at hsum_tendsto
  have hU_tendsto : Tendsto
      (fun X : ℝ ↦ (((⋃ τ ∈ S, boxSlice strictB τ (N X) R₁' R₁ R₂' R₂).ncard : ℝ) / N X))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Bset, typeDensity t b * alphaTrue b)) := by
    refine (hsum_tendsto.comp (tendsto_discThreshold_atTop t)).congr fun X ↦ ?_
    have hdisj : (S : Set (ZMod 32)).PairwiseDisjoint
        (fun τ ↦ boxSlice strictB τ (N X) R₁' R₁ R₂' R₂) := by
      intro τ₁ _ τ₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
      intro u hu₁ hu₂; rw [mem_boxSlice_iff] at hu₁ hu₂
      exact hne (hu₁.2.2.2.2.2.2.2.2.2.symm.trans hu₂.2.2.2.2.2.2.2.2.2)
    rw [ncard_biUnion_finset_eq S _ hdisj (fun τ _ ↦ finite_boxSlice strictB τ (N X) hR₁'),
      Nat.cast_sum, Finset.sum_div]; rfl
  have hlo : Tendsto
      (fun X : ℝ ↦ (((⋃ τ ∈ S, boxSlice strictB τ (N X) R₁' R₁ R₂' R₂).ncard : ℝ) / N X) -
        ((⌊R₂⌋₊ + 1 : ℕ) : ℝ) / N X)
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Bset, typeDensity t b * alphaTrue b)) := by
    have herr : Tendsto (fun X : ℝ ↦ ((⌊R₂⌋₊ + 1 : ℕ) : ℝ) / N X) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_discThreshold_atTop t)
    simpa using hU_tendsto.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hU_tendsto ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hNpos : 0 < N X := by dsimp only [N]; positivity
    have hbd := (countingTripleSlice_ncard_bounds strictB t pos R₁' R₁ R₂' R₂ X hR₁' hX).2.2
    have hbdR : ((⋃ τ ∈ S, boxSlice strictB τ (N X) R₁' R₁ R₂' R₂).ncard : ℝ) ≤
        ((countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) +
          ((⌊R₂⌋₊ + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hbd
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hNpos : 0 < N X := by dsimp only [N]; positivity
    exact div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr
      (countingTripleSlice_ncard_bounds strictB t pos R₁' R₁ R₂' R₂ X hR₁' hX).2.1) hNpos.le

/-- **Theorem 1.4** (normal-form triples version on `[R₁', R₁] × (R₂', R₂]`): asymptotic count of
`(i')–(iv')` triples `(a, b, c)` of Funakura type `t` and sign `pos` with `|Δ_m| ≤ X`,
`|a| / c ∈ [R₁', R₁]`, and `b ∈ (R₂', R₂]`. -/
theorem main_theorem_triples_Ioc (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') * (psiTrue t R₂ - psiTrue t R₂'))) := by
  have hfl_ge1 : 1 ≤ ⌊R₂'⌋₊ := Nat.le_floor (by simpa using hR₂')
  have hfl_le : ⌊R₂'⌋₊ ≤ ⌊R₂⌋₊ := Nat.floor_mono hR₂
  have hpsi : psiTrue t R₂ - psiTrue t R₂' =
      ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, typeDensity t b * alphaTrue b := by
    rw [psiTrue_def, psiTrue_def, sum_Icc_sub_sum_Icc_eq_sum_Ioc hfl_ge1 hfl_le]
  rw [hpsi]
  simpa [countingTripleSlice] using tendsto_countingTripleSlice_div true t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (normal-form triples version on closed `[R₁', R₁] × [R₂', R₂]`): asymptotic
count of `(i')–(iv')` triples `(a, b, c)` of Funakura type `t` and sign `pos` with `|Δ_m| ≤ X`,
`|a| / c ∈ [R₁', R₁]`, and `b ∈ [R₂', R₂]`. -/
theorem main_theorem_triples_closed (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((countingTripleSetClosed t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊, typeDensity t b * alphaTrue b)) := by
  simpa [countingTripleSlice] using tendsto_countingTripleSlice_div false t pos hR₁' hR₁ hR₂' hR₂

/-! ### Section 2: Theorem 1.4 for field isomorphism classes (`PureQuarticIsoClass`) -/

/-- `2`-adic density weight for isomorphism classes of pure quartic fields of type `t` at `b`,
accounting for the additional small even-`a` Type II fields (`|a| < c`). -/
noncomputable def typeIsoDensity (t : QuarticType) (b : ℕ) : ℝ :=
  if t = .II then
    typeDensity .II b + ((nCarefreeCountPerB 8 b + nCarefreeCountPerB 24 b : ℕ) : ℝ) / 1024
  else typeDensity t b

/-- Definitional unfolding of `typeIsoDensity`. -/
theorem typeIsoDensity_def (t : QuarticType) (b : ℕ) :
    typeIsoDensity t b =
      if t = .II then
        typeDensity .II b + ((nCarefreeCountPerB 8 b + nCarefreeCountPerB 24 b : ℕ) : ℝ) / 1024
      else typeDensity t b := by
  rfl

/-- Cumulative isomorphism-class weight
`ψ_t^{iso}(R₂) = ∑_{1 ≤ b ≤ ⌊R₂⌋} typeIsoDensity t b * α(b)`. -/
noncomputable def psiIsoTrue (t : QuarticType) (R₂ : ℝ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, typeIsoDensity t b * alphaTrue b

/-- Definitional unfolding of `psiIsoTrue`. -/
theorem psiIsoTrue_def (t : QuarticType) (R₂ : ℝ) :
    psiIsoTrue t R₂ = ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, typeIsoDensity t b * alphaTrue b := by
  rfl

/-- Funakura-normal triples `(a, b, c)` of type `t` and sign `pos` with `discAbs t a b c ≤ X`,
`max (|a| / c) (c / |a|) ∈ [R₁', R₁]`, and `b ∈ (R₂', R₂]`. -/
def countingFunakuraSetIoc (t : QuarticType) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ) :
    Set (ℤ × ℤ × ℤ) :=
  { u | IsFunakuraNormal u.1 u.2.1 u.2.2 ∧
        (if pos then 0 < u.1 else u.1 < 0) ∧
        quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
        discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
        R₁' ≤ max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ∧
        max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ≤ R₁ ∧
        R₂' < (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ }

/-- Membership characterization for `countingFunakuraSetIoc`. -/
@[simp]
theorem mem_countingFunakuraSetIoc_iff (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (u : ℤ × ℤ × ℤ) :
    u ∈ countingFunakuraSetIoc t pos R₁' R₁ R₂' R₂ X ↔
      IsFunakuraNormal u.1 u.2.1 u.2.2 ∧
      (if pos then 0 < u.1 else u.1 < 0) ∧
      quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
      discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
      R₁' ≤ max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ∧
      max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ≤ R₁ ∧
      R₂' < (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ := by
  rfl

/-- Funakura-normal triples `(a, b, c)` of type `t` and sign `pos` with `discAbs t a b c ≤ X`,
`max (|a| / c) (c / |a|) ∈ [R₁', R₁]`, and `b ∈ [R₂', R₂]`. -/
def countingFunakuraSetClosed (t : QuarticType) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ) :
    Set (ℤ × ℤ × ℤ) :=
  { u | IsFunakuraNormal u.1 u.2.1 u.2.2 ∧
        (if pos then 0 < u.1 else u.1 < 0) ∧
        quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
        discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
        R₁' ≤ max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ∧
        max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ≤ R₁ ∧
        R₂' ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ }

/-- Membership characterization for `countingFunakuraSetClosed`. -/
@[simp]
theorem mem_countingFunakuraSetClosed_iff (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (u : ℤ × ℤ × ℤ) :
    u ∈ countingFunakuraSetClosed t pos R₁' R₁ R₂' R₂ X ↔
      IsFunakuraNormal u.1 u.2.1 u.2.2 ∧
      (if pos then 0 < u.1 else u.1 < 0) ∧
      quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
      discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
      R₁' ≤ max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ∧
      max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ≤ R₁ ∧
      R₂' ≤ (u.2.1 : ℝ) ∧ (u.2.1 : ℝ) ≤ R₂ := by
  rfl

/-- Isomorphism classes of pure quartic fields corresponding to `countingFunakuraSetIoc`. -/
noncomputable def isoClassBoxSetIoc (t : QuarticType) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ) :
    Set PureQuarticIsoClass :=
  funakuraNormalEquivIsoClass ''
    { s : { u : ℤ × ℤ × ℤ // IsFunakuraNormal u.1 u.2.1 u.2.2 } |
      s.1 ∈ countingFunakuraSetIoc t pos R₁' R₁ R₂' R₂ X }

/-- Isomorphism classes of pure quartic fields corresponding to `countingFunakuraSetClosed`. -/
noncomputable def isoClassBoxSetClosed (t : QuarticType) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ) :
    Set PureQuarticIsoClass :=
  funakuraNormalEquivIsoClass ''
    { s : { u : ℤ × ℤ × ℤ // IsFunakuraNormal u.1 u.2.1 u.2.2 } |
      s.1 ∈ countingFunakuraSetClosed t pos R₁' R₁ R₂' R₂ X }

private lemma ncard_isoClass_eq {S : Set (ℤ × ℤ × ℤ)}
    (hS : ∀ u ∈ S, IsFunakuraNormal u.1 u.2.1 u.2.2) :
    (funakuraNormalEquivIsoClass ''
      { s : { u : ℤ × ℤ × ℤ // IsFunakuraNormal u.1 u.2.1 u.2.2 } | s.1 ∈ S }).ncard =
      S.ncard := by
  rw [Set.ncard_image_of_injective _ funakuraNormalEquivIsoClass.injective,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext u
  exact ⟨fun ⟨_s, hs, hsu⟩ ↦ hsu ▸ hs, fun hu ↦ ⟨⟨u, hS u hu⟩, hu, rfl⟩⟩

private def countingFunakuraSlice (strictB : Bool) (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) : Set (ℤ × ℤ × ℤ) :=
  if strictB then countingFunakuraSetIoc t pos R₁' R₁ R₂' R₂ X
  else countingFunakuraSetClosed t pos R₁' R₁ R₂' R₂ X

private lemma mem_countingFunakuraSlice_iff (strictB : Bool) (t : QuarticType) (pos : Bool)
    (R₁' R₁ R₂' R₂ X : ℝ) (u : ℤ × ℤ × ℤ) :
    u ∈ countingFunakuraSlice strictB t pos R₁' R₁ R₂' R₂ X ↔
      IsFunakuraNormal u.1 u.2.1 u.2.2 ∧
      (if pos then 0 < u.1 else u.1 < 0) ∧
      quarticTypeOf (tripleValue u.1 u.2.1 u.2.2) = t ∧
      discAbs t u.1 u.2.1 u.2.2 ≤ X ∧
      R₁' ≤ max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ∧
      max (|(u.1 : ℝ)| / (u.2.2 : ℝ)) ((u.2.2 : ℝ) / |(u.1 : ℝ)|) ≤ R₁ ∧
      (if strictB then R₂' < (u.2.1 : ℝ) else R₂' ≤ (u.2.1 : ℝ)) ∧ (u.2.1 : ℝ) ≤ R₂ := by
  cases strictB <;> simp [countingFunakuraSlice]

private lemma not_four_dvd_int_of_squarefree {a : ℤ} (hsa : Squarefree a) : ¬ (4 : ℤ) ∣ a :=
  fun ⟨k, hk⟩ ↦ Int.prime_two.not_isUnit (hsa 2 ⟨k, by rw [hk]; ring⟩)

private lemma even_and_type_II_of_isFunakuraNormal_lt {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (hlt : a.natAbs < c.natAbs) :
    Even a ∧ Odd b ∧ Odd c ∧ quarticTypeOf (tripleValue a b c) = .II := by
  rcases (isFunakuraNormal_iff a b c).mp hF with ⟨hT, _, hc_odd, hle⟩
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, _, _, hab, _, _, _, _, _, _, _⟩
  have ha_even : Even a := Int.not_odd_iff_even.mp fun ho ↦ by have := hle ho; omega
  have h2a : (2 : ℤ) ∣ a := even_iff_two_dvd.mp ha_even
  have hb_odd : Odd b := by
    refine Int.odd_iff.mpr ?_
    by_contra h
    have h2b : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero (by omega)
    have hu : IsUnit (2 : ℤ) := hab.isUnit_of_dvd' h2a h2b
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
  have h4a : ¬ (4 : ℤ) ∣ a := not_four_dvd_int_of_squarefree hsa
  have hmod4 : tripleValue a b c % 4 = 2 := by
    rw [tripleValue_def]
    have ha4 : a % 4 = 2 := by obtain ⟨k, hk⟩ := h2a; omega
    obtain ⟨jb, rfl⟩ := hb_odd
    obtain ⟨jc, rfl⟩ := hc_odd
    have ha_r : a = 4 * (a / 4) + 2 := by omega
    rw [ha_r]; ring_nf; omega
  have ht : quarticTypeOf (tripleValue a b c) = .II :=
    (quarticTypeOf_eq_iff_of_not_eight_dvd (not_eight_dvd_of_isFunakuraNormal hF)).2.1.mpr
      (Or.inl hmod4)
  exact ⟨ha_even, hb_odd, hc_odd, ht⟩

private lemma max_div_eq_left_of_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hle : y ≤ x) :
    max (x / y) (y / x) = x / y := by
  apply max_eq_left
  have h1 : y / x ≤ 1 := (div_le_one hx).mpr hle
  have h2 : 1 ≤ x / y := (one_le_div hy).mpr hle
  linarith

private lemma max_div_eq_right_of_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hle : x ≤ y) :
    max (x / y) (y / x) = y / x := by
  rw [max_comm]; exact max_div_eq_left_of_le hy hx hle

private lemma smallEven_ncard_eq (strictB : Bool) (pos : Bool) (R₁' R₁ R₂' R₂ X : ℝ)
    (hR₁' : 1 ≤ R₁') (hX : 0 < X) :
    let N := (2 : ℝ) ^ (-(discTwoExp .II : ℝ) / 3) * X ^ ((1 : ℝ) / 3)
    ({ u ∈ countingFunakuraSlice strictB .II pos R₁' R₁ R₂' R₂ X |
        u.1.natAbs < u.2.2.natAbs }).Finite ∧
    ({ u ∈ countingFunakuraSlice strictB .II pos R₁' R₁ R₂' R₂ X |
        u.1.natAbs < u.2.2.natAbs }).ncard =
      (boxSlice strictB 8 N R₁' R₁ R₂' R₂).ncard +
        (boxSlice strictB 24 N R₁' R₁ R₂' R₂).ncard := by
  intro N
  let Small := { u ∈ countingFunakuraSlice strictB .II pos R₁' R₁ R₂' R₂ X |
    u.1.natAbs < u.2.2.natAbs }
  let B8 := boxSlice strictB 8 N R₁' R₁ R₂' R₂
  let B24 := boxSlice strictB 24 N R₁' R₁ R₂' R₂
  let ψ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun u ↦ (u.2.2, u.2.1, (u.1.natAbs : ℤ))
  have hinj : Set.InjOn ψ Small := by
    intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
    simp only [ψ, Prod.mk.injEq] at heq
    have hs₁ := (mem_countingFunakuraSlice_iff strictB .II pos R₁' R₁ R₂' R₂ X _).mp h₁.1
    have hs₂ := (mem_countingFunakuraSlice_iff strictB .II pos R₁' R₁ R₂' R₂ X _).mp h₂.1
    have ha_eq : a₁ = a₂ := by
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs₁ hs₂ <;> omega
    exact Prod.ext ha_eq (Prod.ext heq.2.1 heq.1)
  have himg : ψ '' Small = B8 ∪ B24 := by
    ext ⟨x, b, y⟩
    constructor
    · rintro ⟨⟨a, b', c⟩, ⟨hFmem, hlt⟩, hψ⟩
      simp only [ψ, Prod.mk.injEq] at hψ
      rcases hψ with ⟨rfl, rfl, rfl⟩
      rcases (mem_countingFunakuraSlice_iff strictB .II pos R₁' R₁ R₂' R₂ X _).mp hFmem with
        ⟨hF, hsign, _, hdisc, hr1, hr2, hb_lo, hb_hi⟩
      dsimp only at hsign hlt
      have hT := ((isFunakuraNormal_iff a b' c).mp hF).1
      rcases (isTripleNorm_iff a b' c).mp hT with ⟨hsa, _, _, _, _, _, hb, hc, ha0, _, _⟩
      obtain ⟨ha_even, hb_odd, hc_odd, _⟩ := even_and_type_II_of_isFunakuraNormal_lt hF hlt
      have haR : |(a : ℝ)| = ((a.natAbs : ℤ) : ℝ) := by rw [Int.natCast_natAbs, Int.cast_abs]
      have hmax : max (|(a : ℝ)| / (c : ℝ)) ((c : ℝ) / |(a : ℝ)|) =
          (c : ℝ) / ((a.natAbs : ℤ) : ℝ) := by
        rw [max_div_eq_right_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr ha0)) (Int.cast_pos.mpr hc)
          (by rw [haR]; exact_mod_cast (show (a.natAbs : ℤ) ≤ c by omega)), haR]
      rw [hmax] at hr1 hr2
      have hprod : (c : ℝ) * (b' : ℝ) ^ ((2 : ℝ) / 3) * ((a.natAbs : ℤ) : ℝ) ≤ N := by
        have h1 := (discAbs_le_iff .II hX hb hc).mp hdisc; rw [haR] at h1; linarith
      have hcf_cba : IsCarefree c.natAbs b'.natAbs a.natAbs := by
        have hcf := isCarefree_of_isTripleNorm hT
        rw [isCarefree_iff] at hcf ⊢
        exact ⟨by rw [mul_comm]; exact hcf.2.1, by rw [mul_comm]; exact hcf.1,
          by rw [mul_comm]; exact hcf.2.2⟩
      have hmod32 : (c.natAbs : ZMod 32) * (b'.natAbs : ZMod 32) ^ 2 *
          (a.natAbs : ZMod 32) ^ 3 = 8 ∨
          (c.natAbs : ZMod 32) * (b'.natAbs : ZMod 32) ^ 2 * (a.natAbs : ZMod 32) ^ 3 = 24 := by
        have h4a : ¬ (4 : ℤ) ∣ a := not_four_dvd_int_of_squarefree hsa
        obtain ⟨u, hu⟩ : 2 ∣ a.natAbs := by obtain ⟨k, hk⟩ := even_iff_two_dvd.mp ha_even; omega
        have ha4n : ¬ 4 ∣ a.natAbs := fun ⟨k, hk⟩ ↦ h4a <| by
          rcases le_total 0 a with h | h
          · exact ⟨(k : ℤ), by omega⟩
          · exact ⟨-(k : ℤ), by omega⟩
        have hb_o : b'.natAbs % 2 = 1 := by
          have h := Int.odd_iff.mp hb_odd; dsimp only at h
          rw [show b' = (b'.natAbs : ℤ) by omega] at h; exact_mod_cast h
        have hc_o : c.natAbs % 2 = 1 := by
          have h := Int.odd_iff.mp hc_odd; dsimp only at h
          rw [show c = (c.natAbs : ℤ) by omega] at h; exact_mod_cast h
        have hprod_o : (c.natAbs * b'.natAbs ^ 2 * u ^ 3) % 2 = 1 := by
          simp [Nat.mul_mod, Nat.pow_mod, hc_o, hb_o, show u % 2 = 1 by omega]
        have hnat_mod : (c.natAbs * b'.natAbs ^ 2 * a.natAbs ^ 3) % 32 = 8 ∨
            (c.natAbs * b'.natAbs ^ 2 * a.natAbs ^ 3) % 32 = 24 := by
          have h8eq : c.natAbs * b'.natAbs ^ 2 * a.natAbs ^ 3 =
              8 * (c.natAbs * b'.natAbs ^ 2 * u ^ 3) := by rw [hu]; ring
          omega
        rcases hnat_mod with hm | hm
        · left; rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul,
            ← ZMod.natCast_mod, hm]; decide
        · right; rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul,
            ← ZMod.natCast_mod, hm]; decide
      have ha1R : (1 : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := by
        rw [Int.cast_natCast]; exact_mod_cast Int.natAbs_pos.mpr ha0
      rcases hmod32 with h8 | h24
      · exact Or.inl ((mem_boxSlice_iff strictB 8 N R₁' R₁ R₂' R₂ _).mpr
          ⟨by exact_mod_cast (show (1 : ℤ) ≤ c by omega),
           by exact_mod_cast (show (1 : ℤ) ≤ b' by omega), ha1R, hprod, hr1, hr2, hb_lo, hb_hi,
           by dsimp only; rw [Int.natAbs_natCast]; exact hcf_cba,
           by dsimp only; rw [Int.natAbs_natCast]; exact h8⟩)
      · exact Or.inr ((mem_boxSlice_iff strictB 24 N R₁' R₁ R₂' R₂ _).mpr
          ⟨by exact_mod_cast (show (1 : ℤ) ≤ c by omega),
           by exact_mod_cast (show (1 : ℤ) ≤ b' by omega), ha1R, hprod, hr1, hr2, hb_lo, hb_hi,
           by dsimp only; rw [Int.natAbs_natCast]; exact hcf_cba,
           by dsimp only; rw [Int.natAbs_natCast]; exact h24⟩)
    · intro hmem
      have hbox : 1 ≤ (x : ℝ) ∧ 1 ≤ (b : ℝ) ∧ 1 ≤ (y : ℝ) ∧
          (x : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 3) * (y : ℝ) ≤ N ∧
          R₁' ≤ (x : ℝ) / (y : ℝ) ∧ (x : ℝ) / (y : ℝ) ≤ R₁ ∧
          (if strictB then R₂' < (b : ℝ) else R₂' ≤ (b : ℝ)) ∧ (b : ℝ) ≤ R₂ ∧
          IsCarefree x.natAbs b.natAbs y.natAbs ∧
          ((x.natAbs : ZMod 32) * (b.natAbs : ZMod 32) ^ 2 * (y.natAbs : ZMod 32) ^ 3 = 8 ∨
           (x.natAbs : ZMod 32) * (b.natAbs : ZMod 32) ^ 2 * (y.natAbs : ZMod 32) ^ 3 = 24) := by
        rcases hmem with h8 | h24
        · rcases (mem_boxSlice_iff strictB 8 N R₁' R₁ R₂' R₂ _).mp h8 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, Or.inl h10⟩
        · rcases (mem_boxSlice_iff strictB 24 N R₁' R₁ R₂' R₂ _).mp h24 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, Or.inr h10⟩
      rcases hbox with ⟨hx1, hb1, hy1, hprod, hr1, hr2, hb_lo, hb_hi, hcf, h824⟩
      have hx_pos : 0 < x := by exact_mod_cast (show (0 : ℝ) < (x : ℝ) by linarith)
      have hb_pos : 0 < b := by exact_mod_cast (show (0 : ℝ) < (b : ℝ) by linarith)
      have hy_pos : 0 < y := by exact_mod_cast (show (0 : ℝ) < (y : ℝ) by linarith)
      have h8dvd : 8 ∣ x.natAbs * b.natAbs ^ 2 * y.natAbs ^ 3 := by
        have h0 : ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8)
            ((x.natAbs * b.natAbs ^ 2 * y.natAbs ^ 3 : ℕ) : ZMod 32) = 0 := by
          push_cast; rcases h824 with h | h <;> rw [h] <;> decide
        rwa [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      rcases (isCarefree_iff_squarefree_coprime x.natAbs b.natAbs y.natAbs).mp hcf with
        ⟨hsx, hsb, _, hxb, _, hyx⟩
      have h2y : 2 ∣ y.natAbs := by
        by_contra hny
        have hcop_y : Nat.Coprime 8 (y.natAbs ^ 3) :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr hny).pow_left 3).pow_right 3
        have h8xb : 8 ∣ x.natAbs * b.natAbs ^ 2 := hcop_y.dvd_of_dvd_mul_right h8dvd
        by_cases h2x : 2 ∣ x.natAbs
        · have hnb : ¬ 2 ∣ b.natAbs := fun h2b ↦
            Nat.prime_two.not_dvd_one (hxb.gcd_eq_one ▸ Nat.dvd_gcd h2x h2b)
          have hcop_b : Nat.Coprime 8 (b.natAbs ^ 2) :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr hnb).pow_left 3).pow_right 2
          have h8x : 8 ∣ x.natAbs := hcop_b.dvd_of_dvd_mul_right h8xb
          exact Nat.prime_two.not_isUnit (hsx 2 (dvd_trans (by decide : 2 * 2 ∣ 8) h8x))
        · have h8b2 : 8 ∣ b.natAbs ^ 2 :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr h2x).pow_left 3).dvd_of_dvd_mul_left h8xb
          obtain ⟨k, hk⟩ : 2 ∣ b.natAbs :=
            Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 8) h8b2)
          rw [hk] at h8b2
          obtain ⟨m, rfl⟩ : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow
            (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) (by simpa [mul_pow] using h8b2))
          exact Nat.prime_two.not_isUnit (hsb 2 ⟨m, by omega⟩)
      have hnx : ¬ 2 ∣ x.natAbs := fun h2x ↦
        Nat.prime_two.not_dvd_one (hyx.gcd_eq_one ▸ Nat.dvd_gcd h2y h2x)
      have hcf_ybx : IsCarefree y.natAbs b.natAbs x.natAbs := by
        rw [isCarefree_iff] at hcf ⊢
        exact ⟨by rw [mul_comm]; exact hcf.2.1, by rw [mul_comm]; exact hcf.1,
          by rw [mul_comm]; exact hcf.2.2⟩
      let a : ℤ := if pos then y else -y
      have ha_abs : a.natAbs = y.natAbs := by cases pos <;> simp [a]
      have hlt_yx : y.natAbs < x.natAbs := by
        have hleZ : y ≤ x := by exact_mod_cast (one_le_div (by linarith)).mp (hR₁'.trans hr1)
        have hne : y.natAbs ≠ x.natAbs := fun h ↦ hnx (h ▸ h2y)
        omega
      have ha_even : Even a := by
        have hy_even : Even y := even_iff_two_dvd.mpr ⟨(y.natAbs / 2 : ℕ), by omega⟩
        cases pos <;> simpa [a] using hy_even
      have hT : IsTripleNorm a b x := by
        have hy' : 0 < y.natAbs := Int.natAbs_pos.mpr hy_pos.ne'
        have hb' : 0 < b.natAbs := Int.natAbs_pos.mpr hb_pos.ne'
        have hx' : 0 < x.natAbs := Int.natAbs_pos.mpr hx_pos.ne'
        cases pos
        · simp only [a, Bool.false_eq_true, ↓reduceIte]
          rw [show y = (y.natAbs : ℤ) by omega, show b = (b.natAbs : ℤ) by omega,
            show x = (x.natAbs : ℤ) by omega]
          exact (isTripleNorm_neg_natCast_iff hy' hb' hx').mpr
            ⟨hcf_ybx, fun ⟨hy1', _, _⟩ ↦ by rw [hy1'] at h2y; omega⟩
        · simp only [a, ↓reduceIte]
          rw [show y = (y.natAbs : ℤ) by omega, show b = (b.natAbs : ℤ) by omega,
            show x = (x.natAbs : ℤ) by omega]
          exact (isTripleNorm_natCast_iff hy' hb' hx').mpr
            ⟨hcf_ybx, fun ⟨hy1', _⟩ ↦ by rw [hy1'] at h2y; omega⟩
      have hF : IsFunakuraNormal a b x :=
        (isFunakuraNormal_iff a b x).mpr ⟨hT, fun h1 ↦ (Int.not_odd_iff_even.mpr ha_even)
          (h1 ▸ odd_one), Int.odd_iff.mpr (by omega),
          fun ho ↦ absurd ho (Int.not_odd_iff_even.mpr ha_even)⟩
      have habs_a : |(a : ℝ)| = (y : ℝ) := by
        cases pos <;> simp [a, abs_of_pos (show (0 : ℝ) < (y : ℝ) by linarith)]
      have hmax : max (|(a : ℝ)| / (x : ℝ)) ((x : ℝ) / |(a : ℝ)|) = (x : ℝ) / (y : ℝ) := by
        rw [habs_a]
        exact max_div_eq_right_of_le (by linarith) (by linarith)
          (by exact_mod_cast (show y ≤ x by omega))
      refine ⟨(a, b, x), ⟨(mem_countingFunakuraSlice_iff strictB .II pos R₁' R₁ R₂' R₂ X _).mpr
        ⟨hF, by cases pos <;> simp [a] <;> omega,
         (even_and_type_II_of_isFunakuraNormal_lt hF (ha_abs ▸ hlt_yx)).2.2.2,
         (discAbs_le_iff .II hX hb_pos hx_pos).mpr (by rw [habs_a]; linarith),
         hmax ▸ hr1, hmax ▸ hr2, hb_lo, hb_hi⟩, ha_abs ▸ hlt_yx⟩, ?_⟩
      simp only [ψ, Prod.mk.injEq, ha_abs, true_and]; omega
  have hdisj : Disjoint B8 B24 := by
    rw [Set.disjoint_left]; intro u h8 h24; rw [mem_boxSlice_iff] at h8 h24
    exact (by decide : (8 : ZMod 32) ≠ 24) (h8.2.2.2.2.2.2.2.2.2.symm.trans h24.2.2.2.2.2.2.2.2.2)
  have hfin8 : B8.Finite := finite_boxSlice strictB 8 N hR₁'
  have hfin24 : B24.Finite := finite_boxSlice strictB 24 N hR₁'
  have hfinS : Small.Finite := (himg ▸ hfin8.union hfin24).of_finite_image hinj
  refine ⟨hfinS, ?_⟩
  rw [← Set.ncard_union_eq hdisj hfin8 hfin24, ← himg]
  calc Small.ncard = hfinS.toFinset.card := Set.ncard_eq_toFinset_card _ hfinS
    _ = (hfinS.toFinset.image ψ).card :=
        (Finset.card_image_of_injOn fun u hu v hv huv ↦
          hinj (hfinS.mem_toFinset.mp hu) (hfinS.mem_toFinset.mp hv) huv).symm
    _ = (ψ '' Small).ncard := by rw [← Set.ncard_coe_finset]; congr 1; ext z; simp

private lemma tendsto_countingFunakuraSlice_div (strictB : Bool) (t : QuarticType) (pos : Bool)
    {R₁' R₁ R₂' R₂ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    let Bset : Finset ℕ := if strictB then Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊ else Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊
    Tendsto
      (fun X : ℝ ↦
        ((countingFunakuraSlice strictB t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Bset, typeIsoDensity t b * alphaTrue b)) := by
  intro Bset
  have hlarge_eq : ∀ X : ℝ,
      { u ∈ countingFunakuraSlice strictB t pos R₁' R₁ R₂' R₂ X |
          u.2.2.natAbs ≤ u.1.natAbs } =
        countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X := fun X ↦ by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, mem_countingFunakuraSlice_iff, mem_countingTripleSlice_iff]
    constructor
    · rintro ⟨⟨hF, hsign, htype, hdisc, hr1, hr2, hb_lo, hb_hi⟩, hle⟩
      have hL8 := (isLargeACNormal_and_not_eight_dvd_iff a b c).mpr ⟨hF, hle⟩
      have hT := ((isFunakuraNormal_iff a b c).mp hF).1
      rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, _, hc, ha0, _, _⟩
      have hleR : (c : ℝ) ≤ |(a : ℝ)| := by
        have hc_eq : (c : ℝ) = ((c.natAbs : ℤ) : ℝ) := by
          rw [Int.natCast_natAbs, Int.cast_abs, abs_of_pos (Int.cast_pos.mpr hc)]
        rw [hc_eq, ← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle
      have hmax := max_div_eq_left_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr ha0))
        (Int.cast_pos.mpr hc) hleR
      exact ⟨hL8.1, hL8.2, hsign, htype, hdisc, hmax ▸ hr1, hmax ▸ hr2, hb_lo, hb_hi⟩
    · rintro ⟨hL, h8, hsign, htype, hdisc, hr1, hr2, hb_lo, hb_hi⟩
      have hFle := (isLargeACNormal_and_not_eight_dvd_iff a b c).mp ⟨hL, h8⟩
      have hT := ((isFunakuraNormal_iff a b c).mp hFle.1).1
      rcases (isTripleNorm_iff a b c).mp hT with ⟨_, _, _, _, _, _, _, hc, ha0, _, _⟩
      have hleR : (c : ℝ) ≤ |(a : ℝ)| := by
        have hc_eq : (c : ℝ) = ((c.natAbs : ℤ) : ℝ) := by
          rw [Int.natCast_natAbs, Int.cast_abs, abs_of_pos (Int.cast_pos.mpr hc)]
        rw [hc_eq, ← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hFle.2
      have hmax := max_div_eq_left_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr ha0))
        (Int.cast_pos.mpr hc) hleR
      exact ⟨⟨hFle.1, hsign, htype, hdisc, hmax.symm ▸ hr1, hmax.symm ▸ hr2, hb_lo, hb_hi⟩,
        hFle.2⟩
  by_cases htII : t = .II
  · subst htII
    have hmain := tendsto_countingTripleSlice_div strictB .II pos hR₁' hR₁ hR₂' hR₂
    have h8 := (tendsto_boxSlice_div strictB 8 hR₁' hR₁ hR₂' hR₂).comp
      (tendsto_discThreshold_atTop .II)
    have h24 := (tendsto_boxSlice_div strictB 24 hR₁' hR₁ hR₂' hR₂).comp
      (tendsto_discThreshold_atTop .II)
    have hsum := hmain.add (h8.add h24)
    have hlim :
        (carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
            (∑ b ∈ Bset, typeDensity .II b * alphaTrue b) +
          ((carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
              (∑ b ∈ Bset, (nCarefreeCountPerB 8 b : ℝ) * alphaTrue b) +
            (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
              (∑ b ∈ Bset, (nCarefreeCountPerB 24 b : ℝ) * alphaTrue b)) =
        (carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
          ∑ b ∈ Bset, typeIsoDensity .II b * alphaTrue b := by
      have hterm : ∀ b ∈ Bset,
          typeIsoDensity .II b * alphaTrue b =
            typeDensity .II b * alphaTrue b +
              ((nCarefreeCountPerB 8 b : ℝ) * alphaTrue b +
                (nCarefreeCountPerB 24 b : ℝ) * alphaTrue b) / 1024 := fun b _ ↦ by
        rw [typeIsoDensity_def]; simp only [↓reduceIte, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_add_distrib]
      ring
    rw [hlim] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hsplit : countingFunakuraSlice strictB .II pos R₁' R₁ R₂' R₂ X =
        countingTripleSlice strictB .II pos R₁' R₁ R₂' R₂ X ∪
        { u ∈ countingFunakuraSlice strictB .II pos R₁' R₁ R₂' R₂ X |
            u.1.natAbs < u.2.2.natAbs } := by
      rw [← hlarge_eq X]
      ext u; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro h
        rcases le_or_gt u.2.2.natAbs u.1.natAbs with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (countingTripleSlice strictB .II pos R₁' R₁ R₂' R₂ X)
        { u ∈ countingFunakuraSlice strictB .II pos R₁' R₁ R₂' R₂ X |
            u.1.natAbs < u.2.2.natAbs } := by
      rw [← hlarge_eq X, Set.disjoint_left]; rintro u ⟨_, h1⟩ ⟨_, h2⟩; omega
    have hfin1 := (countingTripleSlice_ncard_bounds strictB .II pos R₁' R₁ R₂' R₂ X hR₁' hX).1
    obtain ⟨hfin2, hcard2⟩ := smallEven_ncard_eq strictB pos R₁' R₁ R₂' R₂ X hR₁' hX
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, hcard2]
    simp only [Function.comp_apply, Nat.cast_add]
    ring
  · have hEq : ∀ X : ℝ, countingFunakuraSlice strictB t pos R₁' R₁ R₂' R₂ X =
        countingTripleSlice strictB t pos R₁' R₁ R₂' R₂ X := fun X ↦ by
      rw [← hlarge_eq X]
      ext u; simp only [Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
      by_contra hgt; push Not at hgt
      have hFm := (mem_countingFunakuraSlice_iff strictB t pos R₁' R₁ R₂' R₂ X u).mp h
      exact htII (hFm.2.2.1.symm.trans (even_and_type_II_of_isFunakuraNormal_lt hFm.1 hgt).2.2.2)
    have hdens : ∑ b ∈ Bset, typeIsoDensity t b * alphaTrue b =
        ∑ b ∈ Bset, typeDensity t b * alphaTrue b :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [typeIsoDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h htII)]
    rw [hdens]; simp_rw [hEq]
    exact tendsto_countingTripleSlice_div strictB t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (isomorphism-class version on `[R₁', R₁] × (R₂', R₂]`): asymptotic count of
isomorphism classes `[K_m] : PureQuarticIsoClass` of Funakura type `t` and sign `pos` with
`|Δ_m| ≤ X`, `max (|a|/c, c/|a|) ∈ [R₁', R₁]`, and `b ∈ (R₂', R₂]`. -/
theorem main_theorem_isoClasses_Ioc (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((isoClassBoxSetIoc t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        (psiIsoTrue t R₂ - psiIsoTrue t R₂'))) := by
  have hfl_ge1 : 1 ≤ ⌊R₂'⌋₊ := Nat.le_floor (by simpa using hR₂')
  have hfl_le : ⌊R₂'⌋₊ ≤ ⌊R₂⌋₊ := Nat.floor_mono hR₂
  have hpsi : psiIsoTrue t R₂ - psiIsoTrue t R₂' =
      ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, typeIsoDensity t b * alphaTrue b := by
    rw [psiIsoTrue_def, psiIsoTrue_def, sum_Icc_sub_sum_Icc_eq_sum_Ioc hfl_ge1 hfl_le]
  have hcard : ∀ X : ℝ, (isoClassBoxSetIoc t pos R₁' R₁ R₂' R₂ X).ncard =
      (countingFunakuraSetIoc t pos R₁' R₁ R₂' R₂ X).ncard := fun X ↦
    ncard_isoClass_eq fun _ hu ↦ hu.1
  simp_rw [hcard, hpsi]
  simpa [countingFunakuraSlice] using
    tendsto_countingFunakuraSlice_div true t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (isomorphism-class version on closed `[R₁', R₁] × [R₂', R₂]`): asymptotic
count of isomorphism classes `[K_m] : PureQuarticIsoClass` of Funakura type `t` and sign `pos`
with `|Δ_m| ≤ X`, `max (|a|/c, c/|a|) ∈ [R₁', R₁]`, and `b ∈ [R₂', R₂]`. -/
theorem main_theorem_isoClasses_closed (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((isoClassBoxSetClosed t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊, typeIsoDensity t b * alphaTrue b)) := by
  have hcard : ∀ X : ℝ, (isoClassBoxSetClosed t pos R₁' R₁ R₂' R₂ X).ncard =
      (countingFunakuraSetClosed t pos R₁' R₁ R₂' R₂ X).ncard := fun X ↦
    ncard_isoClass_eq fun _ hu ↦ hu.1
  simp_rw [hcard]
  simpa [countingFunakuraSlice] using
    tendsto_countingFunakuraSlice_div false t pos hR₁' hR₁ hR₂' hR₂

/-! ### Section 3: Integral-form identities, 2D `hatMu` formulations, and torus-orbit connection -/

/-- Exact ratio integral identity: `∫_{R₁'}^{R₁} (1 / x₁) * w dx₁ = log (R₁ / R₁') * w` for
`1 ≤ R₁' ≤ R₁`. -/
theorem integral_ratio_mul_psi {R₁' R₁ : ℝ} (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (w : ℝ) :
    ∫ x₁ in R₁'..R₁, (1 / x₁) * w = Real.log (R₁ / R₁') * w := by
  have h0 : (0 : ℝ) ∉ Set.uIcc R₁' R₁ := by
    rw [Set.uIcc_of_le hR₁]; rintro ⟨h1, _⟩; linarith
  rw [intervalIntegral.integral_mul_const]
  simp only [one_div]
  rw [integral_inv h0]

/-- Reduced 1D `x₁`-integral identity for the Theorem 1.4 constant (`Apr_14.tex:447`); see
`integral_hatMu_typeDensity_Icc_Ioc` (`TorusMeasure.lean`) and `main_theorem_triples_Ioc_hatMu`
for the full 2D Dirac-product measure `d\hat{\mu}` formulation (`Apr_14.tex:434, 449`). -/
theorem integral_ratio_mul_psi_eq (t : QuarticType) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) :
    (carefreeEulerOdd / 2) * ∫ x₁ in R₁'..R₁, (1 / x₁) * (psiTrue t R₂ - psiTrue t R₂') =
      (carefreeEulerOdd / 2) * Real.log (R₁ / R₁') * (psiTrue t R₂ - psiTrue t R₂') := by
  rw [integral_ratio_mul_psi hR₁' hR₁, mul_assoc]

/-- Difference of `psiIsoTrue` over `(⌊R₂'⌋₊, ⌊R₂⌋₊]` for `R₂' ≤ R₂`. -/
theorem psiIsoTrue_sub_eq_sum_Ioc (t : QuarticType) {R₂' R₂ : ℝ} (hR₂ : R₂' ≤ R₂) :
    psiIsoTrue t R₂ - psiIsoTrue t R₂' =
      ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, typeIsoDensity t b * alphaTrue b := by
  have hfl_le : ⌊R₂'⌋₊ ≤ ⌊R₂⌋₊ := Nat.floor_mono hR₂
  have hsdiff : Finset.Icc 1 ⌊R₂⌋₊ \ Finset.Icc 1 ⌊R₂'⌋₊ = Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊ := by
    ext b; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [psiIsoTrue_def, psiIsoTrue_def, ← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hfl_le),
    hsdiff]
  ring

/-- Exact `hatMu` integral of `typeIsoDensity t ⌊x.2⌋₊` over `[R₁', R₁] × (R₂', R₂]`. -/
theorem integral_hatMu_typeIsoDensity_Icc_Ioc (t : QuarticType) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeIsoDensity t ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * (psiIsoTrue t R₂ - psiIsoTrue t R₂') := by
  rw [setIntegral_hatMu_Icc_Ioc (typeIsoDensity t) hR₁' hR₁ hR₂' hR₂,
    psiIsoTrue_sub_eq_sum_Ioc t hR₂]

/-- Exact `hatMu` integral of `typeIsoDensity t ⌊x.2⌋₊` over `[R₁', R₁) × (R₂', R₂]`. -/
theorem integral_hatMu_typeIsoDensity_Ico_Ioc (t : QuarticType) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    ∫ x in Set.Ico R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeIsoDensity t ⌊x.2⌋₊ ∂hatMu =
      Real.log (R₁ / R₁') * (psiIsoTrue t R₂ - psiIsoTrue t R₂') := by
  rw [setIntegral_hatMu_Ico_Ioc (typeIsoDensity t) hR₁' hR₁ hR₂' hR₂,
    psiIsoTrue_sub_eq_sum_Ioc t hR₂]

/-- **Theorem 1.4** (full 2D `hatMu` integral form for normal-form triples on
`[R₁', R₁] × (R₂', R₂]`; `Apr_14.tex:434-467`). -/
theorem main_theorem_triples_Ioc_hatMu (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) *
        ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeDensity t ⌊x.2⌋₊ ∂hatMu)) := by
  rw [integral_hatMu_typeDensity_Icc_Ioc t hR₁' hR₁ hR₂' hR₂, ← mul_assoc]
  exact main_theorem_triples_Ioc t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (full 2D `hatMu` integral form for normal-form triples over
`[R₁', R₁) × (R₂', R₂]`, matching `[R₁', R₁)` in `Apr_14.tex:435`). -/
theorem main_theorem_triples_Ico_Ioc_hatMu (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) *
        ∫ x in Set.Ico R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeDensity t ⌊x.2⌋₊ ∂hatMu)) := by
  rw [integral_hatMu_typeDensity_Ico_Ioc t hR₁' hR₁ hR₂' hR₂, ← mul_assoc]
  exact main_theorem_triples_Ioc t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (full 2D `hatMu` integral form for normal-form triples on closed
`[R₁', R₁] × [R₂', R₂]`; `Apr_14.tex:434-467`). -/
theorem main_theorem_triples_closed_hatMu (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((countingTripleSetClosed t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) *
        ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Icc R₂' R₂, typeDensity t ⌊x.2⌋₊ ∂hatMu)) := by
  rw [setIntegral_hatMu_Icc_Icc (typeDensity t) hR₁' hR₁ hR₂' hR₂, ← mul_assoc]
  exact main_theorem_triples_closed t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (full 2D `hatMu` integral form for field isomorphism classes
`PureQuarticIsoClass` on `[R₁', R₁] × (R₂', R₂]`; `Apr_14.tex:434-467`). -/
theorem main_theorem_isoClasses_Ioc_hatMu (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((isoClassBoxSetIoc t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) *
        ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeIsoDensity t ⌊x.2⌋₊ ∂hatMu)) := by
  rw [integral_hatMu_typeIsoDensity_Icc_Ioc t hR₁' hR₁ hR₂' hR₂, ← mul_assoc]
  exact main_theorem_isoClasses_Ioc t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (full 2D `hatMu` integral form for field isomorphism classes
`PureQuarticIsoClass` over `[R₁', R₁) × (R₂', R₂]`, matching `[R₁', R₁)` in
`Apr_14.tex:435`). -/
theorem main_theorem_isoClasses_Ico_Ioc_hatMu (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((isoClassBoxSetIoc t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) *
        ∫ x in Set.Ico R₁' R₁ ×ˢ Set.Ioc R₂' R₂, typeIsoDensity t ⌊x.2⌋₊ ∂hatMu)) := by
  rw [integral_hatMu_typeIsoDensity_Ico_Ioc t hR₁' hR₁ hR₂' hR₂, ← mul_assoc]
  exact main_theorem_isoClasses_Ioc t pos hR₁' hR₁ hR₂' hR₂

/-- **Theorem 1.4** (full 2D `hatMu` integral form for field isomorphism classes
`PureQuarticIsoClass` on closed `[R₁', R₁] × [R₂', R₂]`; `Apr_14.tex:434-467`). -/
theorem main_theorem_isoClasses_closed_hatMu (t : QuarticType) (pos : Bool) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun X : ℝ ↦
        ((isoClassBoxSetClosed t pos R₁' R₁ R₂' R₂ X).ncard : ℝ) /
          ((2 : ℝ) ^ (-(discTwoExp t : ℝ) / 3) * X ^ ((1 : ℝ) / 3)))
      atTop
      (nhds ((carefreeEulerOdd / 2) *
        ∫ x in Set.Icc R₁' R₁ ×ˢ Set.Icc R₂' R₂, typeIsoDensity t ⌊x.2⌋₊ ∂hatMu)) := by
  rw [setIntegral_hatMu_Icc_Icc (typeIsoDensity t) hR₁' hR₁ hR₂' hR₂, ← mul_assoc]
  exact main_theorem_isoClasses_closed t pos hR₁' hR₁ hR₂' hR₂

/-- Every triple `(a, b, c)` counted in `countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X` is in
Funakura normal form, and its pure quartic field has shape equal to
`canonicalTorusShape t (|a| / c) b ∈ canonicalTorusOrbit t`. -/
theorem mem_canonicalTorusOrbit_of_mem_countingTripleSetIoc {t : QuarticType} {pos : Bool}
    {R₁' R₁ R₂' R₂ X : ℝ} {a b c : ℤ}
    (hmem : (a, b, c) ∈ countingTripleSetIoc t pos R₁' R₁ R₂' R₂ X)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))]
    [NumberField (PureQuarticField (tripleValue a b c))] :
    IsFunakuraNormal a b c ∧
      ∃ hfin : Module.finrank ℚ (PureQuarticField (tripleValue a b c)) - 1 = 3,
        ((congrArg NumberField.ShapeSpace hfin) ▸
            NumberField.shape (PureQuarticField (tripleValue a b c))) =
          canonicalTorusShape t (|(a : ℝ)| / (c : ℝ)) (b : ℝ) ∧
        ((congrArg NumberField.ShapeSpace hfin) ▸
            NumberField.shape (PureQuarticField (tripleValue a b c))) ∈
          canonicalTorusOrbit t := by
  rw [mem_countingTripleSetIoc_iff] at hmem
  rcases hmem with ⟨hL, h8, _, htype, _, _, _, _, _⟩
  have hFle := (isLargeACNormal_and_not_eight_dvd_iff a b c).mp ⟨hL, h8⟩
  have hF : IsFunakuraNormal a b c := hFle.1
  have hfin : Module.finrank ℚ (PureQuarticField (tripleValue a b c)) - 1 = 3 := by
    have hne := normal_ne_zero hF
    rw [finrank_pureQuarticField hne.2.1 hne.2.2]
  have hshape := shape_pureQuarticField_eq_canonicalTorusShape hF
  have horb := mem_canonicalTorusOrbit_of_isFunakuraNormal hF hFle.2
  rw [htype] at hshape horb
  exact ⟨hF, hfin, hshape, horb⟩

end Papers.arxiv_2506_23766
