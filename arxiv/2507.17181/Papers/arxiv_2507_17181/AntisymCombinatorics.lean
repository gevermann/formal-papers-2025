module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiance Tian, Penghui Wang, Zeyou Zhu, "The norms for symmetric and antisymmetric tensor products of
the weighted shift operators", arXiv:2507.17181 (Canadian Journal of Mathematics, 2026-01-26,
DOI: https://doi.org/10.4153/s0008414x26101990), https://arxiv.org/abs/2507.17181.
Original paper copyright (c) 2026 Xiance Tian, Penghui Wang, and Zeyou Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17181.SymCombinatorics

import Mathlib.GroupTheory.Perm.Sign

/-!
# Antisymmetric-Tuple Combinatorics for Weighted Shift Tensor Products

Section 3.2 combinatorial infrastructure for
*The norms for symmetric and antisymmetric tensor products of the weighted shift operators*,
developing `EvenPermEq`, strictly increasing tail layers (`antisymStrictLayer`), shifted
neighborhoods (`antisymNbhdLayer`), gap layers (`antisymGapLayer`), Lemma 3.2 separation,
polynomial bounds (`eqA0311189`, `eqwkn1`), preimages (`antisymPreimage`), fibers, defect bounds
(`lemma33`), stabilizer estimates (`eqA34`), good/bad asymptotics (`lemmaA.6`, `lemA2.7`,
`lemA248`), and valid permutation decompositions (`validAntisymPerms`).

## Main declarations

* Even-permutation equivalence: `EvenPermEq`, `mkSymNat_eq_of_evenPermEq`,
  `eq_of_evenPermEq_of_strictMono`.
* Antisymmetric layers & separation: `shiftAbsSum`, `antisymStrictLayer`, `antisymNbhdLayer`,
  `antisymGapLayer`, `mkSymNat_ne_of_mem_antisymGapLayer_of_not_mem`,
  `card_antisymNbhdLayer_sub_antisymGapLayer_le`, `card_boundedPartCount_sub_antisymStrictLayer_le`,
  `tendsto_card_antisymStrictLayer_div_boundedPartCount`.
* Preimages, fibers, defects & stabilizers: `antisymPreimage`, `card_antisymPreimage_le`,
  `antisymFiber`, `antisymGapFiber`, `antisymDefect`, `antisymGapDefect`,
  `card_antisymDefect_le`, `antisymPermFixing`, `inv_sqrt_factorial_le_antisymPermFixing`.
* Good/bad fibers & valid permutations: `antisymGood`, `antisymBad`, `antisymGoodGap`,
  `antisymBadGap`, `card_antisymBad_le`, `tendsto_card_antisymGoodGap_div_antisymStrictLayer`,
  `one_sub_pow_le_norm_shiftBeta_of_mem_antisymGood`, `validAntisymPerms`,
  `validAntisymGapPerms`, `validAntisymBadPerms`, `sum_validAntisymPerms`.

## Source correspondence

* Section 3.2: `antisymStrictLayer`, `antisymNbhdLayer`, `antisymGapLayer`,
  `mkSymNat_ne_of_mem_antisymGapLayer_of_not_mem`,
  `card_antisymNbhdLayer_sub_antisymStrictLayer_le`,
  `card_antisymStrictLayer_sub_antisymGapLayer_le`,
  `card_antisymNbhdLayer_sub_antisymGapLayer_le`,
  `card_boundedPartCount_sub_antisymStrictLayer_le`.
* Section 3.2: `antisymPreimage`, `card_antisymPreimage_le`,
  `antisymDefect`, `antisymGapDefect`, `card_antisymDefect_le`, `antisymFiber`, `antisymGapFiber`,
  `antisymPermFixing`, `inv_sqrt_factorial_le_antisymPermFixing`.
* Section 3.2: `antisymGood`, `antisymBad`, `antisymGoodGap`, `antisymBadGap`,
  `card_antisymBad_le`, `tendsto_card_antisymGoodGap_div_antisymStrictLayer`,
  `one_sub_pow_le_norm_shiftBeta_of_mem_antisymGood`, `validAntisymPerms`,
  `validAntisymGapPerms`, `validAntisymBadPerms`, `sum_validAntisymPerms`.

## Formalization Notes

None beyond `SymCombinatorics.lean`. In `\label{lemma33}`, `d ≤ i 0 - l (π 0)` requires
`d + shiftAbsSum l ≤ i 0`; tuples with `i 0 < d + shiftAbsSum l` form an `O(k^{n-2})` boundary
layer handled explicitly in `card_antisymGapDefect_le`. Also `card_antisymDefect_le` and
`tendsto_card_antisymGoodGap_div_antisymStrictLayer` hold without assuming `l` is non-constant
(under `1 ≤ n` and `‖α k‖ → 1` for the ratio limit).
-/

public section

open Filter
open scoped Finset Nat Topology

namespace Papers.arxiv_2507_17181

/-! ### Even-permutation equivalence and strict-monotone uniqueness -/

section EvenPermEq

/-- Equivalence of `n`-tuples up to an even permutation in `Equiv.Perm (Fin n)`. -/
def EvenPermEq {α : Type*} {n : ℕ} (i j : Fin n → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ i = j ∘ σ
theorem evenPermEq_def {α : Type*} {n : ℕ} (i j : Fin n → α) :
    EvenPermEq i j = (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ i = j ∘ σ) := by rfl
@[grind =] theorem evenPermEq_iff {α : Type*} {n : ℕ} {i j : Fin n → α} :
    EvenPermEq i j ↔ ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ i = j ∘ σ :=
  by rw [evenPermEq_def]

@[simp] theorem evenPermEq_refl {α : Type*} {n : ℕ} (i : Fin n → α) : EvenPermEq i i :=
  evenPermEq_iff.mpr ⟨1, map_one _, rfl⟩
theorem evenPermEq_symm {α : Type*} {n : ℕ} {i j : Fin n → α} (h : EvenPermEq i j) :
    EvenPermEq j i := let ⟨σ, hσ, h⟩ := evenPermEq_iff.mp h
  evenPermEq_iff.mpr ⟨σ⁻¹, by simp [hσ], by subst h; ext a; simp⟩
theorem evenPermEq_trans {α : Type*} {n : ℕ} {i j k : Fin n → α}
    (hij : EvenPermEq i j) (hjk : EvenPermEq j k) : EvenPermEq i k :=
  let ⟨σ, hσ, h1⟩ := evenPermEq_iff.mp hij; let ⟨τ, hτ, h2⟩ := evenPermEq_iff.mp hjk
  evenPermEq_iff.mpr ⟨τ * σ, by simp [hσ, hτ], by subst h1 h2; ext a; simp⟩
theorem evenPermEq_comp_of_sign_eq_one {α : Type*} {n : ℕ} (i : Fin n → α)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) : EvenPermEq (i ∘ σ) i :=
  evenPermEq_iff.mpr ⟨σ, hσ, rfl⟩
theorem mkSymNat_eq_of_evenPermEq {n : ℕ} {i j : Fin n → ℕ} (h : EvenPermEq i j) :
    mkSymNat i = mkSymNat j :=
  let ⟨σ, _, hσ⟩ := evenPermEq_iff.mp h; hσ ▸ mkSymNat_comp_perm j σ
theorem mkSymZ_eq_of_evenPermEq {n : ℕ} {z w : Fin n → ℤ} (h : EvenPermEq z w) :
    mkSymZ z = mkSymZ w :=
  let ⟨σ, _, hσ⟩ := evenPermEq_iff.mp h; hσ ▸ mkSymZ_comp_perm w σ
theorem eq_of_mkSymNat_eq_of_strictMono {n : ℕ} {i j : Fin n → ℕ}
    (hi : StrictMono i) (hj : StrictMono j) (h : mkSymNat i = mkSymNat j) : i = j :=
  (eq_symRep_of_monotone hi.monotone rfl).trans (eq_symRep_of_monotone hj.monotone h.symm).symm
theorem eq_of_evenPermEq_of_strictMono {n : ℕ} {i j : Fin n → ℕ}
    (hi : StrictMono i) (hj : StrictMono j) (h : EvenPermEq i j) : i = j :=
  eq_of_mkSymNat_eq_of_strictMono hi hj (mkSymNat_eq_of_evenPermEq h)
theorem sum_eq_of_evenPermEq {n : ℕ} {i j : Fin n → ℕ} (h : EvenPermEq i j) :
    ∑ a, i a = ∑ a, j a := by
  simpa [symWeightNat_mkSymNat] using congrArg symWeightNat (mkSymNat_eq_of_evenPermEq h)
theorem injective_of_evenPermEq {α : Type*} {n : ℕ} {i j : Fin n → α}
    (h : EvenPermEq i j) (hj : Function.Injective j) : Function.Injective i :=
  let ⟨σ, _, hσ⟩ := evenPermEq_iff.mp h; hσ ▸ hj.comp σ.injective
theorem injective_of_mkSymNat_eq {n : ℕ} {i j : Fin n → ℕ}
    (h : mkSymNat i = mkSymNat j) (hj : Function.Injective j) : Function.Injective i :=
  let ⟨π, hπ⟩ := mkSymNat_eq_iff.mp h; hπ ▸ hj.comp π.injective

end EvenPermEq

/-! ### Antisymmetric layers and Lemma 3.2 separation -/

section AntisymLayers

/-- Total ℓ¹ norm `∑ r, |l r|` of a shift tuple `l : Fin n → ℤ`. -/
def shiftAbsSum {n : ℕ} (l : Fin n → ℤ) : ℕ := ∑ r, (l r).natAbs
theorem shiftAbsSum_def {n : ℕ} (l : Fin n → ℤ) : shiftAbsSum l = ∑ r, (l r).natAbs := by rfl
theorem natAbs_le_shiftAbsSum {n : ℕ} (l : Fin n → ℤ) (r : Fin n) :
    (l r).natAbs ≤ shiftAbsSum l := by
  rw [shiftAbsSum_def]
  exact Finset.single_le_sum (f := fun a ↦ (l a).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ r)
theorem natAbs_shiftSum_le_shiftAbsSum {n : ℕ} (l : Fin n → ℤ) :
    (shiftSum l).natAbs ≤ shiftAbsSum l := by
  rw [shiftSum_def, shiftAbsSum_def]; exact Int.natAbs_sum_le Finset.univ l

/-- Strictly increasing tail layer `W_{(k, n)}` of `n`-tuples with sum `k` and coordinates `≥ d`. -/
noncomputable def antisymStrictLayer (n d k : ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter _ (fun i ↦ StrictMono i ∧ ∀ r, d ≤ i r) (Classical.decPred _)
    (Finset.Nat.antidiagonalTuple n k)
theorem antisymStrictLayer_def (n d k : ℕ) : antisymStrictLayer n d k =
    @Finset.filter _ (fun i ↦ StrictMono i ∧ ∀ r, d ≤ i r) (Classical.decPred _)
      (Finset.Nat.antidiagonalTuple n k) := by rfl
@[simp, grind =] theorem mem_antisymStrictLayer_iff {n d k : ℕ} {i : Fin n → ℕ} :
    i ∈ antisymStrictLayer n d k ↔ ∑ r, i r = k ∧ StrictMono i ∧ ∀ r, d ≤ i r := by
  rw [antisymStrictLayer_def]; simp [Finset.Nat.mem_antidiagonalTuple]

/-- Shifted-neighborhood layer `𝔚_{(r, n)}`. -/
noncomputable def antisymNbhdLayer (n d : ℕ) (l : Fin n → ℤ) (r : ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter (Fin n → ℕ) (fun j ↦ Function.Injective j ∧ ∃ i : Fin n → ℕ, StrictMono i ∧
    (∀ a, d ≤ i a) ∧ ∀ a, ((j a : ℤ) - (i a : ℤ)).natAbs ≤ shiftAbsSum l)
    (Classical.decPred _) (Finset.Nat.antidiagonalTuple n r)
theorem antisymNbhdLayer_def (n d : ℕ) (l : Fin n → ℤ) (r : ℕ) : antisymNbhdLayer n d l r =
    @Finset.filter (Fin n → ℕ) (fun j ↦ Function.Injective j ∧ ∃ i : Fin n → ℕ, StrictMono i ∧
      (∀ a, d ≤ i a) ∧ ∀ a, ((j a : ℤ) - (i a : ℤ)).natAbs ≤ shiftAbsSum l)
      (Classical.decPred _) (Finset.Nat.antidiagonalTuple n r) := by rfl
@[simp, grind =] theorem mem_antisymNbhdLayer_iff {n d : ℕ} {l : Fin n → ℤ} {r : ℕ}
    {j : Fin n → ℕ} : j ∈ antisymNbhdLayer n d l r ↔ ∑ a, j a = r ∧ Function.Injective j ∧
      ∃ i : Fin n → ℕ, StrictMono i ∧ (∀ a, d ≤ i a) ∧
        ∀ a, ((j a : ℤ) - (i a : ℤ)).natAbs ≤ shiftAbsSum l := by
  rw [antisymNbhdLayer_def]; simp [Finset.Nat.mem_antidiagonalTuple]
theorem antisymNbhdLayer_subset_antidiagonalTuple (n d : ℕ) (l : Fin n → ℤ) (r : ℕ) :
    antisymNbhdLayer n d l r ⊆ Finset.Nat.antidiagonalTuple n r :=
  fun _ h ↦ Finset.Nat.mem_antidiagonalTuple.mpr (mem_antisymNbhdLayer_iff.mp h).1

/-- Well-separated gap layer `W'_{(k, n)}`. -/
noncomputable def antisymGapLayer (n d : ℕ) (l : Fin n → ℤ) (k : ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter (Fin n → ℕ) (fun i ↦ ∀ a b : Fin n, a < b → i a + 4 * shiftAbsSum l < i b)
    (Classical.decPred _) (antisymStrictLayer n d k)
theorem antisymGapLayer_def (n d : ℕ) (l : Fin n → ℤ) (k : ℕ) : antisymGapLayer n d l k =
    @Finset.filter (Fin n → ℕ) (fun i ↦ ∀ a b : Fin n, a < b → i a + 4 * shiftAbsSum l < i b)
      (Classical.decPred _) (antisymStrictLayer n d k) := by rfl
@[simp, grind =] theorem mem_antisymGapLayer_iff {n d : ℕ} {l : Fin n → ℤ} {k : ℕ}
    {i : Fin n → ℕ} : i ∈ antisymGapLayer n d l k ↔
      i ∈ antisymStrictLayer n d k ∧ ∀ a b : Fin n, a < b → i a + 4 * shiftAbsSum l < i b := by
  rw [antisymGapLayer_def]; simp

/-- Adjacent-step characterization of `antisymGapLayer`. -/
theorem mem_antisymGapLayer_iff_succ {n d : ℕ} {l : Fin n → ℤ} {k : ℕ} {i : Fin n → ℕ} :
    i ∈ antisymGapLayer n d l k ↔ i ∈ antisymStrictLayer n d k ∧
      ∀ m : ℕ, ∀ hm : m + 1 < n, i ⟨m, by omega⟩ + 4 * shiftAbsSum l < i ⟨m + 1, hm⟩ := by
  rw [mem_antisymGapLayer_iff]
  exact and_congr_right fun hi ↦ ⟨fun h m hm ↦ h _ _ (Fin.mk_lt_mk.mpr (by omega)),
    fun h a b hab ↦ (h a.1 (by omega)).trans_le
      ((mem_antisymStrictLayer_iff.mp hi).2.1.monotone (Fin.mk_le_mk.mpr hab))⟩
theorem antisymGapLayer_subset_antisymStrictLayer (n d : ℕ) (l : Fin n → ℤ) (k : ℕ) :
    antisymGapLayer n d l k ⊆ antisymStrictLayer n d k :=
  fun _ h ↦ (mem_antisymGapLayer_iff.mp h).1
theorem antisymStrictLayer_subset_antisymNbhdLayer (n d : ℕ) (l : Fin n → ℤ) (k : ℕ) :
    antisymStrictLayer n d k ⊆ antisymNbhdLayer n d l k := fun i hi ↦
  let ⟨hsum, hmono, hd⟩ := mem_antisymStrictLayer_iff.mp hi
  mem_antisymNbhdLayer_iff.mpr ⟨hsum, hmono.injective, i, hmono, hd, fun a ↦ by simp⟩
theorem antisymGapLayer_subset_antisymNbhdLayer (n d : ℕ) (l : Fin n → ℤ) (k : ℕ) :
    antisymGapLayer n d l k ⊆ antisymNbhdLayer n d l k :=
  (antisymGapLayer_subset_antisymStrictLayer n d l k).trans
    (antisymStrictLayer_subset_antisymNbhdLayer n d l k)

private lemma exists_lt_of_mem_nbhd_not_strict {n d : ℕ} {l : Fin n → ℤ} {r : ℕ}
    {j : Fin n → ℕ} (hj : j ∈ antisymNbhdLayer n d l r) (hn : ¬ StrictMono j) :
    ∃ a b : Fin n, a < b ∧ j b < j a ∧ j a - j b < 2 * shiftAbsSum l := by
  obtain ⟨_, hjinj, i, himono, _, hdist⟩ := mem_antisymNbhdLayer_iff.mp hj
  have hex : ∃ a b : Fin n, a < b ∧ j b ≤ j a := by
    by_contra hcon; push Not at hcon; exact hn fun a b hab ↦ hcon a b hab
  obtain ⟨a, b, hab, hle⟩ := hex
  have hlt : j b < j a := lt_of_le_of_ne hle (fun heq ↦ hab.ne (hjinj heq).symm)
  have := hdist a; have := hdist b; have := himono hab; exact ⟨a, b, hab, hlt, by omega⟩

/-- Any `j' ∈ antisymGapLayer n d l r₁` and
`j ∈ antisymNbhdLayer n d l r₂ \ antisymGapLayer n d l r₂`
satisfy `mkSymNat j' ≠ mkSymNat j` (without assuming `r₁ = r₂`). -/
theorem mkSymNat_ne_of_mem_antisymGapLayer_of_not_mem {n d : ℕ} {l : Fin n → ℤ} {r₁ r₂ : ℕ}
    {j' j : Fin n → ℕ} (hj' : j' ∈ antisymGapLayer n d l r₁)
    (hj : j ∈ antisymNbhdLayer n d l r₂) (hj_not : j ∉ antisymGapLayer n d l r₂) :
    mkSymNat j' ≠ mkSymNat j := by
  intro heq; obtain ⟨hstrict', hgap'⟩ := mem_antisymGapLayer_iff.mp hj'
  obtain ⟨hr1, hj'mono, hj'd⟩ := mem_antisymStrictLayer_iff.mp hstrict'
  have hr12 : r₁ = r₂ := by
    have hwt := congrArg symWeightNat heq
    rw [symWeightNat_mkSymNat, symWeightNat_mkSymNat, hr1,
      (mem_antisymNbhdLayer_iff.mp hj).1] at hwt
    exact hwt
  subst hr12
  by_cases hjstrict : StrictMono j ∧ ∀ a, d ≤ j a
  · exact hj_not ((eq_of_mkSymNat_eq_of_strictMono hj'mono hjstrict.1 heq) ▸ hj')
  · obtain ⟨π, hπ⟩ := mkSymNat_eq_iff.mp heq.symm
    have hjd : ∀ a, d ≤ j a := fun a ↦ by rw [congrFun hπ a]; exact hj'd (π a)
    obtain ⟨a, b, _, hlt, _⟩ := exists_lt_of_mem_nbhd_not_strict hj fun hm ↦ hjstrict ⟨hm, hjd⟩
    have hpa := congrFun hπ a; have hpb := congrFun hπ b
    have hpba : π b < π a := by
      by_contra hcon; push Not at hcon
      have := hj'mono.monotone hcon; dsimp only [Function.comp_apply] at hpa hpb; omega
    have := hgap' (π b) (π a) hpba; dsimp only [Function.comp_apply] at hpa hpb; omega

/-- Any `j' ∈ antisymGapLayer n d l r₁` and
`j ∈ antisymNbhdLayer n d l r₂ \ antisymGapLayer n d l r₂`
are not related by an even permutation. -/
theorem not_evenPermEq_of_mem_antisymGapLayer_of_not_mem {n d : ℕ} {l : Fin n → ℤ} {r₁ r₂ : ℕ}
    {j' j : Fin n → ℕ} (hj' : j' ∈ antisymGapLayer n d l r₁)
    (hj : j ∈ antisymNbhdLayer n d l r₂) (hj_not : j ∉ antisymGapLayer n d l r₂) :
    ¬ EvenPermEq j' j := fun h ↦
  mkSymNat_ne_of_mem_antisymGapLayer_of_not_mem hj' hj hj_not (mkSymNat_eq_of_evenPermEq h)

/-- Any shifted tuple `fun a ↦ ((i a : ℤ) + l (π a)).toNat` matching `mkSymNat j` for
`j ∈ antisymGapLayer` equals `j` coordinatewise. -/
theorem eq_of_mkSymNat_shifted_eq_of_mem_antisymGapLayer {n d : ℕ} {l : Fin n → ℤ} {r : ℕ}
    {i j : Fin n → ℕ} (himono : StrictMono i) (hid : ∀ a, d ≤ i a)
    (hj : j ∈ antisymGapLayer n d l r) {π : Equiv.Perm (Fin n)}
    (hnn : ∀ a, 0 ≤ (i a : ℤ) + l (π a))
    (heq : mkSymNat (fun a ↦ ((i a : ℤ) + l (π a)).toNat) = mkSymNat j) :
    (fun a ↦ ((i a : ℤ) + l (π a)).toNat) = j := by
  let u : Fin n → ℕ := fun a ↦ ((i a : ℤ) + l (π a)).toNat
  have hjst :=
    mem_antisymStrictLayer_iff.mp (antisymGapLayer_subset_antisymStrictLayer n d l r hj)
  have hsum : ∑ a, u a = r := by
    have hwt := congrArg symWeightNat heq
    rwa [symWeightNat_mkSymNat, symWeightNat_mkSymNat, hjst.1] at hwt
  have hu_nbhd : u ∈ antisymNbhdLayer n d l r := mem_antisymNbhdLayer_iff.mpr
    ⟨hsum, injective_of_mkSymNat_eq heq hjst.2.1.injective, i, himono, hid, fun a ↦ by
      have := hnn a; rw [show (u a : ℤ) - (i a : ℤ) = l (π a) by dsimp only [u]; omega]
      exact natAbs_le_shiftAbsSum l (π a)⟩
  have hu_gap : u ∈ antisymGapLayer n d l r := not_not.mp fun hu_not ↦
    mkSymNat_ne_of_mem_antisymGapLayer_of_not_mem hj hu_nbhd hu_not heq.symm
  exact eq_of_mkSymNat_eq_of_strictMono (mem_antisymStrictLayer_iff.mp
    (antisymGapLayer_subset_antisymStrictLayer n d l r hu_gap)).2.1 hjst.2.1 heq

end AntisymLayers

/-! ### Polynomial error bounds and asymptotic partition ratios (`eqA0311189`, `eqwkn1`) -/

section LayerCardBounds

private lemma card_sdiff_cast_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (#t : ℝ) - (#s : ℝ) = (#(t \ s) : ℝ) := by
  have hn := congrArg (Nat.cast (R := ℝ)) (Finset.card_sdiff_add_card_eq_card h)
  push_cast at hn; linarith

private lemma pow_succ_mul_le (n k : ℕ) (hk : 1 ≤ k) :
    (k + 1) ^ (n - 2) ≤ 2 ^ (n - 2) * k ^ (n - 2) :=
  Nat.mul_pow 2 k (n - 2) ▸ Nat.pow_le_pow_left (by omega) (n - 2)

private lemma card_subtype_ne_two' {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Fintype.card {t : Fin n // t ≠ a ∧ t ≠ b} = n - 2 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun t ↦ t ∉ ({a, b} : Finset (Fin n)))
    fun t ↦ by simp [not_or]), Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
    Finset.card_pair hab]

private lemma eq_of_antidiag_ne_two {n k : ℕ} {a b : Fin n} (hab : a ≠ b)
    {i₁ i₂ : Fin n → ℕ} (h₁ : ∑ t, i₁ t = k) (h₂ : ∑ t, i₂ t = k)
    (hrest : ∀ t : {t : Fin n // t ≠ a ∧ t ≠ b}, i₁ t.1 = i₂ t.1)
    (hdiff : i₁ a = i₂ a ∨ (i₁ a : ℤ) - (i₁ b : ℤ) = (i₂ a : ℤ) - (i₂ b : ℤ)) : i₁ = i₂ := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hsum : i₁ a + i₁ b + ∑ t ∈ (Finset.univ.erase a).erase b, i₁ t =
      i₂ a + i₂ b + ∑ t ∈ (Finset.univ.erase a).erase b, i₂ t := by
    rw [add_assoc, Finset.add_sum_erase _ i₁ hb, Finset.add_sum_erase _ i₁ (Finset.mem_univ a),
      add_assoc, Finset.add_sum_erase _ i₂ hb, Finset.add_sum_erase _ i₂ (Finset.mem_univ a),
      h₁, h₂]
  have hrest_sum : ∑ t ∈ (Finset.univ.erase a).erase b, i₁ t =
      ∑ t ∈ (Finset.univ.erase a).erase b, i₂ t := Finset.sum_congr rfl fun t ht ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at ht; exact hrest ⟨t, ht.2.1, ht.1⟩
  have hab_eq : i₁ a = i₂ a ∧ i₁ b = i₂ b := by rcases hdiff with h | h <;> omega
  ext x; by_cases hxa : x = a
  · subst hxa; exact hab_eq.1
  · by_cases hxb : x = b
    · subst hxb; exact hab_eq.2
    · exact hrest ⟨x, hxa, hxb⟩

private lemma card_antidiag_filter_coord_le {n : ℕ} (hn : 2 ≤ n) (r c : ℕ) (j₀ : Fin n) :
    #((Finset.Nat.antidiagonalTuple n r).filter fun i ↦ i j₀ ≤ c) ≤
      (c + 1) * (r + 1) ^ (n - 2) := by
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨b₀, hb₀⟩ := exists_ne j₀; let R := {t : Fin n // t ≠ j₀ ∧ t ≠ b₀}
  refine (Finset.card_le_card_of_injOn (fun i ↦ (i j₀, fun t : R ↦ i t.1))
    (t := Finset.range (c + 1) ×ˢ Fintype.piFinset fun _ : R ↦ Finset.range (r + 1))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)).trans_eq ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hi.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t.1)))⟩)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi₁ hi₂
    exact eq_of_antidiag_ne_two hb₀.symm hi₁.1 hi₂.1
      (congrFun (congrArg Prod.snd heq)) (Or.inl (congrArg Prod.fst heq))
  · rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Finset.card_range, card_subtype_ne_two' hb₀.symm]

private lemma card_antidiag_filter_diff_eq {n : ℕ} (k : ℕ) {a b : Fin n} (hab : a ≠ b) (m : ℤ) :
    #((Finset.Nat.antidiagonalTuple n k).filter fun i ↦ (i a : ℤ) - (i b : ℤ) = m) ≤
      (k + 1) ^ (n - 2) := by
  let R := {t : Fin n // t ≠ a ∧ t ≠ b}
  refine (Finset.card_le_card_of_injOn (fun i (t : R) ↦ i t.1)
    (t := Fintype.piFinset fun _ : R ↦ Finset.range (k + 1))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)).trans_eq ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi
    exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le
        (hi.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t.1))))
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hi₁ hi₂
    exact eq_of_antidiag_ne_two hab hi₁.1 hi₂.1 (congrFun heq) (Or.inr (hi₁.2.trans hi₂.2.symm))
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_range,
      card_subtype_ne_two' hab]

private lemma card_biUnion_coord_le {n : ℕ} (hn : 2 ≤ n) (k c : ℕ) :
    #((Finset.univ : Finset (Fin n)).biUnion fun m ↦
      (Finset.Nat.antidiagonalTuple n k).filter fun i ↦ i m ≤ c) ≤
      n * (c + 1) * (k + 1) ^ (n - 2) :=
  Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun m _ ↦ card_antidiag_filter_coord_le hn k c m).trans_eq
      (by simp [Finset.sum_const, smul_eq_mul, mul_assoc]))

private lemma card_biUnion_diff_le (n k B : ℕ) :
    #((Finset.univ : Finset (Fin n)).biUnion fun a ↦ (Finset.univ.erase a).biUnion fun b ↦
      (Finset.range B).biUnion fun m : ℕ ↦
        (Finset.Nat.antidiagonalTuple n k).filter fun i ↦ (i a : ℤ) - (i b : ℤ) = (m : ℤ)) ≤
      n * n * B * (k + 1) ^ (n - 2) := by
  have h1 (a : Fin n) {b : Fin n} (hb : b ∈ Finset.univ.erase a) :
      #((Finset.range B).biUnion fun m : ℕ ↦ (Finset.Nat.antidiagonalTuple n k).filter fun i ↦
        (i a : ℤ) - (i b : ℤ) = (m : ℤ)) ≤ B * (k + 1) ^ (n - 2) :=
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (s := Finset.range B) fun m _ ↦
        card_antidiag_filter_diff_eq k (Finset.mem_erase.mp hb).1.symm (m : ℤ)).trans_eq
        (by simp [Finset.sum_const, smul_eq_mul]))
  have h2 (a : Fin n) : #((Finset.univ.erase a).biUnion fun b ↦ (Finset.range B).biUnion
      fun m : ℕ ↦ (Finset.Nat.antidiagonalTuple n k).filter fun i ↦
        (i a : ℤ) - (i b : ℤ) = (m : ℤ)) ≤ n * B * (k + 1) ^ (n - 2) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun b hb ↦ h1 a hb).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun a _ ↦ h2 a).trans_eq
    (by simp [Finset.sum_const, smul_eq_mul, mul_assoc]))

private lemma card_antidiag_coord_or_diff_le {n : ℕ} (hn : 2 ≤ n) (k c B : ℕ) (hk : 1 ≤ k)
    {s : Finset (Fin n → ℕ)} (hs : ∀ i ∈ s, ∑ a, i a = k ∧
      ((∃ m, i m ≤ c) ∨ (∃ a b : Fin n, a ≠ b ∧ ∃ m < B, (i a : ℤ) - (i b : ℤ) = (m : ℤ)))) :
    #s ≤ (n * (c + 1) + n * n * B + 1) * 2 ^ (n - 2) * k ^ (n - 2) := by
  have hsub : s ⊆ ((Finset.univ : Finset (Fin n)).biUnion fun m ↦
        (Finset.Nat.antidiagonalTuple n k).filter fun i ↦ i m ≤ c) ∪
      ((Finset.univ : Finset (Fin n)).biUnion fun a ↦ (Finset.univ.erase a).biUnion fun b ↦
        (Finset.range B).biUnion fun m ↦ (Finset.Nat.antidiagonalTuple n k).filter
          fun i ↦ (i a : ℤ) - (i b : ℤ) = (m : ℤ)) := fun i hi ↦ by
    obtain ⟨hsum, ⟨m, hm⟩ | ⟨a, b, hab, m, hmB, hdiff⟩⟩ := hs i hi
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hsum, hm⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩,
          Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmB,
            Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hsum, hdiff⟩⟩⟩⟩)
  have hAD := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_biUnion_coord_le hn k c) (card_biUnion_diff_le n k B)))
  calc #s ≤ (n * (c + 1) + n * n * B) * (k + 1) ^ (n - 2) := by rwa [add_mul]
    _ ≤ (n * (c + 1) + n * n * B + 1) * (2 ^ (n - 2) * k ^ (n - 2)) :=
        Nat.mul_le_mul (Nat.le_succ _) (pow_succ_mul_le n k hk)
    _ = (n * (c + 1) + n * n * B + 1) * 2 ^ (n - 2) * k ^ (n - 2) := by ring

private lemma tendsto_ratio_one_of_bound {n : ℕ} (hn : 2 ≤ n) {f g : ℕ → ℝ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hle : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ g k - f k ∧ g k - f k ≤ C * (k : ℝ) ^ (n - 2))
    (hlow : ∀ᶠ k : ℕ in Filter.atTop, c * (k : ℝ) ^ (n - 1) ≤ g k) :
    Filter.Tendsto (fun k : ℕ ↦ f k / g k) Filter.atTop (𝓝 1) := by
  let err : ℕ → ℝ := fun k ↦ (g k - f k) / g k
  have herr_nn : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ err k := by
    filter_upwards [hle, hlow, eventually_ge_atTop 1] with k hlk hgk hk
    exact div_nonneg hlk.1 ((by positivity : 0 < c * (k : ℝ) ^ (n - 1)).trans_le hgk).le
  have herr_le : ∀ᶠ k : ℕ in Filter.atTop, err k ≤ (C / c) * (k : ℝ)⁻¹ := by
    filter_upwards [hle, hlow, eventually_ge_atTop 1] with k hlk hgk hk
    have hkpos : (0 : ℝ) < k := by positivity
    calc err k ≤ (C * (k : ℝ) ^ (n - 2)) / (c * (k : ℝ) ^ (n - 1)) :=
          div_le_div₀ (by positivity) hlk.2 (by positivity) hgk
      _ = (C / c) * (k : ℝ)⁻¹ := by
          rw [show (k : ℝ) ^ (n - 1) = (k : ℝ) ^ (n - 2) * k from by
            rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]; field_simp [hkpos.ne']
  have hbd : Filter.Tendsto (fun k : ℕ ↦ (C / c) * (k : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C / c)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim := tendsto_const_nhds (x := (1 : ℝ)).sub
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd herr_nn herr_le)
  rw [sub_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [hlow, eventually_ge_atTop 1] with k hgk hk
  have hgpos : 0 < g k := (by positivity : 0 < c * (k : ℝ) ^ (n - 1)).trans_le hgk
  dsimp [err]; field_simp [hgpos.ne']; ring

/-- Polynomial bound `#(antisymNbhdLayer n d l k) - #(antisymStrictLayer n d k) ≤ C₁' * k ^ (n - 2)`
for `2 ≤ n`. -/
theorem card_antisymNbhdLayer_sub_antisymStrictLayer_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (l : Fin n → ℤ) : ∃ C₁' > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (#(antisymNbhdLayer n d l k) : ℝ) - (#(antisymStrictLayer n d k) : ℝ) ≤
        C₁' * (k : ℝ) ^ (n - 2) := by
  let S : ℕ := shiftAbsSum l
  refine ⟨(((n * (d + 1) + n * n * (2 * S + 1) + 1) * 2 ^ (n - 2) : ℕ) : ℝ),
    by positivity, fun k hk ↦ ?_⟩
  rw [card_sdiff_cast_sub (antisymStrictLayer_subset_antisymNbhdLayer n d l k)]
  refine mod_cast card_antidiag_coord_or_diff_le hn k d (2 * S + 1) hk fun j hj ↦ ?_
  obtain ⟨hnbhd, hnot⟩ := Finset.mem_sdiff.mp hj
  have hsum := (mem_antisymNbhdLayer_iff.mp hnbhd).1; refine ⟨hsum, ?_⟩
  by_cases hd : ∀ a, d ≤ j a
  · obtain ⟨a, b, hab, _, _⟩ := exists_lt_of_mem_nbhd_not_strict hnbhd fun hm ↦
      hnot (mem_antisymStrictLayer_iff.mpr ⟨hsum, hm, hd⟩)
    exact Or.inr ⟨a, b, hab.ne, j a - j b, by dsimp only [S]; omega, by omega⟩
  · push Not at hd; obtain ⟨m, hm⟩ := hd; exact Or.inl ⟨m, hm.le⟩

/-- Polynomial bound `#(antisymStrictLayer n d k) - #(antisymGapLayer n d l k) ≤ C₂' * k ^ (n - 2)`
for `2 ≤ n`. -/
theorem card_antisymStrictLayer_sub_antisymGapLayer_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (l : Fin n → ℤ) : ∃ C₂' > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (#(antisymStrictLayer n d k) : ℝ) - (#(antisymGapLayer n d l k) : ℝ) ≤
        C₂' * (k : ℝ) ^ (n - 2) := by
  let S : ℕ := shiftAbsSum l
  refine ⟨(((n * (d + 1) + n * n * (4 * S + 1) + 1) * 2 ^ (n - 2) : ℕ) : ℝ),
    by positivity, fun k hk ↦ ?_⟩
  rw [card_sdiff_cast_sub (antisymGapLayer_subset_antisymStrictLayer n d l k)]
  refine mod_cast card_antidiag_coord_or_diff_le hn k d (4 * S + 1) hk fun i hi ↦ ?_
  obtain ⟨hstrict, hnot⟩ := Finset.mem_sdiff.mp hi
  rw [mem_antisymGapLayer_iff] at hnot; push Not at hnot
  obtain ⟨a, b, hab, hle⟩ := hnot hstrict
  obtain ⟨hsum, himono, _⟩ := mem_antisymStrictLayer_iff.mp hstrict; have := himono hab
  exact ⟨hsum, Or.inr ⟨b, a, hab.ne', i b - i a, by dsimp only [S]; omega, by omega⟩⟩

/-- Polynomial bound `#(antisymNbhdLayer n d l k) - #(antisymGapLayer n d l k) ≤ C₁ * k ^ (n - 2)`
for `2 ≤ n`. -/
theorem card_antisymNbhdLayer_sub_antisymGapLayer_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (l : Fin n → ℤ) : ∃ C₁ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (#(antisymNbhdLayer n d l k) : ℝ) - (#(antisymGapLayer n d l k) : ℝ) ≤
        C₁ * (k : ℝ) ^ (n - 2) := by
  obtain ⟨C₁', h1, h1'⟩ := card_antisymNbhdLayer_sub_antisymStrictLayer_le hn d l
  obtain ⟨C₂', h2, h2'⟩ := card_antisymStrictLayer_sub_antisymGapLayer_le hn d l
  exact ⟨C₁' + C₂', add_pos h1 h2, fun k hk ↦ by linarith [h1' k hk, h2' k hk]⟩

/-- Unconditional upper bound `#(antisymStrictLayer n d k) ≤ boundedPartCount k n`. -/
theorem card_antisymStrictLayer_le_boundedPartCount (n d k : ℕ) :
    #(antisymStrictLayer n d k) ≤ Combinatorics.boundedPartCount k n := by
  rw [← card_symNatLayer]
  exact Finset.card_le_card_of_injOn mkSymNat
    (fun i hi ↦ Finset.mem_coe.mpr (mkSymNat_mem_symNatLayer_iff.mpr
      (mem_antisymStrictLayer_iff.mp (Finset.mem_coe.mp hi)).1))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ eq_of_mkSymNat_eq_of_strictMono
      (mem_antisymStrictLayer_iff.mp (Finset.mem_coe.mp hi₁)).2.1
      (mem_antisymStrictLayer_iff.mp (Finset.mem_coe.mp hi₂)).2.1 heq)

/-- Polynomial bound `boundedPartCount k n - #(antisymStrictLayer n d k) ≤ C * k ^ (n - 2)`
for `2 ≤ n`. -/
theorem card_boundedPartCount_sub_antisymStrictLayer_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Combinatorics.boundedPartCount k n : ℝ) - (#(antisymStrictLayer n d k) : ℝ) ≤
        C * (k : ℝ) ^ (n - 2) := by
  refine ⟨(((n * (d + 1) + n * n * 1 + 1) * 2 ^ (n - 2) : ℕ) : ℝ),
    by positivity, fun k hk ↦ ?_⟩
  let img := (antisymStrictLayer n d k).image mkSymNat
  have himg_sub : img ⊆ symNatLayer k n := fun _ hs ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact mkSymNat_mem_symNatLayer_iff.mpr (mem_antisymStrictLayer_iff.mp hi).1
  have himg_card : #img = #(antisymStrictLayer n d k) :=
    Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ eq_of_mkSymNat_eq_of_strictMono
      (mem_antisymStrictLayer_iff.mp hi₁).2.1 (mem_antisymStrictLayer_iff.mp hi₂).2.1 heq
  rw [← card_symNatLayer, ← himg_card, card_sdiff_cast_sub himg_sub,
    ← Finset.card_image_of_injOn (f := symRep) (s := symNatLayer k n \ img)
      fun _ _ _ _ h ↦ symRep_injective h]
  refine mod_cast card_antidiag_coord_or_diff_le hn k d 1 hk fun _ hs ↦ ?_
  obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hlayer, hnotimg⟩ := Finset.mem_sdiff.mp hs'
  have hsum : ∑ a, symRep s a = k := by rw [sum_symRep]; exact mem_symNatLayer_iff.mp hlayer
  refine ⟨hsum, ?_⟩
  by_cases hd : ∀ a, d ≤ symRep s a
  · have hnotmono : ¬ StrictMono (symRep s) := fun hm ↦ hnotimg (Finset.mem_image.mpr
      ⟨symRep s, mem_antisymStrictLayer_iff.mpr ⟨hsum, hm, hd⟩, mkSymNat_symRep s⟩)
    have hex : ∃ a b : Fin n, a < b ∧ symRep s a = symRep s b := by
      by_contra hcon; push Not at hcon
      exact hnotmono fun a b hab ↦ lt_of_le_of_ne (monotone_symRep s hab.le) (hcon a b hab)
    obtain ⟨a, b, hab, _⟩ := hex; exact Or.inr ⟨a, b, hab.ne, 0, Nat.one_pos, by omega⟩
  · push Not at hd; obtain ⟨m, hm⟩ := hd; exact Or.inl ⟨m, hm.le⟩

private lemma card_antisymStrictLayer_one (d k : ℕ) (hk : d ≤ k) :
    #(antisymStrictLayer 1 d k) = 1 := by
  have heq : antisymStrictLayer 1 d k = {fun _ : Fin 1 ↦ k} := by
    ext i; simp only [mem_antisymStrictLayer_iff, Fin.sum_univ_one, Finset.mem_singleton]
    exact ⟨fun ⟨h, _, _⟩ ↦ funext fun a ↦ by rw [Fin.eq_zero a, h], fun h ↦ ⟨by simp [h],
      fun a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _), fun a ↦ by simp [h, hk]⟩⟩
  rw [heq, Finset.card_singleton]

/-- Asymptotic equivalence `#(antisymStrictLayer n d k) / boundedPartCount k n → 1` for
`1 ≤ n`. -/
theorem tendsto_card_antisymStrictLayer_div_boundedPartCount {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (#(antisymStrictLayer n d k) : ℝ) / (Combinatorics.boundedPartCount k n : ℝ))
      Filter.atTop (𝓝 1) := by
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop d] with k hk
    rw [card_antisymStrictLayer_one d k hk, Combinatorics.boundedPartCount_one_right,
      Nat.cast_one, div_one]
  · have hn2' : 2 ≤ n := not_lt.mp hn2
    obtain ⟨C, hCpos, hC⟩ := card_boundedPartCount_sub_antisymStrictLayer_le hn2' d
    obtain ⟨c, hcpos, hc⟩ := Combinatorics.eventually_pos_mul_pow_le_boundedPartCount hn
    refine tendsto_ratio_one_of_bound hn2' hCpos.le hcpos ?_ hc
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact ⟨sub_nonneg.mpr (by exact_mod_cast card_antisymStrictLayer_le_boundedPartCount n d k),
      hC k hk⟩

/-- Shifted ratio `#(antisymStrictLayer n d (k + S).toNat) / #(antisymStrictLayer n d k) → 1`
for `1 ≤ n`. -/
theorem tendsto_card_antisymStrictLayer_add_div {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (S : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦ (#(antisymStrictLayer n d ((k : ℤ) + S).toNat) : ℝ) /
      (#(antisymStrictLayer n d k) : ℝ)) Filter.atTop (𝓝 1) := by
  have h1 := (tendsto_card_antisymStrictLayer_div_boundedPartCount hn d).comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + S.natAbs, fun k hk ↦ by omega⟩ :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℤ) + S).toNat) Filter.atTop Filter.atTop)
  have h3 := (tendsto_card_antisymStrictLayer_div_boundedPartCount hn d).inv₀ one_ne_zero
  rw [inv_one] at h3
  have hmul := (h1.mul (Combinatorics.tendsto_boundedPartCount_add_div hn S)).mul h3
  rw [one_mul, one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop S.natAbs] with k _
  have hne1 : (Combinatorics.boundedPartCount ((k : ℤ) + S).toNat n : ℝ) ≠ 0 := by
    exact_mod_cast Combinatorics.boundedPartCount_ne_zero _ hn
  have hne2 : (Combinatorics.boundedPartCount k n : ℝ) ≠ 0 := by
    exact_mod_cast Combinatorics.boundedPartCount_ne_zero _ hn
  simp only [Function.comp_apply, inv_div]
  rw [div_mul_div_cancel₀ hne1, div_mul_div_cancel₀ hne2]

private lemma eventually_half_mul_pow_le_antisymStrictLayer {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∃ c' > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      c' * (k : ℝ) ^ (n - 1) ≤ (#(antisymStrictLayer n d k) : ℝ) := by
  obtain ⟨c, hcpos, hc⟩ := Combinatorics.eventually_pos_mul_pow_le_boundedPartCount hn
  refine ⟨c / 2, half_pos hcpos, ?_⟩
  filter_upwards [(tendsto_card_antisymStrictLayer_div_boundedPartCount hn d).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hc] with k hkratio hck
  have hpos_bp : (0 : ℝ) < Combinatorics.boundedPartCount k n := by
    exact_mod_cast Combinatorics.boundedPartCount_pos k hn
  linarith [((lt_div_iff₀ hpos_bp).mp hkratio).le,
    mul_le_mul_of_nonneg_left hck (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Neighborhood-to-strict ratio limit `#(antisymNbhdLayer n d l k) / #(antisymStrictLayer n d k)
→ 1` for `1 ≤ n`. -/
theorem tendsto_card_antisymNbhdLayer_div_antisymStrictLayer {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (l : Fin n → ℤ) :
    Filter.Tendsto (fun k : ℕ ↦ (#(antisymNbhdLayer n d l k) : ℝ) /
      (#(antisymStrictLayer n d k) : ℝ)) Filter.atTop (𝓝 1) := by
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop d] with k hk
    have hnbhd : antisymNbhdLayer 1 d l k = {fun _ : Fin 1 ↦ k} := by
      ext j; simp only [mem_antisymNbhdLayer_iff, Fin.sum_univ_one, Finset.mem_singleton]
      exact ⟨fun ⟨h, _, _⟩ ↦ funext fun a ↦ by rw [Fin.eq_zero a, h],
        fun h ↦ ⟨by simp [h], fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ k,
          fun a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _),
          fun _ ↦ hk, fun _ ↦ by simp [h]⟩⟩
    rw [hnbhd, Finset.card_singleton, card_antisymStrictLayer_one d k hk, Nat.cast_one, div_one]
  · have hn2' : 2 ≤ n := not_lt.mp hn2
    obtain ⟨C₁', hC₁'pos, hC₁'⟩ := card_antisymNbhdLayer_sub_antisymStrictLayer_le hn2' d l
    obtain ⟨c', hc'pos, hc'⟩ := eventually_half_mul_pow_le_antisymStrictLayer hn d
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (#(antisymStrictLayer n d k) : ℝ) /
        (#(antisymNbhdLayer n d l k) : ℝ)) Filter.atTop (𝓝 1) := by
      refine tendsto_ratio_one_of_bound hn2' hC₁'pos.le hc'pos ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with k hk
        have hle := Finset.card_le_card (antisymStrictLayer_subset_antisymNbhdLayer n d l k)
        exact ⟨sub_nonneg.mpr (by exact_mod_cast hle), hC₁' k hk⟩
      · filter_upwards [hc'] with k hck
        exact hck.trans (Nat.cast_le.mpr (Finset.card_le_card
          (antisymStrictLayer_subset_antisymNbhdLayer n d l k)))
    have hres := hinv.inv₀ one_ne_zero; rw [inv_one] at hres; exact hres.congr fun k ↦ inv_div _ _

end LayerCardBounds

/-! ### Antisymmetric preimages, fibers, defects (`lemma33`), and stabilizers (`eqA34`) -/

section PreimageFibersDefectAndStabilizer

/-- Preimage finset `ℛ_i` of strictly increasing tail tuples `j` with `d ≤ j a` reaching `i`
under some permutation `l ∘ π` up to an even permutation (`EvenPermEq`). -/
noncomputable def antisymPreimage {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    Finset (Fin n → ℕ) :=
  if (∑ a, (i a : ℤ)) - shiftSum l < 0 then ∅
  else @Finset.filter _ (fun j ↦ ∃ π : Equiv.Perm (Fin n),
    (∀ a, 0 ≤ (j a : ℤ) + l (π a)) ∧ EvenPermEq (fun a ↦ ((j a : ℤ) + l (π a)).toNat) i)
    (Classical.decPred _) (antisymStrictLayer n d (((∑ a, (i a : ℤ)) - shiftSum l).toNat))
theorem antisymPreimage_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    antisymPreimage d l i = if (∑ a, (i a : ℤ)) - shiftSum l < 0 then ∅
      else @Finset.filter _ (fun j ↦ ∃ π : Equiv.Perm (Fin n), (∀ a, 0 ≤ (j a : ℤ) + l (π a)) ∧
        EvenPermEq (fun a ↦ ((j a : ℤ) + l (π a)).toNat) i) (Classical.decPred _)
        (antisymStrictLayer n d (((∑ a, (i a : ℤ)) - shiftSum l).toNat)) := by rfl

private lemma sum_shifted_ofNat {n : ℕ} (j : Fin n → ℕ) (l : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) (hnn : ∀ a, 0 ≤ (j a : ℤ) + l (π a)) :
    (∑ a, (((j a : ℤ) + l (π a)).toNat : ℤ)) = (∑ a, (j a : ℤ)) + shiftSum l := by
  simp_rw [fun a ↦ Int.toNat_of_nonneg (hnn a), Finset.sum_add_distrib, shiftSum_def]
  congr 1; exact Fintype.sum_equiv π (fun a ↦ l (π a)) l fun _ ↦ rfl

@[simp, grind =] theorem mem_antisymPreimage_iff {n d : ℕ} {l : Fin n → ℤ} {i j : Fin n → ℕ} :
    j ∈ antisymPreimage d l i ↔ StrictMono j ∧ (∀ a, d ≤ j a) ∧ ∃ π : Equiv.Perm (Fin n),
      (∀ a, 0 ≤ (j a : ℤ) + l (π a)) ∧ EvenPermEq (fun a ↦ ((j a : ℤ) + l (π a)).toNat) i := by
  rw [antisymPreimage_def]; split_ifs with hneg
  · refine ⟨fun hj ↦ by simp at hj, fun ⟨_, _, π, hnn, heq⟩ ↦ ?_⟩
    have hz := congrArg (Nat.cast (R := ℤ)) (sum_eq_of_evenPermEq heq)
    rw [Nat.cast_sum, sum_shifted_ofNat j l π hnn, Nat.cast_sum] at hz
    have : (0 : ℤ) ≤ ∑ a, (j a : ℤ) := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _; omega
  · simp only [Finset.mem_filter, mem_antisymStrictLayer_iff]
    refine ⟨fun ⟨⟨_, hm, hd⟩, hex⟩ ↦ ⟨hm, hd, hex⟩, fun ⟨hm, hd, π, hnn, heq⟩ ↦ ?_⟩
    have hz := congrArg (Nat.cast (R := ℤ)) (sum_eq_of_evenPermEq heq)
    rw [Nat.cast_sum, sum_shifted_ofNat j l π hnn, Nat.cast_sum] at hz
    have hc : ((∑ r, j r : ℕ) : ℤ) = ∑ a, (j a : ℤ) := by push_cast; rfl
    exact ⟨⟨by omega, hm, hd⟩, π, hnn, heq⟩

theorem antisymPreimage_eq_of_evenPermEq {n : ℕ} (d : ℕ) (l : Fin n → ℤ) {i₁ i₂ : Fin n → ℕ}
    (h : EvenPermEq i₁ i₂) : antisymPreimage d l i₁ = antisymPreimage d l i₂ := by
  ext j; simp only [mem_antisymPreimage_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right
    fun _ ↦ ⟨fun h1 ↦ evenPermEq_trans h1 h, fun h2 ↦ evenPermEq_trans h2 (evenPermEq_symm h)⟩

/-- Upper bound `#(antisymPreimage d l i) ≤ shiftOrbitCard l`. -/
theorem card_antisymPreimage_le {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    #(antisymPreimage d l i) ≤ shiftOrbitCard l := by
  let f : (Fin n → ℤ) → Fin n → ℕ := fun v ↦ symRep (mkSymNat fun a ↦ ((i a : ℤ) - v a).toNat)
  have hsub : antisymPreimage d l i ⊆ (shiftOrbit l).image f := fun j hj ↦ by
    obtain ⟨hmono, _, π, hnn, σ, _, hσ⟩ := mem_antisymPreimage_iff.mp hj
    refine Finset.mem_image.mpr ⟨l ∘ ⇑(π * σ⁻¹), mem_shiftOrbit_iff.mpr ⟨π * σ⁻¹, rfl⟩, ?_⟩
    have hfun : (fun a ↦ ((i a : ℤ) - (l ∘ ⇑(π * σ⁻¹)) a).toNat) = j ∘ ⇑σ⁻¹ := by
      ext a; have ha := congrFun hσ (σ⁻¹ a); have hsi : σ (σ⁻¹ a) = a := by simp
      simp only [Function.comp_apply, Equiv.Perm.coe_mul, hsi] at ha ⊢
      have := hnn (σ⁻¹ a); omega
    dsimp only [f]; rw [hfun, mkSymNat_comp_perm, symRep_mkSymNat_of_monotone hmono.monotone]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (shiftOrbitCard_def l).symm)

/-- Antisymmetric fiber `ℰ_{r, m}` of neighborhood-layer tuples with preimage cardinality `m`. -/
noncomputable def antisymFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (m : ℕ) :
    Finset (Fin n → ℕ) :=
  if 0 ≤ r then @Finset.filter _ (fun j ↦ #(antisymPreimage d l j) = m)
    (Classical.decPred _) (antisymNbhdLayer n d l r.toNat) else ∅
theorem antisymFiber_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (m : ℕ) :
    antisymFiber d l r m = if 0 ≤ r then @Finset.filter _ (fun j ↦ #(antisymPreimage d l j) = m)
      (Classical.decPred _) (antisymNbhdLayer n d l r.toNat) else ∅ := by rfl
@[simp, grind =] theorem mem_antisymFiber_iff {n d : ℕ} {l : Fin n → ℤ} {r : ℤ} {m : ℕ}
    {j : Fin n → ℕ} : j ∈ antisymFiber d l r m ↔
      0 ≤ r ∧ j ∈ antisymNbhdLayer n d l r.toNat ∧ #(antisymPreimage d l j) = m := by
  rw [antisymFiber_def]; split_ifs with hr <;> simp [hr]

/-- Well-separated antisymmetric fiber `ℰ'_{r, m}` on `antisymGapLayer`. -/
noncomputable def antisymGapFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (m : ℕ) :
    Finset (Fin n → ℕ) :=
  if 0 ≤ r then @Finset.filter _ (fun j ↦ #(antisymPreimage d l j) = m)
    (Classical.decPred _) (antisymGapLayer n d l r.toNat) else ∅
theorem antisymGapFiber_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (m : ℕ) :
    antisymGapFiber d l r m = if 0 ≤ r then @Finset.filter _
      (fun j ↦ #(antisymPreimage d l j) = m) (Classical.decPred _)
      (antisymGapLayer n d l r.toNat) else ∅ := by rfl
@[simp, grind =] theorem mem_antisymGapFiber_iff {n d : ℕ} {l : Fin n → ℤ} {r : ℤ} {m : ℕ}
    {j : Fin n → ℕ} : j ∈ antisymGapFiber d l r m ↔
      0 ≤ r ∧ j ∈ antisymGapLayer n d l r.toNat ∧ #(antisymPreimage d l j) = m := by
  rw [antisymGapFiber_def]; split_ifs with hr <;> simp [hr]

theorem antisymGapFiber_subset_antisymFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (m : ℕ) :
    antisymGapFiber d l r m ⊆ antisymFiber d l r m := fun _ hj ↦
  let ⟨hr, hg, hm⟩ := mem_antisymGapFiber_iff.mp hj
  mem_antisymFiber_iff.mpr ⟨hr, antisymGapLayer_subset_antisymNbhdLayer n d l r.toNat hg, hm⟩
theorem disjoint_antisymFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) {m₁ m₂ : ℕ}
    (hm : m₁ ≠ m₂) : Disjoint (antisymFiber d l r m₁) (antisymFiber d l r m₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hm ((mem_antisymFiber_iff.mp h₁).2.2.symm.trans (mem_antisymFiber_iff.mp h₂).2.2)
theorem pairwiseDisjoint_antisymFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (S : Set ℕ) :
    S.PairwiseDisjoint (antisymFiber d l r) := fun _ _ _ _ h ↦ disjoint_antisymFiber d l r h
theorem disjoint_antisymGapFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) {m₁ m₂ : ℕ}
    (hm : m₁ ≠ m₂) : Disjoint (antisymGapFiber d l r m₁) (antisymGapFiber d l r m₂) :=
  (disjoint_antisymFiber d l r hm).mono
    (antisymGapFiber_subset_antisymFiber d l r m₁) (antisymGapFiber_subset_antisymFiber d l r m₂)
theorem pairwiseDisjoint_antisymGapFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) (S : Set ℕ) :
    S.PairwiseDisjoint (antisymGapFiber d l r) := fun _ _ _ _ h ↦ disjoint_antisymGapFiber d l r h

theorem biUnion_antisymFiber_eq_antisymNbhdLayer {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℕ) :
    (Finset.range (shiftOrbitCard l + 1)).biUnion (antisymFiber d l (k : ℤ)) =
      antisymNbhdLayer n d l k := by
  ext j; simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, mem_antisymFiber_iff,
    Int.toNat_natCast]
  exact ⟨fun ⟨_, _, _, hj, _⟩ ↦ hj, fun hj ↦
    ⟨#(antisymPreimage d l j), card_antisymPreimage_le d l j, Int.natCast_nonneg k, hj, rfl⟩⟩

/-- Antisymmetric defect set `𝒜_k` of neighborhood-layer tuples with non-maximal preimage count. -/
noncomputable def antisymDefect {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℤ) :
    Finset (Fin n → ℕ) :=
  if 0 ≤ k then @Finset.filter _ (fun i ↦ #(antisymPreimage d l i) < shiftOrbitCard l)
    (Classical.decPred _) (antisymNbhdLayer n d l k.toNat) else ∅
theorem antisymDefect_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℤ) :
    antisymDefect d l k = if 0 ≤ k then @Finset.filter _
      (fun i ↦ #(antisymPreimage d l i) < shiftOrbitCard l) (Classical.decPred _)
      (antisymNbhdLayer n d l k.toNat) else ∅ := by rfl
@[simp, grind =] theorem mem_antisymDefect_iff {n d : ℕ} {l : Fin n → ℤ} {k : ℤ}
    {i : Fin n → ℕ} : i ∈ antisymDefect d l k ↔
      0 ≤ k ∧ i ∈ antisymNbhdLayer n d l k.toNat ∧ #(antisymPreimage d l i) < shiftOrbitCard l :=
  by rw [antisymDefect_def]; split_ifs with hk <;> simp [hk]

/-- Well-separated antisymmetric defect set `𝒜'_k` on `antisymGapLayer`. -/
noncomputable def antisymGapDefect {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℤ) :
    Finset (Fin n → ℕ) :=
  if 0 ≤ k then @Finset.filter _ (fun i ↦ #(antisymPreimage d l i) < shiftOrbitCard l)
    (Classical.decPred _) (antisymGapLayer n d l k.toNat) else ∅
theorem antisymGapDefect_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℤ) :
    antisymGapDefect d l k = if 0 ≤ k then @Finset.filter _
      (fun i ↦ #(antisymPreimage d l i) < shiftOrbitCard l) (Classical.decPred _)
      (antisymGapLayer n d l k.toNat) else ∅ := by rfl
@[simp, grind =] theorem mem_antisymGapDefect_iff {n d : ℕ} {l : Fin n → ℤ} {k : ℤ}
    {i : Fin n → ℕ} : i ∈ antisymGapDefect d l k ↔
      0 ≤ k ∧ i ∈ antisymGapLayer n d l k.toNat ∧ #(antisymPreimage d l i) < shiftOrbitCard l :=
  by rw [antisymGapDefect_def]; split_ifs with hk <;> simp [hk]

theorem antisymFiber_subset_antisymDefect {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (r : ℤ) {m : ℕ}
    (hm : m < shiftOrbitCard l) : antisymFiber d l r m ⊆ antisymDefect d l r := fun _ hj ↦
  let ⟨hr, hn, hc⟩ := mem_antisymFiber_iff.mp hj; mem_antisymDefect_iff.mpr ⟨hr, hn, hc ▸ hm⟩
theorem antisymGapDefect_subset_antisymDefect {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℤ) :
    antisymGapDefect d l k ⊆ antisymDefect d l k := fun _ hi ↦
  let ⟨hk, hg, hlt⟩ := mem_antisymGapDefect_iff.mp hi
  mem_antisymDefect_iff.mpr ⟨hk, antisymGapLayer_subset_antisymNbhdLayer n d l k.toNat hg, hlt⟩
theorem antisymGapDefect_subset_antisymGapLayer {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℕ) :
    antisymGapDefect d l (k : ℤ) ⊆ antisymGapLayer n d l k :=
  fun _ hi ↦ by simpa using (mem_antisymGapDefect_iff.mp hi).2.1
theorem antisymDefect_subset_antisymNbhdLayer {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (k : ℕ) :
    antisymDefect d l (k : ℤ) ⊆ antisymNbhdLayer n d l k :=
  fun _ hi ↦ by simpa using (mem_antisymDefect_iff.mp hi).2.1

/-- For `i ∈ antisymGapLayer n d l k` with `d + shiftAbsSum l ≤ i ⟨0, hn⟩`,
`#(symPreimage l (mkSymNat i)) ≤ #(antisymPreimage d l i)`. -/
theorem card_symPreimage_le_card_antisymPreimage_of_mem_antisymGapLayer {n : ℕ} (hn : 0 < n)
    {d k : ℕ} {l : Fin n → ℤ} {i : Fin n → ℕ} (hi : i ∈ antisymGapLayer n d l k)
    (hi0 : d + shiftAbsSum l ≤ i ⟨0, hn⟩) :
    #(symPreimage l (mkSymNat i)) ≤ #(antisymPreimage d l i) := by
  refine Finset.card_le_card_of_injOn symRep ?_ (fun _ _ _ _ h ↦ symRep_injective h)
  intro u hu; obtain ⟨π, hπ⟩ := mem_symPreimage_iff.mp (Finset.mem_coe.mp hu)
  obtain ⟨σ, hσ⟩ := mkSymZ_eq_iff.mp (hπ.trans (symNatToZ_mkSymNat i))
  let j : Fin n → ℕ := fun a ↦ ((i a : ℤ) - l (π (σ⁻¹ a))).toNat
  have him := (mem_antisymStrictLayer_iff.mp
    (antisymGapLayer_subset_antisymStrictLayer n d l k hi)).2.1
  have hle0 (a : Fin n) : i ⟨0, hn⟩ ≤ i a := him.monotone (Fin.mk_le_mk.mpr (Nat.zero_le a.1))
  have ha (a : Fin n) := natAbs_le_shiftAbsSum l (π (σ⁻¹ a))
  have hj_mono : StrictMono j := fun a b hab ↦ by
    have := (mem_antisymGapLayer_iff.mp hi).2 a b hab
    have := ha a; have := ha b; have := hle0 a; dsimp only [j]; omega
  have hj_eq : j = symRep u := eq_symRep_of_monotone hj_mono.monotone (by
    rw [← mkSymNat_symRep u]; refine mkSymNat_eq_iff.mpr ⟨σ⁻¹, funext fun a ↦ ?_⟩
    have hsi := congrFun hσ (σ⁻¹ a); have hsq : σ (σ⁻¹ a) = a := by simp
    simp only [Function.comp_apply, hsq] at hsi ⊢; have := ha a; have := hle0 a
    dsimp only [j]; omega)
  suffices hmem : j ∈ antisymPreimage d l i by simpa [hj_eq] using hmem
  exact mem_antisymPreimage_iff.mpr ⟨hj_mono,
    fun a ↦ by have := ha a; have := hle0 a; dsimp only [j]; omega, π * σ⁻¹,
    fun a ↦ by have := ha a; have := hle0 a
               dsimp only [j, Equiv.Perm.coe_mul, Function.comp_apply]; omega,
    1, Equiv.Perm.sign_one, funext fun a ↦ by
      have := ha a; have := hle0 a
      dsimp only [j, Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Function.comp_apply, id_eq]; omega⟩

private lemma card_le_pow_of_lt_two {n k : ℕ} (hn : n < 2)
    {s : Finset (Fin n → ℕ)} (hs : s ⊆ Finset.Nat.antidiagonalTuple n k) :
    (#s : ℝ) ≤ (1 : ℝ) * (k : ℝ) ^ (n - 2) := by
  have hsub := (Finset.card_le_card hs).trans_eq
    (Combinatorics.orderedPartCount_eq_card_antidiagonalTuple k n).symm
  have hle1 : #s ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hn) with rfl | rfl
    · rw [Combinatorics.orderedPartCount_zero_right] at hsub; split_ifs at hsub <;> omega
    · rw [Combinatorics.orderedPartCount_one_right] at hsub; exact hsub
  have hpow : (1 : ℝ) ≤ (k : ℝ) ^ (n - 2) := by rw [show n - 2 = 0 by omega, pow_zero]
  exact (Nat.cast_le.mpr hle1).trans (by simpa using hpow)

/-- Interior boundary + symmetric-defect bound for `antisymGapDefect d l (k : ℤ)`. -/
theorem card_antisymGapDefect_le {n : ℕ} (d : ℕ) (l : Fin n → ℤ) :
    ∃ M' > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (#(antisymGapDefect d l (k : ℤ)) : ℝ) ≤ M' * (k : ℝ) ^ (n - 2) := by
  classical
  by_cases hn : n < 2
  · exact ⟨1, zero_lt_one, fun k _ ↦ card_le_pow_of_lt_two hn
      ((antisymGapDefect_subset_antisymGapLayer d l k).trans
        ((antisymGapLayer_subset_antisymNbhdLayer n d l k).trans
          (antisymNbhdLayer_subset_antidiagonalTuple n d l k)))⟩
  · have hn2 : 2 ≤ n := not_lt.mp hn; have hn0 : 0 < n := by omega
    obtain ⟨M₀, hM₀pos, hM₀⟩ := card_symDefectOrdered_le l
    let c₀ : ℕ := d + shiftAbsSum l; let B₀ : ℝ := ((c₀ + 1) * 2 ^ (n - 2) : ℕ)
    refine ⟨B₀ + M₀, by positivity, fun k hk ↦ ?_⟩
    let j0 : Fin n := ⟨0, hn0⟩
    let bdy := (Finset.Nat.antidiagonalTuple n k).filter fun i ↦ i j0 ≤ c₀
    have hsub : antisymGapDefect d l (k : ℤ) ⊆ bdy ∪ symDefectOrdered l k := fun i hi ↦ by
      obtain ⟨_, hg, hlt⟩ := mem_antisymGapDefect_iff.mp hi
      have hsum := (mem_antisymStrictLayer_iff.mp
        (antisymGapLayer_subset_antisymStrictLayer n d l k hg)).1
      by_cases hi0 : i j0 < c₀
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hsum, hi0.le⟩)
      · exact Finset.mem_union_right _ (mem_symDefectOrdered_iff.mpr ⟨hsum,
          (card_symPreimage_le_card_antisymPreimage_of_mem_antisymGapLayer hn0 hg
            (not_lt.mp hi0)).trans_lt hlt⟩)
    have hbdy : (#bdy : ℝ) ≤ B₀ * (k : ℝ) ^ (n - 2) := by
      dsimp [B₀]; exact_mod_cast (card_antidiag_filter_coord_le hn2 k c₀ j0).trans
        ((Nat.mul_le_mul_left _ (pow_succ_mul_le n k hk)).trans_eq (by ring))
    have hcard : (#(antisymGapDefect d l (k : ℤ)) : ℝ) ≤
        (#bdy : ℝ) + (#(symDefectOrdered l k) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le bdy _)
    linarith [hM₀ k hk]

/-- Polynomial upper bound `#(antisymDefect d l (k : ℤ)) ≤ M * k ^ (n - 2)` for all `1 ≤ k`. -/
theorem card_antisymDefect_le {n : ℕ} (d : ℕ) (l : Fin n → ℤ) :
    ∃ M > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (#(antisymDefect d l (k : ℤ)) : ℝ) ≤ M * (k : ℝ) ^ (n - 2) := by
  classical
  by_cases hn : n < 2
  · exact ⟨1, zero_lt_one, fun k _ ↦ card_le_pow_of_lt_two hn
      ((antisymDefect_subset_antisymNbhdLayer d l k).trans
        (antisymNbhdLayer_subset_antidiagonalTuple n d l k))⟩
  · have hn2 : 2 ≤ n := not_lt.mp hn
    obtain ⟨C₁, hC₁pos, hC₁⟩ := card_antisymNbhdLayer_sub_antisymGapLayer_le hn2 d l
    obtain ⟨M', hM'pos, hM'⟩ := card_antisymGapDefect_le d l
    refine ⟨C₁ + M', add_pos hC₁pos hM'pos, fun k hk ↦ ?_⟩
    have hsub : antisymDefect d l (k : ℤ) \ antisymGapDefect d l (k : ℤ) ⊆
        antisymNbhdLayer n d l k \ antisymGapLayer n d l k := fun i hi ↦ by
      obtain ⟨hd, hnot⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨_, hn, hlt⟩ := mem_antisymDefect_iff.mp hd
      exact Finset.mem_sdiff.mpr ⟨by simpa using hn, fun hg ↦
        hnot (mem_antisymGapDefect_iff.mpr ⟨Int.natCast_nonneg k, by simpa using hg, hlt⟩)⟩
    have hdiff := (by exact_mod_cast Finset.card_le_card hsub :
      (#(antisymDefect d l (k : ℤ) \ antisymGapDefect d l (k : ℤ)) : ℝ) ≤
        #(antisymNbhdLayer n d l k \ antisymGapLayer n d l k))
    rw [← card_sdiff_cast_sub (antisymGapDefect_subset_antisymDefect d l k),
      ← card_sdiff_cast_sub (antisymGapLayer_subset_antisymNbhdLayer n d l k)] at hdiff
    linarith [hC₁ k hk, hM' k hk]

/-- Permutation fiber `𝒩_{j, i}` of permutations `π ∈ Σ_n` with `i + l_π ≥ 0` and
`EvenPermEq (i + l_π) j`. -/
noncomputable def antisymPermFixing {n : ℕ} (l : Fin n → ℤ) (j i : Fin n → ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun π ↦ (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧
    EvenPermEq (fun a ↦ ((i a : ℤ) + l (π a)).toNat) j) (Classical.decPred _) Finset.univ
theorem antisymPermFixing_def {n : ℕ} (l : Fin n → ℤ) (j i : Fin n → ℕ) :
    antisymPermFixing l j i = @Finset.filter _ (fun π ↦ (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧
      EvenPermEq (fun a ↦ ((i a : ℤ) + l (π a)).toNat) j)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_antisymPermFixing_iff {n : ℕ} {l : Fin n → ℤ} {j i : Fin n → ℕ}
    {π : Equiv.Perm (Fin n)} : π ∈ antisymPermFixing l j i ↔
      (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧ EvenPermEq (fun a ↦ ((i a : ℤ) + l (π a)).toNat) j := by
  rw [antisymPermFixing_def]; simp

theorem mem_antisymPreimage_iff_nonempty_antisymPermFixing {n d : ℕ} {l : Fin n → ℤ}
    {j i : Fin n → ℕ} (himono : StrictMono i) (hid : ∀ a, d ≤ i a) :
    i ∈ antisymPreimage d l j ↔ (antisymPermFixing l j i).Nonempty := by
  rw [mem_antisymPreimage_iff]
  exact ⟨fun ⟨_, _, π, hnn, heq⟩ ↦ ⟨π, mem_antisymPermFixing_iff.mpr ⟨hnn, heq⟩⟩,
    fun ⟨π, hπ⟩ ↦ let ⟨hnn, heq⟩ := mem_antisymPermFixing_iff.mp hπ; ⟨himono, hid, π, hnn, heq⟩⟩

theorem shiftStabCard_le_card_antisymPermFixing_of_nonempty {n : ℕ} {l : Fin n → ℤ}
    {j i : Fin n → ℕ} (hne : (antisymPermFixing l j i).Nonempty) :
    shiftStabCard l ≤ #(antisymPermFixing l j i) := by
  obtain ⟨π₀, hπ₀⟩ := hne; obtain ⟨hnn, heq⟩ := mem_antisymPermFixing_iff.mp hπ₀
  rw [shiftStabCard_def]
  refine Finset.card_le_card_of_injOn (fun τ ↦ τ * π₀) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_right_cancel h)
  rw [Finset.mem_coe, Finset.mem_filter] at hτ
  refine Finset.mem_coe.mpr (mem_antisymPermFixing_iff.mpr ?_)
  simp_rw [show ∀ a, l ((τ * π₀) a) = l (π₀ a) from fun a ↦ congrFun hτ.2 (π₀ a)]
  exact ⟨hnn, heq⟩

/-- Stabilizer lower bound `shiftStabCard l ≤ #(antisymPermFixing l j i)` for
`i ∈ antisymPreimage d l j`. -/
theorem shiftStabCard_le_card_antisymPermFixing {n d : ℕ} {l : Fin n → ℤ}
    {j i : Fin n → ℕ} (hi : i ∈ antisymPreimage d l j) :
    shiftStabCard l ≤ #(antisymPermFixing l j i) :=
  let ⟨_, _, π, hnn, heq⟩ := mem_antisymPreimage_iff.mp hi
  shiftStabCard_le_card_antisymPermFixing_of_nonempty
    ⟨π, mem_antisymPermFixing_iff.mpr ⟨hnn, heq⟩⟩

/-- Normalized stabilizer inequality for `i ∈ antisymPreimage d l j`:
`(Real.sqrt (n ! : ℝ))⁻¹ ≤ (#(antisymPermFixing l j i) * shiftOrbitCard l : ℝ) /
((n ! : ℝ) * Real.sqrt (n ! : ℝ))`. -/
theorem inv_sqrt_factorial_le_antisymPermFixing {n d : ℕ} {l : Fin n → ℤ}
    {j i : Fin n → ℕ} (hi : i ∈ antisymPreimage d l j) :
    (Real.sqrt (n ! : ℝ))⁻¹ ≤
      ((#(antisymPermFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ)) /
        ((n ! : ℝ) * Real.sqrt (n ! : ℝ)) := by
  have hfac : (0 : ℝ) < n ! := by positivity
  have hsqrt : 0 ≤ (Real.sqrt (n ! : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmul : (shiftStabCard l : ℝ) ≤ #(antisymPermFixing l j i) := by
    exact_mod_cast shiftStabCard_le_card_antisymPermFixing hi
  have horb : (shiftOrbitCard l : ℝ) * shiftStabCard l = n ! := by
    exact_mod_cast shiftOrbitCard_mul_shiftStabCard l
  have h1 : (1 : ℝ) ≤ (#(antisymPermFixing l j i) : ℝ) * shiftOrbitCard l / n ! := by
    rw [one_le_div hfac, ← horb, mul_comm (shiftOrbitCard l : ℝ)]
    exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
  calc (Real.sqrt (n ! : ℝ))⁻¹ = 1 * (Real.sqrt (n ! : ℝ))⁻¹ := (one_mul _).symm
    _ ≤ (#(antisymPermFixing l j i) : ℝ) * shiftOrbitCard l / n ! * (Real.sqrt (n ! : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 hsqrt
    _ = _ := by rw [div_eq_mul_inv]; ring

end PreimageFibersDefectAndStabilizer

/-! ### Good/bad fibers, asymptotic density, weight lower bounds, and permutation splits -/

section GoodBadAndPermDecomposition

/-- Good maximal-orbit antisymmetric fiber `\tilde{𝒜}_{r, ℳ, ε}`. -/
noncomputable def antisymGood {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Finset (Fin n → ℕ) :=
  @Finset.filter _
    (fun j ↦ ∀ (m : Fin n) (π : Equiv.Perm (Fin n)), 1 - ε < shiftGamma α (j m) (-l (π m)))
    (Classical.decPred _) (antisymFiber d l r (shiftOrbitCard l))
theorem antisymGood_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    antisymGood d l α r ε = @Finset.filter _
      (fun j ↦ ∀ (m : Fin n) (π : Equiv.Perm (Fin n)), 1 - ε < shiftGamma α (j m) (-l (π m)))
      (Classical.decPred _) (antisymFiber d l r (shiftOrbitCard l)) := by rfl
@[simp, grind =] theorem mem_antisymGood_iff {n d : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ}
    {r : ℤ} {ε : ℝ} {j : Fin n → ℕ} :
    j ∈ antisymGood d l α r ε ↔ j ∈ antisymFiber d l r (shiftOrbitCard l) ∧
      ∀ (m : Fin n) (π : Equiv.Perm (Fin n)), 1 - ε < shiftGamma α (j m) (-l (π m)) := by
  rw [antisymGood_def]; simp

/-- Bad maximal-orbit antisymmetric fiber `\check{𝒜}_{r, ℳ, ε}`. -/
noncomputable def antisymBad {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Finset (Fin n → ℕ) :=
  @Finset.filter _
    (fun j ↦ ∃ (m : Fin n) (π : Equiv.Perm (Fin n)), shiftGamma α (j m) (-l (π m)) ≤ 1 - ε)
    (Classical.decPred _) (antisymFiber d l r (shiftOrbitCard l))
theorem antisymBad_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    antisymBad d l α r ε = @Finset.filter _
      (fun j ↦ ∃ (m : Fin n) (π : Equiv.Perm (Fin n)), shiftGamma α (j m) (-l (π m)) ≤ 1 - ε)
      (Classical.decPred _) (antisymFiber d l r (shiftOrbitCard l)) := by rfl
@[simp, grind =] theorem mem_antisymBad_iff {n d : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ}
    {r : ℤ} {ε : ℝ} {j : Fin n → ℕ} :
    j ∈ antisymBad d l α r ε ↔ j ∈ antisymFiber d l r (shiftOrbitCard l) ∧
      ∃ (m : Fin n) (π : Equiv.Perm (Fin n)), shiftGamma α (j m) (-l (π m)) ≤ 1 - ε := by
  rw [antisymBad_def]; simp

/-- Well-separated good maximal-orbit fiber `\tilde{𝒜}'_{r, ℳ, ε}`. -/
noncomputable def antisymGoodGap {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Finset (Fin n → ℕ) := antisymGood d l α r ε ∩ antisymGapFiber d l r (shiftOrbitCard l)
theorem antisymGoodGap_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    antisymGoodGap d l α r ε =
      antisymGood d l α r ε ∩ antisymGapFiber d l r (shiftOrbitCard l) := by rfl
@[simp, grind =] theorem mem_antisymGoodGap_iff {n d : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ}
    {r : ℤ} {ε : ℝ} {j : Fin n → ℕ} :
    j ∈ antisymGoodGap d l α r ε ↔ j ∈ antisymGapFiber d l r (shiftOrbitCard l) ∧
      ∀ (m : Fin n) (π : Equiv.Perm (Fin n)), 1 - ε < shiftGamma α (j m) (-l (π m)) := by
  rw [antisymGoodGap_def, Finset.mem_inter, mem_antisymGood_iff]
  exact ⟨fun ⟨⟨_, h⟩, f⟩ ↦ ⟨f, h⟩,
    fun ⟨f, h⟩ ↦ ⟨⟨antisymGapFiber_subset_antisymFiber d l r _ f, h⟩, f⟩⟩

/-- Well-separated bad maximal-orbit fiber `\check{𝒜}'_{r, ℳ, ε}`. -/
noncomputable def antisymBadGap {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    Finset (Fin n → ℕ) := antisymBad d l α r ε ∩ antisymGapFiber d l r (shiftOrbitCard l)
theorem antisymBadGap_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ) (ε : ℝ) :
    antisymBadGap d l α r ε =
      antisymBad d l α r ε ∩ antisymGapFiber d l r (shiftOrbitCard l) := by rfl
@[simp, grind =] theorem mem_antisymBadGap_iff {n d : ℕ} {l : Fin n → ℤ} {α : ℕ → ℂ}
    {r : ℤ} {ε : ℝ} {j : Fin n → ℕ} :
    j ∈ antisymBadGap d l α r ε ↔ j ∈ antisymGapFiber d l r (shiftOrbitCard l) ∧
      ∃ (m : Fin n) (π : Equiv.Perm (Fin n)), shiftGamma α (j m) (-l (π m)) ≤ 1 - ε := by
  rw [antisymBadGap_def, Finset.mem_inter, mem_antisymBad_iff]
  exact ⟨fun ⟨⟨_, h⟩, f⟩ ↦ ⟨f, h⟩,
    fun ⟨f, h⟩ ↦ ⟨⟨antisymGapFiber_subset_antisymFiber d l r _ f, h⟩, f⟩⟩

theorem antisymGoodGap_subset_antisymGapFiber {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ)
    (r : ℤ) (ε : ℝ) : antisymGoodGap d l α r ε ⊆ antisymGapFiber d l r (shiftOrbitCard l) :=
  fun _ h ↦ (mem_antisymGoodGap_iff.mp h).1
theorem antisymGoodGap_subset_antisymGood {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ)
    (r : ℤ) (ε : ℝ) : antisymGoodGap d l α r ε ⊆ antisymGood d l α r ε := by
  rw [antisymGoodGap_def]; exact Finset.inter_subset_left
theorem antisymGood_union_antisymBad {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ)
    (ε : ℝ) :
    antisymGood d l α r ε ∪ antisymBad d l α r ε = antisymFiber d l r (shiftOrbitCard l) := by
  ext j; simp only [Finset.mem_union, mem_antisymGood_iff, mem_antisymBad_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ ?_⟩
  by_cases hg : ∀ (m : Fin n) (π : Equiv.Perm (Fin n)), 1 - ε < shiftGamma α (j m) (-l (π m))
  · exact Or.inl ⟨hj, hg⟩
  · push Not at hg; exact Or.inr ⟨hj, hg⟩
theorem disjoint_antisymGood_antisymBad {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ)
    (ε : ℝ) : Disjoint (antisymGood d l α r ε) (antisymBad d l α r ε) :=
  Finset.disjoint_left.mpr fun _ hg hb ↦ absurd ((mem_antisymGood_iff.mp hg).2 _ _)
    (not_lt_of_ge (mem_antisymBad_iff.mp hb).2.choose_spec.choose_spec)
theorem antisymGoodGap_union_antisymBadGap {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ) (r : ℤ)
    (ε : ℝ) : antisymGoodGap d l α r ε ∪ antisymBadGap d l α r ε =
      antisymGapFiber d l r (shiftOrbitCard l) := by
  rw [antisymGoodGap_def, antisymBadGap_def, ← Finset.union_inter_distrib_right,
    antisymGood_union_antisymBad,
    Finset.inter_eq_right.mpr (antisymGapFiber_subset_antisymFiber d l r _)]
theorem disjoint_antisymGoodGap_antisymBadGap {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (α : ℕ → ℂ)
    (r : ℤ) (ε : ℝ) : Disjoint (antisymGoodGap d l α r ε) (antisymBadGap d l α r ε) :=
  (disjoint_antisymGood_antisymBad d l α r ε).mono (antisymGoodGap_subset_antisymGood d l α r ε)
    (by rw [antisymBadGap_def]; exact Finset.inter_subset_left)

private lemma antisymBad_eq_empty_eventually_of_le_one {n : ℕ} (hn : n ≤ 1) (d : ℕ)
    (l : Fin n → ℤ) {α : ℕ → ℂ} (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, antisymBad d l α ((k : ℤ) + shiftSum l) ε = ∅ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Eventually.of_forall fun _ ↦ Finset.eq_empty_of_forall_notMem fun j hj ↦
      Fin.elim0 (mem_antisymBad_iff.mp hj).2.choose
  · obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hα.eventually (Ioi_mem_nhds (sub_lt_self (1 : ℝ) hε)))
    refine eventually_atTop.mpr ⟨N + (l 0).natAbs + (-l 0).toNat + 1, fun k hk ↦
      Finset.eq_empty_of_forall_notMem fun j hj ↦ ?_⟩
    obtain ⟨hf, m, π, hb⟩ := mem_antisymBad_iff.mp hj; rw [Fin.eq_zero m, Fin.eq_zero (π 0)] at hb
    have := (le_add_natAbs_of_shiftGamma_neg_le hε (N := N) (fun t ht ↦ hN t ht.le) hb).2
    obtain ⟨hr, hnb, _⟩ := mem_antisymFiber_iff.mp hf
    have hwt := (mem_antisymNbhdLayer_iff.mp hnb).1
    rw [Fin.sum_univ_one] at hwt; rw [shiftSum_def, Fin.sum_univ_one] at hr hwt; omega

/-- Eventual polynomial bound `#(antisymBad d l α ((k : ℤ) + shiftSum l) ε) ≤ C * k ^ (n - 2)`
as `k → ∞` when `‖α k‖ → 1` and `0 < ε`. -/
theorem card_antisymBad_le {n : ℕ} (d : ℕ) (l : Fin n → ℤ) {α : ℕ → ℂ}
    (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      (#(antisymBad d l α ((k : ℤ) + shiftSum l) ε) : ℝ) ≤ C * (k : ℝ) ^ (n - 2) := by
  by_cases hn : n < 2
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [antisymBad_eq_empty_eventually_of_le_one (Nat.lt_succ_iff.mp hn) d l hα hε,
      eventually_ge_atTop 1] with k hkemp _
    rw [hkemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hn2 : 2 ≤ n := not_lt.mp hn
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hα.eventually (Ioi_mem_nhds (sub_lt_self (1 : ℝ) hε)))
    let h : ℕ := Finset.univ.sup fun r : Fin n ↦ (l r).natAbs
    refine ⟨(((n * (N + h + 1) + 1) * 3 ^ (n - 2) : ℕ) : ℝ), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop ((shiftSum l).natAbs + 1)] with k hk
    let r : ℕ := ((k : ℤ) + shiftSum l).toNat
    have hsub : antisymBad d l α ((k : ℤ) + shiftSum l) ε ⊆ (Finset.univ : Finset (Fin n)).biUnion
        fun m ↦ (Finset.Nat.antidiagonalTuple n r).filter fun j ↦ j m ≤ N + h := fun j hj ↦ by
      obtain ⟨hfiber, m, π, hbad⟩ := mem_antisymBad_iff.mp hj
      have hwt := (mem_antisymNbhdLayer_iff.mp (mem_antisymFiber_iff.mp hfiber).2.1).1
      have := (le_add_natAbs_of_shiftGamma_neg_le hε (N := N) (fun t ht ↦ hN t ht.le) hbad).2
      have := Finset.le_sup (f := fun r : Fin n ↦ (l r).natAbs) (Finset.mem_univ (π m))
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hwt, by omega⟩⟩
    have hpow : (r + 1) ^ (n - 2) ≤ (3 * k) ^ (n - 2) := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast (Finset.card_le_card hsub).trans ((card_biUnion_coord_le hn2 r (N + h)).trans
      ((Nat.mul_le_mul (Nat.le_succ _) hpow).trans_eq (by rw [Nat.mul_pow, ← mul_assoc])))

private lemma tendsto_card_antisymGoodGap_one (d : ℕ) (l : Fin 1 → ℤ) {α : ℕ → ℂ}
    (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k : ℕ ↦ (#(antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε) : ℝ) /
      (#(antisymStrictLayer 1 d k) : ℝ)) Filter.atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [antisymBad_eq_empty_eventually_of_le_one le_rfl d l hα hε,
    eventually_ge_atTop (d + (l 0).natAbs + (-l 0).toNat + 1)] with k hk_bad hk
  have hsum_l : shiftSum l = l 0 := by rw [shiftSum_def, Fin.sum_univ_one]
  let r : ℕ := ((k : ℤ) + shiftSum l).toNat; let j₀ : Fin 1 → ℕ := fun _ ↦ r
  have horb : shiftOrbitCard l = 1 := by
    have := shiftOrbitCard_mul_shiftStabCard l; have := shiftOrbitCard_pos l
    have := shiftStabCard_pos l; simp only [Nat.factorial_one] at *; nlinarith
  have hj₀_gap : j₀ ∈ antisymGapLayer 1 d l r := mem_antisymGapLayer_iff.mpr
    ⟨mem_antisymStrictLayer_iff.mpr ⟨by simp [j₀], fun _ _ _ ↦ by omega,
      fun _ ↦ by dsimp [j₀, r]; rw [hsum_l]; omega⟩, fun _ _ _ ↦ by omega⟩
  have hpre : #(antisymPreimage d l j₀) = shiftOrbitCard l := by
    have hm : (fun _ : Fin 1 ↦ k) ∈ antisymPreimage d l j₀ := mem_antisymPreimage_iff.mpr
      ⟨fun _ _ _ ↦ by omega, fun _ ↦ by omega, 1, fun a ↦ by simp [Fin.eq_zero a]; omega,
        1, Equiv.Perm.sign_one, funext fun a ↦ by simp [Fin.eq_zero a, j₀, r, hsum_l]⟩
    have := card_antisymPreimage_le d l j₀; have := Finset.card_pos.mpr ⟨_, hm⟩; omega
  have hj₀_good : j₀ ∈ antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε := by
    have hf : j₀ ∈ antisymGapFiber d l ((k : ℤ) + shiftSum l) (shiftOrbitCard l) :=
      mem_antisymGapFiber_iff.mpr ⟨by rw [hsum_l]; omega, hj₀_gap, hpre⟩
    rw [← antisymGoodGap_union_antisymBadGap d l α ((k : ℤ) + shiftSum l) ε,
      Finset.mem_union] at hf
    exact hf.resolve_right fun h ↦ by simp [antisymBadGap_def, hk_bad] at h
  have hgg : antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε = {j₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀_good, fun j hj ↦ funext fun a ↦ by
      have hs := (mem_antisymStrictLayer_iff.mp (antisymGapLayer_subset_antisymStrictLayer 1 d l r
        (mem_antisymGapFiber_iff.mp (antisymGoodGap_subset_antisymGapFiber d l α _ _ hj)).2.1)).1
      rw [Fin.eq_zero a]; simpa [Fin.sum_univ_one] using hs⟩
  rw [hgg, Finset.card_singleton, card_antisymStrictLayer_one d k (by omega),
    Nat.cast_one, div_one]

/-- Asymptotic density `#(antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε) /
#(antisymStrictLayer n d k) → 1` as `k → ∞` for `1 ≤ n`, `‖α k‖ → 1`, and `0 < ε`. -/
theorem tendsto_card_antisymGoodGap_div_antisymStrictLayer {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (l : Fin n → ℤ) {α : ℕ → ℂ} (hα : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k : ℕ ↦ (#(antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε) : ℝ) /
      (#(antisymStrictLayer n d k) : ℝ)) Filter.atTop (𝓝 1) := by
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1; exact tendsto_card_antisymGoodGap_one d l hα hε
  · have hn2' : 2 ≤ n := not_lt.mp hn2
    obtain ⟨C₂', hC₂'pos, hC₂'⟩ := card_antisymStrictLayer_sub_antisymGapLayer_le hn2' d l
    obtain ⟨M, hMpos, hM⟩ := card_antisymDefect_le d l
    obtain ⟨C, _, hC⟩ := card_antisymBad_le d l hα hε
    obtain ⟨c', hc'pos, hc'⟩ := eventually_half_mul_pow_le_antisymStrictLayer hn d
    let K : ℝ := C₂' * 2 ^ (n - 2) + M * 2 ^ (n - 2) + C
    have hsub_le : ∀ᶠ k : ℕ in Filter.atTop,
        0 ≤ (#(antisymStrictLayer n d ((k : ℤ) + shiftSum l).toNat) : ℝ) -
          (#(antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε) : ℝ) ∧
        (#(antisymStrictLayer n d ((k : ℤ) + shiftSum l).toNat) : ℝ) -
          (#(antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε) : ℝ) ≤ K * (k : ℝ) ^ (n - 2) := by
      filter_upwards [hC, eventually_ge_atTop ((shiftSum l).natAbs + 1)] with k hCk hk
      let r : ℕ := ((k : ℤ) + shiftSum l).toNat
      let G := antisymGoodGap d l α ((k : ℤ) + shiftSum l) ε
      have hr1 : 1 ≤ r := by omega
      have hrc : (r : ℤ) = (k : ℤ) + shiftSum l := Int.toNat_of_nonneg (by omega)
      have hgs : G ⊆ antisymStrictLayer n d r := fun j hj ↦
        antisymGapLayer_subset_antisymStrictLayer n d l r
          (mem_antisymGapFiber_iff.mp (antisymGoodGap_subset_antisymGapFiber d l α _ _ hj)).2.1
      have hcov : antisymStrictLayer n d r \ G ⊆
          (antisymStrictLayer n d r \ antisymGapLayer n d l r) ∪
            antisymDefect d l ((k : ℤ) + shiftSum l) ∪
            antisymBad d l α ((k : ℤ) + shiftSum l) ε := fun j hj ↦ by
        obtain ⟨hs, hnot⟩ := Finset.mem_sdiff.mp hj
        by_cases hg : j ∈ antisymGapLayer n d l r
        · by_cases hlt : #(antisymPreimage d l j) < shiftOrbitCard l
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_antisymDefect_iff.mpr
              ⟨by omega, hrc ▸ antisymGapLayer_subset_antisymNbhdLayer n d l r hg, hlt⟩))
          · have hf : j ∈ antisymGapFiber d l ((k : ℤ) + shiftSum l) (shiftOrbitCard l) :=
              mem_antisymGapFiber_iff.mpr ⟨by omega, hrc ▸ hg,
                le_antisymm (card_antisymPreimage_le d l j) (not_lt.mp hlt)⟩
            rw [← antisymGoodGap_union_antisymBadGap d l α ((k : ℤ) + shiftSum l) ε,
              Finset.mem_union] at hf
            exact Finset.mem_union_right _ (by
              rw [antisymBadGap_def] at hf; exact (Finset.mem_inter.mp (hf.resolve_left hnot)).1)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hg⟩))
      have hpow : (r : ℝ) ^ (n - 2) ≤ (2 * (k : ℝ)) ^ (n - 2) := by
        gcongr; exact_mod_cast (by omega : r ≤ 2 * k)
      have h1 : (#(antisymStrictLayer n d r \ G) : ℝ) ≤
          (#(antisymStrictLayer n d r \ antisymGapLayer n d l r) : ℝ) +
            (#(antisymDefect d l ((k : ℤ) + shiftSum l)) : ℝ) +
            (#(antisymBad d l α ((k : ℤ) + shiftSum l) ε) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have h2 := (hC₂' r hr1).trans
        ((mul_le_mul_of_nonneg_left hpow hC₂'pos.le).trans_eq (by rw [mul_pow, ← mul_assoc]))
      have h3 := (hM r hr1).trans
        ((mul_le_mul_of_nonneg_left hpow hMpos.le).trans_eq (by rw [mul_pow, ← mul_assoc]))
      rw [card_sdiff_cast_sub (antisymGapLayer_subset_antisymStrictLayer n d l r)] at h2
      rw [hrc] at h3
      refine ⟨sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hgs), ?_⟩
      rw [card_sdiff_cast_sub hgs]; dsimp [K]; linarith
    have hlow : ∀ᶠ k : ℕ in Filter.atTop, (c' / 2) * (k : ℝ) ^ (n - 1) ≤
        (#(antisymStrictLayer n d ((k : ℤ) + shiftSum l).toNat) : ℝ) := by
      filter_upwards [hc', (tendsto_card_antisymStrictLayer_add_div hn d (shiftSum l)).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), eventually_ge_atTop 1] with k hck hr hk
      have hwpos : (0 : ℝ) < #(antisymStrictLayer n d k) :=
        (by positivity : 0 < c' * (k : ℝ) ^ (n - 1)).trans_le hck
      linarith [((lt_div_iff₀ hwpos).mp hr).le,
        mul_le_mul_of_nonneg_left hck (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hmain := (tendsto_ratio_one_of_bound hn2' (by positivity : 0 ≤ K) (half_pos hc'pos)
      hsub_le hlow).mul (tendsto_card_antisymStrictLayer_add_div hn d (shiftSum l))
    rw [one_mul] at hmain; refine hmain.congr' ?_
    filter_upwards [hlow, eventually_ge_atTop 1] with k hlowk hk
    exact div_mul_div_cancel₀
      ((by positivity : 0 < (c' / 2) * (k : ℝ) ^ (n - 1)).trans_le hlowk).ne'

/-- For `ε ≤ 1`, `j ∈ antisymGood d l α r ε`, and `π ∈ antisymPermFixing l j i`,
`(1 - ε) ^ (l (π a)).natAbs ≤ ‖shiftBeta α (i a) (l (π a))‖`. -/
theorem one_sub_pow_le_norm_shiftBeta_of_mem_antisymGood {n d : ℕ} {l : Fin n → ℤ}
    {α : ℕ → ℂ} {r : ℤ} {ε : ℝ} (hε : ε ≤ 1) {j i : Fin n → ℕ}
    (hj : j ∈ antisymGood d l α r ε) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ antisymPermFixing l j i) (a : Fin n) :
    (1 - ε) ^ (l (π a)).natAbs ≤ ‖shiftBeta α (i a) (l (π a))‖ := by
  obtain ⟨hnn, σ, _, hσ⟩ := mem_antisymPermFixing_iff.mp hπ
  have htoNat : ((i a : ℤ) + l (π a)).toNat = j (σ a) := by
    have h := congrFun hσ a; simp only [Function.comp_apply] at h; have := hnn a; omega
  refine one_sub_pow_le_norm_shiftBeta_of_shiftGamma_neg hε (hnn a) ?_
  rw [htoNat, ← Equiv.swap_apply_left (σ a) (π a)]
  exact (mem_antisymGood_iff.mp hj).2 (σ a) (Equiv.swap (σ a) (π a))

theorem one_sub_pow_le_norm_shiftBeta_of_mem_antisymGoodGap {n d : ℕ} {l : Fin n → ℤ}
    {α : ℕ → ℂ} {r : ℤ} {ε : ℝ} (hε : ε ≤ 1) {j i : Fin n → ℕ}
    (hj : j ∈ antisymGoodGap d l α r ε) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ antisymPermFixing l j i) (a : Fin n) :
    (1 - ε) ^ (l (π a)).natAbs ≤ ‖shiftBeta α (i a) (l (π a))‖ :=
  one_sub_pow_le_norm_shiftBeta_of_mem_antisymGood hε
    (antisymGoodGap_subset_antisymGood d l α r ε hj) hπ a

/-- Valid antisymmetric permutations `Σ''_{n, i}` landing in injective nonnegative tuples. -/
noncomputable def validAntisymPerms {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun π ↦ (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧
    Function.Injective (fun a ↦ ((i a : ℤ) + l (π a)).toNat)) (Classical.decPred _) Finset.univ
theorem validAntisymPerms_def {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    validAntisymPerms l i = @Finset.filter _ (fun π ↦ (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧
      Function.Injective (fun a ↦ ((i a : ℤ) + l (π a)).toNat))
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_validAntisymPerms_iff {n : ℕ} {l : Fin n → ℤ} {i : Fin n → ℕ}
    {π : Equiv.Perm (Fin n)} : π ∈ validAntisymPerms l i ↔
      (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧ Function.Injective (fun a ↦ ((i a : ℤ) + l (π a)).toNat) :=
  by rw [validAntisymPerms_def]; simp

/-- Good-gap valid permutations: `π ∈ validAntisymPerms l i` landing in `antisymGapLayer`. -/
noncomputable def validAntisymGapPerms {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun π ↦ (fun a ↦ ((i a : ℤ) + l (π a)).toNat) ∈
    antisymGapLayer n d l ((∑ a, (i a : ℤ)) + shiftSum l).toNat)
    (Classical.decPred _) (validAntisymPerms l i)
theorem validAntisymGapPerms_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    validAntisymGapPerms d l i = @Finset.filter _ (fun π ↦ (fun a ↦ ((i a : ℤ) + l (π a)).toNat) ∈
      antisymGapLayer n d l ((∑ a, (i a : ℤ)) + shiftSum l).toNat)
      (Classical.decPred _) (validAntisymPerms l i) := by rfl
@[simp, grind =] theorem mem_validAntisymGapPerms_iff {n d : ℕ} {l : Fin n → ℤ}
    {i : Fin n → ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ validAntisymGapPerms d l i ↔ π ∈ validAntisymPerms l i ∧
      (fun a ↦ ((i a : ℤ) + l (π a)).toNat) ∈
        antisymGapLayer n d l ((∑ a, (i a : ℤ)) + shiftSum l).toNat := by
  rw [validAntisymGapPerms_def]; simp

/-- Remainder valid permutations `Σ'''_{n, i}` outside `validAntisymGapPerms`. -/
noncomputable def validAntisymBadPerms {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    Finset (Equiv.Perm (Fin n)) := validAntisymPerms l i \ validAntisymGapPerms d l i
theorem validAntisymBadPerms_def {n : ℕ} (d : ℕ) (l : Fin n → ℤ) (i : Fin n → ℕ) :
    validAntisymBadPerms d l i = validAntisymPerms l i \ validAntisymGapPerms d l i := by rfl
@[simp, grind =] theorem mem_validAntisymBadPerms_iff {n d : ℕ} {l : Fin n → ℤ}
    {i : Fin n → ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ validAntisymBadPerms d l i ↔ π ∈ validAntisymPerms l i ∧ π ∉ validAntisymGapPerms d l i :=
  by rw [validAntisymBadPerms_def, Finset.mem_sdiff]

theorem validAntisymGapPerms_union_validAntisymBadPerms {n : ℕ} (d : ℕ) (l : Fin n → ℤ)
    (i : Fin n → ℕ) :
    validAntisymGapPerms d l i ∪ validAntisymBadPerms d l i = validAntisymPerms l i := by
  rw [validAntisymBadPerms_def]
  exact Finset.union_sdiff_of_subset fun _ h ↦ (mem_validAntisymGapPerms_iff.mp h).1
theorem disjoint_validAntisymGapPerms_validAntisymBadPerms {n : ℕ} (d : ℕ) (l : Fin n → ℤ)
    (i : Fin n → ℕ) : Disjoint (validAntisymGapPerms d l i) (validAntisymBadPerms d l i) := by
  rw [validAntisymBadPerms_def]; exact disjoint_sdiff_self_right

theorem shifted_mem_antisymNbhdLayer_of_mem_validAntisymPerms {n d k : ℕ} {l : Fin n → ℤ}
    {i : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ validAntisymPerms l i) :
    (fun a ↦ ((i a : ℤ) + l (π a)).toNat) ∈
      antisymNbhdLayer n d l ((k : ℤ) + shiftSum l).toNat := by
  obtain ⟨hsum, himono, hid⟩ := mem_antisymStrictLayer_iff.mp hi
  obtain ⟨hnn, hinj⟩ := mem_validAntisymPerms_iff.mp hπ
  have := sum_shifted_ofNat i l π hnn
  have : (∑ a, (i a : ℤ)) = k := by exact_mod_cast hsum
  have : ((∑ a, ((i a : ℤ) + l (π a)).toNat : ℕ) : ℤ) =
      ∑ a, (((i a : ℤ) + l (π a)).toNat : ℤ) := by push_cast; rfl
  refine mem_antisymNbhdLayer_iff.mpr ⟨by omega, hinj, i, himono, hid, fun a ↦ ?_⟩
  have := hnn a; rw [show ((((i a : ℤ) + l (π a)).toNat : ℤ) - (i a : ℤ)) = l (π a) by omega]
  exact natAbs_le_shiftAbsSum l (π a)

theorem shifted_mem_antisymNbhdLayer_sdiff_gapLayer_of_mem_validAntisymBadPerms {n d k : ℕ}
    {l : Fin n → ℤ} {i : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ validAntisymBadPerms d l i) :
    (fun a ↦ ((i a : ℤ) + l (π a)).toNat) ∈
      antisymNbhdLayer n d l ((k : ℤ) + shiftSum l).toNat \
        antisymGapLayer n d l ((k : ℤ) + shiftSum l).toNat := by
  obtain ⟨hval, hnot⟩ := mem_validAntisymBadPerms_iff.mp hπ
  have hsumZ : (∑ a, (i a : ℤ)) = (k : ℤ) := by
    exact_mod_cast (mem_antisymStrictLayer_iff.mp hi).1
  exact Finset.mem_sdiff.mpr ⟨shifted_mem_antisymNbhdLayer_of_mem_validAntisymPerms hi hval,
    fun hgap ↦ hnot (mem_validAntisymGapPerms_iff.mpr ⟨hval, by simpa [hsumZ] using hgap⟩)⟩

/-- For `i` (`StrictMono`, `∀ a, d ≤ i a`) and `j ∈ antisymGapLayer`, `π ∈ antisymPermFixing`
iff `∀ a, 0 ≤ i a + l (π a)` and `fun a ↦ (i a + l (π a)).toNat = j`. -/
theorem mem_antisymPermFixing_iff_eq_of_mem_antisymGapLayer {n d r : ℕ} {l : Fin n → ℤ}
    {i j : Fin n → ℕ} (himono : StrictMono i) (hid : ∀ a, d ≤ i a)
    (hj : j ∈ antisymGapLayer n d l r) {π : Equiv.Perm (Fin n)} :
    π ∈ antisymPermFixing l j i ↔
      (∀ a, 0 ≤ (i a : ℤ) + l (π a)) ∧ (fun a ↦ ((i a : ℤ) + l (π a)).toNat) = j := by
  rw [mem_antisymPermFixing_iff]
  exact ⟨fun ⟨hnn, heq⟩ ↦ ⟨hnn, eq_of_mkSymNat_shifted_eq_of_mem_antisymGapLayer
    himono hid hj hnn (mkSymNat_eq_of_evenPermEq heq)⟩,
    fun ⟨hnn, heq⟩ ↦ ⟨hnn, heq ▸ evenPermEq_refl j⟩⟩

private lemma strictMono_of_mem_antisymGapFiber {n d : ℕ} {l : Fin n → ℤ} {r : ℤ} {t : ℕ}
    {j : Fin n → ℕ} (hj : j ∈ antisymGapFiber d l r t) : StrictMono j :=
  (mem_antisymStrictLayer_iff.mp (antisymGapLayer_subset_antisymStrictLayer n d l r.toNat
    (mem_antisymGapFiber_iff.mp hj).2.1)).2.1

theorem pairwiseDisjoint_antisymPermFixing_gapFiber {n d : ℕ} (l : Fin n → ℤ) (r : ℤ)
    (t : ℕ) (i : Fin n → ℕ) :
    (antisymGapFiber d l r t : Set (Fin n → ℕ)).PairwiseDisjoint fun j ↦
      antisymPermFixing l j i := fun _ hj₁ _ hj₂ hne ↦
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_evenPermEq_of_strictMono
    (strictMono_of_mem_antisymGapFiber hj₁) (strictMono_of_mem_antisymGapFiber hj₂)
    (evenPermEq_trans (evenPermEq_symm (mem_antisymPermFixing_iff.mp h₁).2)
      (mem_antisymPermFixing_iff.mp h₂).2))

theorem pairwiseDisjoint_biUnion_antisymPermFixing_gapFiber {n d : ℕ} (l : Fin n → ℤ)
    (r : ℤ) (i : Fin n → ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint fun t ↦ (antisymGapFiber d l r t).biUnion fun j ↦
      antisymPermFixing l j i := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
  obtain ⟨j₁, hj₁, hπ₁⟩ := Finset.mem_biUnion.mp h₁
  obtain ⟨j₂, hj₂, hπ₂⟩ := Finset.mem_biUnion.mp h₂
  have hj_eq : j₁ = j₂ := eq_of_evenPermEq_of_strictMono
    (strictMono_of_mem_antisymGapFiber hj₁) (strictMono_of_mem_antisymGapFiber hj₂)
    (evenPermEq_trans (evenPermEq_symm (mem_antisymPermFixing_iff.mp hπ₁).2)
      (mem_antisymPermFixing_iff.mp hπ₂).2)
  subst hj_eq; exact Finset.disjoint_left.mp (disjoint_antisymGapFiber d l r hne) hj₁ hj₂

/-- Disjoint fiber partition of `validAntisymGapPerms d l i` over `antisymGapFiber`. -/
theorem validAntisymGapPerms_eq_biUnion_antisymGapFiber {n d k : ℕ} {l : Fin n → ℤ}
    {i : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k) :
    validAntisymGapPerms d l i = (Finset.Icc 1 (shiftOrbitCard l)).biUnion fun t ↦
      (antisymGapFiber d l ((k : ℤ) + shiftSum l) t).biUnion fun j ↦
        antisymPermFixing l j i := by
  obtain ⟨hsum, himono, hid⟩ := mem_antisymStrictLayer_iff.mp hi
  have hsumZ : (∑ a, (i a : ℤ)) = (k : ℤ) := by exact_mod_cast hsum
  ext π; simp only [mem_validAntisymGapPerms_iff, mem_validAntisymPerms_iff, Finset.mem_biUnion,
    Finset.mem_Icc, mem_antisymGapFiber_iff]
  constructor
  · rintro ⟨⟨hnn, _⟩, hgap⟩
    let u : Fin n → ℕ := fun a ↦ ((i a : ℤ) + l (π a)).toNat
    have h1 : (∑ a, (u a : ℤ)) = (k : ℤ) + shiftSum l := by
      dsimp only [u]; rw [sum_shifted_ofNat i l π hnn, hsumZ]
    have h2 : (0 : ℤ) ≤ ∑ a, (u a : ℤ) := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hpre : i ∈ antisymPreimage d l u :=
      (mem_antisymPreimage_iff_nonempty_antisymPermFixing himono hid).mpr
        ⟨π, mem_antisymPermFixing_iff.mpr ⟨hnn, evenPermEq_refl u⟩⟩
    exact ⟨#(antisymPreimage d l u), ⟨Finset.card_pos.mpr ⟨_, hpre⟩,
      card_antisymPreimage_le d l u⟩, u, ⟨by omega, by simpa [u, hsumZ] using hgap, rfl⟩,
      mem_antisymPermFixing_iff.mpr ⟨hnn, evenPermEq_refl u⟩⟩
  · rintro ⟨_, _, j, ⟨_, hgap, _⟩, hπj⟩
    obtain ⟨hnn, heq⟩ :=
      (mem_antisymPermFixing_iff_eq_of_mem_antisymGapLayer himono hid hgap).mp hπj
    exact ⟨⟨hnn, heq ▸ (mem_antisymStrictLayer_iff.mp
      (antisymGapLayer_subset_antisymStrictLayer n d l _ hgap)).2.1.injective⟩,
      by simpa [heq, hsumZ] using hgap⟩

/-- Sum decomposition over `validAntisymGapPerms d l i`. -/
theorem sum_validAntisymGapPerms {M : Type*} [AddCommMonoid M] {n d k : ℕ} {l : Fin n → ℤ}
    {i : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k) (f : Equiv.Perm (Fin n) → M) :
    ∑ π ∈ validAntisymGapPerms d l i, f π =
      ∑ t ∈ Finset.Icc 1 (shiftOrbitCard l),
        ∑ j ∈ antisymGapFiber d l ((k : ℤ) + shiftSum l) t,
          ∑ π ∈ antisymPermFixing l j i, f π := by
  rw [validAntisymGapPerms_eq_biUnion_antisymGapFiber hi,
    Finset.sum_biUnion (pairwiseDisjoint_biUnion_antisymPermFixing_gapFiber l _ i _)]
  exact Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_biUnion (pairwiseDisjoint_antisymPermFixing_gapFiber l _ _ i)

/-- Full sum decomposition over `validAntisymPerms l i` into bad and gap-fiber terms. -/
theorem sum_validAntisymPerms {M : Type*} [AddCommMonoid M] {n d k : ℕ} {l : Fin n → ℤ}
    {i : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k) (f : Equiv.Perm (Fin n) → M) :
    ∑ π ∈ validAntisymPerms l i, f π =
      (∑ π ∈ validAntisymBadPerms d l i, f π) +
      ∑ t ∈ Finset.Icc 1 (shiftOrbitCard l),
        ∑ j ∈ antisymGapFiber d l ((k : ℤ) + shiftSum l) t,
          ∑ π ∈ antisymPermFixing l j i, f π := by
  rw [← validAntisymGapPerms_union_validAntisymBadPerms d l i,
    Finset.sum_union (disjoint_validAntisymGapPerms_validAntisymBadPerms d l i),
    add_comm, sum_validAntisymGapPerms hi f]

end GoodBadAndPermDecomposition

end Papers.arxiv_2507_17181
