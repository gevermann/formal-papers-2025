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
public import Papers.arxiv_2506_23766.CarefreeLocal
public import Papers.arxiv_2506_23766.CarefreeSieve

import Papers.arxiv_2506_23766.LatticeCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carefree Triple Box Counts and Inclusion–Exclusion

This file extends the analytic carefree sieve of `CarefreeSieve.lean` from strict `< N` bounds on
`[1, R₁] × [1, R₂]` to non-strict `≤ N` bounds and general boxes `[R₁', R₁] × (R₂', R₂]` and
`[R₁', R₁] × [R₂', R₂]` via inclusion–exclusion, showing that the ratio boundary line `a / c = R₁'`
contributes `O(√N)` points.

## Main declarations

* `Papers.arxiv_2506_23766.carefreeTripleSetLe`, `mem_carefreeTripleSetLe_iff`,
  `finite_carefreeTripleSetLe`, `tendsto_carefreeTripleSetLe_div`: carefree triples with
  non-strict threshold `a * b^(2/3) * c ≤ N` in `[1, R₁] × [1, R₂]`.
* `Papers.arxiv_2506_23766.carefreeStripSet`, `mem_carefreeStripSet_iff`,
  `finite_carefreeStripSet`, `tendsto_carefreeStripSet_div`: strip asymptotics on
  `[R₁', R₁] × [1, R₂]` via subtraction and `O(√N)` boundary-line control.
* `Papers.arxiv_2506_23766.carefreeBoxSetIoc`, `mem_carefreeBoxSetIoc_iff`,
  `finite_carefreeBoxSetIoc`, `carefreeBoxSetClosed`, `mem_carefreeBoxSetClosed_iff`,
  `finite_carefreeBoxSetClosed`: box sets and finiteness on `[R₁', R₁] × (R₂', R₂]` and
  `[R₁', R₁] × [R₂', R₂]`.
* `Papers.arxiv_2506_23766.sum_Icc_sub_sum_Icc_eq_sum_Ioc`, `tendsto_carefreeBoxSetIoc_div`,
  `tendsto_carefreeBoxSetClosed_div`: inclusion–exclusion sum identity and box asymptotics.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Proposition 4.11 (`Apr_14.tex:1372-1403`) and Theorem 1.4 inclusion–exclusion
  (`Apr_14.tex:434-467, 1414-1427`) of `Apr_14.tex` (`arXiv:2506.23766v2`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2506_23766

/-! ### Non-strict threshold and box inclusion–exclusion from Proposition 4.11 -/

/-- Carefree triples with non-strict threshold `a * b^(2/3) * c ≤ N` in `[1, R₁] × [1, R₂]`. -/
def carefreeTripleSetLe (τ : ZMod 32) (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t | 1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
        (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
        (t.2.2 : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ R₁ * (t.2.2 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
        IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
        (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
          (t.2.2.natAbs : ZMod 32) ^ 3 = τ }

/-- Membership characterization for `carefreeTripleSetLe`. -/
@[simp]
theorem mem_carefreeTripleSetLe_iff (τ : ZMod 32) (N R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ carefreeTripleSetLe τ N R₁ R₂ ↔
      1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
      (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
      (t.2.2 : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ R₁ * (t.2.2 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
      IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
        (t.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  rfl

private lemma carefreeTripleSet_subset_le (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    carefreeTripleSet τ N R₁ R₂ ⊆ carefreeTripleSetLe τ N R₁ R₂ := fun _ ht ↦ by
  rw [mem_carefreeTripleSet_iff, mem_rLattice_iff] at ht
  exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.1.2.2.2.1.le, ht.1.2.2.2.2.1, ht.1.2.2.2.2.2.1,
    ht.1.2.2.2.2.2.2, ht.2.1, ht.2.2⟩

private lemma carefreeTripleSetLe_subset_succ (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    carefreeTripleSetLe τ N R₁ R₂ ⊆ carefreeTripleSet τ (N + 1) R₁ R₂ := fun _ ht ↦ by
  rw [mem_carefreeTripleSet_iff, mem_rLattice_iff]
  exact ⟨⟨ht.1, ht.2.1, ht.2.2.1, by linarith [ht.2.2.2.1], ht.2.2.2.2.1, ht.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.1⟩, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- `carefreeTripleSetLe τ N R₁ R₂` is finite. -/
theorem finite_carefreeTripleSetLe (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    (carefreeTripleSetLe τ N R₁ R₂).Finite :=
  (finite_carefreeTripleSet τ (N + 1) R₁ R₂).subset (carefreeTripleSetLe_subset_succ τ N R₁ R₂)

/-- Non-strict `≤ N` version of Proposition 4.11. -/
theorem tendsto_carefreeTripleSetLe_div (τ : ZMod 32) {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    Tendsto
      (fun N : ℝ ↦ ((carefreeTripleSetLe τ N R₁ R₂).ncard : ℝ) / N)
      atTop
      (nhds ((carefreeEulerOdd / (2 * 1024)) * Real.log R₁ *
        ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) := by
  set L : ℝ := (carefreeEulerOdd / (2 * 1024)) * Real.log R₁ *
    ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b
  have hlo := tendsto_carefreeTripleSet_div τ hR₁ hR₂
  have hratio : Tendsto (fun N : ℝ ↦ (N + 1) / N) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℝ ↦ (1 : ℝ) + N⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN; field_simp [hN.ne']
  have hhi : Tendsto (fun N : ℝ ↦ ((carefreeTripleSet τ (N + 1) R₁ R₂).ncard : ℝ) / N)
      atTop (nhds L) := by
    have hmul : Tendsto (fun N : ℝ ↦
        (((carefreeTripleSet τ (N + 1) R₁ R₂).ncard : ℝ) / (N + 1)) * ((N + 1) / N))
        atTop (nhds L) := by
      simpa [L] using (hlo.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).mul hratio
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have hN1 : N + 1 ≠ 0 := by linarith
    field_simp [hN.ne', hN1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (carefreeTripleSet_subset_le τ N R₁ R₂)
        (finite_carefreeTripleSetLe τ N R₁ R₂))) hN.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (carefreeTripleSetLe_subset_succ τ N R₁ R₂)
        (finite_carefreeTripleSet τ (N + 1) R₁ R₂))) hN.le

private def ratioBoundaryLine (τ : ZMod 32) (N R₁' R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t ∈ carefreeTripleSetLe τ N R₁ R₂ | (t.1 : ℝ) / (t.2.2 : ℝ) = R₁' }

private lemma card_ratioBoundaryLine_le (τ : ZMod 32) {N R₁' R₁ R₂ : ℝ} (hN : 0 ≤ N) :
    (ratioBoundaryLine τ N R₁' R₁ R₂).ncard ≤ ⌊R₂⌋₊ * ⌊Real.sqrt N⌋₊ := by
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 ⌊R₂⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt N⌋₊
  let f : ℤ × ℤ × ℤ → ℕ × ℕ := fun t ↦ (t.2.1.natAbs, t.2.2.natAbs)
  have hmaps : Set.MapsTo f (ratioBoundaryLine τ N R₁' R₁ R₂) (S : Set (ℕ × ℕ)) := by
    rintro ⟨a, b, c⟩ ⟨hmem, _⟩
    rcases (mem_carefreeTripleSetLe_iff τ N R₁ R₂ _).mp hmem with
      ⟨ha1, hb1, hc1, hprod, hca, _, hbR₂, _, _⟩
    have hb_pos : 0 < b := by exact_mod_cast (show (0 : ℝ) < (b : ℝ) by linarith)
    have hc_pos : 0 < c := by exact_mod_cast (show (0 : ℝ) < (c : ℝ) by linarith)
    have hb_cast : (b.natAbs : ℝ) = (b : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb_pos.le]
    have hc_cast : (c.natAbs : ℝ) = (c : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hc_pos.le]
    have hcsq : (c : ℝ) ^ 2 ≤ N := by
      have hbr : (1 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hb1 (by positivity)
      have h1 : (c : ℝ) ^ 2 ≤ (a : ℝ) * (c : ℝ) := by nlinarith
      have h2 : (a : ℝ) * (c : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 3) * (c : ℝ) := by
        calc (a : ℝ) * (c : ℝ) = (a : ℝ) * 1 * (c : ℝ) := by ring
          _ ≤ (a : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 3) * (c : ℝ) := by gcongr
      linarith
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨Int.natAbs_pos.mpr hb_pos.ne', Nat.le_floor (hb_cast.symm ▸ hbR₂)⟩,
      ⟨Int.natAbs_pos.mpr hc_pos.ne',
        Nat.le_floor (hc_cast.symm ▸ (Real.le_sqrt (by linarith) hN).mpr hcsq)⟩⟩
  have hinj : Set.InjOn f (ratioBoundaryLine τ N R₁' R₁ R₂) := by
    intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
    simp only [f, Prod.mk.injEq] at heq
    have h1m := (mem_carefreeTripleSetLe_iff τ N R₁ R₂ _).mp h₁.1
    have h2m := (mem_carefreeTripleSetLe_iff τ N R₁ R₂ _).mp h₂.1
    have hb₁ : 0 < b₁ := by exact_mod_cast (show (0 : ℝ) < (b₁ : ℝ) by linarith [h1m.2.1])
    have hb₂ : 0 < b₂ := by exact_mod_cast (show (0 : ℝ) < (b₂ : ℝ) by linarith [h2m.2.1])
    have hc₁ : 0 < c₁ := by exact_mod_cast (show (0 : ℝ) < (c₁ : ℝ) by linarith [h1m.2.2.1])
    have hc₂ : 0 < c₂ := by exact_mod_cast (show (0 : ℝ) < (c₂ : ℝ) by linarith [h2m.2.2.1])
    have hbeq : b₁ = b₂ := by omega
    have hceq : c₁ = c₂ := by omega
    have haeq : a₁ = a₂ := by
      have hc1R : (c₁ : ℝ) ≠ 0 := by positivity
      have haR : (a₁ : ℝ) = (a₂ : ℝ) :=
        (div_left_inj₀ hc1R).mp (h₁.2.trans (hceq ▸ h₂.2).symm)
      exact_mod_cast haR
    exact Prod.ext haeq (Prod.ext hbeq hceq)
  have hfin : (ratioBoundaryLine τ N R₁' R₁ R₂).Finite :=
    (finite_carefreeTripleSetLe τ N R₁ R₂).subset fun _ ht ↦ ht.1
  calc (ratioBoundaryLine τ N R₁' R₁ R₂).ncard
      = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
    _ ≤ S.card := Finset.card_le_card_of_injOn f
        (fun x hx ↦ hmaps (hfin.mem_toFinset.mp hx))
        (fun x hx y hy hxy ↦ hinj (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy) hxy)
    _ = ⌊R₂⌋₊ * ⌊Real.sqrt N⌋₊ := by simp [S, Finset.card_product]

private lemma tendsto_ratioBoundaryLine_div (τ : ZMod 32) (R₁' R₁ R₂ : ℝ) :
    Tendsto (fun N : ℝ ↦ ((ratioBoundaryLine τ N R₁' R₁ R₂).ncard : ℝ) / N) atTop (nhds 0) := by
  have hhi : Tendsto (fun N : ℝ ↦ (⌊R₂⌋₊ : ℝ) * (Real.sqrt N)⁻¹) atTop (nhds 0) := by
    have hsq : Tendsto (fun N : ℝ ↦ (Real.sqrt N)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨(max b 0) ^ 2, fun N hN ↦ le_trans (le_max_left b 0)
          ((Real.le_sqrt (le_max_right b 0) (le_trans (sq_nonneg _) hN)).mpr hN)⟩)
    simpa using hsq.const_mul (⌊R₂⌋₊ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN; positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hbd :
      ((ratioBoundaryLine τ N R₁' R₁ R₂).ncard : ℝ) ≤ (⌊R₂⌋₊ : ℝ) * (⌊Real.sqrt N⌋₊ : ℝ) := by
    exact_mod_cast card_ratioBoundaryLine_le τ hN.le
  have hfl : (⌊Real.sqrt N⌋₊ : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  calc ((ratioBoundaryLine τ N R₁' R₁ R₂).ncard : ℝ) / N
      ≤ ((⌊R₂⌋₊ : ℝ) * (⌊Real.sqrt N⌋₊ : ℝ)) / N := div_le_div_of_nonneg_right hbd hN.le
    _ ≤ ((⌊R₂⌋₊ : ℝ) * Real.sqrt N) / N := by gcongr
    _ = ((⌊R₂⌋₊ : ℝ) * Real.sqrt N) / (Real.sqrt N * Real.sqrt N) := by
        rw [Real.mul_self_sqrt hN.le]
    _ = (⌊R₂⌋₊ : ℝ) * (Real.sqrt N)⁻¹ := by field_simp [hsq_pos.ne']

/-- Carefree triples with `a * b^(2/3) * c ≤ N`, `R₁' ≤ a / c ≤ R₁`, and `1 ≤ b ≤ R₂`. -/
def carefreeStripSet (τ : ZMod 32) (N R₁' R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t | 1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
        (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
        R₁' ≤ (t.1 : ℝ) / (t.2.2 : ℝ) ∧ (t.1 : ℝ) / (t.2.2 : ℝ) ≤ R₁ ∧ (t.2.1 : ℝ) ≤ R₂ ∧
        IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
        (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
          (t.2.2.natAbs : ZMod 32) ^ 3 = τ }

/-- Membership characterization for `carefreeStripSet`. -/
@[simp]
theorem mem_carefreeStripSet_iff (τ : ZMod 32) (N R₁' R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ carefreeStripSet τ N R₁' R₁ R₂ ↔
      1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
      (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
      R₁' ≤ (t.1 : ℝ) / (t.2.2 : ℝ) ∧ (t.1 : ℝ) / (t.2.2 : ℝ) ≤ R₁ ∧ (t.2.1 : ℝ) ≤ R₂ ∧
      IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
        (t.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  rfl

/-- `carefreeStripSet` is finite when `1 ≤ R₁'`. -/
theorem finite_carefreeStripSet (τ : ZMod 32) (N : ℝ) {R₁' R₁ R₂ : ℝ} (hR₁' : 1 ≤ R₁') :
    (carefreeStripSet τ N R₁' R₁ R₂).Finite :=
  (finite_carefreeTripleSetLe τ N R₁ R₂).subset fun t ht ↦ by
    have hc : 0 < (t.2.2 : ℝ) := by linarith [ht.2.2.1]
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, (one_le_div hc).mp (hR₁'.trans ht.2.2.2.2.1),
      (div_le_iff₀ hc).mp ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2⟩

/-- Asymptotic density of `carefreeStripSet τ N R₁' R₁ R₂` for `1 ≤ R₁' ≤ R₁` and `1 ≤ R₂`. -/
theorem tendsto_carefreeStripSet_div (τ : ZMod 32) {R₁' R₁ R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂ : 1 ≤ R₂) :
    Tendsto
      (fun N : ℝ ↦ ((carefreeStripSet τ N R₁' R₁ R₂).ncard : ℝ) / N)
      atTop
      (nhds ((carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) := by
  have hcomb := ((tendsto_carefreeTripleSetLe_div τ (hR₁'.trans hR₁) hR₂).sub
    (tendsto_carefreeTripleSetLe_div τ hR₁' hR₂)).add (tendsto_ratioBoundaryLine_div τ R₁' R₁ R₂)
  have hlim :
      (carefreeEulerOdd / (2 * 1024)) * Real.log R₁ *
          (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) -
        (carefreeEulerOdd / (2 * 1024)) * Real.log R₁' *
          (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) + 0 =
      (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b := by
    rw [add_zero, Real.log_div (by linarith) (by linarith)]; ring
  rw [hlim] at hcomb
  refine hcomb.congr fun N ↦ ?_
  have hsub : carefreeTripleSetLe τ N R₁' R₂ ⊆ carefreeTripleSetLe τ N R₁ R₂ := fun t ht ↦ by
    have hc : 0 < (t.2.2 : ℝ) := by linarith [ht.2.2.1]
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
      ht.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hR₁ hc.le), ht.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩
  have hdecomp : carefreeStripSet τ N R₁' R₁ R₂ =
      (carefreeTripleSetLe τ N R₁ R₂ \ carefreeTripleSetLe τ N R₁' R₂) ∪
        ratioBoundaryLine τ N R₁' R₁ R₂ := by
    ext t
    simp only [mem_carefreeStripSet_iff, Set.mem_union, Set.mem_sdiff, ratioBoundaryLine,
      Set.mem_ofPred_eq, mem_carefreeTripleSetLe_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      have hc : 0 < (t.2.2 : ℝ) := by linarith
      have hm : 1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
          (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
          (t.2.2 : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ R₁ * (t.2.2 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
          IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
          (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
            (t.2.2.natAbs : ZMod 32) ^ 3 = τ :=
        ⟨h1, h2, h3, h4, (one_le_div hc).mp (hR₁'.trans h5), (div_le_iff₀ hc).mp h6, h7, h8, h9⟩
      rcases eq_or_lt_of_le h5 with heq | hlt
      · exact Or.inr ⟨hm, heq.symm⟩
      · exact Or.inl ⟨hm, fun h' ↦ by linarith [(div_le_iff₀ hc).mpr h'.2.2.2.2.2.1]⟩
    · rintro (⟨hm, hnot⟩ | ⟨hm, heq⟩)
      · have hc : 0 < (t.2.2 : ℝ) := by linarith [hm.2.2.1]
        have hgt : R₁' < (t.1 : ℝ) / (t.2.2 : ℝ) := by
          by_contra hle; push Not at hle
          exact hnot ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, (div_le_iff₀ hc).mp hle,
            hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
        exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hgt.le, (div_le_iff₀ hc).mpr hm.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
      · have hc : 0 < (t.2.2 : ℝ) := by linarith [hm.2.2.1]
        exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, heq.ge, (div_le_iff₀ hc).mpr hm.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
  have hdisj : Disjoint (carefreeTripleSetLe τ N R₁ R₂ \ carefreeTripleSetLe τ N R₁' R₂)
      (ratioBoundaryLine τ N R₁' R₁ R₂) := by
    rw [Set.disjoint_left]; intro t hdiff hline
    apply hdiff.2
    have hm := (mem_carefreeTripleSetLe_iff τ N R₁ R₂ t).mp hline.1
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
      (div_le_iff₀ (by linarith [hm.2.2.1])).mp hline.2.le, hm.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
  have hfin1 := finite_carefreeTripleSetLe τ N R₁ R₂
  have hfin2 := finite_carefreeTripleSetLe τ N R₁' R₂
  have hcard : ((carefreeStripSet τ N R₁' R₁ R₂).ncard : ℝ) =
      ((carefreeTripleSetLe τ N R₁ R₂).ncard : ℝ) - ((carefreeTripleSetLe τ N R₁' R₂).ncard : ℝ) +
      ((ratioBoundaryLine τ N R₁' R₁ R₂).ncard : ℝ) := by
    rw [hdecomp, Set.ncard_union_eq hdisj hfin1.sdiff (hfin1.subset fun _ ht ↦ ht.1),
      Set.ncard_sdiff hsub hfin2, Nat.cast_add, Nat.cast_sub (Set.ncard_le_ncard hsub hfin1)]
  rw [hcard]; ring

/-- Carefree triples with `a * b^(2/3) * c ≤ N`, `a / c ∈ [R₁', R₁]`, and `b ∈ (R₂', R₂]`. -/
def carefreeBoxSetIoc (τ : ZMod 32) (N R₁' R₁ R₂' R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t | 1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
        (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
        R₁' ≤ (t.1 : ℝ) / (t.2.2 : ℝ) ∧ (t.1 : ℝ) / (t.2.2 : ℝ) ≤ R₁ ∧
        R₂' < (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
        IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
        (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
          (t.2.2.natAbs : ZMod 32) ^ 3 = τ }

/-- Membership characterization for `carefreeBoxSetIoc`. -/
@[simp]
theorem mem_carefreeBoxSetIoc_iff (τ : ZMod 32) (N R₁' R₁ R₂' R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ carefreeBoxSetIoc τ N R₁' R₁ R₂' R₂ ↔
      1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
      (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
      R₁' ≤ (t.1 : ℝ) / (t.2.2 : ℝ) ∧ (t.1 : ℝ) / (t.2.2 : ℝ) ≤ R₁ ∧
      R₂' < (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
      IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
        (t.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  rfl

/-- Carefree triples with `a * b^(2/3) * c ≤ N`, `a / c ∈ [R₁', R₁]`, and `b ∈ [R₂', R₂]`. -/
def carefreeBoxSetClosed (τ : ZMod 32) (N R₁' R₁ R₂' R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t | 1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
        (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
        R₁' ≤ (t.1 : ℝ) / (t.2.2 : ℝ) ∧ (t.1 : ℝ) / (t.2.2 : ℝ) ≤ R₁ ∧
        R₂' ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
        IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
        (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
          (t.2.2.natAbs : ZMod 32) ^ 3 = τ }

/-- Membership characterization for `carefreeBoxSetClosed`. -/
@[simp]
theorem mem_carefreeBoxSetClosed_iff (τ : ZMod 32) (N R₁' R₁ R₂' R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ carefreeBoxSetClosed τ N R₁' R₁ R₂' R₂ ↔
      1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
      (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) ≤ N ∧
      R₁' ≤ (t.1 : ℝ) / (t.2.2 : ℝ) ∧ (t.1 : ℝ) / (t.2.2 : ℝ) ≤ R₁ ∧
      R₂' ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ ∧
      IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
        (t.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  rfl

/-- `carefreeBoxSetIoc` is finite when `1 ≤ R₁'`. -/
theorem finite_carefreeBoxSetIoc (τ : ZMod 32) (N : ℝ) {R₁' R₁ R₂' R₂ : ℝ} (hR₁' : 1 ≤ R₁') :
    (carefreeBoxSetIoc τ N R₁' R₁ R₂' R₂).Finite :=
  (finite_carefreeStripSet τ N hR₁').subset fun _ ht ↦
    ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2⟩

/-- `carefreeBoxSetClosed` is finite when `1 ≤ R₁'`. -/
theorem finite_carefreeBoxSetClosed (τ : ZMod 32) (N : ℝ) {R₁' R₁ R₂' R₂ : ℝ} (hR₁' : 1 ≤ R₁') :
    (carefreeBoxSetClosed τ N R₁' R₁ R₂' R₂).Finite :=
  (finite_carefreeStripSet τ N hR₁').subset fun _ ht ↦
    ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2⟩

/-- Inclusion–exclusion difference for finite sums over `Finset.Icc 1`:
`∑ k ∈ Icc 1 b, f k - ∑ k ∈ Icc 1 a, f k = ∑ k ∈ Ioc a b, f k` for `1 ≤ a ≤ b`. -/
theorem sum_Icc_sub_sum_Icc_eq_sum_Ioc {f : ℕ → ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc 1 b, f k) - (∑ k ∈ Finset.Icc 1 a, f k) =
      ∑ k ∈ Finset.Ioc a b, f k := by
  have hsdiff : Finset.Icc 1 b \ Finset.Icc 1 a = Finset.Ioc a b := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_right hab), hsdiff]; ring

/-- Box inclusion–exclusion asymptotic on `[R₁', R₁] × (R₂', R₂]`. -/
theorem tendsto_carefreeBoxSetIoc_div (τ : ZMod 32) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun N : ℝ ↦ ((carefreeBoxSetIoc τ N R₁' R₁ R₂' R₂).ncard : ℝ) / N)
      atTop
      (nhds ((carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) := by
  have hdiff := (tendsto_carefreeStripSet_div τ hR₁' hR₁ (hR₂'.trans hR₂)).sub
    (tendsto_carefreeStripSet_div τ hR₁' hR₁ hR₂')
  have hlim :
      (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
          (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) -
        (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
          (∑ b ∈ Finset.Icc 1 ⌊R₂'⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) =
      (carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Ioc ⌊R₂'⌋₊ ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b := by
    rw [← mul_sub, sum_Icc_sub_sum_Icc_eq_sum_Ioc (Nat.le_floor (by simpa using hR₂'))
      (Nat.floor_mono hR₂)]
  rw [hlim] at hdiff
  refine hdiff.congr fun N ↦ ?_
  have hsub : carefreeStripSet τ N R₁' R₁ R₂' ⊆ carefreeStripSet τ N R₁' R₁ R₂ := fun _ ht ↦
    ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.1.trans hR₂, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩
  have heq : carefreeBoxSetIoc τ N R₁' R₁ R₂' R₂ =
      carefreeStripSet τ N R₁' R₁ R₂ \ carefreeStripSet τ N R₁' R₁ R₂' := by
    ext t; simp only [mem_carefreeBoxSetIoc_iff, Set.mem_sdiff, mem_carefreeStripSet_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h6, h8, h9, h10⟩, fun h' ↦ by linarith [h'.2.2.2.2.2.2.1]⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h8, h9, h10⟩, hnot⟩
      have hgt : R₂' < (t.2.1 : ℝ) := by
        by_contra hle; push Not at hle; exact hnot ⟨h1, h2, h3, h4, h5, h6, hle, h9, h10⟩
      exact ⟨h1, h2, h3, h4, h5, h6, hgt, h8, h9, h10⟩
  have hfin := finite_carefreeStripSet τ N (R₁ := R₁) (R₂ := R₂) hR₁'
  have hfin' := finite_carefreeStripSet τ N (R₁ := R₁) (R₂ := R₂') hR₁'
  rw [heq, Set.ncard_sdiff hsub hfin', Nat.cast_sub (Set.ncard_le_ncard hsub hfin), sub_div]

/-- Box inclusion–exclusion asymptotic on closed `[R₁', R₁] × [R₂', R₂]`. -/
theorem tendsto_carefreeBoxSetClosed_div (τ : ZMod 32) {R₁' R₁ R₂' R₂ : ℝ}
    (hR₁' : 1 ≤ R₁') (hR₁ : R₁' ≤ R₁) (hR₂' : 1 ≤ R₂') (hR₂ : R₂' ≤ R₂) :
    Tendsto
      (fun N : ℝ ↦ ((carefreeBoxSetClosed τ N R₁' R₁ R₂' R₂).ncard : ℝ) / N)
      atTop
      (nhds ((carefreeEulerOdd / (2 * 1024)) * Real.log (R₁ / R₁') *
        ∑ b ∈ Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) := by
  have hceil_ge1 : 1 ≤ ⌈R₂'⌉₊ := by
    have : (1 : ℝ) ≤ (⌈R₂'⌉₊ : ℝ) := hR₂'.trans (Nat.le_ceil R₂'); exact_mod_cast this
  by_cases hceil1 : ⌈R₂'⌉₊ = 1
  · have hR₂'1 : R₂' = 1 :=
      le_antisymm (by have h := Nat.le_ceil R₂'; rw [hceil1] at h; simpa using h) hR₂'
    have hset : ∀ N : ℝ, carefreeBoxSetClosed τ N R₁' R₁ R₂' R₂ =
        carefreeStripSet τ N R₁' R₁ R₂ := fun N ↦ by
      ext t; simp only [mem_carefreeBoxSetClosed_iff, mem_carefreeStripSet_iff, hR₂'1]; tauto
    simp_rw [hset, hceil1]
    exact tendsto_carefreeStripSet_div τ hR₁' hR₁ (hR₂'.trans hR₂)
  · let m : ℕ := ⌈R₂'⌉₊ - 1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hm_le : (m : ℝ) ≤ R₂ := ((Nat.lt_ceil).mp (show m < ⌈R₂'⌉₊ by omega)).le.trans hR₂
    have hset : ∀ N : ℝ, carefreeBoxSetClosed τ N R₁' R₁ R₂' R₂ =
        carefreeBoxSetIoc τ N R₁' R₁ (m : ℝ) R₂ := fun N ↦ by
      ext t; simp only [mem_carefreeBoxSetClosed_iff, mem_carefreeBoxSetIoc_iff]
      have hiff : 1 ≤ (t.2.1 : ℝ) → (R₂' ≤ (t.2.1 : ℝ) ↔ (m : ℝ) < (t.2.1 : ℝ)) := fun hb1 ↦ by
        have hb_nn : 0 ≤ t.2.1 := by exact_mod_cast (show (0 : ℝ) ≤ (t.2.1 : ℝ) by linarith)
        have hcast : (t.2.1.natAbs : ℝ) = (t.2.1 : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb_nn]
        rw [← hcast, ← Nat.ceil_le, Nat.cast_lt]; omega
      exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
          ⟨h1, h2, h3, h4, h5, h6, (hiff h2).mp h7, h8, h9, h10⟩,
        fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
          ⟨h1, h2, h3, h4, h5, h6, (hiff h2).mpr h7, h8, h9, h10⟩⟩
    have hIoc : Finset.Ioc m ⌊R₂⌋₊ = Finset.Icc ⌈R₂'⌉₊ ⌊R₂⌋₊ := by
      ext b; simp only [Finset.mem_Ioc, Finset.mem_Icc, m]; omega
    simp_rw [hset]
    simpa [Nat.floor_natCast, hIoc] using tendsto_carefreeBoxSetIoc_div τ hR₁' hR₁ hm1 hm_le

end Papers.arxiv_2506_23766
