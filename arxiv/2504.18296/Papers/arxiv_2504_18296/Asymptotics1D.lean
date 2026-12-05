/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.PosHomogeneous
public import Papers.arxiv_2504_18296.Symmetry1D
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Sums and Asymptotics (Section 4, Part 2 of arXiv:2504.18296)

Formalization of Section 4 (`sections/4_The_Symmetry_Coefficient_of_1d.tex`, lines 183–249) of
Max Nilsson and Pontus Giselsson, *The Symmetry Coefficient of Positively Homogeneous Functions*
(`arXiv:2504.18296`):

1. **Theorem 4.1 (`symmetry_sum_absPow`)**: for `1 < p 0 ≤ p 1 ≤ ... ≤ p (m - 1)` and positive
   weights `lam i > 0`, the weighted sum `H x := ∑ i, lam i * |x| ^ (p i)` is Legendre in
   `Γ₀(ℝ)` and satisfies `α(H) = min α(|·|^{p 0}) α(|·|^{p (m - 1)})`.
2. **Theorem 4.2 (`asymptotic_theorem_1d`)**:
   - Part (i) (`bregmanSymmetryCoeff_absPow_gt_inv_two_mul`): `α(|·|^p) > (2p)⁻¹` for `p > 2`.
   - Part (ii) (`bregmanSymmetryCoeff_absPow_eventually_lt`): for every `c ∈ (0, 2)`, eventually
     `α(|·|^p) < (cp)⁻¹` as `p → ∞`.
   - Part (iii) (`tendsto_two_mul_bregmanSymmetryCoeff_absPow`,
     `bregmanSymmetryCoeff_absPow_isEquivalent`): `2 * p * α(|·|^p) → 1` and
     `α(|·|^p) ~ (2p)⁻¹` as `p → ∞`.
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff)
open VariationalAnalysis (InGamma0 IsLegendre)
open scoped Topology

/-! ### 1. Theorem 4.1 (`prp::answering-proposition to question`): Sums of 1D Powers -/

section SumAbsPow

private lemma coe_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma isERealPosHomOn_smul_absPow (c r : ℝ) :
    IsERealPosHomOn r (interior {x : ℝ | ((c : ℝ) : EReal) * absPow r x ≠ ⊤})
      (fun x : ℝ ↦ ((c : ℝ) : EReal) * absPow r x) := by
  rw [isERealPosHomOn_iff]
  intro lam hlam x _ _
  simp only [absPow_apply, smul_eq_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg x)]
  ring

private lemma bregmanSymmetryCoeff_absPow_le_of_between {x y z : ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    min (bregmanSymmetryCoeff (absPow x)) (bregmanSymmetryCoeff (absPow z)) ≤
      bregmanSymmetryCoeff (absPow y) := by
  rcases le_or_gt y 2 with hy2 | hy2
  · refine (min_le_left _ _).trans ?_
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono
        (by linarith : (2 : ℝ) < 3) le_rfl hy2 hlt hx).2.le
  · refine (min_le_right _ _).trans ?_
    rcases eq_or_lt_of_le hyz with rfl | hlt
    · exact le_rfl
    · exact (bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono
        hlt hy2.le le_rfl (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3 / 2)).1.le

private lemma group_absPow_sum {m : ℕ} [NeZero m] {p lam : Fin m → ℝ}
    (hp_mono : Monotone p) (hlam : ∀ i, 0 < lam i) :
    ∃ (k : ℕ) (hk : NeZero k) (d μ : Fin k → ℝ),
      StrictMono d ∧ (∀ j, 0 < μ j) ∧
      d ⟨0, hk.pos⟩ = p ⟨0, NeZero.pos m⟩ ∧
      d ⟨k - 1, Nat.sub_lt hk.pos Nat.one_pos⟩ =
        p ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ ∧
      (fun x : ℝ ↦ ∑ i : Fin m, ((lam i : ℝ) : EReal) * absPow (p i) x) =
        fun x : ℝ ↦ ∑ j : Fin k, ((μ j : ℝ) : EReal) * absPow (d j) x := by
  classical
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let i₁ : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  let S : Finset ℝ := Finset.univ.image p
  have hS_ne : S.Nonempty := ⟨p i₀, Finset.mem_image_of_mem p (Finset.mem_univ i₀)⟩
  have hk_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  let hk_nz : NeZero S.card := ⟨hk_pos.ne'⟩
  let emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let μ : Fin S.card → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ p i = emb j), lam i
  refine ⟨S.card, hk_nz, emb, μ, emb.strictMono, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl j)
    exact Finset.sum_pos' (fun a _ ↦ (hlam a).le)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hlam i⟩
  · change S.orderEmbOfFin rfl ⟨0, hk_pos⟩ = p i₀
    rw [Finset.orderEmbOfFin_zero rfl hk_pos]
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem p (Finset.mem_univ i₀))) ?_
    rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hp_mono (Fin.zero_le i)
  · change S.orderEmbOfFin rfl ⟨S.card - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ = p i₁
    rw [Finset.orderEmbOfFin_last rfl hk_pos]
    refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem p (Finset.mem_univ i₁)))
    rw [Finset.max'_le_iff]
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hp_mono (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
  · funext x
    symm
    calc
      ∑ j : Fin S.card, ((μ j : ℝ) : EReal) * absPow (emb j) x
          = ∑ j : Fin S.card, ((∑ i ∈ Finset.univ.filter (fun i ↦ p i = emb j),
              lam i * |x| ^ (emb j) : ℝ) : EReal) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [μ, absPow_apply, ← EReal.coe_mul, Finset.sum_mul]
      _ = ∑ j : Fin S.card, ∑ i ∈ Finset.univ.filter (fun i ↦ p i = emb j),
            ((lam i * |x| ^ (p i) : ℝ) : EReal) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [coe_finset_sum_real]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ j : Fin S.card, ∑ i : Fin m,
            (if p i = emb j then ((lam i * |x| ^ (p i) : ℝ) : EReal) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter _ _
      _ = ∑ i : Fin m, ∑ j : Fin S.card,
            (if p i = emb j then ((lam i * |x| ^ (p i) : ℝ) : EReal) else 0) := Finset.sum_comm
      _ = ∑ i : Fin m, ((lam i : ℝ) : EReal) * absPow (p i) x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hrange : p i ∈ Set.range (S.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]
              exact Finset.mem_image_of_mem p (Finset.mem_univ i)
            obtain ⟨j₀, hj₀⟩ := hrange
            rw [Finset.sum_eq_single j₀]
            · simp [emb, hj₀, absPow_apply, ← EReal.coe_mul]
            · intro j _ hjne
              have hne : p i ≠ emb j := fun heq ↦
                hjne (emb.injective (hj₀.trans heq)).symm
              simp [hne]
            · intro habs; exact absurd (Finset.mem_univ j₀) habs

private lemma symmetry_sum_absPow_of_strictMono {k : ℕ} [NeZero k] {d μ : Fin k → ℝ}
    (hd0 : 1 < d ⟨0, NeZero.pos k⟩) (hd_strict : StrictMono d) (hμ : ∀ j, 0 < μ j) :
    (InGamma0 (fun x : ℝ ↦ ∑ j : Fin k, ((μ j : ℝ) : EReal) * absPow (d j) x) ∧
      IsLegendre (fun x : ℝ ↦ ∑ j : Fin k, ((μ j : ℝ) : EReal) * absPow (d j) x)) ∧
    bregmanSymmetryCoeff (fun x : ℝ ↦ ∑ j : Fin k, ((μ j : ℝ) : EReal) * absPow (d j) x) =
      min (bregmanSymmetryCoeff (absPow (d ⟨0, NeZero.pos k⟩)))
        (bregmanSymmetryCoeff (absPow (d ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩))) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hd_gt_one (j : Fin k) : 1 < d j :=
    hd0.trans_le (hd_strict.monotone (Fin.zero_le j))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk2
  · have hsingle : (fun x : ℝ ↦ ∑ j : Fin k, ((μ j : ℝ) : EReal) * absPow (d j) x) =
        fun x : ℝ ↦ ((μ ⟨0, hk_pos⟩ : ℝ) : EReal) * absPow (d ⟨0, hk_pos⟩) x := by
      funext x
      refine Finset.sum_eq_single (⟨0, hk_pos⟩ : Fin k) (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      exact absurd (Fin.ext (by omega : j.1 = 0)) hj
    have hidx : (⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ : Fin k) = ⟨0, hk_pos⟩ :=
      Fin.ext (by omega)
    have h0 := inGamma0_and_isLegendre_absPow (hd_gt_one ⟨0, hk_pos⟩)
    rw [hsingle, hidx, min_self]
    exact ⟨inGamma0_and_isLegendre_smul_pos h0.1 h0.2 (hμ ⟨0, hk_pos⟩),
      bregmanSymmetryCoeff_smul_pos (hμ ⟨0, hk_pos⟩)⟩
  · have h_term (j : Fin k) :
        InGamma0 (fun x : ℝ ↦ ((μ j : ℝ) : EReal) * absPow (d j) x) ∧
          IsLegendre (fun x : ℝ ↦ ((μ j : ℝ) : EReal) * absPow (d j) x) := by
      have hj := inGamma0_and_isLegendre_absPow (hd_gt_one j)
      exact inGamma0_and_isLegendre_smul_pos hj.1 hj.2 (hμ j)
    have h_bounds := sum_posHom_symmetry_bounds (E := ℝ) hk2 (p := d)
      (h := fun j x ↦ ((μ j : ℝ) : EReal) * absPow (d j) x) h_term hd_gt_one
      (fun j ↦ isERealPosHomOn_smul_absPow (μ j) (d j))
      hd_strict.monotone
      (hd_strict (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
      (hd_strict (Fin.mk_lt_mk.mpr (by omega)))
    have hcoeff (j : Fin k) :
        bregmanSymmetryCoeff (fun x : ℝ ↦ ((μ j : ℝ) : EReal) * absPow (d j) x) =
          bregmanSymmetryCoeff (absPow (d j)) :=
      bregmanSymmetryCoeff_smul_pos (hμ j)
    refine ⟨h_bounds.1, ?_⟩
    have hlow : min (bregmanSymmetryCoeff (absPow (d ⟨0, hk_pos⟩)))
        (bregmanSymmetryCoeff (absPow (d ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩))) ≤
        Finset.univ.inf' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
          (fun j ↦ bregmanSymmetryCoeff (fun x : ℝ ↦ ((μ j : ℝ) : EReal) * absPow (d j) x)) := by
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [hcoeff j]
      exact bregmanSymmetryCoeff_absPow_le_of_between (hd_gt_one ⟨0, hk_pos⟩)
        (hd_strict.monotone (Fin.zero_le j))
        (hd_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt)))
    have hmem := h_bounds.2
    rw [hcoeff ⟨0, by omega⟩, hcoeff ⟨k - 1, by omega⟩] at hmem
    exact le_antisymm hmem.2 (hlow.trans hmem.1)

/-- **Theorem 4.1 (`prp::answering-proposition to question`)**: if `1 < p 0`, `p` is monotone on
`Fin m`, and `lam i > 0` for all `i`, then `H x := ∑ i, lam i * |x| ^ (p i)` belongs to `Γ₀(ℝ)`,
is Legendre, and satisfies `α(H) = min (α(|·|^{p 0})) (α(|·|^{p (m - 1)}))`. -/
theorem symmetry_sum_absPow {m : ℕ} [NeZero m] {p lam : Fin m → ℝ}
    (hp0 : 1 < p ⟨0, NeZero.pos m⟩) (hp_mono : Monotone p) (hlam : ∀ i, 0 < lam i) :
    (InGamma0 (fun x : ℝ ↦ ∑ i : Fin m, ((lam i : ℝ) : EReal) * absPow (p i) x) ∧
      IsLegendre (fun x : ℝ ↦ ∑ i : Fin m, ((lam i : ℝ) : EReal) * absPow (p i) x)) ∧
    bregmanSymmetryCoeff (fun x : ℝ ↦ ∑ i : Fin m, ((lam i : ℝ) : EReal) * absPow (p i) x) =
      min (bregmanSymmetryCoeff (absPow (p ⟨0, NeZero.pos m⟩)))
        (bregmanSymmetryCoeff (absPow (p ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩))) := by
  obtain ⟨k, hk, d, μ, hd_strict, hμ_pos, hd0, hd_last, hsum⟩ :=
    group_absPow_sum hp_mono hlam
  rw [hsum, ← hd0, ← hd_last]
  exact symmetry_sum_absPow_of_strictMono (hd0.symm ▸ hp0) hd_strict hμ_pos

end SumAbsPow

/-! ### 2. Theorem 4.2 (`thm:assymptotic theorem`): Asymptotic Analysis as `p → ∞` -/

section Asymptotics1D

private noncomputable def g1pc (p c u : ℝ) : ℝ :=
  (c * p * (p - 1) - 1) * u ^ p + c * p ^ 2 * u ^ (p - 1) - p * u + p * (c - 1) + 1

private noncomputable def g2pc (p c u : ℝ) : ℝ :=
  (c * p * (p - 1) - 1) * u ^ (p - 1) + c * p * (p - 1) * u ^ (p - 2) - 1

private lemma fp_neg_inv_sub_inv {p c u : ℝ} (hp : 1 < p) (hc : 0 < c) (hu : 0 < u) :
    (fp p (-u))⁻¹ - (c * p)⁻¹ = g1pc p c u / (c * p * (u ^ p + p * u + p - 1)) := by
  have hfp : fp p (-u) = (u ^ p + p * u + (p - 1)) /
      ((p - 1) * u ^ p + p * u ^ (p - 1) + 1) := by
    rw [fp_of_ne_one (by linarith : -u ≠ 1)]
    rw [abs_neg, abs_of_pos hu, Real.sign_of_neg (neg_lt_zero.mpr hu)]; ring
  have hden : 0 < u ^ p + p * u + p - 1 := by
    have := Real.rpow_pos_of_pos hu p
    linarith [mul_pos (by linarith : 0 < p) hu]
  have hcp : 0 < c * p := mul_pos hc (by linarith)
  rw [hfp, inv_div]
  dsimp only [g1pc]
  field_simp [hden.ne', hcp.ne']
  ring

private lemma two_lt_mul_mul_sub_one {p c : ℝ} (hp : 2 < p) (hc : 1 < c) :
    2 < c * p * (p - 1) := by
  have hcp : 2 < c * p := by nlinarith
  nlinarith

private lemma hasDerivAt_g1pc {p c u : ℝ} (hu : 0 < u) :
    HasDerivAt (g1pc p c) (p * g2pc p c u) u := by
  have hd1 := (Real.hasDerivAt_rpow_const (x := u) (p := p) (Or.inl hu.ne')).const_mul
    (c * p * (p - 1) - 1)
  have hd2 := (Real.hasDerivAt_rpow_const (x := u) (p := p - 1) (Or.inl hu.ne')).const_mul
    (c * p ^ 2)
  have hd3 := (hasDerivAt_id u).const_mul p
  have hd := ((hd1.add hd2).sub hd3).add_const (p * (c - 1) + 1)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    dsimp only [g1pc]; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)).congr_deriv ?_
  dsimp only [g2pc]
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private lemma g1pc_continuous {p : ℝ} (hp : 2 < p) (c : ℝ) : Continuous (g1pc p c) :=
  ((((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).add
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).sub
    (continuous_const.mul continuous_id)).add continuous_const).add continuous_const

private lemma g2pc_continuous {p : ℝ} (hp : 2 < p) (c : ℝ) : Continuous (g2pc p c) :=
  ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).add
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).sub
    continuous_const

private lemma g2pc_zero {p : ℝ} (hp : 2 < p) (c : ℝ) : g2pc p c 0 = -1 := by
  dsimp only [g2pc]
  rw [Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0)]
  ring

private lemma g2pc_one (p c : ℝ) : g2pc p c 1 = 2 * (c * p * (p - 1) - 1) := by
  dsimp only [g2pc]
  rw [Real.one_rpow, Real.one_rpow]
  ring

private lemma g2pc_strictMonoOn {p c : ℝ} (hp : 2 < p) (hc : 1 < c) :
    StrictMonoOn (g2pc p c) (Set.Ici 0) := by
  intro u hu v hv huv
  dsimp only [g2pc]
  have h1 : u ^ (p - 1) < v ^ (p - 1) := Real.rpow_lt_rpow hu huv (by linarith)
  have h2 : u ^ (p - 2) < v ^ (p - 2) := Real.rpow_lt_rpow hu huv (by linarith)
  have hmul : 2 < c * p * (p - 1) := two_lt_mul_mul_sub_one hp hc
  have hc1 : 0 < c * p * (p - 1) - 1 := by linarith
  have hc2 : 0 < c * p * (p - 1) := by linarith
  nlinarith

private lemma existsUnique_root_g2pc {p c : ℝ} (hp : 2 < p) (hc : 1 < c) :
    ∃! u₀ ∈ Set.Ioo (0 : ℝ) 1, g2pc p c u₀ = 0 := by
  have h0 : g2pc p c 0 ≤ 0 := by rw [g2pc_zero hp]; norm_num
  have hmul : 2 < c * p * (p - 1) := two_lt_mul_mul_sub_one hp hc
  have h1 : 0 ≤ g2pc p c 1 := by rw [g2pc_one]; linarith
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (g2pc_continuous hp c).continuousOn ⟨h0, h1⟩
  have hu₀_Ioo : u₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu₀_mem.1 ?_, lt_of_le_of_ne hu₀_mem.2 ?_⟩
    · rintro rfl; linarith [g2pc_zero hp c]
    · rintro rfl; rw [g2pc_one] at hu₀_eq; linarith
  refine ⟨u₀, ⟨hu₀_Ioo, hu₀_eq⟩, fun u hu ↦ ?_⟩
  exact (g2pc_strictMonoOn hp hc).injOn hu.1.1.le hu₀_Ioo.1.le (hu.2.trans hu₀_eq.symm)

private lemma g1pc_min_at_root {p c u₀ : ℝ} (hp : 2 < p) (hc : 1 < c)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hroot : g2pc p c u₀ = 0) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, g1pc p c u₀ ≤ g1pc p c u := by
  have hanti : StrictAntiOn (g1pc p c) (Set.Icc 0 u₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u₀) (g1pc_continuous hp c).continuousOn
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g1pc hu.1).deriv]
    have hg2 : g2pc p c u < 0 := by
      rw [← hroot]
      exact g2pc_strictMonoOn hp hc hu.1.le hu₀.1.le hu.2
    exact mul_neg_of_pos_of_neg (by linarith) hg2
  have hmono : StrictMonoOn (g1pc p c) (Set.Icc u₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u₀ 1) (g1pc_continuous hp c).continuousOn
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_g1pc (hu₀.1.trans hu.1)).deriv]
    have hg2 : 0 < g2pc p c u := by
      rw [← hroot]
      exact g2pc_strictMonoOn hp hc hu₀.1.le (hu₀.1.le.trans hu.1.le) hu.1
    exact mul_pos (by linarith) hg2
  intro u hu
  rcases le_or_gt u u₀ with hle | hgt
  · exact hanti.antitoneOn ⟨hu.1.le, hle⟩ ⟨hu₀.1.le, le_rfl⟩ hle
  · exact hmono.monotoneOn ⟨le_rfl, hu₀.2.le⟩ ⟨hgt.le, hu.2.le⟩ hgt.le

private lemma gt_inv_mul_iff_g1pc_pos {p c u₀ : ℝ} (hp : 2 < p) (hc : 1 < c)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hroot : g2pc p c u₀ = 0) :
    ((c * p)⁻¹ < bregmanSymmetryCoeff (absPow p) ↔ 0 < g1pc p c u₀) ∧
      (bregmanSymmetryCoeff (absPow p) < (c * p)⁻¹ ↔ g1pc p c u₀ < 0) := by
  obtain ⟨_, ⟨v₀, ⟨hv₀_mem, hv₀_max⟩, _⟩, hprops⟩ := technical_lemma_part_one hp
  obtain ⟨hv₀_Ioo, _, _⟩ := hprops v₀ hv₀_mem hv₀_max
  obtain ⟨_, hsup_eq, _⟩ := bregmanSymmetryCoeff_absPow_eq_inv_max hp
  have hgreatest : IsGreatest (fp p '' Set.Ioo (-1 : ℝ) 0) (fp p v₀) :=
    ⟨⟨v₀, hv₀_Ioo, rfl⟩, fun r ⟨x, hx, hrx⟩ ↦ hrx ▸ hv₀_max ⟨hx.1.le, by linarith [hx.2]⟩⟩
  have hα_eq : bregmanSymmetryCoeff (absPow p) = (fp p v₀)⁻¹ := by
    rw [hsup_eq, hgreatest.csSup_eq]
  let uStar : ℝ := -v₀
  have huStar_Ioo : uStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hv₀_Ioo.2, by linarith [hv₀_Ioo.1]⟩
  have hα_star : bregmanSymmetryCoeff (absPow p) = (fp p (-uStar))⁻¹ := by
    simpa [uStar] using hα_eq
  have hα_le (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      bregmanSymmetryCoeff (absPow p) ≤ (fp p (-u))⁻¹ := by
    rw [hα_eq]
    have hmem : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact inv_anti₀ (fp_pos (by linarith) (-u)) (hv₀_max hmem)
  have hden_pos (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      0 < c * p * (u ^ p + p * u + p - 1) := by
    have h1 := Real.rpow_pos_of_pos hu.1 p
    have h2 : 0 < u ^ p + p * u + p - 1 := by nlinarith [hu.1]
    exact mul_pos (mul_pos (by linarith) (by linarith)) h2
  have hmin := g1pc_min_at_root hp hc hu₀ hroot
  constructor
  · constructor
    · intro hlt
      have hdiff : 0 < (fp p (-u₀))⁻¹ - (c * p)⁻¹ := sub_pos.mpr (hlt.trans_le (hα_le u₀ hu₀))
      rw [fp_neg_inv_sub_inv (by linarith) (by linarith) hu₀.1,
        div_pos_iff_of_pos_right (hden_pos u₀ hu₀)] at hdiff
      exact hdiff
    · intro hg1
      have hg_star : 0 < g1pc p c uStar := hg1.trans_le (hmin uStar huStar_Ioo)
      have hdiff : 0 < (fp p (-uStar))⁻¹ - (c * p)⁻¹ := by
        rw [fp_neg_inv_sub_inv (by linarith) (by linarith) huStar_Ioo.1]
        exact div_pos hg_star (hden_pos uStar huStar_Ioo)
      linarith [hα_star]
  · constructor
    · intro hlt
      have hdiff : (fp p (-uStar))⁻¹ - (c * p)⁻¹ < 0 := sub_neg.mpr (hα_star ▸ hlt)
      rw [fp_neg_inv_sub_inv (by linarith) (by linarith) huStar_Ioo.1,
        div_neg_iff] at hdiff
      rcases hdiff with ⟨_, hneg⟩ | ⟨hg_star, _⟩
      · exact absurd (hden_pos uStar huStar_Ioo) (not_lt.mpr hneg.le)
      · exact (hmin uStar huStar_Ioo).trans_lt hg_star
    · intro hg1
      have hdiff : (fp p (-u₀))⁻¹ - (c * p)⁻¹ < 0 := by
        rw [fp_neg_inv_sub_inv (by linarith) (by linarith) hu₀.1]
        exact div_neg_of_neg_of_pos hg1 (hden_pos u₀ hu₀)
      linarith [hα_le u₀ hu₀]

private lemma g1pc_at_root {p c u : ℝ} (hu : 0 < u) (hroot : g2pc p c u = 0) :
    g1pc p c u = p * (c * u ^ (p - 1) + c - (u + 1)) + u + 1 := by
  have h1 : u ^ p = u * u ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hu.ne', sub_add_cancel]
  have h2 : u ^ (p - 1) = u * u ^ (p - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hu.ne', show p - 2 + 1 = p - 1 by ring]
  have hu_root : (c * p * (p - 1) - 1) * u ^ p + c * p * (p - 1) * u ^ (p - 1) - u = 0 := by
    have hmul : u * g2pc p c u = 0 := by rw [hroot, mul_zero]
    dsimp only [g2pc] at hmul
    linear_combination hmul + (c * p * (p - 1) - 1) * h1 + c * p * (p - 1) * h2
  dsimp only [g1pc]
  linarith

private noncomputable def uRoot (p c : ℝ) : ℝ :=
  if h : 2 < p ∧ 1 < c then Classical.choose (existsUnique_root_g2pc h.1 h.2).exists else 1 / 2

private lemma uRoot_mem {p c : ℝ} (hp : 2 < p) (hc : 1 < c) : uRoot p c ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [uRoot]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_root_g2pc h.1 h.2).exists).1
  · exact absurd ⟨hp, hc⟩ h

private lemma g2pc_uRoot {p c : ℝ} (hp : 2 < p) (hc : 1 < c) : g2pc p c (uRoot p c) = 0 := by
  dsimp only [uRoot]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_root_g2pc h.1 h.2).exists).2
  · exact absurd ⟨hp, hc⟩ h

/-- **Theorem 4.2(i) (`thm:assymptotic theorem`)**: for every `p > 2`,
`α(|·|^p) > (2p)⁻¹`. -/
theorem bregmanSymmetryCoeff_absPow_gt_inv_two_mul {p : ℝ} (hp : 2 < p) :
    (2 * p)⁻¹ < bregmanSymmetryCoeff (absPow p) := by
  have hc : (1 : ℝ) < 2 := by norm_num
  have hu := uRoot_mem hp hc
  have hroot := g2pc_uRoot hp hc
  rw [(gt_inv_mul_iff_g1pc_pos hp hc hu hroot).1, g1pc_at_root hu.1 hroot]
  have hpow : 0 < uRoot p 2 ^ (p - 1) := Real.rpow_pos_of_pos hu.1 (p - 1)
  nlinarith [hu.1, hu.2]

private lemma tendsto_uRoot_rpow_atTop {c : ℝ} (hc : 1 < c) :
    Tendsto (fun p : ℝ ↦ uRoot p c ^ (p - 1)) atTop (𝓝 0) := by
  have hden : Tendsto (fun p : ℝ ↦ c * p * (p - 1) - 1) atTop atTop := by
    have hmul : Tendsto (fun p : ℝ ↦ c * p * (p - 1)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by linarith)).atTop_mul_atTop₀
        (tendsto_id.atTop_add tendsto_const_nhds)
    exact hmul.atTop_add tendsto_const_nhds
  have hupp : Tendsto (fun p : ℝ ↦ (c * p * (p - 1) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    exact (Real.rpow_pos_of_pos (uRoot_mem hp hc).1 (p - 1)).le
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    have hu := uRoot_mem hp hc
    have hroot := g2pc_uRoot hp hc
    have hmul := two_lt_mul_mul_sub_one hp hc
    have hden_pos : 0 < c * p * (p - 1) - 1 := by linarith
    have hterm_pos : 0 < c * p * (p - 1) * uRoot p c ^ (p - 2) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hu.1 (p - 2))
    have hle_one : (c * p * (p - 1) - 1) * uRoot p c ^ (p - 1) ≤ 1 := by
      dsimp only [g2pc] at hroot
      linarith
    rwa [← one_div, le_div_iff₀' hden_pos]

private lemma tendsto_uRoot_atTop {c : ℝ} (hc : 1 < c) :
    Tendsto (fun p : ℝ ↦ uRoot p c) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let u : ℝ := 1 - min (1 / 2) (ε / 2)
  have hu_pos : 0 < u := by dsimp only [u]; linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
  have hu_lt : u < 1 := by
    dsimp only [u]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]
  have hu_eps : 1 - ε < u := by
    dsimp only [u]; linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  have hlog_neg : Real.log u < 0 := Real.log_neg hu_pos hu_lt
  let r : ℝ := -Real.log u
  have hr : 0 < r := neg_pos.mpr hlog_neg
  have hpow_lim : Tendsto (fun p : ℝ ↦ p ^ (2 : ℝ) * Real.exp (-r * p)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 r hr
  have h1 : Tendsto (fun p : ℝ ↦ c * p ^ 2 * u ^ (p - 1)) atTop (𝓝 0) := by
    have heq : (fun p : ℝ ↦ (c * u⁻¹) * (p ^ (2 : ℝ) * Real.exp (-r * p))) =ᶠ[atTop]
        fun p : ℝ ↦ c * p ^ 2 * u ^ (p - 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have hexp : Real.exp (-r * p) = u ^ p := by
        dsimp only [r]; rw [neg_neg, Real.rpow_def_of_pos hu_pos, mul_comm]
      have hup1 : u ^ (p - 1) = u⁻¹ * u ^ p := by
        rw [show p - 1 = -1 + p by ring, Real.rpow_add hu_pos, Real.rpow_neg_one]
      rw [hexp, hup1, show p ^ (2 : ℝ) = p ^ 2 by norm_cast]
      ring
    simpa using ((tendsto_const_nhds (x := c * u⁻¹)).mul hpow_lim).congr' heq
  have h2 : Tendsto (fun p : ℝ ↦ c * p ^ 2 * u ^ (p - 2)) atTop (𝓝 0) := by
    have heq : (fun p : ℝ ↦ (c * u ^ (-2 : ℝ)) * (p ^ (2 : ℝ) * Real.exp (-r * p))) =ᶠ[atTop]
        fun p : ℝ ↦ c * p ^ 2 * u ^ (p - 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have hexp : Real.exp (-r * p) = u ^ p := by
        dsimp only [r]; rw [neg_neg, Real.rpow_def_of_pos hu_pos, mul_comm]
      have hup2 : u ^ (p - 2) = u ^ (-2 : ℝ) * u ^ p := by
        rw [show p - 2 = -2 + p by ring, Real.rpow_add hu_pos]
      rw [hexp, hup2, show p ^ (2 : ℝ) = p ^ 2 by norm_cast]
      ring
    simpa using ((tendsto_const_nhds (x := c * u ^ (-2 : ℝ))).mul hpow_lim).congr' heq
  have hg_lim : Tendsto (fun p : ℝ ↦ c * p ^ 2 * u ^ (p - 1) + c * p ^ 2 * u ^ (p - 2) - 1)
      atTop (𝓝 (-1)) := by
    simpa using (h1.add h2).sub tendsto_const_nhds
  have hev_neg : ∀ᶠ p in atTop, g2pc p c u < 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      hg_lim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with p hp hbound
    have hcoeff1 : c * p * (p - 1) - 1 ≤ c * p ^ 2 := by nlinarith
    have hcoeff2 : c * p * (p - 1) ≤ c * p ^ 2 := by nlinarith
    have hu1_pos : 0 < u ^ (p - 1) := Real.rpow_pos_of_pos hu_pos _
    have hu2_pos : 0 < u ^ (p - 2) := Real.rpow_pos_of_pos hu_pos _
    dsimp only [g2pc]
    nlinarith
  obtain ⟨P, hP⟩ := eventually_atTop.mp (hev_neg.and (eventually_gt_atTop (2 : ℝ)))
  refine ⟨max P 3, fun p hp ↦ ?_⟩
  obtain ⟨hg_neg, hp2⟩ := hP p ((le_max_left P 3).trans hp)
  have hu_root := uRoot_mem hp2 hc
  have hroot := g2pc_uRoot hp2 hc
  have hu_lt_root : u < uRoot p c := by
    by_contra hnot
    rw [not_lt] at hnot
    have hle := (g2pc_strictMonoOn hp2 hc).monotoneOn hu_root.1.le hu_pos.le hnot
    rw [hroot] at hle
    linarith
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_root.2)]
  linarith

/-- **Theorem 4.2(ii) (`thm:assymptotic theorem`)**: for every `c ∈ (0, 2)`, there exists
`P > 2` such that `α(|·|^p) < (cp)⁻¹` for all `p > P`. -/
theorem bregmanSymmetryCoeff_absPow_eventually_lt {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ P : ℝ, 2 < P ∧ ∀ {p : ℝ}, P < p → bregmanSymmetryCoeff (absPow p) < (c * p)⁻¹ := by
  have h_case (c' : ℝ) (hc'1 : 1 < c') (hc'2 : c' < 2) :
      ∃ P : ℝ, 2 < P ∧ ∀ {p : ℝ}, P < p → bregmanSymmetryCoeff (absPow p) < (c' * p)⁻¹ := by
    have h1 : ∀ᶠ p in atTop, c' - (uRoot p c' + 1) < (c' - 2) / 2 := by
      have hlim : Tendsto (fun p : ℝ ↦ c' - (uRoot p c' + 1)) atTop (𝓝 (c' - 2)) := by
        simpa [show c' - (1 + 1) = c' - 2 by ring] using
          (tendsto_const_nhds (x := c')).sub
            ((tendsto_uRoot_atTop hc'1).add (tendsto_const_nhds (x := (1 : ℝ))))
      exact hlim.eventually (Iio_mem_nhds (by linarith))
    have h2 : ∀ᶠ p in atTop, uRoot p c' ^ (p - 1) < (2 - c') / (4 * c') :=
      (tendsto_uRoot_rpow_atTop hc'1).eventually
        (Iio_mem_nhds (div_pos (sub_pos.mpr hc'2) (by linarith)))
    obtain ⟨P0, hP0⟩ := eventually_atTop.mp (h1.and h2)
    let P : ℝ := max P0 (max 3 (8 / (2 - c')))
    refine ⟨P, (by norm_num : (2 : ℝ) < 3).trans_le
      ((le_max_left 3 _).trans (le_max_right P0 _)), ?_⟩
    intro p hp
    have hpP0 : P0 ≤ p := (le_max_left P0 _).trans hp.le
    have hp2 : 2 < p := (by norm_num : (2 : ℝ) < 3).trans
      ((le_max_left 3 _).trans_lt ((le_max_right P0 _).trans_lt hp))
    have hp8 : 8 / (2 - c') < p := (le_max_right 3 _).trans_lt ((le_max_right P0 _).trans_lt hp)
    obtain ⟨hc_sub, hu_pow⟩ := hP0 p hpP0
    have hu := uRoot_mem hp2 hc'1
    have hroot := g2pc_uRoot hp2 hc'1
    rw [(gt_inv_mul_iff_g1pc_pos hp2 hc'1 hu hroot).2, g1pc_at_root hu.1 hroot]
    have hcpow : c' * uRoot p c' ^ (p - 1) < (2 - c') / 4 := by
      have h := mul_lt_mul_of_pos_left hu_pow (by linarith : 0 < c')
      have heq : c' * ((2 - c') / (4 * c')) = (2 - c') / 4 := by
        field_simp [(by linarith : c' ≠ 0)]
      rwa [heq] at h
    have hp_mul : p * (c' * uRoot p c' ^ (p - 1) + c' - (uRoot p c' + 1)) < p * ((c' - 2) / 4) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hp8_mul : p * ((c' - 2) / 4) + 2 < 0 := by
      have h := (div_lt_iff₀ (sub_pos.mpr hc'2)).mp hp8
      linarith
    linarith [hu.2]
  by_cases hc1 : 1 < c
  · exact h_case c hc1 hc2
  · obtain ⟨P, hP2, hP⟩ := h_case (3 / 2) (by norm_num) (by norm_num)
    refine ⟨P, hP2, fun {p} hp ↦ (hP hp).trans ?_⟩
    have hp0 : 0 < p := by linarith
    exact inv_strictAnti₀ (mul_pos hc0 hp0) (mul_lt_mul_of_pos_right (by linarith) hp0)

/-- **Theorem 4.2(iii) (`thm:assymptotic theorem`)**: `2 * p * α(|·|^p) → 1` as `p → ∞`. -/
theorem tendsto_two_mul_bregmanSymmetryCoeff_absPow :
    Tendsto (fun p : ℝ ↦ 2 * p * bregmanSymmetryCoeff (absPow p)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℝ := min (ε / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hε) (by norm_num)
  let c : ℝ := 2 / (1 + d)
  have hc0 : 0 < c := div_pos (by norm_num) (by linarith)
  have hc2 : c < 2 := (div_lt_iff₀ (by linarith : 0 < 1 + d)).mpr (by linarith)
  obtain ⟨P, hP2, hP⟩ := bregmanSymmetryCoeff_absPow_eventually_lt hc0 hc2
  refine ⟨P + 1, fun p hp ↦ ?_⟩
  have hpP : P < p := by linarith
  have hp2 : 2 < p := hP2.trans hpP
  have hp0 : 0 < p := by linarith
  have hgt : 1 < 2 * p * bregmanSymmetryCoeff (absPow p) := by
    have hlow := bregmanSymmetryCoeff_absPow_gt_inv_two_mul hp2
    have hmul := mul_lt_mul_of_pos_left hlow (by linarith : 0 < 2 * p)
    rwa [mul_inv_cancel₀ (by linarith)] at hmul
  have hlt : 2 * p * bregmanSymmetryCoeff (absPow p) < 1 + ε := by
    have hupp := hP hpP
    have hmul := mul_lt_mul_of_pos_left hupp (by linarith : 0 < 2 * p)
    have hrhs : 2 * p * (c * p)⁻¹ = 1 + d := by
      dsimp only [c]
      field_simp [hp0.ne', (by linarith : 1 + d ≠ 0)]
    rw [hrhs] at hmul
    have hd_lt : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    linarith
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
  linarith

/-- **Theorem 4.2(iii) (`thm:assymptotic theorem`)**: `α(|·|^p) ~ (2p)⁻¹` as `p → ∞`. -/
theorem bregmanSymmetryCoeff_absPow_isEquivalent :
    Asymptotics.IsEquivalent atTop (fun p : ℝ ↦ bregmanSymmetryCoeff (absPow p))
      (fun p : ℝ ↦ (2 * p)⁻¹) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine tendsto_two_mul_bregmanSymmetryCoeff_absPow.congr fun p ↦ ?_
  simp only [Pi.div_apply, div_inv_eq_mul]
  ring

/-- **Theorem 4.2 (`thm:assymptotic theorem`)**: asymptotic lower bound, upper bound for every
`c ∈ (0, 2)`, limit `2 * p * α(|·|^p) → 1`, and equivalence `α(|·|^p) ~ (2p)⁻¹` as `p → ∞`. -/
theorem asymptotic_theorem_1d :
    (∀ {p : ℝ}, 2 < p → (2 * p)⁻¹ < bregmanSymmetryCoeff (absPow p)) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 →
      ∃ P : ℝ, 2 < P ∧ ∀ {p : ℝ}, P < p → bregmanSymmetryCoeff (absPow p) < (c * p)⁻¹) ∧
    Tendsto (fun p : ℝ ↦ 2 * p * bregmanSymmetryCoeff (absPow p)) atTop (𝓝 1) ∧
    Asymptotics.IsEquivalent atTop (fun p : ℝ ↦ bregmanSymmetryCoeff (absPow p))
      (fun p : ℝ ↦ (2 * p)⁻¹) :=
  ⟨bregmanSymmetryCoeff_absPow_gt_inv_two_mul,
    bregmanSymmetryCoeff_absPow_eventually_lt,
    tendsto_two_mul_bregmanSymmetryCoeff_absPow,
    bregmanSymmetryCoeff_absPow_isEquivalent⟩

end Asymptotics1D

end Papers.arxiv_2504_18296
