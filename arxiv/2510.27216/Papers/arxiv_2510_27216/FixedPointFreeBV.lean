module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27216.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Bounded Variation for Fixed-Point-Free Flows (Appendix A: Lemma A.2 & Proposition A.1)

This module proves shared integral, combinatorial, and `EReal` limit utilities together with
Lemma A.2 (Thomas's time-reparametrization control) and Proposition A.1 (every continuous
observable has bounded variation along a fixed-point-free continuous flow on a compact metric
space) of Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for Singular Flows*
(`arXiv:2510.27216`).

## Main declarations

- `Papers.arxiv_2510_27216.exists_mem_Icc_integral_eq_mul`: mean value theorem for interval
  integrals of continuous real functions.
- `Papers.arxiv_2510_27216.card_stepOneSeq_le`: `3 ^ n` bound for integer sequences with
  `S 0 = 0` and unit steps `S (i + 1) - S i ∈ {-1, 0, 1}`.
- `Papers.arxiv_2510_27216.ereal_le_of_forall_pos_add`,
  `Papers.arxiv_2510_27216.ereal_limsup_add_const`,
  `Papers.arxiv_2510_27216.ereal_liminf_add_const`,
  `Papers.arxiv_2510_27216.ereal_limsup_add_tendsto`,
  `Papers.arxiv_2510_27216.ereal_liminf_add_tendsto`.
- `Papers.arxiv_2510_27216.exists_pos_minPeriod_of_fixedPointFree`: uniform positive lower
  bound on periods of a fixed-point-free continuous flow on a compact metric space.
- `Papers.arxiv_2510_27216.lemma_A_2_thomas_time_control_all`,
  `Papers.arxiv_2510_27216.lemma_A_2_thomas_time_control`: Lemma A.2 (Thomas 1987).
- `Papers.arxiv_2510_27216.prop_A_1_uniform_bound`,
  `Papers.arxiv_2510_27216.prop_A_1_hasBoundedVariation`: Proposition A.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Appendix A
(lines 1537–1700): Proposition A.1 and Lemma A.2.

## Formalization Notes

None in Appendix A.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_27216

section Helpers

/-- Mean value theorem for interval integrals: for a continuous function `g` on `[a, b]` with
`a ≤ b`, there exists `c ∈ [a, b]` with `∫ s in a..b, g s = g c * (b - a)`. -/
theorem exists_mem_Icc_integral_eq_mul {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ∃ c ∈ Icc a b, ∫ s in a..b, g s = g c * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨c₁, hc₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg
  obtain ⟨c₂, hc₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg
  have hint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hlo : g c₁ * (b - a) ≤ ∫ s in a..b, g s := by
    have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun s hs ↦ hmin hs)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
  have hhi : ∫ s in a..b, g s ≤ g c₂ * (b - a) := by
    have := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun s hs ↦ hmax hs)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
  set avg : ℝ := (∫ s in a..b, g s) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hlt
  have hlo' : g c₁ ≤ avg := (le_div_iff₀ hba).2 hlo
  have hhi' : avg ≤ g c₂ := (div_le_iff₀ hba).2 hhi
  have hmem : avg ∈ g '' Icc a b :=
    isPreconnected_Icc.intermediate_value hc₁ hc₂ hg ⟨hlo', hhi'⟩
  rcases hmem with ⟨c, hc, hgc⟩
  refine ⟨c, hc, ?_⟩
  rw [hgc, div_mul_cancel₀ _ hba.ne']

/-- Step-1 integer-sequence counting bound: the set of sequences `S : Fin (n + 1) → ℤ` with
`S 0 = 0` and `S (i + 1) - S i ∈ {-1, 0, 1}` has cardinality at most `3 ^ n`. -/
theorem card_stepOneSeq_le (n : ℕ) :
    ∃ T : Finset (Fin (n + 1) → ℤ),
      T.card ≤ 3 ^ n ∧
      ∀ S : Fin (n + 1) → ℤ,
        S 0 = 0 →
        (∀ i : Fin n, S i.succ - S i.castSucc ∈ ({-1, 0, 1} : Set ℤ)) →
        S ∈ T := by
  classical
  let steps : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)
  let build : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun d i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), d j
  refine ⟨steps.image build, ?_, ?_⟩
  · calc (steps.image build).card
        ≤ steps.card := Finset.card_image_le
      _ = ∏ _ : Fin n, ({-1, 0, 1} : Finset ℤ).card := Fintype.card_piFinset _
      _ = 3 ^ n := by simp
  · intro S h0 hstep
    rw [Finset.mem_image]
    refine ⟨fun i : Fin n ↦ S i.succ - S i.castSucc, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      simpa using hstep i
    · funext i
      induction i using Fin.induction with
      | zero =>
        simp [build, h0]
      | succ k ih =>
        have hfilter :
            Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k.succ : ℕ)) =
              insert k (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k.castSucc : ℕ))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.val_castSucc]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
            · exact Or.inr h
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | h)
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt h
        have hnotmem : k ∉ Finset.univ.filter
            (fun j : Fin n ↦ (j : ℕ) < (k.castSucc : ℕ)) := by
          simp
        simp only [build] at ih ⊢
        rw [hfilter, Finset.sum_insert hnotmem, ih]
        ring

/-- In `EReal`, if `x ≤ y + c` for every real `c > 0`, then `x ≤ y`. -/
theorem ereal_le_of_forall_pos_add {x y : EReal}
    (h : ∀ c : ℝ, 0 < c → x ≤ y + (c : EReal)) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne y ⊤ with rfl | hytop
  · exact not_lt_of_ge le_top hlt
  rcases eq_or_ne y ⊥ with rfl | hybot
  · rcases eq_or_ne x ⊤ with rfl | hxtop
    · have h1 := h 1 one_pos
      simp only [EReal.bot_add, top_le_iff] at h1
      exact bot_ne_top h1
    · have h1 := h 1 one_pos
      simp only [EReal.bot_add, le_bot_iff] at h1
      exact hlt.ne' h1
  · rcases eq_or_ne x ⊤ with rfl | hxtop
    · have := h 1 one_pos
      rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_add] at this
      exact not_le_of_gt (EReal.coe_lt_top _) this
    · have hxbot : x ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlt)
      have hreal : y.toReal < x.toReal := by
        rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop hxbot] at hlt
        exact_mod_cast hlt
      have hc : 0 < (x.toReal - y.toReal) / 2 := half_pos (sub_pos.2 hreal)
      have hle := h ((x.toReal - y.toReal) / 2) hc
      rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop hxbot,
        ← EReal.coe_add] at hle
      have hle' : x.toReal ≤ y.toReal + (x.toReal - y.toReal) / 2 := EReal.coe_le_coe_iff.1 hle
      linarith

/-- Translation `z ↦ z + c` as an order isomorphism on `EReal`. -/
def erealAddConstOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun z := z + (c : EReal)
  invFun z := z + ((-c : ℝ) : EReal)
  left_inv z := by
    dsimp only
    induction z using EReal.rec with
    | bot => simp
    | top => simp
    | coe a => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]
  right_inv z := by
    dsimp only
    induction z using EReal.rec with
    | bot => simp
    | top => simp
    | coe a => rw [← EReal.coe_add, ← EReal.coe_add, neg_add_cancel_right]
  map_rel_iff' {a b} := by
    constructor
    · intro h
      change a + (c : EReal) ≤ b + (c : EReal) at h
      have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
      have ha : a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
        induction a using EReal.rec with
        | bot => simp
        | top => simp
        | coe x => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]
      have hb : b + (c : EReal) + ((-c : ℝ) : EReal) = b := by
        induction b using EReal.rec with
        | bot => simp
        | top => simp
        | coe x => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]
      rwa [ha, hb] at h'
    · intro h
      exact add_le_add h le_rfl

/-- Positive scalar multiplication `z ↦ c * z` as an order isomorphism on `EReal`. -/
def erealPosMulOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun z := (c : EReal) * z
  invFun z := ((c⁻¹ : ℝ) : EReal) * z
  left_inv z := by
    dsimp only
    have hcpos : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
    have hcipos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hc
    induction z using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hcpos, EReal.mul_bot_of_pos hcipos]
    | top => rw [EReal.mul_top_of_pos hcpos, EReal.mul_top_of_pos hcipos]
    | coe a => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  right_inv z := by
    dsimp only
    have hcpos : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
    have hcipos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hc
    induction z using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hcipos, EReal.mul_bot_of_pos hcpos]
    | top => rw [EReal.mul_top_of_pos hcipos, EReal.mul_top_of_pos hcpos]
    | coe a => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  map_rel_iff' {a b} := by
    have hcpos : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
    have hmono : ∀ {x y : EReal} {d : ℝ}, 0 < d → x ≤ y → (d : EReal) * x ≤ (d : EReal) * y := by
      intro x y d hd hxy
      have hdpos : (0 : EReal) < (d : EReal) := by exact_mod_cast hd
      induction x using EReal.rec with
      | bot => rw [EReal.mul_bot_of_pos hdpos]; exact bot_le
      | top =>
        have hy : y = ⊤ := top_le_iff.1 hxy
        rw [hy]
      | coe r =>
        induction y using EReal.rec with
        | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) hxy)
        | top => rw [EReal.mul_top_of_pos hdpos]; exact le_top
        | coe s =>
          rw [← EReal.coe_mul, ← EReal.coe_mul]
          exact EReal.coe_le_coe_iff.2
            (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hxy) hd.le)
    constructor
    · intro h
      change (c : EReal) * a ≤ (c : EReal) * b at h
      have h' := hmono (inv_pos.2 hc) h
      have ha : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * a) = a := by
        have hcipos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hc
        induction a using EReal.rec with
        | bot => rw [EReal.mul_bot_of_pos hcpos, EReal.mul_bot_of_pos hcipos]
        | top => rw [EReal.mul_top_of_pos hcpos, EReal.mul_top_of_pos hcipos]
        | coe r =>
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      have hb : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * b) = b := by
        have hcipos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hc
        induction b using EReal.rec with
        | bot => rw [EReal.mul_bot_of_pos hcpos, EReal.mul_bot_of_pos hcipos]
        | top => rw [EReal.mul_top_of_pos hcpos, EReal.mul_top_of_pos hcipos]
        | coe r =>
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rwa [ha, hb] at h'
    · exact hmono hc

/-- Adding a finite real constant commutes with `limsup` in `EReal`. -/
theorem ereal_limsup_add_const {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    limsup (fun x ↦ u x + (c : EReal)) l = limsup u l + (c : EReal) := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · simp [Filter.limsup_bot]
  · have : l.NeBot := ⟨hl⟩
    let e := erealAddConstOrderIso c
    exact (e.monotone.map_limsup_of_continuousAt (F := l) (a := u)
      (show ContinuousAt e (limsup u l) from e.toHomeomorph.continuous.continuousAt)
      (by isBoundedDefault) (by isBoundedDefault)).symm

/-- Adding a finite real constant commutes with `liminf` in `EReal`. -/
theorem ereal_liminf_add_const {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    liminf (fun x ↦ u x + (c : EReal)) l = liminf u l + (c : EReal) := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · simp [Filter.liminf_bot]
  · have : l.NeBot := ⟨hl⟩
    let e := erealAddConstOrderIso c
    exact (e.monotone.map_liminf_of_continuousAt (F := l) (a := u)
      (show ContinuousAt e (liminf u l) from e.toHomeomorph.continuous.continuousAt)
      (by isBoundedDefault) (by isBoundedDefault)).symm

/-- Positive scalar multiplication commutes with `limsup` in `EReal`. -/
theorem ereal_limsup_pos_mul {α : Type*} {l : Filter α} (u : α → EReal) {c : ℝ} (hc : 0 < c) :
    limsup (fun x ↦ (c : EReal) * u x) l = (c : EReal) * limsup u l := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · have hcpos : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
    simp [Filter.limsup_bot, EReal.mul_bot_of_pos hcpos]
  · have : l.NeBot := ⟨hl⟩
    let e := erealPosMulOrderIso hc
    exact (e.monotone.map_limsup_of_continuousAt (F := l) (a := u)
      (show ContinuousAt e (limsup u l) from e.toHomeomorph.continuous.continuousAt)
      (by isBoundedDefault) (by isBoundedDefault)).symm

/-- Positive scalar multiplication commutes with `liminf` in `EReal`. -/
theorem ereal_liminf_pos_mul {α : Type*} {l : Filter α} (u : α → EReal) {c : ℝ} (hc : 0 < c) :
    liminf (fun x ↦ (c : EReal) * u x) l = (c : EReal) * liminf u l := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · have hcpos : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
    simp [Filter.liminf_bot, EReal.mul_top_of_pos hcpos]
  · have : l.NeBot := ⟨hl⟩
    let e := erealPosMulOrderIso hc
    exact (e.monotone.map_liminf_of_continuousAt (F := l) (a := u)
      (show ContinuousAt e (liminf u l) from e.toHomeomorph.continuous.continuousAt)
      (by isBoundedDefault) (by isBoundedDefault)).symm

/-- `limsup (u + v) ≤ limsup u + c` in `EReal` when `v → c`. -/
theorem ereal_limsup_add_tendsto {α : Type*} {l : Filter α} {u v : α → ℝ} {c : ℝ}
    (hv : Tendsto v l (𝓝 c)) :
    limsup (fun t ↦ ((u t + v t : ℝ) : EReal)) l ≤
      limsup (fun t ↦ ((u t : ℝ) : EReal)) l + (c : EReal) := by
  refine ereal_le_of_forall_pos_add fun ε hε ↦ ?_
  have hev : ∀ᶠ t in l, ((u t + v t : ℝ) : EReal) ≤
      ((u t : ℝ) : EReal) + ((c + ε : ℝ) : EReal) := by
    filter_upwards [(Metric.tendsto_nhds.1 hv) ε hε] with t ht
    rw [Real.dist_eq] at ht
    have hlt : v t < c + ε := by linarith [(abs_lt.1 ht).2]
    rw [← EReal.coe_add]
    exact_mod_cast (by linarith : u t + v t ≤ u t + (c + ε))
  calc limsup (fun t ↦ ((u t + v t : ℝ) : EReal)) l
      ≤ limsup (fun t ↦ ((u t : ℝ) : EReal) + ((c + ε : ℝ) : EReal)) l :=
        Filter.limsup_le_limsup hev
    _ = limsup (fun t ↦ ((u t : ℝ) : EReal)) l + ((c + ε : ℝ) : EReal) :=
        ereal_limsup_add_const _ _
    _ = limsup (fun t ↦ ((u t : ℝ) : EReal)) l + (c : EReal) + (ε : EReal) := by
        rw [EReal.coe_add, add_assoc]

/-- `liminf (u + v) ≤ liminf u + c` in `EReal` when `v → c`. -/
theorem ereal_liminf_add_tendsto {α : Type*} {l : Filter α} {u v : α → ℝ} {c : ℝ}
    (hv : Tendsto v l (𝓝 c)) :
    liminf (fun t ↦ ((u t + v t : ℝ) : EReal)) l ≤
      liminf (fun t ↦ ((u t : ℝ) : EReal)) l + (c : EReal) := by
  refine ereal_le_of_forall_pos_add fun ε hε ↦ ?_
  have hev : ∀ᶠ t in l, ((u t + v t : ℝ) : EReal) ≤
      ((u t : ℝ) : EReal) + ((c + ε : ℝ) : EReal) := by
    filter_upwards [(Metric.tendsto_nhds.1 hv) ε hε] with t ht
    rw [Real.dist_eq] at ht
    have hlt : v t < c + ε := by linarith [(abs_lt.1 ht).2]
    rw [← EReal.coe_add]
    exact_mod_cast (by linarith : u t + v t ≤ u t + (c + ε))
  calc liminf (fun t ↦ ((u t + v t : ℝ) : EReal)) l
      ≤ liminf (fun t ↦ ((u t : ℝ) : EReal) + ((c + ε : ℝ) : EReal)) l :=
        Filter.liminf_le_liminf hev
    _ = liminf (fun t ↦ ((u t : ℝ) : EReal)) l + ((c + ε : ℝ) : EReal) :=
        ereal_liminf_add_const _ _
    _ = liminf (fun t ↦ ((u t : ℝ) : EReal)) l + (c : EReal) + (ε : EReal) := by
        rw [EReal.coe_add, add_assoc]

/-- Sum over a `biUnion` of nonneg real terms is bounded by the iterated sum. -/
theorem sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, g b ≤
        (∑ b ∈ t a, g b) + ∑ b ∈ s.biUnion t, g b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, g b := Finset.sum_nonneg fun b _ ↦ hg b
      linarith
    linarith

end Helpers

section FixedPointFree

variable {M : Type*} [MetricSpace M] [CompactSpace M]

omit [CompactSpace M] in
private lemma flow_zsmul_eq_self (ϕ : Flow ℝ M) {x : M} {p : ℝ} (hp : ϕ p x = x) (m : ℤ) :
    ϕ ((m : ℝ) * p) x = x := by
  have hneg : ϕ (-p) x = x := by
    have h := congrArg (ϕ (-p)) hp
    simpa [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply] using h.symm
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : (((k : ℤ) + 1 : ℤ) : ℝ) * p = (k : ℝ) * p + p := by push_cast; ring
    rw [h1, ϕ.map_add, hp]
    simpa using ih
  | pred k ih =>
    have h1 : ((-(k : ℤ) - 1 : ℤ) : ℝ) * p = (-(k : ℝ)) * p + (-p) := by push_cast; ring
    rw [h1, ϕ.map_add, hneg]
    simpa using ih

/-- A fixed-point-free continuous flow on a compact metric space admits a uniform positive lower
bound `T₀ > 0` on all positive periods: `ϕ t x ≠ x` for all `x ∈ M` and `t ∈ (0, T₀]`. -/
theorem exists_pos_minPeriod_of_fixedPointFree (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ x : M, ∀ t ∈ Ioc 0 T₀, ϕ t x ≠ x := by
  by_contra hall
  push Not at hall
  have hseq : ∀ n : ℕ, ∃ x : M, ∃ p ∈ Ioc 0 (1 / ((n : ℝ) + 1)), ϕ p x = x := fun n ↦
    hall (1 / ((n : ℝ) + 1)) (by positivity)
  choose x p hp hfix using hseq
  obtain ⟨x₀, -, ψ, hψmono, hψlim⟩ := isCompact_univ.tendsto_subseq (x := x) (fun _ ↦ trivial)
  have hp_zero : Tendsto (fun k ↦ p (ψ k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hp (ψ k)).1.le) (fun k ↦ (hp (ψ k)).2) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψmono.tendsto_atTop
  obtain ⟨t, htne⟩ := hno x₀
  apply htne
  let m : ℕ → ℤ := fun k ↦ ⌊t / p (ψ k)⌋
  have hm_lim : Tendsto (fun k ↦ (m k : ℝ) * p (ψ k)) atTop (𝓝 t) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hp_zero) ε hε] with k hk
    have hppos : 0 < p (ψ k) := (hp (ψ k)).1
    have hfl := Int.floor_le (t / p (ψ k))
    have hlt := Int.lt_floor_add_one (t / p (ψ k))
    have h1 : (m k : ℝ) * p (ψ k) ≤ t := (le_div_iff₀ hppos).1 hfl
    have h2 : t < ((m k : ℝ) + 1) * p (ψ k) := (div_lt_iff₀ hppos).1 hlt
    rw [Real.dist_eq] at hk ⊢
    rw [sub_zero, abs_of_pos hppos] at hk
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hflow_lim : Tendsto (fun k ↦ ϕ ((m k : ℝ) * p (ψ k)) (x (ψ k))) atTop (𝓝 (ϕ t x₀)) :=
    (ϕ.continuous continuous_fst continuous_snd).continuousAt.tendsto.comp
      (hm_lim.prodMk_nhds hψlim)
  have hconst : (fun k ↦ ϕ ((m k : ℝ) * p (ψ k)) (x (ψ k))) = fun k ↦ x (ψ k) := by
    funext k
    exact flow_zsmul_eq_self ϕ (hfix (ψ k)) (m k)
  rw [hconst] at hflow_lim
  exact tendsto_nhds_unique hflow_lim hψlim

/-- **Lemma A.2 (Thomas 1987)**: strong form valid for all `t ≥ 0` and `s ∈ [0, t]`.
For a fixed-point-free flow `ϕ` on compact `M` and `η, r > 0`, there is `ε₀ > 0` such that any
reparametrization `α ∈ Rep([0, t])` with `d(ϕ_{α(s)} x, ϕ_s y) < ε₀` on `[0, t]` satisfies
`|α(s) - s| < η s` for `s ≥ r` and `|α(s) - s| < η r` for `s ≤ r`. -/
theorem lemma_A_2_thomas_time_control_all (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ x y : M, ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ → ℝ, IsRep (Icc 0 t) α →
        (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε₀) →
        (∀ s ∈ Icc 0 t, (r ≤ s → |α s - s| < η * s) ∧ (s ≤ r → |α s - s| < η * r)) := by
  by_cases hM : IsEmpty M
  · exact ⟨1, one_pos, fun x ↦ hM.elim x⟩
  rw [not_isEmpty_iff] at hM
  obtain ⟨T₀, hT₀pos, hT₀⟩ := exists_pos_minPeriod_of_fixedPointFree ϕ hno
  set s₀ : ℝ := min r (T₀ / 2)
  have hs₀pos : 0 < s₀ := lt_min hr (half_pos hT₀pos)
  set δ₁ : ℝ := min (η * s₀ / 2) (T₀ / 2)
  have hδ₁pos : 0 < δ₁ := lt_min (half_pos (mul_pos hη hs₀pos)) (half_pos hT₀pos)
  have hδ₁T₀ : δ₁ ≤ T₀ := (min_le_right _ _).trans (by linarith)
  have hmin_pos : ∃ m : ℝ, 0 < m ∧
      (∀ z : M, m ≤ dist (ϕ δ₁ z) z) ∧ (∀ z : M, m ≤ dist (ϕ (-δ₁) z) z) := by
    have hc1 : Continuous (fun z : M ↦ dist (ϕ δ₁ z) z) :=
      (ϕ.continuous continuous_const continuous_id).dist continuous_id
    have hc2 : Continuous (fun z : M ↦ dist (ϕ (-δ₁) z) z) :=
      (ϕ.continuous continuous_const continuous_id).dist continuous_id
    obtain ⟨z₁, -, hz₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc1.continuousOn
    obtain ⟨z₂, -, hz₂⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc2.continuousOn
    have hm1 : 0 < dist (ϕ δ₁ z₁) z₁ :=
      dist_pos.2 (hT₀ z₁ δ₁ ⟨hδ₁pos, hδ₁T₀⟩)
    have hm2 : 0 < dist (ϕ (-δ₁) z₂) z₂ := by
      refine dist_pos.2 fun hEq ↦ hT₀ z₂ δ₁ ⟨hδ₁pos, hδ₁T₀⟩ ?_
      have h := congrArg (ϕ δ₁) hEq
      simpa [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply] using h.symm
    refine ⟨min (dist (ϕ δ₁ z₁) z₁) (dist (ϕ (-δ₁) z₂) z₂), lt_min hm1 hm2, ?_, ?_⟩
    · intro z
      exact (min_le_left _ _).trans (hz₁ trivial)
    · intro z
      exact (min_le_right _ _).trans (hz₂ trivial)
  obtain ⟨m, hmpos, hm_pos_step, hm_neg_step⟩ := hmin_pos
  have huc : UniformContinuousOn (fun p : ℝ × M ↦ ϕ p.1 p.2) (Icc 0 s₀ ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
      (ϕ.continuous continuous_fst continuous_snd).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δu, hδupos, hδu⟩ := huc (m / 2) (half_pos hmpos)
  set ε₀ : ℝ := min (m / 2) δu
  have hε₀pos : 0 < ε₀ := lt_min (half_pos hmpos) hδupos
  have honeStep : ∀ x y : M, ∀ t : ℝ, 0 ≤ t → ∀ α : ℝ → ℝ, IsRep (Icc 0 t) α →
      (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε₀) →
      ∀ s ∈ Icc 0 (min t s₀), |α s - s| < δ₁ := by
    intro x y t ht α hα hd s hs
    have hαc : ContinuousOn α (Icc 0 t) := (isRep_iff.1 hα).1
    have hα0 : α 0 = 0 := (isRep_iff.1 hα).2.2
    by_contra hge
    push Not at hge
    have hg_cont : ContinuousOn (fun u : ℝ ↦ |α u - u|) (Icc 0 s) :=
      ((hαc.mono (Icc_subset_Icc_right (hs.2.trans (min_le_left _ _)))).sub
        continuousOn_id).abs
    have h0 : |α 0 - 0| = 0 := by simp [hα0]
    have hivt := intermediate_value_Icc hs.1 hg_cont
    have hmem : δ₁ ∈ Icc |α 0 - 0| |α s - s| := ⟨by linarith, hge⟩
    rcases hivt hmem with ⟨u, hu, hgu⟩
    have hut : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans (hs.2.trans (min_le_left _ _))⟩
    have hus₀ : u ∈ Icc 0 s₀ := ⟨hu.1, hu.2.trans (hs.2.trans (min_le_right _ _))⟩
    have hdxy : dist x y < δu := by
      have h0d := hd 0 ⟨le_rfl, ht⟩
      rw [hα0, ϕ.map_zero_apply, ϕ.map_zero_apply] at h0d
      exact h0d.trans_le (min_le_right _ _)
    have hflow_d : dist (ϕ u x) (ϕ u y) < m / 2 := by
      have hpair : dist ((u, x) : ℝ × M) (u, y) < δu := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hdxy
      exact hδu (u, x) ⟨hus₀, trivial⟩ (u, y) ⟨hus₀, trivial⟩ hpair
    have htri : dist (ϕ (α u) x) (ϕ u x) < m := by
      calc dist (ϕ (α u) x) (ϕ u x)
          ≤ dist (ϕ (α u) x) (ϕ u y) + dist (ϕ u y) (ϕ u x) := dist_triangle _ _ _
        _ < ε₀ + m / 2 := by
            rw [dist_comm (ϕ u y)]
            exact add_lt_add (hd u hut) hflow_d
        _ ≤ m / 2 + m / 2 := by gcongr; exact min_le_left _ _
        _ = m := add_halves m
    have hshift : ϕ (α u) x = ϕ (α u - u) (ϕ u x) := by
      rw [← ϕ.map_add, sub_add_cancel]
    rw [hshift] at htri
    rcases eq_or_eq_neg_of_abs_eq hgu with hpos | hneg
    · rw [hpos] at htri
      exact not_lt_of_ge (hm_pos_step (ϕ u x)) htri
    · rw [hneg] at htri
      exact not_lt_of_ge (hm_neg_step (ϕ u x)) htri
  refine ⟨ε₀, hε₀pos, fun x y t ht α hα hd s hs ↦ ?_⟩
  have hα0 : α 0 = 0 := (isRep_iff.1 hα).2.2
  have hbound_any : ∀ u ∈ Icc 0 t,
      |α u - u| < (((Nat.floor (u / s₀) : ℕ) + 1 : ℝ) * δ₁) := by
    intro u hu
    set k : ℕ := Nat.floor (u / s₀)
    have hks : (k : ℝ) * s₀ ≤ u := by
      have := Nat.floor_le (div_nonneg hu.1 hs₀pos.le)
      exact (le_div_iff₀ hs₀pos).1 this
    have hrem : u - (k : ℝ) * s₀ < s₀ := by
      have := Nat.lt_floor_add_one (u / s₀)
      have h' := (div_lt_iff₀ hs₀pos).1 this
      linarith
    have hstep_j : ∀ j : ℕ, j < k →
        |α (((j : ℝ) + 1) * s₀) - α ((j : ℝ) * s₀) - s₀| < δ₁ := by
      intro j hj
      have hj1 : ((j : ℝ) + 1) * s₀ ≤ u := by
        have : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hj
        nlinarith
      have hja : (j : ℝ) * s₀ ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg j) hs₀pos.le, (by linarith : (j : ℝ) * s₀ ≤ u).trans hu.2⟩
      have hαj := hα.shift hja
      have hdj : ∀ v ∈ Icc 0 (t - (j : ℝ) * s₀),
          dist (ϕ (α (v + (j : ℝ) * s₀) - α ((j : ℝ) * s₀)) (ϕ (α ((j : ℝ) * s₀)) x))
            (ϕ v (ϕ ((j : ℝ) * s₀) y)) < ε₀ := by
        intro v hv
        rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
        exact hd (v + (j : ℝ) * s₀) ⟨by linarith [hv.1, hja.1], by linarith [hv.2]⟩
      have hs0mem : s₀ ∈ Icc 0 (min (t - (j : ℝ) * s₀) s₀) :=
        ⟨hs₀pos.le, le_min (by linarith [hu.2]) le_rfl⟩
      have hres := honeStep (ϕ (α ((j : ℝ) * s₀)) x) (ϕ ((j : ℝ) * s₀) y)
        (t - (j : ℝ) * s₀) (by linarith [hja.2]) _ hαj hdj s₀ hs0mem
      have heq : s₀ + (j : ℝ) * s₀ = ((j : ℝ) + 1) * s₀ := by ring
      simpa [heq] using hres
    have hlast : |α u - α ((k : ℝ) * s₀) - (u - (k : ℝ) * s₀)| < δ₁ := by
      have hka : (k : ℝ) * s₀ ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hs₀pos.le, hks.trans hu.2⟩
      have hαk := hα.shift hka
      have hdk : ∀ v ∈ Icc 0 (t - (k : ℝ) * s₀),
          dist (ϕ (α (v + (k : ℝ) * s₀) - α ((k : ℝ) * s₀)) (ϕ (α ((k : ℝ) * s₀)) x))
            (ϕ v (ϕ ((k : ℝ) * s₀) y)) < ε₀ := by
        intro v hv
        rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
        exact hd (v + (k : ℝ) * s₀) ⟨by linarith [hv.1, hka.1], by linarith [hv.2]⟩
      have hrmem : u - (k : ℝ) * s₀ ∈ Icc 0 (min (t - (k : ℝ) * s₀) s₀) :=
        ⟨by linarith, le_min (by linarith [hu.2]) hrem.le⟩
      have hres := honeStep (ϕ (α ((k : ℝ) * s₀)) x) (ϕ ((k : ℝ) * s₀) y)
        (t - (k : ℝ) * s₀) (by linarith [hka.2]) _ hαk hdk (u - (k : ℝ) * s₀) hrmem
      simpa [sub_add_cancel] using hres
    have htel : α ((k : ℝ) * s₀) - (k : ℝ) * s₀ =
        ∑ j ∈ Finset.range k, (α (((j : ℝ) + 1) * s₀) - α ((j : ℝ) * s₀) - s₀) := by
      have hsum := Finset.sum_range_sub (fun j : ℕ ↦ α ((j : ℝ) * s₀) - (j : ℝ) * s₀) k
      calc α ((k : ℝ) * s₀) - (k : ℝ) * s₀
          = (α ((k : ℝ) * s₀) - (k : ℝ) * s₀) - (α ((0 : ℕ) * s₀) - (0 : ℕ) * s₀) := by
              simp [hα0]
        _ = ∑ j ∈ Finset.range k,
              ((α (((j + 1 : ℕ) : ℝ) * s₀) - ((j + 1 : ℕ) : ℝ) * s₀) -
                (α ((j : ℝ) * s₀) - (j : ℝ) * s₀)) := hsum.symm
        _ = ∑ j ∈ Finset.range k,
              (α (((j : ℝ) + 1) * s₀) - α ((j : ℝ) * s₀) - s₀) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              push_cast; ring
    have hsum_le : |α ((k : ℝ) * s₀) - (k : ℝ) * s₀| ≤ (k : ℝ) * δ₁ := by
      rw [htel]
      calc |∑ j ∈ Finset.range k, (α (((j : ℝ) + 1) * s₀) - α ((j : ℝ) * s₀) - s₀)|
          ≤ ∑ j ∈ Finset.range k, |α (((j : ℝ) + 1) * s₀) - α ((j : ℝ) * s₀) - s₀| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range k, δ₁ :=
            Finset.sum_le_sum fun j hj ↦ (hstep_j j (Finset.mem_range.1 hj)).le
        _ = (k : ℝ) * δ₁ := by simp
    have hsplit : α u - u =
        (α ((k : ℝ) * s₀) - (k : ℝ) * s₀) + (α u - α ((k : ℝ) * s₀) - (u - (k : ℝ) * s₀)) := by
      ring
    calc |α u - u|
        ≤ |α ((k : ℝ) * s₀) - (k : ℝ) * s₀| +
            |α u - α ((k : ℝ) * s₀) - (u - (k : ℝ) * s₀)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ < (k : ℝ) * δ₁ + δ₁ := add_lt_add_of_le_of_lt hsum_le hlast
      _ = ((k : ℝ) + 1) * δ₁ := by ring
  have hδ₁_eta : δ₁ ≤ η * s₀ / 2 := min_le_left _ _
  have hs₀_r : s₀ ≤ r := min_le_left _ _
  have hcase : ∀ u ∈ Icc 0 t,
      (s₀ ≤ u → |α u - u| < η * u) ∧ (u ≤ s₀ → |α u - u| < η * s₀ / 2) := by
    intro u hu
    constructor
    · intro hsu
      have h1 := hbound_any u hu
      have hfl : (Nat.floor (u / s₀) : ℝ) ≤ u / s₀ := Nat.floor_le (div_nonneg hu.1 hs₀pos.le)
      have hone : (1 : ℝ) ≤ u / s₀ := (one_le_div hs₀pos).2 hsu
      have h2 : ((Nat.floor (u / s₀) : ℕ) + 1 : ℝ) * δ₁ ≤ η * u := by
        calc ((Nat.floor (u / s₀) : ℕ) + 1 : ℝ) * δ₁
            ≤ (u / s₀ + u / s₀) * (η * s₀ / 2) := by
              exact mul_le_mul (by linarith) hδ₁_eta hδ₁pos.le (by positivity)
          _ = η * u := by field_simp [hs₀pos.ne']; ring
      exact h1.trans_le h2
    · intro hus
      exact (honeStep x y t ht α hα hd u ⟨hu.1, le_min hu.2 hus⟩).trans_le hδ₁_eta
  constructor
  · intro hrs
    exact (hcase s hs).1 (hs₀_r.trans hrs)
  · intro hsr
    by_cases hss₀ : s ≤ s₀
    · have h1 := (hcase s hs).2 hss₀
      nlinarith
    · push Not at hss₀
      have h1 := (hcase s hs).1 hss₀.le
      nlinarith

/-- **Lemma A.2 (Thomas 1987)** in the exact statement of Appendix A (`t ≥ r`). -/
theorem lemma_A_2_thomas_time_control (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ x y : M, ∀ t : ℝ, r ≤ t → ∀ α : ℝ → ℝ, IsRep (Icc 0 t) α →
        (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε₀) →
        (∀ s ∈ Icc r t, |α s - s| < η * s) ∧ (∀ s ∈ Icc 0 r, |α s - s| < η * r) := by
  obtain ⟨ε₀, hε₀pos, hctrl⟩ := lemma_A_2_thomas_time_control_all ϕ hno hη hr
  refine ⟨ε₀, hε₀pos, fun x y t hrt α hα hd ↦ ?_⟩
  have ht : 0 ≤ t := hr.le.trans hrt
  exact ⟨fun s hs ↦ (hctrl x y t ht α hα hd s ⟨hr.le.trans hs.1, hs.2⟩).1 hs.1,
    fun s hs ↦ (hctrl x y t ht α hα hd s ⟨hs.1, hs.2.trans hrt⟩).2 hs.2⟩

private lemma prop_A_1_one_side (ϕ : Flow ℝ M) (f : C(M, ℝ))
    {σ η r ε₁ t : ℝ} (hσ : 0 < σ) (hrpos : 0 < r) (hrt : r ≤ t)
    (hη : ∀ ⦃a b : M⦄, dist a b < η → dist (f a) (f b) < σ / (8 * (‖f‖ + 1)))
    (hshort : ∀ x : M, ∀ u₁ u₂ : ℝ, |u₁ - u₂| < 4 * r → dist (ϕ u₁ x) (ϕ u₂ x) < η)
    (hctrl : ∀ x y : M, ∀ s_end : ℝ, r ≤ s_end → ∀ α : ℝ → ℝ, IsRep (Icc 0 s_end) α →
      (∀ s ∈ Icc 0 s_end, dist (ϕ (α s) x) (ϕ s y) < ε₁) →
      (∀ s ∈ Icc r s_end, |α s - s| < min (σ / (8 * (‖f‖ + 1))) 1 * s) ∧
      (∀ s ∈ Icc 0 r, |α s - s| < min (σ / (8 * (‖f‖ + 1))) 1 * r))
    {x y : M} {α : ℝ → ℝ} (hα : IsRep (Icc 0 t) α)
    (hαd1 : ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε₁)
    (hαdη : ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < η) :
    |∫ s in (0 : ℝ)..(((Nat.floor (t / r) : ℕ) : ℝ) * r), (f (ϕ s y) - f (ϕ s x))| <
      (3 * σ / 8) * t := by
  set c_σ : ℝ := σ / (8 * (‖f‖ + 1))
  have hcσ_pos : 0 < c_σ := div_pos hσ (by positivity)
  have hαc : ContinuousOn α (Icc 0 t) := (isRep_iff.1 hα).1
  have hα0 : α 0 = 0 := (isRep_iff.1 hα).2.2
  have htpos : 0 < t := hrpos.trans_le hrt
  obtain ⟨hctrl_ge, _⟩ := hctrl x y t hrt α hα hαd1
  set n : ℕ := Nat.floor (t / r)
  have hn_pos : 1 ≤ n := Nat.le_floor (by simpa using (one_le_div hrpos).2 hrt)
  have hnr_le_t : (n : ℝ) * r ≤ t :=
    (le_div_iff₀ hrpos).1 (Nat.floor_le (div_nonneg htpos.le hrpos.le))
  have hr_le_nr : r ≤ (n : ℝ) * r := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith
  have hnr_pos : 0 < (n : ℝ) * r := hrpos.trans_le hr_le_nr
  have hcont_α : ContinuousOn (fun s ↦ f (ϕ (α s) x)) (Icc 0 t) :=
    f.continuous.comp_continuousOn
      ((ϕ.continuous continuous_fst continuous_snd).comp_continuousOn
        (hαc.prodMk continuousOn_const))
  have hint_y : IntervalIntegrable (fun s ↦ f (ϕ s y)) volume 0 ((n : ℝ) * r) :=
    intervalIntegrable_comp_flow ϕ f y 0 _
  have hint_x : IntervalIntegrable (fun s ↦ f (ϕ s x)) volume 0 ((n : ℝ) * r) :=
    intervalIntegrable_comp_flow ϕ f x 0 _
  have hint_α : IntervalIntegrable (fun s ↦ f (ϕ (α s) x)) volume 0 ((n : ℝ) * r) :=
    (hcont_α.mono (Icc_subset_Icc_right hnr_le_t)).intervalIntegrable_of_Icc hnr_pos.le
  have hpart1 : |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ (α s) x))| < c_σ * t := by
    have hbound : ∀ s ∈ Ioc 0 ((n : ℝ) * r), |f (ϕ s y) - f (ϕ (α s) x)| ≤ c_σ := by
      intro s hs
      have hd' : dist (ϕ s y) (ϕ (α s) x) < η := by
        rw [dist_comm]; exact hαdη s ⟨hs.1.le, hs.2.trans hnr_le_t⟩
      simpa [Real.dist_eq] using (hη hd').le
    have hstrict : ∃ s ∈ Icc 0 ((n : ℝ) * r), |f (ϕ s y) - f (ϕ (α s) x)| < c_σ := by
      refine ⟨0, ⟨le_rfl, hnr_pos.le⟩, ?_⟩
      have hd' : dist (ϕ 0 y) (ϕ (α 0) x) < η := by
        rw [dist_comm]; exact hαdη 0 ⟨le_rfl, htpos.le⟩
      simpa [Real.dist_eq] using hη hd'
    have hle : |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ (α s) x))| ≤
        ∫ s in (0 : ℝ)..((n : ℝ) * r), |f (ϕ s y) - f (ϕ (α s) x)| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ f (ϕ s y) - f (ϕ (α s) x)) (μ := volume) hnr_pos.le
    have hlt_int : ∫ s in (0 : ℝ)..((n : ℝ) * r), |f (ϕ s y) - f (ϕ (α s) x)| <
        ∫ _s in (0 : ℝ)..((n : ℝ) * r), c_σ := by
      rcases hstrict with ⟨s₀, hs₀, hs₀lt⟩
      have hcont_abs : ContinuousOn (fun s ↦ |f (ϕ s y) - f (ϕ (α s) x)|)
          (Icc 0 ((n : ℝ) * r)) :=
        (((continuous_comp_flow ϕ f y).continuousOn).sub
          (hcont_α.mono (Icc_subset_Icc_right hnr_le_t))).abs
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hnr_pos hcont_abs continuousOn_const hbound ⟨s₀, hs₀, hs₀lt⟩
    have hconst : ∫ _s in (0 : ℝ)..((n : ℝ) * r), c_σ = c_σ * ((n : ℝ) * r) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hle_t : c_σ * ((n : ℝ) * r) ≤ c_σ * t := mul_le_mul_of_nonneg_left hnr_le_t hcσ_pos.le
    linarith
  have hpart2 : |(∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x)) -
      (∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s x))| < (σ / 8) * t := by
    have hsub := abs_integral_comp_flow_sub_le ϕ f x ((n : ℝ) * r) (α ((n : ℝ) * r))
    have hαnr : |α ((n : ℝ) * r) - (n : ℝ) * r| < min c_σ 1 * ((n : ℝ) * r) :=
      hctrl_ge ((n : ℝ) * r) ⟨hr_le_nr, hnr_le_t⟩
    have hαnr' : |α ((n : ℝ) * r) - (n : ℝ) * r| < c_σ * ((n : ℝ) * r) :=
      hαnr.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hnr_pos.le)
    have hfnorm : ‖f‖ * (c_σ * ((n : ℝ) * r)) < (σ / 8) * t := by
      have hden : 0 < ‖f‖ + 1 := by positivity
      have h1 : ‖f‖ / (‖f‖ + 1) < 1 := (div_lt_one hden).2 (by linarith)
      have h2 : ‖f‖ * c_σ = (‖f‖ / (‖f‖ + 1)) * (σ / 8) := by
        simp only [c_σ]; field_simp [hden.ne']
      have h3 : ‖f‖ * c_σ < σ / 8 := by nlinarith
      nlinarith
    calc |(∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x)) -
            (∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s x))|
        ≤ ‖f‖ * |α ((n : ℝ) * r) - (n : ℝ) * r| := hsub
      _ ≤ ‖f‖ * (c_σ * ((n : ℝ) * r)) := mul_le_mul_of_nonneg_left hαnr'.le (norm_nonneg f)
      _ < (σ / 8) * t := hfnorm
  have hpart3 : |(∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (α s) x)) -
      (∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x))| < (σ / 8) * t := by
    have hsum_α : ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (α s) x) =
        ∑ k ∈ Finset.range n,
          ∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (α s) x) := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) * r) (f := fun s ↦ f (ϕ (α s) x)) (μ := volume) (n := n)
        (fun k hk ↦ by
          have hk1 : ((k : ℝ) + 1) * r ≤ (n : ℝ) * r := by
            have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
            nlinarith
          have hsub : Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r) ⊆ Icc 0 t :=
            Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg k) hrpos.le) (hk1.trans hnr_le_t)
          simpa [Nat.cast_add, Nat.cast_one] using
            (hcont_α.mono hsub).intervalIntegrable_of_Icc (by nlinarith))
      simpa [Nat.cast_add, Nat.cast_one] using this.symm
    have hsum_x : ∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x) =
        ∑ k ∈ Finset.range n,
          ∫ s in (α ((k : ℝ) * r))..(α (((k : ℝ) + 1) * r)), f (ϕ s x) := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ α ((k : ℝ) * r)) (f := fun s ↦ f (ϕ s x)) (μ := volume) (n := n)
        (fun k _ ↦ intervalIntegrable_comp_flow ϕ f x _ _)
      simpa [hα0, Nat.cast_add, Nat.cast_one] using this.symm
    rw [hsum_α, hsum_x, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range n,
        |(∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (α s) x)) -
          (∫ s in (α ((k : ℝ) * r))..(α (((k : ℝ) + 1) * r)), f (ϕ s x))| <
          (σ / 8) * r := by
      intro k hk
      have hklt : k < n := Finset.mem_range.1 hk
      have hk1 : ((k : ℝ) + 1) * r ≤ (n : ℝ) * r := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hklt
        nlinarith
      have hkr_le : (k : ℝ) * r ≤ ((k : ℝ) + 1) * r := by nlinarith
      have hk0 : (k : ℝ) * r ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hrpos.le, (hkr_le.trans hk1).trans hnr_le_t⟩
      have hk1_mem : ((k : ℝ) + 1) * r ∈ Icc 0 t := ⟨by nlinarith, hk1.trans hnr_le_t⟩
      have hsubk : Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r) ⊆ Icc 0 t :=
        Icc_subset_Icc hk0.1 hk1_mem.2
      obtain ⟨sk, hsk, hInt1⟩ := exists_mem_Icc_integral_eq_mul hkr_le (hcont_α.mono hsubk)
      have hα_le : α ((k : ℝ) * r) ≤ α (((k : ℝ) + 1) * r) :=
        hα.monotoneOn hk0 hk1_mem hkr_le
      obtain ⟨uk, huk, hInt2⟩ := exists_mem_Icc_integral_eq_mul hα_le
        (continuous_comp_flow ϕ f x).continuousOn
      have huk_img : uk ∈ α '' Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r) :=
        intermediate_value_Icc hkr_le (hαc.mono hsubk) huk
      rcases huk_img with ⟨sk', hsk', hαsk'⟩
      rw [← hαsk'] at hInt2
      have hαbar := hα.shift hk0
      have htr : r ≤ t - (k : ℝ) * r := by linarith [hk1, hnr_le_t]
      have hdbar : ∀ v ∈ Icc 0 (t - (k : ℝ) * r),
          dist (ϕ (α (v + (k : ℝ) * r) - α ((k : ℝ) * r)) (ϕ (α ((k : ℝ) * r)) x))
            (ϕ v (ϕ ((k : ℝ) * r) y)) < ε₁ := by
        intro v hv
        rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
        exact hαd1 (v + (k : ℝ) * r) ⟨by linarith [hv.1, hk0.1], by linarith [hv.2]⟩
      obtain ⟨hge_bar, hle_bar⟩ := hctrl (ϕ (α ((k : ℝ) * r)) x) (ϕ ((k : ℝ) * r) y)
        (t - (k : ℝ) * r) htr _ hαbar hdbar
      have hdiff_r : |α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r| < c_σ * r := by
        have h1 := hge_bar r ⟨le_rfl, htr⟩
        have heq : r + (k : ℝ) * r = ((k : ℝ) + 1) * r := by ring
        rw [heq] at h1
        exact h1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpos.le)
      have hsk_small : |α sk - α ((k : ℝ) * r) - (sk - (k : ℝ) * r)| < r := by
        have h1 := hle_bar (sk - (k : ℝ) * r) ⟨by linarith [hsk.1], by linarith [hsk.2]⟩
        rw [sub_add_cancel] at h1
        exact h1.trans_le (by nlinarith [min_le_right c_σ 1])
      have hsk'_small : |α sk' - α ((k : ℝ) * r) - (sk' - (k : ℝ) * r)| < r := by
        have h1 := hle_bar (sk' - (k : ℝ) * r) ⟨by linarith [hsk'.1], by linarith [hsk'.2]⟩
        rw [sub_add_cancel] at h1
        exact h1.trans_le (by nlinarith [min_le_right c_σ 1])
      have hsk_diff : |sk - sk'| ≤ r := by
        rw [abs_le]
        constructor <;> linarith [hsk.1, hsk.2, hsk'.1, hsk'.2]
      have hα_close : |α sk - α sk'| < 4 * r := by
        have hsplit : α sk - α sk' =
            (α sk - α ((k : ℝ) * r) - (sk - (k : ℝ) * r)) + (sk - sk') -
            (α sk' - α ((k : ℝ) * r) - (sk' - (k : ℝ) * r)) := by ring
        have htri : |α sk - α sk'| ≤
            |α sk - α ((k : ℝ) * r) - (sk - (k : ℝ) * r)| + |sk - sk'| +
            |α sk' - α ((k : ℝ) * r) - (sk' - (k : ℝ) * r)| := by
          rw [hsplit]
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      have hf_close : |f (ϕ (α sk) x) - f (ϕ (α sk') x)| < c_σ := by
        simpa [Real.dist_eq] using hη (hshort x (α sk) (α sk') hα_close)
      have hf_bound : |f (ϕ (α sk') x)| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (ϕ (α sk') x)
      rw [hInt1, hInt2]
      have hr_sub : ((k : ℝ) + 1) * r - (k : ℝ) * r = r := by ring
      rw [hr_sub]
      have halg : f (ϕ (α sk) x) * r -
            f (ϕ (α sk') x) * (α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r)) =
          (f (ϕ (α sk) x) - f (ϕ (α sk') x)) * r -
            f (ϕ (α sk') x) * (α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r) := by ring
      rw [halg]
      have htri : |(f (ϕ (α sk) x) - f (ϕ (α sk') x)) * r -
            f (ϕ (α sk') x) * (α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r)| ≤
          |f (ϕ (α sk) x) - f (ϕ (α sk') x)| * r +
            |f (ϕ (α sk') x)| * |α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r| := by
        have := abs_sub ((f (ϕ (α sk) x) - f (ϕ (α sk') x)) * r)
          (f (ϕ (α sk') x) * (α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r))
        simpa [abs_mul, abs_of_pos hrpos] using this
      have h1 : |f (ϕ (α sk) x) - f (ϕ (α sk') x)| * r < c_σ * r :=
        mul_lt_mul_of_pos_right hf_close hrpos
      have h2 : |f (ϕ (α sk') x)| * |α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r| ≤
          ‖f‖ * (c_σ * r) :=
        mul_le_mul hf_bound hdiff_r.le (abs_nonneg _) (norm_nonneg f)
      have hsum_eq : c_σ * r + ‖f‖ * (c_σ * r) = (σ / 8) * r := by
        simp only [c_σ]
        have hden : ‖f‖ + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith
    calc |∑ k ∈ Finset.range n,
            ((∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (α s) x)) -
              (∫ s in (α ((k : ℝ) * r))..(α (((k : ℝ) + 1) * r)), f (ϕ s x)))|
        ≤ ∑ k ∈ Finset.range n,
            |(∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (α s) x)) -
              (∫ s in (α ((k : ℝ) * r))..(α (((k : ℝ) + 1) * r)), f (ϕ s x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _k ∈ Finset.range n, ((σ / 8) * r) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) hterm
      _ = (σ / 8) * ((n : ℝ) * r) := by simp; ring
      _ ≤ (σ / 8) * t := mul_le_mul_of_nonneg_left hnr_le_t (by positivity)
  have hsub_int : ∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ s x)) =
      (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ (α s) x))) +
      ((∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (α s) x)) -
        ∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x)) +
      ((∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x)) -
        ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s x)) := by
    rw [intervalIntegral.integral_sub hint_y hint_x,
      intervalIntegral.integral_sub hint_y hint_α]
    ring
  have hcσ_le : c_σ ≤ σ / 8 := by
    simp only [c_σ]
    have h1 : (8 : ℝ) ≤ 8 * (‖f‖ + 1) := by nlinarith [norm_nonneg f]
    exact div_le_div_of_nonneg_left hσ.le (by positivity) h1
  have htri : |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ s x))| ≤
      |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ (α s) x))| +
      |(∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (α s) x)) -
        ∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x)| +
      |(∫ s in (0 : ℝ)..(α ((n : ℝ) * r)), f (ϕ s x)) -
        ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s x)| := by
    rw [hsub_int]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcσ_t : c_σ * t ≤ (σ / 8) * t := mul_le_mul_of_nonneg_right hcσ_le htpos.le
  linarith

/-- **Proposition A.1 (uniform estimate)**: For a fixed-point-free continuous flow `ϕ` on a
compact metric space `M`, every `f : C(M, ℝ)`, and every `σ > 0`, there exist `ε₀ > 0` and
`T > 0` such that `|∫_0^t (f (ϕ_s y) - f (ϕ_s z)) ds| / t < σ` for all `0 < ε ≤ ε₀`, `t > T`,
`x ∈ M`, and `y, z ∈ B̃(x, t, ε)`. -/
theorem prop_A_1_uniform_bound (ϕ : Flow ℝ M) (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x)
    (f : C(M, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε₀ > 0, ∃ T > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > T, ∀ x : M,
      ∀ y ∈ reparamBowenBall ϕ x t ε, ∀ z ∈ reparamBowenBall ϕ x t ε,
        |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))| / t < σ := by
  set c_σ : ℝ := σ / (8 * (‖f‖ + 1))
  have hcσ_pos : 0 < c_σ := div_pos hσ (by positivity)
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rw [Metric.uniformContinuous_iff] at hf_uc
  obtain ⟨η, hηpos, hη⟩ := hf_uc c_σ hcσ_pos
  have hϕ_uc : UniformContinuousOn (fun p : ℝ × M ↦ ϕ p.1 p.2) (Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
      (ϕ.continuous continuous_fst continuous_snd).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hϕ_uc
  obtain ⟨δϕ, hδϕpos, hδϕ⟩ := hϕ_uc η hηpos
  set r : ℝ := min (1 / 4) (δϕ / 5)
  have hrpos : 0 < r := lt_min (by norm_num) (by positivity)
  have h4r_lt : 4 * r < δϕ := by
    have : r ≤ δϕ / 5 := min_le_right _ _
    linarith
  have h4r_le_one : 4 * r ≤ 1 := by
    have : r ≤ 1 / 4 := min_le_left _ _
    linarith
  have hshort : ∀ x : M, ∀ u₁ u₂ : ℝ, |u₁ - u₂| < 4 * r → dist (ϕ u₁ x) (ϕ u₂ x) < η := by
    intro x u₁ u₂ hu
    have hshift : dist (ϕ u₁ x) (ϕ u₂ x) = dist (ϕ (u₁ - u₂) (ϕ u₂ x)) (ϕ 0 (ϕ u₂ x)) := by
      rw [← ϕ.map_add, sub_add_cancel, ϕ.map_zero_apply]
    rw [hshift]
    have hmem1 : (u₁ - u₂, ϕ u₂ x) ∈ Icc (-1 : ℝ) 1 ×ˢ Set.univ :=
      ⟨abs_le.1 (hu.le.trans h4r_le_one), trivial⟩
    have hmem2 : ((0 : ℝ), ϕ u₂ x) ∈ Icc (-1 : ℝ) 1 ×ˢ Set.univ :=
      ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    have hdist : dist ((u₁ - u₂, ϕ u₂ x) : ℝ × M) (0, ϕ u₂ x) < δϕ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
      exact hu.trans h4r_lt
    exact hδϕ _ hmem1 _ hmem2 hdist
  set η_ctrl : ℝ := min c_σ 1
  have hηctrl_pos : 0 < η_ctrl := lt_min hcσ_pos one_pos
  obtain ⟨ε₁, hε₁pos, hctrl⟩ := lemma_A_2_thomas_time_control ϕ hno hηctrl_pos hrpos
  set ε₀ : ℝ := min ε₁ η
  have hε₀pos : 0 < ε₀ := lt_min hε₁pos hηpos
  set T : ℝ := max r (8 * ‖f‖ * r / σ + 1)
  have hTpos : 0 < T := lt_of_lt_of_le hrpos (le_max_left _ _)
  refine ⟨ε₀, hε₀pos, T, hTpos, fun ε hε t ht x y hy z hz ↦ ?_⟩
  have hrt : r ≤ t := (le_max_left _ _).trans ht.le
  have htpos : 0 < t := hrpos.trans_le hrt
  set n : ℕ := Nat.floor (t / r)
  have hnr_le : (n : ℝ) * r ≤ t :=
    (le_div_iff₀ hrpos).1 (Nat.floor_le (div_nonneg htpos.le hrpos.le))
  have ht_sub_nr : t - (n : ℝ) * r < r := by
    have := Nat.lt_floor_add_one (t / r)
    have h' := (div_lt_iff₀ hrpos).1 this
    linarith
  have htail_y := abs_integral_comp_flow_sub_le ϕ f y ((n : ℝ) * r) t
  have htail_z := abs_integral_comp_flow_sub_le ϕ f z ((n : ℝ) * r) t
  have habs_tr : |t - (n : ℝ) * r| = t - (n : ℝ) * r := abs_of_nonneg (by linarith)
  rw [habs_tr] at htail_y htail_z
  rcases mem_reparamBowenBall_iff.1 hy with ⟨αy, hαy, hαyd⟩
  rcases mem_reparamBowenBall_iff.1 hz with ⟨αz, hαz, hαzd⟩
  have hmain_y := prop_A_1_one_side ϕ f hσ hrpos hrt hη hshort hctrl hαy
    (fun s hs ↦ (hαyd s hs).trans_le (hε.2.trans (min_le_left _ _)))
    (fun s hs ↦ (hαyd s hs).trans_le (hε.2.trans (min_le_right _ _)))
  have hmain_z := prop_A_1_one_side ϕ f hσ hrpos hrt hη hshort hctrl hαz
    (fun s hs ↦ (hαzd s hs).trans_le (hε.2.trans (min_le_left _ _)))
    (fun s hs ↦ (hαzd s hs).trans_le (hε.2.trans (min_le_right _ _)))
  have hint_yz_t : ∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z)) =
      ((∫ s in (0 : ℝ)..t, f (ϕ s y)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s y)) -
      ((∫ s in (0 : ℝ)..t, f (ϕ s z)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s z)) +
      (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ s x))) -
      (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s z) - f (ϕ s x))) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
          (intervalIntegrable_comp_flow ϕ f z 0 t),
        intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 _)
          (intervalIntegrable_comp_flow ϕ f x 0 _),
        intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f z 0 _)
          (intervalIntegrable_comp_flow ϕ f x 0 _)]
    ring
  have hT_tail : 2 * ‖f‖ * r < (σ / 4) * t := by
    have h1 : 8 * ‖f‖ * r / σ + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have h2 : 8 * ‖f‖ * r / σ < t := by linarith
    have h3 : 8 * ‖f‖ * r < t * σ := (div_lt_iff₀ hσ).1 h2
    linarith [mul_comm t σ]
  have hnum : |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))| < σ * t := by
    rw [hint_yz_t]
    have htri : |_ - _ + _ - _| ≤
        |(∫ s in (0 : ℝ)..t, f (ϕ s y)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s y)| +
        |(∫ s in (0 : ℝ)..t, f (ϕ s z)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s z)| +
        |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ s x))| +
        |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s z) - f (ϕ s x))| :=
      (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    have htail_bound : ‖f‖ * (t - (n : ℝ) * r) ≤ ‖f‖ * r :=
      mul_le_mul_of_nonneg_left ht_sub_nr.le (norm_nonneg f)
    linarith
  exact (div_lt_iff₀ htpos).2 hnum

/-- **Proposition A.1**: Every continuous function `f : C(M, ℝ)` has bounded variation along a
fixed-point-free continuous flow `ϕ` on a compact metric space `M`. -/
theorem prop_A_1_hasBoundedVariation (ϕ : Flow ℝ M) (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x)
    (f : C(M, ℝ)) : HasBoundedVariation ϕ f := by
  rw [hasBoundedVariation_def]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hnonneg : (0 : EReal) ≤
        limsup (fun t : ℝ ↦ ((reparamVar ϕ f t ε / t : ℝ) : EReal)) atTop := by
      have hge : (fun _ : ℝ ↦ (0 : EReal)) ≤ᶠ[atTop]
          (fun t : ℝ ↦ ((reparamVar ϕ f t ε / t : ℝ) : EReal)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact_mod_cast div_nonneg (reparamVar_nonneg ϕ f t ε) ht.le
      calc (0 : EReal) = limsup (fun _ : ℝ ↦ (0 : EReal)) atTop := by simp
        _ ≤ _ := Filter.limsup_le_limsup hge
    exact ha.trans_le hnonneg
  · rcases eq_or_ne b ⊤ with rfl | hbtop
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hle : limsup (fun t : ℝ ↦ ((reparamVar ϕ f t ε / t : ℝ) : EReal)) atTop ≤
          ((2 * ‖f‖ : ℝ) : EReal) := by
        refine limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hv : reparamVar ϕ f t ε ≤ 2 * ‖f‖ * t := by
          refine reparamVar_le_of_forall ϕ f t ε (2 * ‖f‖ * t) (by positivity) ?_
          intro x y _ z _
          rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
            (intervalIntegrable_comp_flow ϕ f z 0 t)]
          have hy' := abs_integral_comp_flow_le ϕ f y 0 t
          have hz' := abs_integral_comp_flow_le ϕ f z 0 t
          rw [sub_zero, abs_of_pos ht] at hy' hz'
          exact (abs_sub _ _).trans (by linarith)
        exact_mod_cast (div_le_iff₀ ht).2 hv
      exact hle.trans_lt (EReal.coe_lt_top _)
    · have hσ : 0 < b.toReal := EReal.toReal_pos hb hbtop
      obtain ⟨ε₀, hε₀pos, T, _, hbound⟩ := prop_A_1_uniform_bound ϕ hno f (σ := b.toReal / 2)
        (half_pos hσ)
      filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
      have hle : limsup (fun t : ℝ ↦ ((reparamVar ϕ f t ε / t : ℝ) : EReal)) atTop ≤
          ((b.toReal / 2 : ℝ) : EReal) := by
        refine limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
        filter_upwards [eventually_gt_atTop (max T 0)] with t ht
        have htT : T < t := (le_max_left _ _).trans_lt ht
        have ht0 : 0 < t := (le_max_right _ _).trans_lt ht
        have hv : reparamVar ϕ f t ε ≤ (b.toReal / 2) * t := by
          refine reparamVar_le_of_forall ϕ f t ε ((b.toReal / 2) * t) (by positivity) ?_
          intro x y hy z hz
          exact ((div_lt_iff₀ ht0).1 (hbound ε ⟨hε.1, hε.2.le⟩ t htT x y hy z hz)).le
        exact_mod_cast (div_le_iff₀ ht0).2 hv
      have hlt : ((b.toReal / 2 : ℝ) : EReal) < b := by
        rw [← EReal.coe_toReal hbtop (ne_of_gt (lt_of_le_of_lt (by simp) hb))]
        exact_mod_cast half_lt_self hσ
      exact hle.trans_lt hlt

end FixedPointFree

end Papers.arxiv_2510_27216
