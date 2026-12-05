module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Su Gao and Tianhao Wang, https://arxiv.org/abs/2502.00598 (v1, (c)
   2025 authors, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without warranties; no
   author endorsement implied (see README.md). -/
public import Papers.arxiv_2502_00598.StrongMarkerShiftCore

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clopen Strong Marker Theorem on the Binary Bernoulli Shift

Completes the clopen strong marker theorem on $F(2^{\mathbb{Z}^n})$ for
`main.tex`, building on
`Papers/arxiv-2502.00598/StrongMarkerShiftCore.lean`.

## Main declarations

- `Arxiv250200598.exists_clopen_strong_packages_of_region`:
  clopen strong packages from a region map.
- `Arxiv250200598.exists_clopen_strong_packages`: unconditional existence of `reg` and `pkg`.
- `Arxiv250200598.thm_main`:
  clopen strong marker theorem on $F(2^{\mathbb{Z}^n})$ for $n, d_0 \ge 1$.
- `Arxiv250200598.exists_witness_thm_main`: non-vacuity witness for $n = 2, d_0 = 2$.

## Source correspondence

- `main.tex` (`\label{thm:main}` and the Introduction strong marker
  theorem):
  `Arxiv250200598.exists_clopen_strong_packages_of_region`,
  `Arxiv250200598.exists_clopen_strong_packages`,
  `Arxiv250200598.thm_main`, `Arxiv250200598.exists_witness_thm_main`.

-/
@[expose] public section
namespace Papers.arxiv_2502_00598
open Combinatorics.Grid Descriptive
section NearbyGeometryAndHelpers
private lemma mem_shiftRect_iff {n : ℕ} {g : Fin n → ℤ} {Q : GenIntRect n}
    {z : Fin n → ℤ} : z ∈ (shiftRect g Q).toSet ↔ z - g ∈ Q.toSet := by
  constructor <;> intro h k <;> have hk := h k <;> refine ⟨?_, ?_⟩
  · have h1 : Q.lower k + g k ≤ z k := hk.1; dsimp only [Pi.sub_apply]; omega
  · have h2 : z k ≤ Q.upper k + g k := hk.2; dsimp only [Pi.sub_apply]; omega
  · have h1 : Q.lower k ≤ (z - g) k := hk.1
    change Q.lower k + g k ≤ z k; dsimp only [Pi.sub_apply] at h1; omega
  · have h2 : (z - g) k ≤ Q.upper k := hk.2
    change z k ≤ Q.upper k + g k; dsimp only [Pi.sub_apply] at h2; omega

private lemma sideCard_le_D1_add_one {m D₁ : ℕ}
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)}
    (hside : ∀ x k, (reg x).sideCard k = D₁ ∨ (reg x).sideCard k = D₁ + 1)
    (x : addFreePart Bool (Fin (m + 1) → ℤ)) (k : Fin (m + 1)) :
    (reg x).sideCard k ≤ D₁ + 1 := by
  rcases hside x k with h1 | h2 <;> omega

private lemma exists_shift_mem_of_dropCoord_mem {m : ℕ} {i : Fin (m + 1)} {Q : GenIntRect (m + 1)}
    {x : Fin (m + 1) → ℤ} (hdrop : dropCoord i x ∈ (Q.dropCoord i).toSet) :
    ∃ a : ℤ, x + a • stdBasisVec (m + 1) i ∈ Q.toSet := by
  refine ⟨Q.lower i - x i, fun k ↦ Fin.succAboveCases i ?_ (fun j ↦ ?_) k⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
    have := Q.le i; omega
  · simpa [stdBasisVec_ne (Fin.succAbove_ne i j)] using hdrop j

private lemma setLInfDist_shiftRect_symm {n : ℕ} (P Q : GenIntRect n) (g : Fin n → ℤ) :
    setLInfDist Q.toSet (shiftRect (-g) P).toSet = setLInfDist P.toSet (shiftRect g Q).toSet := by
  conv_lhs => rw [setLInfDist_symm]
  simp only [setLInfDist_def]
  refine le_antisymm ?_ ?_ <;> refine le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ ?_
  · have hbg : b - g ∈ Q.toSet := mem_shiftRect_iff.mp hb
    have hba : a - g ∈ (shiftRect (-g) P).toSet :=
      mem_shiftRect_iff.mpr (by simpa [sub_eq_add_neg])
    have hdist : (intLInfDist (a - g) (b - g) : ℕ∞) = (intLInfDist a b : ℕ∞) := by
      congr 1; simp only [intLInfDist_def]; congr 1; ext k; simp only [Pi.sub_apply]; ring_nf
    exact (iInf₂_le_of_le (a - g) hba (iInf₂_le (b - g) hbg)).trans_eq hdist
  · have hbg : b + g ∈ (shiftRect g Q).toSet := mem_shiftRect_iff.mpr (by simpa using hb)
    have hba : a + g ∈ P.toSet := by simpa [sub_eq_add_neg] using mem_shiftRect_iff.mp ha
    have hdist : (intLInfDist (a + g) (b + g) : ℕ∞) = (intLInfDist a b : ℕ∞) := by
      congr 1; simp only [intLInfDist_def]; congr 1; ext k
      simp only [Pi.sub_apply, Pi.add_apply]; ring_nf
    exact (iInf₂_le_of_le (a + g) hba (iInf₂_le (b + g) hbg)).trans_eq hdist

private lemma setLInfDist_shiftRect_ge_of_intVecSupNorm_gt {m D₁ K : ℕ}
    {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)}
    {x y : addFreePart Bool (Fin (m + 1) → ℤ)}
    (hx0 : ∀ r, (reg x).lower r = 0) (hy0 : ∀ r, (reg y).lower r = 0)
    (hx_side : ∀ r, (reg x).sideCard r ≤ D₁ + 1) (hy_side : ∀ r, (reg y).sideCard r ≤ D₁ + 1)
    {P Q : GenIntRect (m + 1)} (hP : P.toSet ⊆ (reg x).toSet) (hQ : Q.toSet ⊆ (reg y).toSet)
    {g : Fin (m + 1) → ℤ} (hg : D₁ + K < intVecSupNorm g) :
    ((K + 1 : ℕ) : ℕ∞) ≤ setLInfDist P.toSet (shiftRect g Q).toSet := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), D₁ + K + 1 ≤ (g k).natAbs := by
    by_contra h; push Not at h
    have hle : intVecSupNorm g ≤ D₁ + K := by
      rw [intVecSupNorm_le_iff]; exact fun k ↦ Nat.lt_succ_iff.mp (h k)
    omega
  rw [le_setLInfDist_iff]; intro u hu w hw
  have huR := hP hu k; have hqR := hQ (mem_shiftRect_iff.mp hw) k
  have hxs := (reg x).natCast_sideCard k; have hys := (reg y).natCast_sideCard k
  have hx0k := hx0 k; have hy0k := hy0 k
  have hxsk : ((reg x).sideCard k : ℤ) ≤ (D₁ : ℤ) + 1 := by exact_mod_cast hx_side k
  have hysk : ((reg y).sideCard k : ℤ) ≤ (D₁ : ℤ) + 1 := by exact_mod_cast hy_side k
  dsimp only [Pi.sub_apply] at hqR
  have hgk : ((D₁ + K + 1 : ℕ) : ℤ) ≤ |g k| :=
    Int.natCast_natAbs (g k) ▸ (Int.ofNat_le.mpr hk)
  have hsep : K + 1 ≤ (u k - w k).natAbs := by
    zify; rw [le_abs] at hgk ⊢; rcases hgk with hgpos | hgneg <;> [right; left] <;> omega
  exact hsep.trans (natAbs_le_intLInfNorm (u - w) k)

private lemma card_buildStepNearby_le {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (hside : ∀ x k,
      (reg x).sideCard k = strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) ∨
      (reg x).sideCard k = strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (x : addFreePart Bool (Fin (m + 1) → ℤ)) :
    (buildStepNearby req (by omega) reg x).card ≤ 6 ^ (m + 1) := by
  classical
  have hb : 1 ≤ Finset.univ.sup req :=
    le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin (m + 1))))
  let d₀ := strongShiftDSeq (m + 1) (Finset.univ.sup req) 0
  let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
  have hD₁_pos : 1 ≤ D₁ := one_le_strongShiftD1 (by omega) hb
  have h256 : 256 * d₀ ≤ D₁ := twofiveSix_mul_d0_le_strongShiftD1 (by omega)
  let S := buildStepNearby req (by omega) reg x
  let box : Finset (Fin (m + 1) → ℤ) :=
    gridBox (m + 1) (fun _ ↦ -((D₁ + d₀ : ℕ) : ℤ)) (fun _ ↦ ((2 * D₁ + d₀ : ℕ) : ℤ))
  let Rg : (Fin (m + 1) → ℤ) → GenIntRect (m + 1) := fun g ↦ shiftRect g (reg (freeShift g x))
  have hsub : ∀ g ∈ S, (Rg g).toFinset ⊆ box := fun g hg z hz ↦ by
    obtain ⟨hgB, _, hglow⟩ := mem_buildStepNearby.mp hg
    have hgn : intVecSupNorm g ≤ D₁ + d₀ := mem_supBallFinset_iff.mp hgB
    rw [GenIntRect.mem_toFinset] at hz; rw [mem_gridBox]; intro k; have hzk := hz k
    simp only [Rg, shiftRect_lower, shiftRect_upper, hglow k, zero_add] at hzk
    have hgk : ((g k).natAbs : ℤ) ≤ ((D₁ + d₀ : ℕ) : ℤ) := by
      exact_mod_cast (natAbs_le_intVecSupNorm g k).trans hgn
    rw [Int.natCast_natAbs, abs_le] at hgk
    have hs := (reg (freeShift g x)).natCast_sideCard k
    have hsk : ((reg (freeShift g x)).sideCard k : ℤ) ≤ (D₁ : ℤ) + 1 := by
      exact_mod_cast sideCard_le_D1_add_one hside (freeShift g x) k
    have hup : (reg (freeShift g x)).upper k ≤ (D₁ : ℤ) := by rw [hglow k] at hs; omega
    omega
  have hdisj : (S : Set (Fin (m + 1) → ℤ)).PairwiseDisjoint (fun g ↦ (Rg g).toFinset) := by
    intro g₁ hg₁ g₂ hg₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨_, _, hg₁low⟩ := mem_buildStepNearby.mp hg₁
    obtain ⟨_, _, hg₂low⟩ := mem_buildStepNearby.mp hg₂
    rw [GenIntRect.mem_toFinset] at hz₁ hz₂
    have hs₁ := (hshift (freeShift g₁ x) (z - g₁) (mem_shiftRect_iff.mp hz₁)).1
    have hs₂ := (hshift (freeShift g₂ x) (z - g₂) (mem_shiftRect_iff.mp hz₂)).1
    rw [← freeShift_add, sub_add_cancel] at hs₁ hs₂
    apply hne; ext k; have hk := congr_fun (hs₁.symm.trans hs₂) k
    simp only [Pi.sub_apply, hg₁low k, hg₂low k] at hk; omega
  have hvol_each : ∀ g ∈ S, D₁ ^ (m + 1) ≤ (Rg g).toFinset.card := fun g _ ↦ by
    rw [GenIntRect.card_toFinset]
    calc D₁ ^ (m + 1) = ∏ _k : Fin (m + 1), D₁ := by simp
      _ ≤ ∏ k : Fin (m + 1), (Rg g).sideCard k := Finset.prod_le_prod fun k _ ↦ by
          have hsc : (Rg g).sideCard k = (reg (freeShift g x)).sideCard k := by
            rw [GenIntRect.sideCard_def, GenIntRect.sideCard_def]
            simp only [Rg, shiftRect_lower, shiftRect_upper]; congr 1; omega
          rw [hsc]; rcases hside (freeShift g x) k with h1 | h2 <;> omega
  have hbox_card : box.card ≤ 6 ^ (m + 1) * D₁ ^ (m + 1) := by
    dsimp only [box]; rw [gridBox_def, Fintype.card_piFinset]; simp only [Int.card_Icc]
    have hle : (((2 * D₁ + d₀ : ℕ) : ℤ) + 1 - -((D₁ + d₀ : ℕ) : ℤ)).toNat ≤ 6 * D₁ := by omega
    calc ∏ _i : Fin (m + 1), (((2 * D₁ + d₀ : ℕ) : ℤ) + 1 - -((D₁ + d₀ : ℕ) : ℤ)).toNat
        ≤ ∏ _i : Fin (m + 1), (6 * D₁) := Finset.prod_le_prod fun _ _ ↦ hle
      _ = 6 ^ (m + 1) * D₁ ^ (m + 1) := by simp [mul_pow]
  have hsum_le : S.card * D₁ ^ (m + 1) ≤ 6 ^ (m + 1) * D₁ ^ (m + 1) := by
    calc S.card * D₁ ^ (m + 1) = ∑ _g ∈ S, D₁ ^ (m + 1) := by simp
      _ ≤ ∑ g ∈ S, (Rg g).toFinset.card := Finset.sum_le_sum hvol_each
      _ = (S.biUnion (fun g ↦ (Rg g).toFinset)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ box.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
      _ ≤ 6 ^ (m + 1) * D₁ ^ (m + 1) := hbox_card
  exact Nat.le_of_mul_le_mul_right hsum_le (pow_pos hD₁_pos (m + 1))

end NearbyGeometryAndHelpers

section InductiveStepPreservation

private def RegSideShift {m : ℕ} (req : Fin (m + 1) → ℕ)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)) : Prop :=
  (∀ x k,
    (reg x).sideCard k = strongShiftD1 (m + 1) (Finset.univ.sup req) (Nat.succ_pos m) ∨
    (reg x).sideCard k = strongShiftD1 (m + 1) (Finset.univ.sup req) (Nat.succ_pos m) + 1) ∧
  (∀ x g, g ∈ (reg x).toSet →
    (reg (freeShift g x)).lower = (reg x).lower - g ∧
    (reg (freeShift g x)).upper = (reg x).upper - g)

variable {m H : ℕ} {req : Fin (m + 1) → ℕ}
  {reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)}
  {Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ))}
  {prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
  {i : Fin (m + 1)} {h : ℕ} {samePrev : _ → Finset (GenIntRect (m + 1))}

private lemma qprev_facts_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hinv : strongShiftInv req reg Xp prev i h samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : ∀ r, (reg x).lower r = 0) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
    let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
    (0 < i.val → Qprev.card ≤ strongShiftNSeq (m + 1) (i.val - 1)) ∧
    (∀ p₁ ∈ Qprev, ∀ p₂ ∈ Qprev, p₁ ≠ p₂ →
      ((6 * d i : ℕ) : ℕ∞) ≤ setLInfDist p₁.toSet p₂.toSet) := by
  intro d Qprev
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  refine ⟨fun hi ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  · let ik : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    have hik_lt : ik < i := Fin.mk_lt_mk.mpr (by omega)
    have hsub : Qprev ⊆ prev ik x ∪
        (Finset.univ.filter fun t : Fin (m + 1) ↦ t < ik).biUnion (fun t ↦ prev t x) :=
      fun p hp ↦ by
        obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
        have hti : t < i := (Finset.mem_filter.mp ht).2
        rcases lt_or_eq_of_le (show t.val ≤ i.val - 1 by change t.val < i.val at hti; omega)
            with hlt | heq
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hpt⟩)
        · obtain rfl : t = ik := Fin.ext heq; exact Finset.mem_union_left _ hpt
    exact (Finset.card_le_card hsub).trans (hinv.prev_rounds ik hik_lt x hx).1.card
  · obtain ⟨t₁, ht₁, hp₁t₁⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨t₂, ht₂, hp₂t₂⟩ := Finset.mem_biUnion.mp hp₂
    have ht₁i := (Finset.mem_filter.mp ht₁).2; have ht₂i := (Finset.mem_filter.mp ht₂).2
    have h6 : ∀ t : Fin (m + 1), t < i → ((6 * d i : ℕ) : ℕ∞) ≤ d t := fun t hti ↦ by
      have := thirtytwo_mul_n_strongShiftDSeq_le (baseD := Finset.univ.sup req) hti
      exact_mod_cast (by nlinarith : 6 * d i ≤ d t)
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · rw [setLInfDist_symm]
      exact (h6 t₂ ht₂i).trans ((hinv.prev_rounds t₂ ht₂i x hx).1.prev_sep p₁
        (Finset.mem_biUnion.mpr ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hp₁t₁⟩)
        p₂ hp₂t₂)
    · exact (h6 t₁ ht₁i).trans ((hinv.prev_rounds t₁ ht₁i x hx).1.sep p₁ hp₁t₁ p₂ hp₂t₂ hne)
    · exact (h6 t₁ ht₁i).trans ((hinv.prev_rounds t₁ ht₁i x hx).1.prev_sep p₂
        (Finset.mem_biUnion.mpr ⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hp₂t₂⟩)
        p₁ hp₁t₁)

private lemma prev_cross_six_mul_le (hinv : strongShiftInv req reg Xp prev i h samePrev)
    {x y : addFreePart Bool (Fin (m + 1) → ℤ)}
    (hx_zero : ∀ r, (reg x).lower r = 0) (hy_zero : ∀ r, (reg y).lower r = 0)
    {g : Fin (m + 1) → ℤ} (hgx : freeShift g x = y) (hg_ne : g ≠ 0)
    {t j : Fin (m + 1)} (hti : t < i) (hji : j < i)
    {p₀ q₀ : GenIntRect (m + 1)} (hp₀ : p₀ ∈ prev t x) (hq₀ : q₀ ∈ prev j y) :
    ((6 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ) : ℕ∞) ≤
      setLInfDist p₀.toSet (shiftRect g q₀).toSet := by
  have h6 : ∀ k : Fin (m + 1), k < i →
      ((6 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ) : ℕ∞) ≤
        strongShiftDSeq (m + 1) (Finset.univ.sup req) k := fun k hki ↦ by
    have := thirtytwo_mul_n_strongShiftDSeq_le (baseD := Finset.univ.sup req) hki
    exact_mod_cast (by nlinarith : 6 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤
      strongShiftDSeq (m + 1) (Finset.univ.sup req) k)
  rcases lt_trichotomy j t with hjt | rfl | htj
  · exact (h6 t hti).trans ((hinv.prev_rounds t hti x hx_zero).1.cross y hy_zero g hgx hg_ne
      j hjt p₀ hp₀ q₀ hq₀)
  · exact (h6 j hji).trans ((hinv.prev_rounds j hji x hx_zero).2.1 y hy_zero g hgx hg_ne
      p₀ hp₀ q₀ hq₀)
  · have hfg_neg : freeShift (-g) y = x := by rw [← hgx, freeShift_neg_add]
    have hinv_sym := (hinv.prev_rounds j hji y hy_zero).1.cross x hx_zero (-g)
      hfg_neg (neg_ne_zero.mpr hg_ne) t htj q₀ hq₀ p₀ hp₀
    rw [setLInfDist_shiftRect_symm p₀ q₀ g] at hinv_sym; exact (h6 j hji).trans hinv_sym

private lemma buildStep_rp_spec (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hinv : strongShiftInv req reg Xp prev i h samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx_zero : ∀ r, (reg x).lower r = 0)
    {p : GenIntRect (m + 1)}
    (hp : p ∈ (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req) i
    let q := buildStepRp req hreq i (reg x) p
    q.toSet ⊆ (reg x).toSet ∧ (∀ u ∈ q.toSet, ∃ v ∈ p.toSet, intLInfDist u v ≤ 2 * d) ∧
    (∀ k : Fin (m + 1), k ≠ i →
      q.lower k = max ((reg x).lower k) (p.lower k - 2 * (d : ℤ)) ∧
      q.upper k = min ((reg x).upper k) (p.upper k + 2 * (d : ℤ))) ∧
    req i ≤ q.sideCard i ∧ q.sideCard i ≤ d ∧
    (∀ k : Fin (m + 1), k ≠ i → q.sideCard k ≤ p.sideCard k + 4 * d) ∧
    (d : ℕ∞) ≤ setLInfDist q.toSet p.toSet := by
  have hdi_le_d0 : strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤
      strongShiftDSeq (m + 1) (Finset.univ.sup req) ⟨0, by omega⟩ :=
    strongShiftDSeq_anti (Fin.zero_le i)
  have h256 :=
    twofiveSix_mul_d0_le_strongShiftD1 (n := m + 1) (baseD := Finset.univ.sup req) (by omega)
  have hreg_ge : strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) ≤
      (reg x).sideCard i := by rcases hreg.1 x i with h1 | h2 <;> omega
  obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
  have hpp := (hinv.prev_rounds t (Finset.mem_filter.mp ht).2 x hx_zero).1
  exact buildStepRp_spec req hreq i (reg x) p (hpp.subset p hpt).1 (hpp.side p hpt i).2 (by omega)

private lemma buildStep_not_nearby_dist (hreg : RegSideShift req reg)
    {x y : addFreePart Bool (Fin (m + 1) → ℤ)}
    (hx0 : ∀ r, (reg x).lower r = 0) (hy0 : ∀ r, (reg y).lower r = 0)
    {g : Fin (m + 1) → ℤ} (hgx : freeShift g x = y) (hg_ne : g ≠ 0)
    (hg_not : g ∉ buildStepNearby req (by omega) reg x)
    {P Q : GenIntRect (m + 1)} (hP : P.toSet ⊆ (reg x).toSet) (hQ : Q.toSet ⊆ (reg y).toSet) :
    ((strongShiftDSeq (m + 1) (Finset.univ.sup req) 0 + 1 : ℕ) : ℕ∞) ≤
      setLInfDist P.toSet (shiftRect g Q).toSet := by
  let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
  have hg_gt : D₁ + strongShiftDSeq (m + 1) (Finset.univ.sup req) 0 < intVecSupNorm g := by
    by_contra hle; push Not at hle
    exact hg_not (mem_buildStepNearby.mpr ⟨mem_supBallFinset_iff.mpr hle, hg_ne, hgx ▸ hy0⟩)
  exact setLInfDist_shiftRect_ge_of_intVecSupNorm_gt hx0 hy0
    (sideCard_le_D1_add_one hreg.1 x) (sideCard_le_D1_add_one hreg.1 y) hP hQ hg_gt

private lemma buildStepSubcells_card_le_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hinv : strongShiftInv req reg Xp prev i h samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx_zero : ∀ r, (reg x).lower r = 0) :
    let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
    let Rspecial := Qprev.image (buildStepRp req hreq i (reg x))
    let nearby := buildStepNearby req (by omega) reg x
    let nearPrev := buildStepNearPrev req reg i prev x
    let subRes := buildStepSubcells req i (reg x) (Rspecial.image (GenIntRect.dropCoord i))
      nearby nearPrev
    (i.val = 0 → Qprev = ∅ ∧ Rspecial = ∅ ∧ subRes.2.2.card ≤ strongShiftNSeq (m + 1) 0) ∧
    (0 < i.val → Qprev.card ≤ strongShiftNSeq (m + 1) (i.val - 1) ∧
      Rspecial.card ≤ strongShiftNSeq (m + 1) (i.val - 1) ∧
      subRes.2.2.card + 2 * strongShiftNSeq (m + 1) (i.val - 1) + 1 ≤
        strongShiftNSeq (m + 1) i.val) := by
  classical
  intro Qprev Rspecial nearby nearPrev subRes
  let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  obtain ⟨hc1, _, _, _, hPkeep, _, _, h𝒮_card⟩ := buildStepSubcells_spec req i (reg x)
    (Rspecial.image (GenIntRect.dropCoord i)) nearby nearPrev
  have hflt : subRes.2.1 ⊆ subRes.1 := fun U hU ↦ (hPkeep U |>.mp hU).1
  refine ⟨fun hi0 ↦ ?_, fun hi_pos ↦ ?_⟩
  · have hQ0 : Qprev = ∅ := by
      ext q; simp only [Qprev, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro t ht; have : t.val < i.val := ht; omega
    have hR0 : Rspecial = ∅ := by simp [Rspecial, hQ0]
    have hnp0 : ∀ g, nearPrev g = ∅ := fun g ↦ by
      ext q; simp only [nearPrev, mem_buildStepNearPrev, Finset.notMem_empty, iff_false]
      rintro ⟨_, j, hj, _⟩; have : j.val < i.val := hj; omega
    have hanc0 : ((Rspecial.image (GenIntRect.dropCoord i)) ∪ nearby.biUnion fun g ↦
        (nearPrev g).image fun q ↦ fattenDropRect i (3 * d i) (shiftRect g q)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.union_eq_empty]; refine ⟨by simp [hR0], ?_⟩
      ext q; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.notMem_empty, iff_false,
        not_exists, not_and]; intro g _ q' hq'; rw [hnp0 g] at hq'; simp at hq'
    rw [hanc0] at hc1
    have hc2 : subRes.2.1.card ≤ 1 := (Finset.card_le_card hflt).trans (hc1.trans (by simp))
    refine ⟨hQ0, hR0, h𝒮_card.trans ?_⟩
    rw [strongShiftNSeq_zero, Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_right _ hc2).trans (by simp)
  · have hQ := (qprev_facts_of_inv hreq hinv hx_zero).1 hi_pos
    have hRspec : Rspecial.card ≤ strongShiftNSeq (m + 1) (i.val - 1) :=
      Finset.card_image_le.trans hQ
    have hnear_card := card_buildStepNearby_le req hreq reg hreg.1 hreg.2 x
    have hnp_card : ∀ g ∈ nearby, (nearPrev g).card ≤ strongShiftNSeq (m + 1) (i.val - 1) :=
      fun g hg ↦ by
        have hQy := (qprev_facts_of_inv hreq hinv (mem_buildStepNearby.mp hg).2.2).1 hi_pos
        refine (Finset.card_le_card fun q hq ↦ ?_).trans hQy
        obtain ⟨_, j, hj, hqj⟩ := mem_buildStepNearPrev.mp hq
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hqj⟩
    have hanc_le : ((Rspecial.image (GenIntRect.dropCoord i)) ∪ nearby.biUnion fun g ↦
        (nearPrev g).image fun q ↦ fattenDropRect i (3 * d i) (shiftRect g q)).card ≤
        (6 ^ (m + 1) + 1) * strongShiftNSeq (m + 1) (i.val - 1) := by
      have h1u := Finset.card_union_le (Rspecial.image (GenIntRect.dropCoord i))
        (nearby.biUnion fun g ↦ (nearPrev g).image fun q ↦
          fattenDropRect i (3 * d i) (shiftRect g q))
      have h2s : (Rspecial.image (GenIntRect.dropCoord i)).card ≤
          strongShiftNSeq (m + 1) (i.val - 1) := Finset.card_image_le.trans hRspec
      have h3b : (nearby.biUnion fun g ↦ (nearPrev g).image fun q ↦
          fattenDropRect i (3 * d i) (shiftRect g q)).card ≤
          6 ^ (m + 1) * strongShiftNSeq (m + 1) (i.val - 1) := by
        calc _ ≤ ∑ g ∈ nearby, ((nearPrev g).image fun q ↦
              fattenDropRect i (3 * d i) (shiftRect g q)).card := Finset.card_biUnion_le
          _ ≤ ∑ g ∈ nearby, (nearPrev g).card :=
              Finset.sum_le_sum fun g _ ↦ Finset.card_image_le
          _ ≤ ∑ _g ∈ nearby, strongShiftNSeq (m + 1) (i.val - 1) := Finset.sum_le_sum hnp_card
          _ = nearby.card * strongShiftNSeq (m + 1) (i.val - 1) := by simp
          _ ≤ 6 ^ (m + 1) * strongShiftNSeq (m + 1) (i.val - 1) :=
              Nat.mul_le_mul_right _ hnear_card
      linarith
    have hc1' : subRes.1.card ≤
        (2 * (6 ^ (m + 1) + 1) * strongShiftNSeq (m + 1) (i.val - 1) + 1) ^ m :=
      hc1.trans (Nat.pow_le_pow_left
        ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hanc_le) 1).trans_eq (by ring)) m)
    have hS_le : subRes.2.2.card ≤ strongShiftSubdiv (m + 1) ^ m *
        (2 * (6 ^ (m + 1) + 1) * strongShiftNSeq (m + 1) (i.val - 1) + 1) ^ m := by
      refine h𝒮_card.trans ?_; rw [mul_comm (strongShiftSubdiv (m + 1) ^ m)]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card hflt).trans hc1')
    have hN_eq : strongShiftNSeq (m + 1) i.val = strongShiftSubdiv (m + 1) ^ m *
        (2 * (6 ^ (m + 1) + 1) * strongShiftNSeq (m + 1) (i.val - 1) + 1) ^ m +
        2 * strongShiftNSeq (m + 1) (i.val - 1) + 1 := by
      have hi_eq : i.val = (i.val - 1) + 1 := by omega
      conv_lhs => rw [hi_eq, strongShiftNSeq_succ, Nat.add_sub_cancel]
    exact ⟨hQ, hRspec, by omega⟩

private lemma buildStep_anc_bound_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hi : 0 < i.val)
    (hinv : strongShiftInv req reg Xp prev i h samePrev)
    (x : addFreePart Bool (Fin (m + 1) → ℤ)) (s : GenIntRect m) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
    let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
    let L := (D₁ + 1) / strongShiftSubdiv (m + 1) + 1 + 5 * d ⟨0, by omega⟩
    let nearby := buildStepNearby req (by omega) reg x
    let nearPrev := buildStepNearPrev req reg i prev x
    let anc := buildStepAnc (d i) i nearby nearPrev
    ∑ p ∈ anc s, ((p.2 - p.1 + 1).toNat / (3 * d i) + 2) ≤
      strongShiftAncBound (m + 1) * (L / (3 * d i) + 2) := by
  classical
  intro d D₁ L nearby nearPrev anc
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  have hcard_each : ∀ g ∈ nearby, ((nearPrev g).filter fun q ↦
      s.toSet ⊆ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet).card ≤
      (m + 1) * 2 ^ (m + 1) := fun g hg ↦ by
    have hy_zero := (mem_buildStepNearby.mp hg).2.2; let y := freeShift g x
    let pkg_y : Fin (m + 1) → Finset (GenIntRect (m + 1)) := fun k ↦ prev k y
    let Rnew_y : Fin (m + 1) → Finset (GenIntRect (m + 1)) := fun k ↦
      if hk : k < i then (hinv.prev_rounds k hk y hy_zero).2.2.choose else ∅
    let ch_y : Fin (m + 1) → GenIntRect (m + 1) → GenIntRect (m + 1) := fun k ↦
      if hk : k < i then (hinv.prev_rounds k hk y hy_zero).2.2.choose_spec.choose else id
    have hhit := card_ancestor_hit_le hb i hi pkg_y Rnew_y ch_y
      (fun k hk ↦ by simpa [Rnew_y, ch_y, hk] using
        (hinv.prev_rounds k hk y hy_zero).2.2.choose_spec.choose_spec.mem)
      (fun k hk ↦ by simpa [Rnew_y, hk] using
        (hinv.prev_rounds k hk y hy_zero).2.2.choose_spec.choose_spec.rnew_sep)
      (fun k hk ↦ by simpa [ch_y, hk] using
        (hinv.prev_rounds k hk y hy_zero).2.2.choose_spec.choose_spec.ch_near) g s.lower
    have hsub : (nearPrev g).filter (fun q ↦
        s.toSet ⊆ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet) ⊆
        ((Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion pkg_y).filter
          (fun q ↦ s.lower ∈ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet) := fun q hq ↦ by
      obtain ⟨hq_np, hqs⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, j, hj, hqj⟩ := mem_buildStepNearPrev.mp hq_np
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hqj⟩, hqs s.lower_mem_toSet⟩
    exact (Finset.card_le_card hsub).trans hhit
  have hanc_card : (anc s).card ≤ strongShiftAncBound (m + 1) := by
    have h1 : (anc s).card ≤ ∑ g ∈ nearby, ((nearPrev g).filter fun q ↦
        s.toSet ⊆ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ ↦ Finset.card_image_le)
    have h2 : _ ≤ nearby.card * ((m + 1) * 2 ^ (m + 1)) :=
      (Finset.sum_le_sum hcard_each).trans (by simp [Nat.mul_comm])
    have h4 : 6 ^ (m + 1) * ((m + 1) * 2 ^ (m + 1)) = 12 ^ (m + 1) * (m + 1) := by
      rw [show (12 : ℕ) = 6 * 2 by decide, mul_pow]; ring
    exact h1.trans (h2.trans ((Nat.mul_le_mul_right _
      (card_buildStepNearby_le req hreq reg hreg.1 hreg.2 x)).trans_eq h4))
  have hterm_le : ∀ p ∈ anc s, (p.2 - p.1 + 1).toNat / (3 * d i) + 2 ≤ L / (3 * d i) + 2 := by
    intro p hp; obtain ⟨g, hg, q, hq, _, rfl⟩ := mem_buildStepAnc.mp hp
    obtain ⟨_, j, hj, hqj⟩ := mem_buildStepNearPrev.mp hq
    have hq_side :=
      ((hinv.prev_rounds j hj (freeShift g x) (mem_buildStepNearby.mp hg).2.2).1.side q hqj i).1
    have hsum_lt : 4 * ∑ s ∈ Finset.Ioc (0 : Fin (m + 1)) j, d s < d ⟨0, by omega⟩ := by
      simpa only [show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl] using
        four_mul_sum_Ioc_strongShiftDSeq_lt (by omega : 1 ≤ m + 1) hb j
    have hdi_le_d0 : d i ≤ d ⟨0, by omega⟩ := strongShiftDSeq_anti (Fin.le_def.mpr (Nat.zero_le _))
    have hlen_eq : ((g i + q.upper i + 2 * (d i : ℤ)) -
        (g i + q.lower i - 2 * (d i : ℤ)) + 1).toNat = q.sideCard i + 4 * d i := by
      have := q.natCast_sideCard i; omega
    have hlen_le : q.sideCard i + 4 * d i ≤ L := by
      dsimp only [L, D₁, d] at hq_side hsum_lt hdi_le_d0 ⊢; omega
    rw [hlen_eq]; exact Nat.add_le_add_right (Nat.div_le_div_right hlen_le) 2
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hanc_card

private lemma buildStep_core_valid (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hXp_sub : ∀ h, Xp h ⊆ {x | ∀ r, (reg x).lower r = 0})
    (h₀ : Fin H) (hinv : strongShiftInv req reg Xp prev i h₀.val samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : x ∈ Xp h₀) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
    let B := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) / (3 * d i)
    let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
    let Rspecial := Qprev.image (buildStepRp req hreq i (reg x))
    let nearby := buildStepNearby req (by omega) reg x
    let nearPrev := buildStepNearPrev req reg i prev x
    let nearSame := buildStepNearSame req reg Xp h₀.val samePrev x
    let 𝒮 := (buildStepSubcells req i (reg x) (Rspecial.image (GenIntRect.dropCoord i))
      nearby nearPrev).2.2
    let J := buildStepJ (d i) (reg x) Rspecial nearby nearSame i
    let anc := buildStepAnc (d i) i nearby nearPrev
    (3 * d i * B ≤ (reg x).sideCard i) ∧
    (∀ s ∈ 𝒮, s.toSet ⊆ ((reg x).dropCoord i).toSet) ∧
    (∀ p ∈ J, p.2 - p.1 ≤ (d i : ℤ)) ∧
    (∀ s ∈ 𝒮, 2 * J.card + 𝒮.card +
      ∑ p ∈ anc s, ((p.2 - p.1 + 1).toNat / (3 * d i) + 2) ≤ B) := by
  classical
  intro d B Qprev Rspecial nearby nearPrev nearSame 𝒮 J anc
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  have hx_zero : ∀ r, (reg x).lower r = 0 := hXp_sub h₀ hx
  have hreg_ge : ∀ r, strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) ≤
      (reg x).sideCard r := fun r ↦ by rcases hreg.1 x r with h1 | h2 <;> omega
  have h1 : 3 * d i * B ≤ (reg x).sideCard i := (Nat.mul_div_le _ _).trans (hreg_ge i)
  obtain ⟨_, hunion, _, _, hPkeep, _, h𝒮_sub, _⟩ := buildStepSubcells_spec req i (reg x)
    (Rspecial.image (GenIntRect.dropCoord i)) nearby nearPrev
  have h2 : ∀ s ∈ 𝒮, s.toSet ⊆ ((reg x).dropCoord i).toSet := fun s hs ↦ by
    obtain ⟨U, hU, hsU, _⟩ := h𝒮_sub s hs
    exact hsU.trans (hunion ▸ Set.subset_biUnion_of_mem (hPkeep U |>.mp hU).1)
  have h3 : ∀ p ∈ J, p.2 - p.1 ≤ (d i : ℤ) := fun p hp ↦ by
    rcases mem_buildStepJ.mp hp with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨g, _, q, hq, rfl⟩
    · dsimp only; omega
    · dsimp only; omega
    · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hq
      have hsc := (buildStepRp req hreq i (reg x) p₀).natCast_sideCard i
      have hle := (buildStep_rp_spec hreq hreg hinv hx_zero hp₀).2.2.2.2.1; dsimp only [d]; omega
    · obtain ⟨_, ⟨h₂, hh₂, hy⟩, hq_mem⟩ := mem_buildStepNearSame.mp hq
      have hq_sc := ((hinv.cur_round h₂ hh₂ (freeShift g x) hy).1.subset q hq_mem).2.2
      have hsc := q.natCast_sideCard i; dsimp only [d]; omega
  have hnear_card := card_buildStepNearby_le req hreq reg hreg.1 hreg.2 x
  have hnearSame_card : ∀ g ∈ nearby, (nearSame g).card ≤ strongShiftNSeq (m + 1) i.val := by
    intro g hg
    by_cases hcond : ∃ j : Fin H, j.val < h₀.val ∧ freeShift g x ∈ Xp j
    · obtain ⟨j, hj, hy⟩ := hcond
      have heq : nearSame g = samePrev (freeShift g x) := by
        ext q; simp only [nearSame, mem_buildStepNearSame]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hg, ⟨j, hj, hy⟩, h⟩⟩
      rw [heq]; exact (Finset.card_le_card Finset.subset_union_left).trans
        (hinv.cur_round j hj (freeShift g x) hy).1.card
    · have heq : nearSame g = ∅ := by
        ext q; simp only [nearSame, mem_buildStepNearSame, Finset.notMem_empty, iff_false]
        intro h; exact hcond h.2.1
      rw [heq]; simp
  obtain ⟨hsub0, hsubpos⟩ := buildStepSubcells_card_le_of_inv hreq hreg hinv hx_zero
  have hmJ : J.card ≤ (6 ^ (m + 1) + 1) * strongShiftNSeq (m + 1) i.val + 2 := by
    have hcb := card_buildStepJ_le (d i) (reg x) Rspecial nearby nearSame i
    have hsum_ns : ∑ g ∈ nearby, (nearSame g).card ≤
        6 ^ (m + 1) * strongShiftNSeq (m + 1) i.val := by
      calc _ ≤ ∑ _g ∈ nearby, strongShiftNSeq (m + 1) i.val := Finset.sum_le_sum hnearSame_card
        _ = nearby.card * strongShiftNSeq (m + 1) i.val := by simp
        _ ≤ 6 ^ (m + 1) * strongShiftNSeq (m + 1) i.val := Nat.mul_le_mul_right _ hnear_card
    have hRspec_le : Rspecial.card ≤ strongShiftNSeq (m + 1) i.val := by
      by_cases hi0 : i.val = 0
      · have hR0 := (hsub0 hi0).2.1; change Rspecial = ∅ at hR0; rw [hR0]; simp
      · exact (hsubpos (Nat.pos_of_ne_zero hi0)).2.1.trans
          (strongShiftNSeq_mono (m + 1) (Nat.sub_le _ _))
    change J.card ≤ _ at hcb; linarith
  have hsCard : 𝒮.card ≤ strongShiftNSeq (m + 1) i.val := by
    by_cases hi0 : i.val = 0
    · rw [hi0]; exact (hsub0 hi0).2.2
    · have hS := (hsubpos (Nat.pos_of_ne_zero hi0)).2.2
      dsimp only [𝒮, Rspecial, Qprev, nearby, nearPrev] at hS ⊢; omega
  refine ⟨h1, h2, h3, fun s _ ↦ ?_⟩
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hanc0 : anc s = ∅ := by
      ext p; simp only [anc, mem_buildStepAnc, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro _ _ q hq _ _; obtain ⟨_, j, hj, _⟩ := mem_buildStepNearPrev.mp hq
      exact Nat.not_lt_zero j.val (hi0 ▸ hj)
    rw [hanc0, Finset.sum_empty, add_zero]; rw [hi0] at hmJ hsCard
    dsimp only [B, d]; rw [hi_eq]; exact strongShift_block_budget_zero (by omega) hb hmJ hsCard
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hanc_sum := buildStep_anc_bound_of_inv hreq hreg hi_pos hinv x s
    have hbud := strongShift_block_budget_pos (n := m + 1) (baseD := Finset.univ.sup req)
      (by omega) hb i hmJ hsCard
    dsimp only [d, B] at hanc_sum hbud ⊢; exact (Nat.add_le_add_left hanc_sum _).trans hbud

private lemma buildStep_new_avoid_fatten (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hXp_sub : ∀ h, Xp h ⊆ {x | ∀ r, (reg x).lower r = 0})
    (h₀ : Fin H) (hinv : strongShiftInv req reg Xp prev i h₀.val samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : x ∈ Xp h₀) {P : GenIntRect (m + 1)}
    (hP : P ∈ (buildStepCore req hreq i (reg x)
      ((Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x))
      (buildStepNearby req (by omega) reg x) (buildStepNearPrev req reg i prev x)
      (buildStepNearSame req reg Xp h₀.val samePrev x)).2.1)
    {g : Fin (m + 1) → ℤ} (hg : g ∈ buildStepNearby req (by omega) reg x)
    {q : GenIntRect (m + 1)} (hq : q ∈ buildStepNearPrev req reg i prev x g)
    {u w : Fin (m + 1) → ℤ} (hu : u ∈ P.toSet)
    (hw : ∃ v ∈ (shiftRect g q).toSet,
      intLInfDist w v ≤ 2 * strongShiftDSeq (m + 1) (Finset.univ.sup req) i) :
    strongShiftDSeq (m + 1) (Finset.univ.sup req) i ≤ intLInfDist u w := by
  let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
  let nearby := buildStepNearby req (by omega) reg x
  let nearPrev := buildStepNearPrev req reg i prev x
  obtain ⟨hv1, hv2, hv3, hv4⟩ := buildStep_core_valid hreq hreg hXp_sub h₀ hinv hx
  obtain ⟨_, _, hc_card, _, hc_img, _, _, hc_anc⟩ := buildStepCore_spec req hreq i (reg x) Qprev
    nearby nearPrev (buildStepNearSame req reg Xp h₀.val samePrev x) hv1 hv2 hv3 hv4
  obtain ⟨_, _, _, halignN, hPkeep, _, h𝒮_sub, _⟩ := buildStepSubcells_spec req i (reg x)
    ((Qprev.image (buildStepRp req hreq i (reg x))).image (GenIntRect.dropCoord i))
    nearby nearPrev
  have hs_mem : P.dropCoord i ∈ (buildStepSubcells req i (reg x)
      ((Qprev.image (buildStepRp req hreq i (reg x))).image (GenIntRect.dropCoord i))
      nearby nearPrev).2.2 := by rw [← hc_img]; exact Finset.mem_image_of_mem _ hP
  obtain ⟨U, hU, hsU, _⟩ := h𝒮_sub (P.dropCoord i) hs_mem
  have hU1 := (hPkeep U |>.mp hU).1; obtain ⟨v, hv, hwv⟩ := hw
  rcases halignN U hU1 g hg q hq with hU_sub | hU_disj
  · have hinj : Set.InjOn (GenIntRect.dropCoord i) ((buildStepCore req hreq i (reg x) Qprev
        nearby nearPrev (buildStepNearSame req reg Xp h₀.val samePrev x)).2.1 :
          Set (GenIntRect (m + 1))) := Finset.card_image_iff.mp (hc_img.symm ▸ hc_card.symm)
    obtain ⟨q₀, hq₀, hq₀_eq, hq₀_anc⟩ := hc_anc ⟨P.dropCoord i, hs_mem⟩
    have hq₀P : q₀ = P := hinj hq₀ hP hq₀_eq; subst hq₀P
    have hanc_mem : (g i + q.lower i - 2 * (d i : ℤ), g i + q.upper i + 2 * (d i : ℤ)) ∈
        buildStepAnc (d i) i nearby nearPrev (q₀.dropCoord i) :=
      mem_buildStepAnc.mpr ⟨g, hg, q, hq, hsU.trans hU_sub, rfl⟩
    have hwi : w i ∈ Set.Icc (g i + q.lower i - 2 * (d i : ℤ))
        (g i + q.upper i + 2 * (d i : ℤ)) := by
      have hvi := hv i; simp only [shiftRect_lower, shiftRect_upper] at hvi
      have hwvi : (w i - v i).natAbs ≤ 2 * d i := (natAbs_le_intLInfNorm (w - v) i).trans hwv
      simp only [Set.mem_Icc]; omega
    exact (hq₀_anc _ hanc_mem u hu (w i) hwi).trans (natAbs_le_intLInfNorm (u - w) i)
  · have hnot : dropCoord i u ∉ (fattenDropRect i (3 * d i) (shiftRect g q)).toSet :=
      Set.disjoint_left.mp (hU_disj.mono_left hsU) fun r ↦ hu (i.succAbove r)
    rw [mem_fattenDropRect_iff] at hnot; push Not at hnot; obtain ⟨r, hr⟩ := hnot
    simp only [shiftRect_lower, shiftRect_upper] at hr
    have hvr := hv (i.succAbove r); simp only [shiftRect_lower, shiftRect_upper] at hvr
    have hwvr : (w (i.succAbove r) - v (i.succAbove r)).natAbs ≤ 2 * d i :=
      (natAbs_le_intLInfNorm (w - v) (i.succAbove r)).trans hwv
    have hdrop_eq : dropCoord i u r = u (i.succAbove r) := rfl
    have hsep_w : d i ≤ (u (i.succAbove r) - w (i.succAbove r)).natAbs := by
      by_cases hle : q.lower (i.succAbove r) + g (i.succAbove r) - (3 * d i : ℤ) ≤
          u (i.succAbove r)
      · have hgt := hr hle; rw [hdrop_eq] at hgt; omega
      · push Not at hle; omega
    exact hsep_w.trans (natAbs_le_intLInfNorm (u - w) (i.succAbove r))

private lemma buildStep_pointProps_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hXp_sub : ∀ h, Xp h ⊆ {x | ∀ r, (reg x).lower r = 0})
    (h₀ : Fin H) (hinv : strongShiftInv req reg Xp prev i h₀.val samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : x ∈ Xp h₀) :
    strongShiftPointProps req reg prev i x
      (buildStep req hreq reg Xp i h₀.val prev samePrev x) := by
  classical
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
  let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
  let Rspecial := Qprev.image (buildStepRp req hreq i (reg x))
  let nearby := buildStepNearby req (by omega) reg x
  let nearPrev := buildStepNearPrev req reg i prev x
  let nearSame := buildStepNearSame req reg Xp h₀.val samePrev x
  let subRes := buildStepSubcells req i (reg x) (Rspecial.image (GenIntRect.dropCoord i))
    nearby nearPrev
  have hx_zero : ∀ r, (reg x).lower r = 0 := hXp_sub h₀ hx
  have hreg_ge : ∀ r, D₁ ≤ (reg x).sideCard r := fun r ↦ by rcases hreg.1 x r with h1 | h2 <;> omega
  have hreg_le : ∀ r, (reg x).sideCard r ≤ D₁ + 1 := sideCard_le_D1_add_one hreg.1 x
  obtain ⟨hv1, hv2, hv3, hv4⟩ := buildStep_core_valid hreq hreg hXp_sub h₀ hinv hx
  obtain ⟨hc_un, _, hc_card, hc_sub, hc_img, hc_sep, hc_J, _⟩ :=
    buildStepCore_spec req hreq i (reg x) Qprev nearby nearPrev nearSame hv1 hv2 hv3 hv4
  let core := buildStepCore req hreq i (reg x) Qprev nearby nearPrev nearSame
  change strongShiftPointProps req reg prev i x core.1
  obtain ⟨_, hunion, halignS, _, hPkeep, hPkeep_cov, h𝒮_sub, _⟩ :=
    buildStepSubcells_spec req i (reg x) (Rspecial.image (GenIntRect.dropCoord i)) nearby nearPrev
  have hQprev_sep := (qprev_facts_of_inv hreq hinv hx_zero).2
  have hreq_d : req i ≤ d i :=
    (Finset.le_sup (Finset.mem_univ i)).trans (baseD_lt_strongShiftDSeq (by omega) hb i).le
  have hRnew_Rspec : ∀ q₁ ∈ core.2.1, ∀ q₂ ∈ Rspecial,
      (d i : ℕ∞) ≤ setLInfDist q₁.toSet q₂.toSet := fun q₁ hq₁ q₂ hq₂ ↦ by
    rw [le_setLInfDist_iff]; intro u hu v hv
    have hJmem : (q₂.lower i, q₂.upper i) ∈
        buildStepJ (d i) (reg x) Rspecial nearby nearSame i :=
      mem_buildStepJ.mpr (Or.inr (Or.inr (Or.inl ⟨q₂, hq₂, rfl⟩)))
    exact (hc_J q₁ hq₁ _ hJmem u hu (v i) (hv i)).trans (natAbs_le_intLInfNorm (u - v) i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hdrop : dropCoord i z ∈ ((reg x).dropCoord i).toSet := fun j ↦ hz (i.succAbove j)
    rw [← hunion] at hdrop; obtain ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp hdrop
    by_cases hkeep : ∀ T ∈ Rspecial.image (GenIntRect.dropCoord i), Disjoint U.toSet T.toSet
    · obtain ⟨s, hs, hys⟩ := hPkeep_cov U ((hPkeep U).mpr ⟨hU, hkeep⟩) (dropCoord i z) hyU
      obtain ⟨P, hP, hPs⟩ := Finset.mem_image.mp (hc_img.symm ▸ hs)
      exact ⟨P, hc_un ▸ Finset.mem_union_left _ hP, exists_shift_mem_of_dropCoord_mem (hPs ▸ hys)⟩
    · push Not at hkeep; obtain ⟨T, hT, hnd⟩ := hkeep
      rcases halignS U hU T hT with hUT | hdisj
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨P, hc_un ▸ Finset.mem_union_right _ hP, exists_shift_mem_of_dropCoord_mem (hUT hyU)⟩
      · exact (hnd hdisj).elim
  · intro P hP; rw [hc_un] at hP
    rcases Finset.mem_union.mp hP with hnew | hspec
    · have hc := hc_sub P hnew; exact ⟨hc.1, hc.2 ▸ le_rfl, hc.2 ▸ hreq_d⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hspec
      have hs := buildStep_rp_spec hreq hreg hinv hx_zero hp; exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  · intro P₁ hP₁ P₂ hP₂ hne; rw [hc_un] at hP₁ hP₂
    rcases Finset.mem_union.mp hP₁ with h1 | h1 <;> rcases Finset.mem_union.mp hP₂ with h2 | h2
    · rw [le_setLInfDist_iff]; intro u hu v hv
      exact (hc_sep P₁ h1 P₂ h2 hne u hu v hv).trans (natAbs_le_intLInfNorm (u - v) i)
    · exact hRnew_Rspec P₁ h1 P₂ h2
    · rw [setLInfDist_symm]; exact hRnew_Rspec P₂ h2 P₁ h1
    · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp h2
      rw [le_setLInfDist_iff]; intro u hu v hv
      obtain ⟨y₁, hy₁, hd1⟩ := (buildStep_rp_spec hreq hreg hinv hx_zero hp₁).2.1 u hu
      obtain ⟨y₂, hy₂, hd2⟩ := (buildStep_rp_spec hreq hreg hinv hx_zero hp₂).2.1 v hv
      have h6 := le_setLInfDist_iff.mp
        (hQprev_sep p₁ hp₁ p₂ hp₂ (fun h ↦ hne (congrArg _ h))) y₁ hy₁ y₂ hy₂
      have t1 := intLInfDist_triangle y₁ u y₂; rw [intLInfDist_comm y₁ u] at t1
      have t2 := intLInfDist_triangle u v y₂; omega
  · intro P₁ hP₁ P₂ hP₂; rw [hc_un] at hP₂
    rcases Finset.mem_union.mp hP₂ with hnew | hspec
    · have hs_mem : P₂.dropCoord i ∈ subRes.2.2 := by
        rw [← hc_img]; exact Finset.mem_image_of_mem _ hnew
      obtain ⟨U, hU, hsU, _⟩ := h𝒮_sub (P₂.dropCoord i) hs_mem
      have hdisj_U := (hPkeep U |>.mp hU).2 ((buildStepRp req hreq i (reg x) P₁).dropCoord i)
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hP₁))
      have h2d := le_setLInfDist_of_disjoint_dropCoord i (hc_sub P₂ hnew).1
        (buildStep_rp_spec hreq hreg hinv hx_zero hP₁).2.2.1 (hdisj_U.mono_left hsU)
      exact (Nat.cast_le.mpr (by omega : d i ≤ 2 * d i)).trans h2d
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hspec
      by_cases hpP : p = P₁
      · subst hpP; exact (buildStep_rp_spec hreq hreg hinv hx_zero hp).2.2.2.2.2.2
      · rw [le_setLInfDist_iff]; intro u hu v hv
        obtain ⟨y, hy, hd1⟩ := (buildStep_rp_spec hreq hreg hinv hx_zero hp).2.1 u hu
        have h6 := le_setLInfDist_iff.mp (hQprev_sep p hp P₁ hP₁ hpP) y hy v hv
        have t1 := intLInfDist_triangle y u v; rw [intLInfDist_comm y u] at t1; omega
  · intro P hP r
    have hwide : P.sideCard r ≤ (D₁ + 1) / strongShiftSubdiv (m + 1) + 1 +
        4 * ∑ s ∈ Finset.Ioc 0 i, d s := by
      have hd_div : d i ≤ (D₁ + 1) / strongShiftSubdiv (m + 1) + 1 :=
        (strongShiftDSeq_anti (Fin.zero_le i)).trans (d0_le_div_subdiv_add_one (by omega))
      rw [hc_un] at hP; rcases Finset.mem_union.mp hP with hnew | hspec
      · by_cases hri : r = i
        · subst hri; exact (hc_sub P hnew).2 ▸ hreq_d.trans (hd_div.trans (Nat.le_add_right _ _))
        · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hri
          have hs_mem : P.dropCoord i ∈ subRes.2.2 := by
            rw [← hc_img]; exact Finset.mem_image_of_mem _ hnew
          obtain ⟨_, _, _, hs_side⟩ := h𝒮_sub (P.dropCoord i) hs_mem
          have h1 := hs_side r'; rw [GenIntRect.sideCard_dropCoord, hr'] at h1
          exact (h1.trans (Nat.add_le_add_right (Nat.div_le_div_right (hreg_le r)) 1)).trans
            (Nat.le_add_right _ _)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hspec
        by_cases hri : r = i
        · subst hri; exact (buildStep_rp_spec hreq hreg hinv hx_zero hp).2.2.2.2.1.trans
            (hd_div.trans (Nat.le_add_right _ _))
        · obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
          have hti := (Finset.mem_filter.mp ht).2
          have hp_side := ((hinv.prev_rounds t hti x hx_zero).1.side p hpt r).1
          have hRp_side := (buildStep_rp_spec hreq hreg hinv hx_zero hp).2.2.2.2.2.1 r hri
          have hsub_ioc : insert i (Finset.Ioc 0 t) ⊆ Finset.Ioc 0 i := fun s hs ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Fin.zero_le t) hti, le_rfl⟩
            · exact Finset.mem_Ioc.mpr
                ⟨(Finset.mem_Ioc.mp hs').1, (Finset.mem_Ioc.mp hs').2.trans hti.le⟩
          have hi_not : i ∉ Finset.Ioc 0 t := fun h ↦
            absurd ((Finset.mem_Ioc.mp h).2.trans_lt hti) (lt_irrefl _)
          have hsum_add : ∑ s ∈ Finset.Ioc 0 t, d s + d i ≤ ∑ s ∈ Finset.Ioc 0 i, d s := by
            rw [add_comm, ← Finset.sum_insert hi_not]; exact Finset.sum_le_sum_of_subset hsub_ioc
          dsimp only [D₁, d] at hp_side hRp_side hsum_add ⊢; omega
    exact ⟨hwide, strongShift_widening_half (by omega) hb i (hreg_ge r) hwide⟩
  · have hsub_un : core.1 ∪ Qprev ⊆ core.2.1 ∪ Rspecial ∪ Qprev := by rw [hc_un]
    refine (Finset.card_le_card hsub_un).trans ?_
    obtain ⟨hsub0, hsubpos⟩ := buildStepSubcells_card_le_of_inv hreq hreg hinv hx_zero
    by_cases hi0 : i.val = 0
    · obtain ⟨hQ0, hR0, hS0⟩ := hsub0 hi0
      change Qprev = ∅ at hQ0; change Rspecial = ∅ at hR0
      rw [hQ0, hR0, Finset.union_empty, Finset.union_empty, hc_card, hi0]; exact hS0
    · obtain ⟨hQ, hRspec, _⟩ := hsubpos (Nat.pos_of_ne_zero hi0)
      have hcu := (Finset.card_union_le (core.2.1) Rspecial |> fun h ↦
        (Finset.card_union_le (core.2.1 ∪ Rspecial) Qprev).trans (Nat.add_le_add_right h _))
      rw [hc_card] at hcu
      dsimp only [Qprev, Rspecial, nearby, nearPrev] at hcu hQ hRspec ⊢
      change _ ≤ strongShiftNSeq (m + 1) i.val; omega
  · intro y hy_zero g hgz hg_ne j hj P hP Q hQ
    have hP_sub : P.toSet ⊆ (reg x).toSet := by
      rw [hc_un] at hP; rcases Finset.mem_union.mp hP with hnew | hspec
      · exact (hc_sub P hnew).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hspec
        exact (buildStep_rp_spec hreq hreg hinv hx_zero hp).1
    have hQ_sub : Q.toSet ⊆ (reg y).toSet := ((hinv.prev_rounds j hj y hy_zero).1.subset Q hQ).1
    by_cases hg_near : g ∈ nearby
    · rw [hc_un] at hP; rcases Finset.mem_union.mp hP with hnew | hspec
      · rw [le_setLInfDist_iff]; intro u hu w hw
        exact buildStep_new_avoid_fatten hreq hreg hXp_sub h₀ hinv hx hnew hg_near
          (mem_buildStepNearPrev.mpr ⟨hg_near, j, hj, hgz ▸ hQ⟩) hu ⟨w, hw, by simp⟩
      · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hspec
        obtain ⟨t, ht, hp₀t⟩ := Finset.mem_biUnion.mp hp₀
        have hp₀_Q := prev_cross_six_mul_le hinv hx_zero hy_zero hgz hg_ne
          (Finset.mem_filter.mp ht).2 hj hp₀t hQ
        rw [le_setLInfDist_iff]; intro u hu w hw
        obtain ⟨v, hv, huv⟩ := (buildStep_rp_spec hreq hreg hinv hx_zero hp₀).2.1 u hu
        have hvw := le_setLInfDist_iff.mp hp₀_Q v hv w hw
        have tri := intLInfDist_triangle v u w; rw [intLInfDist_comm v u] at tri; omega
    · exact (Nat.cast_le.mpr ((strongShiftDSeq_anti (Fin.zero_le i)).trans (Nat.le_succ _))).trans
        (buildStep_not_nearby_dist hreg hx_zero hy_zero hgz hg_ne hg_near hP_sub hQ_sub)

private lemma buildStep_lineageProps_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hXp_sub : ∀ h, Xp h ⊆ {x | ∀ r, (reg x).lower r = 0})
    (h₀ : Fin H) (hinv : strongShiftInv req reg Xp prev i h₀.val samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : x ∈ Xp h₀) :
    ∃ Rnew_x ch_x, strongShiftLineageProps req reg prev i x
      (buildStep req hreq reg Xp i h₀.val prev samePrev x) Rnew_x ch_x := by
  classical
  let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
  let nearby := buildStepNearby req (by omega) reg x
  let nearPrev := buildStepNearPrev req reg i prev x
  let nearSame := buildStepNearSame req reg Xp h₀.val samePrev x
  have hx_zero : ∀ r, (reg x).lower r = 0 := hXp_sub h₀ hx
  obtain ⟨hv1, hv2, hv3, hv4⟩ := buildStep_core_valid hreq hreg hXp_sub h₀ hinv hx
  obtain ⟨hc_un, hc_rp, _, hc_sub, _, hc_sep, _, _⟩ :=
    buildStepCore_spec req hreq i (reg x) Qprev nearby nearPrev nearSame hv1 hv2 hv3 hv4
  let core := buildStepCore req hreq i (reg x) Qprev nearby nearPrev nearSame
  refine ⟨core.2.1, core.2.2, ?_, hc_sep, ?_, ?_⟩
  · change core.1 ⊆ _; rw [hc_un, hc_rp]
  · intro p hp u hu; change u ∈ (core.2.2 p).toSet at hu; rw [hc_rp] at hu
    exact (buildStep_rp_spec hreq hreg hinv hx_zero hp).2.1 u hu
  · intro z hz_zero g hgz hg_ne p hp Q hQ r hr w ⟨u, hu, hwu⟩
    by_cases hi0 : i.val = 0
    · exfalso; obtain ⟨t, ht, _⟩ := Finset.mem_biUnion.mp hp
      have : t.val < i.val := (Finset.mem_filter.mp ht).2; omega
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      obtain ⟨t, ht, hpt⟩ := Finset.mem_biUnion.mp hp
      have hti := (Finset.mem_filter.mp ht).2
      have hQ_sub := (hc_sub Q hQ).1
      have hp_sub := ((hinv.prev_rounds t hti z hz_zero).1.subset p hpt).1
      have hfgz : freeShift (-g) x = z := by rw [← hgz, freeShift_neg_add]
      by_cases hng_near : -g ∈ nearby
      · have hp_np : p ∈ nearPrev (-g) := mem_buildStepNearPrev.mpr ⟨hng_near, t, hti, hfgz ▸ hpt⟩
        have hr_g : r - g ∈ Q.toSet := mem_shiftRect_iff.mp hr
        have hu_g : u - g ∈ (shiftRect (-g) p).toSet := mem_shiftRect_iff.mpr (by simpa)
        have hwu_g : intLInfDist (w - g) (u - g) ≤ 2 * d i := by
          rwa [show intLInfDist (w - g) (u - g) = intLInfDist w u by
            simp only [intLInfDist_def]; congr 1; ext k; simp [Pi.sub_apply]]
        have hsep := buildStep_new_avoid_fatten hreq hreg hXp_sub h₀ hinv hx hQ
          hng_near hp_np hr_g ⟨u - g, hu_g, hwu_g⟩
        rwa [show intLInfDist (r - g) (w - g) = intLInfDist r w by
          simp only [intLInfDist_def]; congr 1; ext k; simp [Pi.sub_apply]] at hsep
      · have hdist := buildStep_not_nearby_dist hreg hx_zero hz_zero hfgz
          (neg_ne_zero.mpr hg_ne) hng_near hQ_sub hp_sub
        rw [setLInfDist_shiftRect_symm p Q g] at hdist
        have hur : d 0 + 1 ≤ intLInfDist u r :=
          Nat.cast_le.mp (le_setLInfDist_iff.mp hdist u hu r hr)
        have h32 : 32 * d i ≤ d 0 := by
          rw [show (0 : Fin (m + 1)) = ⟨0, by omega⟩ from rfl]
          exact le_trans (by nlinarith : 32 * d i ≤ 32 * (m + 1) * d i)
            (thirtytwo_mul_n_strongShiftDSeq_le (Fin.mk_lt_mk.mpr hi_pos))
        have tri := intLInfDist_triangle u w r
        rw [intLInfDist_comm u w, intLInfDist_comm w r] at tri
        dsimp only [d] at hur hwu h32 ⊢; omega

private lemma buildStep_cross_same_round_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hXp_sub : ∀ h, Xp h ⊆ {x | ∀ r, (reg x).lower r = 0})
    (hXp_sep : ∀ h, ∀ x ∈ Xp h, ∀ y ∈ Xp h, x ≠ y → SameOrbit x y →
      ((3 * strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) : ℕ) : ℕ∞) ≤
        orbitDist x y)
    (h₀ : Fin H) (hinv : strongShiftInv req reg Xp prev i h₀.val samePrev)
    {x : addFreePart Bool (Fin (m + 1) → ℤ)} (hx : x ∈ Xp h₀)
    (hpt : strongShiftPointProps req reg prev i x
      (buildStep req hreq reg Xp i h₀.val prev samePrev x)) :
    ∀ h₂ : Fin H, h₂.val ≤ h₀.val → ∀ y ∈ Xp h₂, ∀ g, freeShift g x = y → g ≠ 0 →
      ∀ P ∈ buildStep req hreq reg Xp i h₀.val prev samePrev x,
      ∀ Q ∈ (if h₂ = h₀ then buildStep req hreq reg Xp i h₀.val prev samePrev y else samePrev y),
        (strongShiftDSeq (m + 1) (Finset.univ.sup req) i : ℕ∞) ≤
          setLInfDist P.toSet (shiftRect g Q).toSet := by
  classical
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq i) (Finset.le_sup (Finset.mem_univ i))
  let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
  let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
  have hdi_le_d0 : d i ≤ d ⟨0, by omega⟩ := strongShiftDSeq_anti (Fin.zero_le i)
  have h256 :=
    twofiveSix_mul_d0_le_strongShiftD1 (n := m + 1) (baseD := Finset.univ.sup req) (by omega)
  have hD₁_pos : 1 ≤ D₁ := one_le_strongShiftD1 (by omega) hb
  have hx_zero : ∀ r, (reg x).lower r = 0 := hXp_sub h₀ hx
  have hx_side : ∀ r, (reg x).sideCard r ≤ D₁ + 1 := sideCard_le_D1_add_one hreg.1 x
  intro h₂ hh₂ y hy g hgx hg_ne P hP Q hQ
  have hy_zero : ∀ r, (reg y).lower r = 0 := hXp_sub h₂ hy
  have hy_side : ∀ r, (reg y).sideCard r ≤ D₁ + 1 := sideCard_le_D1_add_one hreg.1 y
  have hP_sub : P.toSet ⊆ (reg x).toSet := (hpt.subset P hP).1
  rcases eq_or_lt_of_le hh₂ with heq | hlt
  · have hh_eq : h₂ = h₀ := Fin.ext heq; rw [ite_eq_left hh_eq] at hQ
    have hxy_ne : x ≠ y := fun h ↦ hg_ne (eq_zero_of_freeShift_eq (hgx.trans h.symm))
    have horb := hXp_sep h₀ x hx y (hh_eq ▸ hy) hxy_ne ⟨g, hgx⟩
    rw [← hgx, orbitDist_freeShift_eq, Nat.cast_le] at horb
    have hQ_sub : Q.toSet ⊆ (reg y).toSet := by
      have hv := buildStep_core_valid hreq hreg hXp_sub h₀ hinv (hh_eq ▸ hy)
      have hc := buildStepCore_spec req hreq i (reg y)
        ((Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t y))
        (buildStepNearby req (by omega) reg y) (buildStepNearPrev req reg i prev y)
        (buildStepNearSame req reg Xp h₀.val samePrev y) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      change Q ∈ (buildStepCore req hreq i (reg y) _ _ _ _).1 at hQ; rw [hc.1] at hQ
      rcases Finset.mem_union.mp hQ with hnew | hspec
      · exact (hc.2.2.2.1 Q hnew).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hspec
        exact (buildStep_rp_spec hreq hreg hinv hy_zero hp).1
    have hg_gt : D₁ + d i < intVecSupNorm g := by
      dsimp only [D₁, d] at horb hdi_le_d0 h256 hD₁_pos ⊢; omega
    exact (Nat.cast_le.mpr (Nat.le_succ (d i))).trans
      (setLInfDist_shiftRect_ge_of_intVecSupNorm_gt hx_zero hy_zero hx_side hy_side hP_sub hQ_sub
        hg_gt)
  · rw [ite_eq_right (Fin.ne_of_lt hlt)] at hQ
    have hQ_sub : Q.toSet ⊆ (reg y).toSet := ((hinv.cur_round h₂ hlt y hy).1.subset Q hQ).1
    let nearby := buildStepNearby req (by omega) reg x
    by_cases hg_near : g ∈ nearby
    · have hv := buildStep_core_valid hreq hreg hXp_sub h₀ hinv hx
      let Qprev := (Finset.univ.filter fun t : Fin (m + 1) ↦ t < i).biUnion (fun t ↦ prev t x)
      let nearPrev := buildStepNearPrev req reg i prev x
      let nearSame := buildStepNearSame req reg Xp h₀.val samePrev x
      have hc := buildStepCore_spec req hreq i (reg x) Qprev nearby nearPrev nearSame
        hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      change P ∈ (buildStepCore req hreq i (reg x) Qprev nearby nearPrev nearSame).1 at hP
      rw [hc.1] at hP; rcases Finset.mem_union.mp hP with hnew | hspec
      · have hQ_ns : Q ∈ nearSame g :=
          mem_buildStepNearSame.mpr ⟨hg_near, ⟨h₂, hlt, hgx ▸ hy⟩, hgx ▸ hQ⟩
        have hJ_mem : (g i + Q.lower i, g i + Q.upper i) ∈
            buildStepJ (d i) (reg x) (Qprev.image (buildStepRp req hreq i (reg x)))
              nearby nearSame i :=
          mem_buildStepJ.mpr (Or.inr (Or.inr (Or.inr ⟨g, hg_near, Q, hQ_ns, rfl⟩)))
        rw [le_setLInfDist_iff]; intro u hu w hw
        have hwi : w i ∈ Set.Icc (g i + Q.lower i) (g i + Q.upper i) := by
          have := hw i; simp only [shiftRect_lower, shiftRect_upper] at this
          simp only [Set.mem_Icc]; omega
        exact (hc.2.2.2.2.2.2.1 P hnew _ hJ_mem u hu (w i) hwi).trans
          (natAbs_le_intLInfNorm (u - w) i)
      · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hspec
        obtain ⟨t, ht, hp₀t⟩ := Finset.mem_biUnion.mp hp₀
        have hRp_near := (buildStep_rp_spec hreq hreg hinv hx_zero hp₀).2.1
        obtain ⟨Rnew_y, ch_y, hlin_y⟩ := (hinv.cur_round h₂ hlt y hy).2.2
        rcases Finset.mem_union.mp (hlin_y.mem hQ) with hQ_new | hQ_img
        · rw [le_setLInfDist_iff]; intro u hu w hw
          obtain ⟨v, hv_mem, huv⟩ := hRp_near u hu
          have hanc := hlin_y.anc_avoid x hx_zero g hgx hg_ne p₀ hp₀ Q hQ_new w hw u
            ⟨v, hv_mem, huv⟩
          rwa [intLInfDist_comm] at hanc
        · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hQ_img
          obtain ⟨j, hj, hq₀j⟩ := Finset.mem_biUnion.mp hq₀
          have hp₀_q₀ := prev_cross_six_mul_le hinv hx_zero hy_zero hgx hg_ne
            (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2 hp₀t hq₀j
          rw [le_setLInfDist_iff]; intro u hu w hw
          obtain ⟨v, hv_mem, huv⟩ := hRp_near u hu
          obtain ⟨q', hq'm, hwc⟩ := hlin_y.ch_near q₀ hq₀ (w - g) (mem_shiftRect_iff.mp hw)
          have hq'_shift : q' + g ∈ (shiftRect g q₀).toSet :=
            mem_shiftRect_iff.mpr (by simpa using hq'm)
          have hw_q' : intLInfDist w (q' + g) ≤ 2 * d i := by
            rwa [show intLInfDist w (q' + g) = intLInfDist (w - g) q' by
              simp only [intLInfDist_def]; congr 1; ext k
              simp only [Pi.sub_apply, Pi.add_apply]; ring_nf]
          have hv_q' : 6 * d i ≤ intLInfDist v (q' + g) :=
            Nat.cast_le.mp (le_setLInfDist_iff.mp hp₀_q₀ v hv_mem (q' + g) hq'_shift)
          have t1 := intLInfDist_triangle v u (q' + g); rw [intLInfDist_comm v u] at t1
          have t2 := intLInfDist_triangle u w (q' + g)
          dsimp only [d] at huv hw_q' hv_q' ⊢; omega
    · exact (Nat.cast_le.mpr ((strongShiftDSeq_anti (Fin.zero_le i)).trans (Nat.le_succ _))).trans
        (buildStep_not_nearby_dist hreg hx_zero hy_zero hgx hg_ne hg_near hP_sub hQ_sub)

private lemma buildStep_spec_of_inv (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (hreg : RegSideShift req reg) (hXp_sub : ∀ h, Xp h ⊆ {x | ∀ r, (reg x).lower r = 0})
    (hXp_disj : Pairwise fun h₁ h₂ ↦ Disjoint (Xp h₁) (Xp h₂))
    (hXp_sep : ∀ h, ∀ x ∈ Xp h, ∀ y ∈ Xp h, x ≠ y → SameOrbit x y →
      ((3 * strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) : ℕ) : ℕ∞) ≤
        orbitDist x y)
    (h₀ : Fin H) (hinv : strongShiftInv req reg Xp prev i h₀.val
      (if h₀.val = 0 then (fun _ ↦ ∅) else stepPkg req hreq reg Xp i prev (h₀.val - 1))) :
    strongShiftInv req reg Xp prev i (h₀.val + 1) (stepPkg req hreq reg Xp i prev h₀.val) := by
  classical
  let samePrev := if h₀.val = 0 then (fun _ ↦ ∅) else stepPkg req hreq reg Xp i prev (h₀.val - 1)
  have hcur_eq_prev : ∀ h' : Fin H, h'.val < h₀.val → ∀ x ∈ Xp h',
      stepPkg req hreq reg Xp i prev h₀.val x = samePrev x := by
    intro h' hh' x hx; have hh_pos : 0 < h₀.val := Nat.zero_lt_of_lt hh'
    have hnot : ¬ ∃ hh : (h₀.val - 1) + 1 < H, x ∈ Xp ⟨(h₀.val - 1) + 1, hh⟩ := by
      rintro ⟨hh, hx'⟩
      exact Set.disjoint_left.mp (hXp_disj fun heq ↦ by
        have hv := congrArg Fin.val heq; simp at hv; omega) hx hx'
    have hstep_eq : stepPkg req hreq reg Xp i prev ((h₀.val - 1) + 1) x =
        stepPkg req hreq reg Xp i prev (h₀.val - 1) x := dite_eq_right hnot
    rw [show (h₀.val - 1) + 1 = h₀.val by omega] at hstep_eq
    simpa [samePrev, Nat.ne_of_gt hh_pos] using hstep_eq
  have hcur_eq_self : ∀ x ∈ Xp h₀,
      stepPkg req hreq reg Xp i prev h₀.val x =
        buildStep req hreq reg Xp i h₀.val prev samePrev x := fun x hx ↦
    stepPkg_eq_of_mem req hreq reg Xp hXp_disj i prev hx h₀.val le_rfl
  refine ⟨hinv.prev_rounds, fun h' hh' x hx ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hh') with hlt | heq
  · rw [hcur_eq_prev h' hlt x hx]; have hc := hinv.cur_round h' hlt x hx
    refine ⟨hc.1, fun h₂ hh₂ y hy g hgx hg_ne P hP Q hQ ↦ ?_, hc.2.2⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hh₂) with hlt₂ | heq₂
    · rw [hcur_eq_prev h₂ hlt₂ y hy] at hQ; exact hc.2.1 h₂ hlt₂ y hy g hgx hg_ne P hP Q hQ
    · have hh₂_eq : h₂ = h₀ := Fin.ext heq₂; rw [hcur_eq_self y (hh₂_eq ▸ hy)] at hQ
      have hpt_y := buildStep_pointProps_of_inv hreq hreg hXp_sub h₀ hinv (hh₂_eq ▸ hy)
      have hfg_neg : freeShift (-g) y = x := by rw [← hgx, freeShift_neg_add]
      have hcr := buildStep_cross_same_round_of_inv hreq hreg hXp_sub hXp_sep h₀ hinv
        (hh₂_eq ▸ hy) hpt_y h' (le_of_lt hlt) x hx (-g) hfg_neg (neg_ne_zero.mpr hg_ne) Q hQ P
        (by rw [ite_eq_right (Fin.ne_of_lt hlt)]; exact hP)
      rwa [setLInfDist_shiftRect_symm P Q g] at hcr
  · have hh'_eq : h' = h₀ := Fin.ext heq; rw [hcur_eq_self x (hh'_eq ▸ hx)]
    have hpt := buildStep_pointProps_of_inv hreq hreg hXp_sub h₀ hinv (hh'_eq ▸ hx)
    have hlin := buildStep_lineageProps_of_inv hreq hreg hXp_sub h₀ hinv (hh'_eq ▸ hx)
    refine ⟨hpt, fun h₂ hh₂ y hy g hgx hg_ne P hP Q hQ ↦ ?_, hlin⟩
    have hh₂_le : h₂.val ≤ h₀.val := Nat.lt_succ_iff.mp hh₂
    have hcr := buildStep_cross_same_round_of_inv hreq hreg hXp_sub hXp_sep h₀ hinv
      (hh'_eq ▸ hx) hpt h₂ hh₂_le y hy g hgx hg_ne P hP
    rcases eq_or_lt_of_le hh₂_le with heq₂ | hlt₂
    · have hh₂_eq : h₂ = h₀ := Fin.ext heq₂; rw [hcur_eq_self y (hh₂_eq ▸ hy)] at hQ
      exact hcr Q (by rw [ite_eq_left hh₂_eq]; exact hQ)
    · rw [hcur_eq_prev h₂ hlt₂ y hy] at hQ
      exact hcr Q (by rw [ite_eq_right (Fin.ne_of_lt hlt₂)]; exact hQ)

end InductiveStepPreservation

section ClopenStrongPackages

private lemma exists_open_agree_ball_shift {n H : ℕ} (rad k : ℕ)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg)
    {Xp : Fin H → Set (addFreePart Bool (Fin n → ℤ))} (hXp : ∀ j, IsClopen (Xp j))
    {f : ℕ → addFreePart Bool (Fin n → ℤ) → Finset (GenIntRect n)}
    (hf : ∀ t < k, IsLocallyConstant (f t))
    {gLoc : addFreePart Bool (Fin n → ℤ) → Finset (GenIntRect n)}
    (hgLoc : IsLocallyConstant gLoc) (x₀ : addFreePart Bool (Fin n → ℤ)) :
    ∃ U : Set (addFreePart Bool (Fin n → ℤ)), IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ g ∈ supBallFinset n rad, reg (freeShift g x) = reg (freeShift g x₀) ∧
        (∀ j : Fin H, freeShift g x ∈ Xp j ↔ freeShift g x₀ ∈ Xp j) ∧
        (∀ t < k, f t (freeShift g x) = f t (freeShift g x₀)) ∧
        gLoc (freeShift g x) = gLoc (freeShift g x₀) := by
  classical
  have h1 : ∀ g : Fin n → ℤ, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
      reg (freeShift g x) = reg (freeShift g x₀) ∧
      (∀ j : Fin H, freeShift g x ∈ Xp j ↔ freeShift g x₀ ∈ Xp j) ∧
      (∀ t < k, f t (freeShift g x) = f t (freeShift g x₀)) ∧
      gLoc (freeShift g x) = gLoc (freeShift g x₀) := fun g ↦ by
    obtain ⟨U₁, hU₁o, hx₁, hU₁⟩ := (hreg.comp_continuous (continuous_freeShift g)).exists_open x₀
    obtain ⟨U₂, hU₂o, hx₂, hU₂⟩ := (hgLoc.comp_continuous (continuous_freeShift g)).exists_open x₀
    have hXp_ex : ∀ j : Fin H, ∃ U, IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, (freeShift g x ∈ Xp j ↔ freeShift g x₀ ∈ Xp j) := fun j ↦ by
      by_cases hx : freeShift g x₀ ∈ Xp j
      · exact ⟨_, (hXp j).isOpen.preimage (continuous_freeShift g), hx, fun _ h ↦ iff_of_true h hx⟩
      · exact ⟨_, (hXp j).isClosed.isOpen_compl.preimage (continuous_freeShift g), hx,
          fun _ (h : freeShift g _ ∉ Xp j) ↦ iff_of_false h hx⟩
    have hf_ex : ∀ t : Fin k, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
        f t.1 (freeShift g x) = f t.1 (freeShift g x₀) := fun t ↦
      ((hf t.1 t.2).comp_continuous (continuous_freeShift g)).exists_open x₀
    refine ⟨U₁ ∩ U₂ ∩ (⋂ j, (hXp_ex j).choose) ∩ (⋂ t, (hf_ex t).choose),
      ((hU₁o.inter hU₂o).inter (isOpen_iInter_of_finite fun j ↦ (hXp_ex j).choose_spec.1)).inter
        (isOpen_iInter_of_finite fun t ↦ (hf_ex t).choose_spec.1),
      ⟨⟨⟨hx₁, hx₂⟩, Set.mem_iInter.mpr fun j ↦ (hXp_ex j).choose_spec.2.1⟩,
        Set.mem_iInter.mpr fun t ↦ (hf_ex t).choose_spec.2.1⟩, fun x hx ↦
      ⟨hU₁ x hx.1.1.1, fun j ↦ (hXp_ex j).choose_spec.2.2 x (Set.mem_iInter.mp hx.1.2 j),
        fun t ht ↦ (hf_ex ⟨t, ht⟩).choose_spec.2.2 x (Set.mem_iInter.mp hx.2 ⟨t, ht⟩),
        hU₂ x hx.1.1.2⟩⟩
  let B := supBallFinset n rad
  exact ⟨⋂ g ∈ B, (h1 g).choose, B.finite_toSet.isOpen_biInter fun g _ ↦ (h1 g).choose_spec.1,
    Set.mem_iInter₂.mpr fun g _ ↦ (h1 g).choose_spec.2.1,
    fun x hx g hg ↦ (h1 g).choose_spec.2.2 x (Set.mem_iInter₂.mp hx g hg)⟩

section RoundStage

variable {m H : ℕ} (req : Fin (m + 1) → ℕ) (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
  (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
  (Xp : Fin H → Set (addFreePart Bool (Fin (m + 1) → ℤ)))

private lemma isLocallyConstant_buildStep_local (hreg : IsLocallyConstant reg)
    (hXp : ∀ j, IsClopen (Xp j)) (i : Fin (m + 1)) (h : ℕ)
    {prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    (hprev : ∀ j : Fin (m + 1), j < i → IsLocallyConstant (prev j))
    {samePrev : addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    (hsame : IsLocallyConstant samePrev) :
    IsLocallyConstant (buildStep req hreq reg Xp i h prev samePrev) := by
  classical
  let f : ℕ → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)) :=
    fun t x ↦ if ht : t < i.val then prev ⟨t, ht.trans i.isLt⟩ x else ∅
  have hf : ∀ t < i.val, IsLocallyConstant (f t) := fun t ht ↦ by
    rw [show f t = prev ⟨t, ht.trans i.isLt⟩ from funext fun x ↦ dite_eq_left ht]
    exact hprev ⟨t, ht.trans i.isLt⟩ (Fin.mk_lt_mk.mpr ht)
  rw [IsLocallyConstant.iff_exists_open]; intro x₀
  obtain ⟨U, hUo, hx₀U, hU⟩ := exists_open_agree_ball_shift
    (shiftBallRad (m + 1) req (by omega)) i.val hreg hXp hf hsame x₀
  refine ⟨U, hUo, hx₀U, fun x hx ↦ ?_⟩
  have h0 := hU x hx 0 (mem_supBallFinset_iff.mpr (by rw [intVecSupNorm_zero]; omega))
  rw [freeShift_zero, freeShift_zero] at h0
  have hQ_eq : (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion (fun j ↦ prev j x) =
      (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion (fun j ↦ prev j x₀) :=
    Finset.biUnion_congr rfl fun j hj ↦ by
      have hjlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hfeq := h0.2.2.1 j.val hjlt; dsimp only [f] at hfeq
      rw [dite_eq_left hjlt, dite_eq_left hjlt] at hfeq; simpa using hfeq
  have hnear_eq : buildStepNearby req (by omega) reg x =
      buildStepNearby req (by omega) reg x₀ := by
    ext g; simp only [mem_buildStepNearby]
    exact and_congr_right fun hgB ↦ and_congr_right fun _ ↦ by rw [(hU x hx g hgB).1]
  have hnp_eq : buildStepNearPrev req reg i prev x = buildStepNearPrev req reg i prev x₀ := by
    funext g; ext q; simp only [mem_buildStepNearPrev, hnear_eq]
    refine and_congr_right fun hg ↦ exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
    have hfeq := (hU x hx g (mem_buildStepNearby.mp hg).1).2.2.1 j.val (Fin.lt_def.mp hj)
    dsimp only [f] at hfeq
    rw [dite_eq_left (Fin.lt_def.mp hj), dite_eq_left (Fin.lt_def.mp hj)] at hfeq
    simpa using congrArg (q ∈ ·) hfeq
  have hns_eq : buildStepNearSame req reg Xp h samePrev x =
      buildStepNearSame req reg Xp h samePrev x₀ := by
    funext g; ext q; simp only [mem_buildStepNearSame, hnear_eq]
    refine and_congr_right fun hg ↦ ?_; have hag := hU x hx g (mem_buildStepNearby.mp hg).1
    exact and_congr (exists_congr fun j ↦ and_congr_right fun _ ↦ hag.2.1 j) (by rw [hag.2.2.2])
  change (buildStepCore _ _ _ (reg x) _ _ _ _).1 = (buildStepCore _ _ _ (reg x₀) _ _ _ _).1
  rw [h0.1, hQ_eq, hnear_eq, hnp_eq, hns_eq]

private lemma isLocallyConstant_stepPkg_local (hreg : IsLocallyConstant reg)
    (hXp : ∀ j, IsClopen (Xp j)) (i : Fin (m + 1))
    {prev : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))}
    (hprev : ∀ j : Fin (m + 1), j < i → IsLocallyConstant (prev j)) (h : ℕ) :
    IsLocallyConstant (stepPkg req hreq reg Xp i prev h) := by
  classical
  have hl_ite : ∀ {S : Set (addFreePart Bool (Fin (m + 1) → ℤ))}
      {f₁ f₂ : _ → Finset (GenIntRect (m + 1))}, IsClopen S → IsLocallyConstant f₁ →
      IsLocallyConstant f₂ → IsLocallyConstant fun x ↦ if x ∈ S then f₁ x else f₂ x := by
    intro S f₁ f₂ hS hf₁ hf₂; rw [IsLocallyConstant.iff_exists_open]; intro x₀
    obtain ⟨U₁, hU₁o, hx₁, hU₁⟩ := hf₁.exists_open x₀
    obtain ⟨U₂, hU₂o, hx₂, hU₂⟩ := hf₂.exists_open x₀
    by_cases hx₀ : x₀ ∈ S
    · exact ⟨U₁ ∩ S, hU₁o.inter hS.isOpen, ⟨hx₁, hx₀⟩,
        fun x hx ↦ by rw [ite_eq_left hx.2, ite_eq_left hx₀, hU₁ x hx.1]⟩
    · exact ⟨U₂ ∩ Sᶜ, hU₂o.inter hS.isClosed.isOpen_compl, ⟨hx₂, hx₀⟩,
        fun x hx ↦ by rw [ite_eq_right hx.2, ite_eq_right hx₀, hU₂ x hx.1]⟩
  have hstep : ∀ k (f : _ → Finset (GenIntRect (m + 1))), IsLocallyConstant f →
      IsLocallyConstant fun x ↦ if _ : ∃ hh : k < H, x ∈ Xp ⟨k, hh⟩ then
        buildStep req hreq reg Xp i k prev f x else f x := fun k f hf ↦ by
    by_cases hk : k < H
    · rw [show (fun x ↦ if _ : ∃ hh : k < H, x ∈ Xp ⟨k, hh⟩ then
          buildStep req hreq reg Xp i k prev f x else f x) =
          fun x ↦ if x ∈ Xp ⟨k, hk⟩ then buildStep req hreq reg Xp i k prev f x else f x
          from funext fun x ↦ by
            by_cases hx : x ∈ Xp ⟨k, hk⟩
            · rw [dite_eq_left ⟨hk, hx⟩, ite_eq_left hx]
            · rw [dite_eq_right (fun ⟨_, h'⟩ ↦ hx h'), ite_eq_right hx]]
      exact hl_ite (hXp ⟨k, hk⟩)
        (isLocallyConstant_buildStep_local req hreq reg Xp hreg hXp i k hprev hf) hf
    · rw [show (fun x ↦ if _ : ∃ hh : k < H, x ∈ Xp ⟨k, hh⟩ then
          buildStep req hreq reg Xp i k prev f x else f x) = f from funext fun x ↦
        dite_eq_right fun ⟨hk', _⟩ ↦ hk hk']
      exact hf
  induction h with
  | zero => exact hstep 0 (fun _ ↦ ∅) (IsLocallyConstant.const _)
  | succ h ih => exact hstep (h + 1) _ ih

private noncomputable def roundStagePkg :
    ℕ → Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))
  | 0, _, _ => ∅
  | k + 1, j, x =>
    let prev := roundStagePkg k
    if hk : k < m + 1 then
      if j.val = k then stepPkg req hreq reg Xp ⟨k, hk⟩ prev H x else prev j x
    else prev j x

private lemma roundStagePkg_lt_eq (k : ℕ) (j : Fin (m + 1)) (hj : j.val < k) :
    roundStagePkg req hreq reg Xp (k + 1) j = roundStagePkg req hreq reg Xp k j := by
  funext x; rw [roundStagePkg]; split_ifs with hk hjk <;> first | omega | rfl

private lemma roundStagePkg_succ_self (k : ℕ) (hk : k < m + 1) :
    roundStagePkg req hreq reg Xp (k + 1) ⟨k, hk⟩ =
      stepPkg req hreq reg Xp ⟨k, hk⟩ (roundStagePkg req hreq reg Xp k) H := by
  funext x; rw [roundStagePkg, dite_eq_left hk, ite_eq_left rfl]

private lemma isLocallyConstant_roundStagePkg (hreg : IsLocallyConstant reg)
    (hXp : ∀ j, IsClopen (Xp j)) (k : ℕ) (j : Fin (m + 1)) :
    IsLocallyConstant (roundStagePkg req hreq reg Xp k j) := by
  induction k generalizing j with
  | zero => exact IsLocallyConstant.const _
  | succ k ih =>
    by_cases h : k < m + 1 ∧ j.val = k
    · have hj : j = ⟨k, h.1⟩ := Fin.ext h.2
      rw [hj, roundStagePkg_succ_self req hreq reg Xp k h.1]
      exact isLocallyConstant_stepPkg_local req hreq reg Xp hreg hXp ⟨k, h.1⟩ (fun j' _ ↦ ih j') H
    · rw [show roundStagePkg req hreq reg Xp (k + 1) j = roundStagePkg req hreq reg Xp k j from
        funext fun x ↦ by rw [roundStagePkg]; split_ifs <;> first | omega | rfl]
      exact ih j

end RoundStage

/-- Region-parameterized clopen strong package theorem: given any locally constant,
shift-equivariant marker region map `reg` on $F(2^{\mathbb{Z}^{m+1}})$ with side cardinalities
in $\{D_1, D_1 + 1\}$, constructs locally constant package maps `pkg i` satisfying directional
line coverage, cardinality bounds, intra-round and inter-round separation, and cross-region
separation. -/
theorem exists_clopen_strong_packages_of_region {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i)
    (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1))
    (hreg_lc : IsLocallyConstant reg)
    (hside : ∀ x k,
      (reg x).sideCard k = strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) ∨
      (reg x).sideCard k = strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega) + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g) :
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
    ∃ pkg : Fin (m + 1) → addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1)),
      (∀ i, IsLocallyConstant (pkg i)) ∧
      (∀ i x, (∀ r, (reg x).lower r = 0) → ∀ z ∈ (reg x).toSet,
        ∃ P ∈ pkg i x, ∃ a : ℤ, z + a • stdBasisVec (m + 1) i ∈ P.toSet) ∧
      (∀ i x, (∀ r, (reg x).lower r = 0) → ∀ P ∈ pkg i x,
        P.toSet ⊆ (reg x).toSet ∧ req i ≤ P.sideCard i ∧ P.sideCard i ≤ d i) ∧
      (∀ i x, (∀ r, (reg x).lower r = 0) → ∀ P₁ ∈ pkg i x, ∀ P₂ ∈ pkg i x,
        P₁ ≠ P₂ → (d i : ℕ∞) ≤ setLInfDist P₁.toSet P₂.toSet) ∧
      (∀ j i, j < i → ∀ x, (∀ r, (reg x).lower r = 0) → ∀ P₁ ∈ pkg j x,
        ∀ P₂ ∈ pkg i x, (d i : ℕ∞) ≤ setLInfDist P₂.toSet P₁.toSet) ∧
      (∀ j i, j ≤ i → ∀ x y, (∀ r, (reg x).lower r = 0) → (∀ r, (reg y).lower r = 0) →
        ∀ g, freeShift g x = y → g ≠ 0 → ∀ P ∈ pkg i x, ∀ Q ∈ pkg j y,
          (d i : ℕ∞) ≤ setLInfDist P.toSet (shiftRect g Q).toSet) := by
  classical
  let X : Set (addFreePart Bool (Fin (m + 1) → ℤ)) := {x | ∀ r, (reg x).lower r = 0}
  have hX_clop : IsClopen X :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
        obtain ⟨U, hUo, hxU, hU⟩ := hreg_lc.exists_open x
        exact ⟨U, fun y hy hyX ↦ hx fun r ↦ by rw [← hU y hy]; exact hyX r, hUo, hxU⟩),
      isOpen_iff_forall_mem_open.mpr fun x hx ↦ by
        obtain ⟨U, hUo, hxU, hU⟩ := hreg_lc.exists_open x
        exact ⟨U, fun y hy r ↦ by rw [hU y hy]; exact hx r, hUo, hxU⟩⟩
  let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
  obtain ⟨H, Xp, hXp_clop, hXp_sub, hXp_disj, hXp_union, hXp_sep⟩ :=
    exists_clopen_partition_orbitDist_ge (m + 1) (3 * D₁) hX_clop
  let pkgK := roundStagePkg req hreq reg Xp; let pkg := pkgK (m + 1)
  have hround_ind : ∀ k : ℕ, k ≤ m + 1 →
      ∀ j : Fin (m + 1), j.val < k → ∀ x, (∀ r, (reg x).lower r = 0) →
        strongShiftPointProps req reg (pkgK k) j x (pkgK k j x) ∧
        (∀ y, (∀ r, (reg y).lower r = 0) → ∀ g, freeShift g x = y → g ≠ 0 →
          ∀ P ∈ pkgK k j x, ∀ Q ∈ pkgK k j y,
            (strongShiftDSeq (m + 1) (Finset.univ.sup req) j : ℕ∞) ≤
              setLInfDist P.toSet (shiftRect g Q).toSet) ∧
        ∃ Rnew_x ch_x, strongShiftLineageProps req reg (pkgK k) j x (pkgK k j x) Rnew_x ch_x := by
    intro k; induction k with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk; have ih_k := ih (by omega); let i : Fin (m + 1) := ⟨k, hk⟩; let prev' := pkgK k
      have hstep_inv : ∀ h : ℕ, h ≤ H → strongShiftInv req reg Xp prev' i h
          (if h = 0 then (fun _ ↦ ∅) else stepPkg req hreq reg Xp i prev' (h - 1)) := by
        intro h; induction h with
        | zero => intro _; exact ⟨fun j hj x hx ↦ ih_k j (Fin.lt_def.mp hj) x hx,
            fun h' hh' ↦ absurd hh' (Nat.not_lt_zero _)⟩
        | succ h ih_h =>
          intro hh; exact buildStep_spec_of_inv hreq ⟨hside, hshift⟩ hXp_sub hXp_disj hXp_sep
            ⟨h, by omega⟩ (ih_h (by omega))
      have hinv_H := hstep_inv H le_rfl
      have hpkg_i : ∀ x, pkgK (k + 1) i x =
          (if H = 0 then (fun _ ↦ ∅) else stepPkg req hreq reg Xp i prev' (H - 1)) x := by
        intro x; rw [show pkgK (k + 1) i x = stepPkg req hreq reg Xp i prev' H x from
          congrFun (roundStagePkg_succ_self req hreq reg Xp k hk) x]
        cases H with
        | zero => exact dite_eq_right fun ⟨hh, _⟩ ↦ absurd hh (lt_irrefl 0)
        | succ H' => change (if _ : _ then _ else stepPkg req hreq reg Xp i prev' H' x) = _
                     exact dite_eq_right fun ⟨hh, _⟩ ↦ absurd hh (lt_irrefl _)
      have hpkg_eq_lt : ∀ t : Fin (m + 1), t < i → pkgK (k + 1) t = prev' t :=
        fun t ht ↦ roundStagePkg_lt_eq req hreq reg Xp k t ht
      intro j hj x hx
      have hcongr : ∀ y, ∀ t ∈ Finset.univ.filter (fun t : Fin (m + 1) ↦ t < j),
          pkgK (k + 1) t y = prev' t y := fun y t ht ↦ congrFun (hpkg_eq_lt t (Fin.lt_def.mpr
            ((Fin.lt_def.mp (Finset.mem_filter.mp ht).2).trans_le (Nat.lt_succ_iff.mp hj)))) y
      have hbi_eq : ∀ y, (Finset.univ.filter fun t : Fin (m + 1) ↦ t < j).biUnion
          (fun t ↦ pkgK (k + 1) t y) = (Finset.univ.filter fun t : Fin (m + 1) ↦
            t < j).biUnion (fun t ↦ prev' t y) := fun y ↦ Finset.biUnion_congr rfl (hcongr y)
      have hcast_pt : ∀ S, strongShiftPointProps req reg prev' j x S →
          strongShiftPointProps req reg (pkgK (k + 1)) j x S :=
        fun S ⟨c1, c2, c3, _, c5, _, c7⟩ ↦ ⟨c1, c2, c3, by rwa [hbi_eq x], c5, by rwa [hbi_eq x],
          fun y hy g hgx hg_ne t htj P hP Q hQ ↦ c7 y hy g hgx hg_ne t htj P hP Q (by
            rw [hcongr y t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩)] at hQ; exact hQ)⟩
      have hcast_lin : ∀ S Rnew_x ch_x,
          strongShiftLineageProps req reg prev' j x S Rnew_x ch_x →
          strongShiftLineageProps req reg (pkgK (k + 1)) j x S Rnew_x ch_x :=
        fun S Rnew_x ch_x ⟨l1, l2, l3, l4⟩ ↦ ⟨by rwa [hbi_eq x], l2, by rwa [hbi_eq x],
          fun z hz g hgz hg_ne p hp Q hQ r hr w hw ↦
            l4 z hz g hgz hg_ne p (by rwa [← hbi_eq z]) Q hQ r hr w hw⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      · have hj_prev := ih_k j hlt x hx; rw [hpkg_eq_lt j hlt]
        obtain ⟨Rnew_x, ch_x, hlin⟩ := hj_prev.2.2
        exact ⟨hcast_pt _ hj_prev.1, hj_prev.2.1, Rnew_x, ch_x, hcast_lin _ Rnew_x ch_x hlin⟩
      · obtain rfl : j = i := Fin.ext heq
        obtain ⟨h', hx'⟩ :=
          Set.mem_iUnion.mp (by rw [hXp_union]; exact hx : x ∈ ⋃ h' : Fin H, Xp h')
        have hc := hinv_H.cur_round h' h'.isLt x hx'; rw [← hpkg_i x] at hc
        obtain ⟨Rnew_x, ch_x, hlin⟩ := hc.2.2
        refine ⟨hcast_pt _ hc.1, fun y hy g hgx hg_ne P hP Q hQ ↦ ?_,
          Rnew_x, ch_x, hcast_lin _ Rnew_x ch_x hlin⟩
        obtain ⟨h₂, hy₂⟩ :=
          Set.mem_iUnion.mp (by rw [hXp_union]; exact hy : y ∈ ⋃ h' : Fin H, Xp h')
        exact hc.2.1 h₂ h₂.isLt y hy₂ g hgx hg_ne P hP Q (by rwa [← hpkg_i y])
  have hall := hround_ind (m + 1) le_rfl
  refine ⟨pkg, fun i ↦ isLocallyConstant_roundStagePkg req hreq reg Xp hreg_lc
      hXp_clop (m + 1) i, fun i x hx ↦ (hall i i.isLt x hx).1.cover,
    fun i x hx ↦ (hall i i.isLt x hx).1.subset, fun i x hx ↦ (hall i i.isLt x hx).1.sep,
    fun j i hji x hx P₁ hP₁ P₂ hP₂ ↦ (hall i i.isLt x hx).1.prev_sep P₁
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hP₁⟩) P₂ hP₂,
    fun j i hji x y hx hy g hgx hg_ne P hP Q hQ ↦ ?_⟩
  rcases eq_or_lt_of_le hji with rfl | hlt
  · exact (hall j j.isLt x hx).2.1 y hy g hgx hg_ne P hP Q hQ
  · exact (hall i i.isLt x hx).1.cross y hy g hgx hg_ne j hlt P hP Q hQ

/-- Unconditional existence of locally constant marker regions and strong packages on
$F(2^{\mathbb{Z}^{m+1}})$ for arbitrary per-direction cardinality requirements
$\mathrm{req}_i \ge 1$. -/
theorem exists_clopen_strong_packages {m : ℕ} (req : Fin (m + 1) → ℕ)
    (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) :
    let baseD := Finset.univ.sup req; let d := strongShiftDSeq (m + 1) baseD
    let D₁ := strongShiftD1 (m + 1) baseD (by omega)
    ∃ (reg : addFreePart Bool (Fin (m + 1) → ℤ) → GenIntRect (m + 1)) (pkg : Fin (m + 1) →
        addFreePart Bool (Fin (m + 1) → ℤ) → Finset (GenIntRect (m + 1))),
      IsLocallyConstant reg ∧ (∀ x, (0 : Fin (m + 1) → ℤ) ∈ (reg x).toSet) ∧
      (∀ x k, (reg x).sideCard k = D₁ ∨ (reg x).sideCard k = D₁ + 1) ∧
      (∀ x g, g ∈ (reg x).toSet → (reg (freeShift g x)).lower = (reg x).lower - g ∧
        (reg (freeShift g x)).upper = (reg x).upper - g) ∧
      (∀ i, IsLocallyConstant (pkg i)) ∧
      (∀ i x, (∀ r, (reg x).lower r = 0) → ∀ z ∈ (reg x).toSet,
        ∃ P ∈ pkg i x, ∃ a : ℤ, z + a • stdBasisVec (m + 1) i ∈ P.toSet) ∧
      (∀ i x, (∀ r, (reg x).lower r = 0) → ∀ P ∈ pkg i x,
        P.toSet ⊆ (reg x).toSet ∧ req i ≤ P.sideCard i ∧ P.sideCard i ≤ d i) ∧
      (∀ i x, (∀ r, (reg x).lower r = 0) → ∀ P₁ ∈ pkg i x, ∀ P₂ ∈ pkg i x,
        P₁ ≠ P₂ → (d i : ℕ∞) ≤ setLInfDist P₁.toSet P₂.toSet) ∧
      (∀ j i, j < i → ∀ x, (∀ r, (reg x).lower r = 0) → ∀ P₁ ∈ pkg j x,
        ∀ P₂ ∈ pkg i x, (d i : ℕ∞) ≤ setLInfDist P₂.toSet P₁.toSet) ∧
      (∀ j i, j ≤ i → ∀ x y, (∀ r, (reg x).lower r = 0) → (∀ r, (reg y).lower r = 0) →
        ∀ g, freeShift g x = y → g ≠ 0 → ∀ P ∈ pkg i x, ∀ Q ∈ pkg j y,
          (d i : ℕ∞) ≤ setLInfDist P.toSet (shiftRect g Q).toSet) := by
  have hb : 1 ≤ Finset.univ.sup req := le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : _)))
  have hD₁ := one_le_strongShiftD1 (n := m + 1) (baseD := Finset.univ.sup req) (by omega) hb
  obtain ⟨reg, hlc, hside, hzero, hshift, _, _, _⟩ := exists_clopen_rect_region_map_bool_intVec
    (m + 1) (strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)) hD₁
  obtain ⟨pkg, hpkg⟩ := exists_clopen_strong_packages_of_region req hreq reg hlc hside hshift
  exact ⟨reg, pkg, hlc, hzero, hside, hshift, hpkg⟩

end ClopenStrongPackages

section MainTheorem

/-- Clopen strong marker theorem on $F(2^{\mathbb{Z}^n})$: for every $n \ge 1$ and $d_0 \ge 1$,
there exists $D \ge d_0$ and a clopen subset $M \subseteq F(2^{\mathbb{Z}^n})$ that is
$d_0$-orbit-separated and meets both the forward ray $\{a \mathbf{e}_i \cdot x \mid a \le D\}$
and the backward ray $\{(-b \mathbf{e}_i) \cdot x \mid b \le D\}$ for every point $x$ and every
coordinate direction $i : \mathrm{Fin}\,n$. -/
theorem thm_main {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) :
    ∃ D : ℕ, d₀ ≤ D ∧ ∃ M : Set (addFreePart Bool (Fin n → ℤ)), IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y) ∧
      (∀ i : Fin n, ∀ x : addFreePart Bool (Fin n → ℤ),
        (∃ a ≤ D, freeShift ((a : ℤ) • stdBasisVec n i) x ∈ M) ∧
        (∃ b ≤ D, freeShift ((-(b : ℤ)) • stdBasisVec n i) x ∈ M)) := by
  classical
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    let req : Fin (m + 1) → ℕ := fun _ ↦ 2 * d₀ ^ (m + 1) - d₀
    have hpow : d₀ ≤ d₀ ^ (m + 1) :=
      (pow_one d₀).symm.trans_le (Nat.pow_le_pow_right hd₀ (by omega))
    have hreq : ∀ i : Fin (m + 1), 1 ≤ req i := fun _ ↦ by dsimp only [req]; omega
    have hb : 1 ≤ Finset.univ.sup req :=
      le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin (m + 1))))
    let d := strongShiftDSeq (m + 1) (Finset.univ.sup req)
    let D₁ := strongShiftD1 (m + 1) (Finset.univ.sup req) (by omega)
    have hd₀_le_d : ∀ i : Fin (m + 1), d₀ ≤ d i := fun i ↦ ((by dsimp only [req]; omega :
      d₀ ≤ req i).trans (Finset.le_sup (Finset.mem_univ i))).trans
        (baseD_lt_strongShiftDSeq (by omega) hb i).le
    have hd₀_le_D₁ : d₀ ≤ D₁ := (hd₀_le_d 0).trans
      ((by nlinarith : d 0 ≤ 256 * d 0).trans (twofiveSix_mul_d0_le_strongShiftD1 (by omega)))
    obtain ⟨reg, pkg, hreg_lc, hzero, hside, hshift, hpkg_lc, hcov, hsub, hsep_same,
        hsep_diff, hcross⟩ := exists_clopen_strong_packages req hreq
    let chooseM : Fin (m + 1) → GenIntRect (m + 1) → Finset (Fin (m + 1) → ℤ) :=
      fun i P ↦ if h : req i ≤ P.sideCard i then (lem_1direction hd₀ i P h).choose else ∅
    have hchooseM : ∀ (i : Fin (m + 1)) (P : GenIntRect (m + 1)), req i ≤ P.sideCard i →
        ((chooseM i P : Set (Fin (m + 1) → ℤ)) ⊆ P.toSet) ∧
        (∀ u ∈ chooseM i P, ∀ v ∈ chooseM i P, u ≠ v → d₀ ≤ intLInfDist u v) ∧
        (∀ z ∈ P.toSet, ∃ a : ℤ, z + a • stdBasisVec (m + 1) i ∈ chooseM i P) := fun i P hP ↦ by
      have hspec := (lem_1direction hd₀ i P hP).choose_spec
      rwa [show chooseM i P = (lem_1direction hd₀ i P hP).choose from dite_eq_left hP]
    let basePt : addFreePart Bool (Fin (m + 1) → ℤ) → addFreePart Bool (Fin (m + 1) → ℤ) :=
      fun x ↦ freeShift (reg x).lower x
    have hbasePt_zero : ∀ x r, (reg (basePt x)).lower r = 0 := fun x r ↦ by
      have hs := (hshift x (reg x).lower (reg x).lower_mem_toSet).1
      change (reg (freeShift (reg x).lower x)).lower r = 0; rw [hs]; simp
    let M : Set (addFreePart Bool (Fin (m + 1) → ℤ)) :=
      {x | ∃ i : Fin (m + 1), ∃ P ∈ pkg i (basePt x), -(reg x).lower ∈ chooseM i P}
    have hM_clop : IsClopen M := by
      have hloc : ∀ x₀, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, (x ∈ M ↔ x₀ ∈ M) := fun x₀ ↦ by
        obtain ⟨U₀, hU₀o, hx₀U₀, hU₀⟩ := hreg_lc.exists_open x₀; let l₀ := (reg x₀).lower
        have hpkg_ex : ∀ i : Fin (m + 1), ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
            pkg i (freeShift l₀ x) = pkg i (freeShift l₀ x₀) := fun i ↦
          ((hpkg_lc i).comp_continuous (continuous_freeShift l₀)).exists_open x₀
        refine ⟨U₀ ∩ ⋂ i : Fin (m + 1), (hpkg_ex i).choose, hU₀o.inter
            (isOpen_iInter_of_finite fun i ↦ (hpkg_ex i).choose_spec.1),
          ⟨hx₀U₀, Set.mem_iInter.mpr fun i ↦ (hpkg_ex i).choose_spec.2.1⟩, fun x hx ↦ ?_⟩
        have hreg_eq : reg x = reg x₀ := hU₀ x hx.1
        have hpkg_eq : ∀ i, pkg i (basePt x) = pkg i (basePt x₀) := fun i ↦ by
          dsimp only [basePt]; rw [hreg_eq]
          exact (hpkg_ex i).choose_spec.2.2 x (Set.mem_iInter.mp hx.2 i)
        simp only [M, Set.mem_ofPred_eq, hreg_eq, hpkg_eq]
      exact ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦
          let ⟨U, hUo, hx₀U, hU⟩ := hloc x₀
          ⟨U, fun x hx hxM ↦ hx₀ ((hU x hx).mp hxM), hUo, hx₀U⟩),
        isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦
          let ⟨U, hUo, hx₀U, hU⟩ := hloc x₀; ⟨U, fun x hx ↦ (hU x hx).mpr hx₀, hUo, hx₀U⟩⟩
    have hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y := by
      intro x hx y hy hxy ⟨g, hgx⟩
      obtain ⟨i, P, hP, huP⟩ := hx; obtain ⟨j, Q, hQ, hvQ⟩ := hy
      have hP_sub := hsub i (basePt x) (hbasePt_zero x) P hP
      have hQ_sub := hsub j (basePt y) (hbasePt_zero y) Q hQ
      have hu_mem := (hchooseM i P hP_sub.2.1).1 huP
      have hv_mem := (hchooseM j Q hQ_sub.2.1).1 hvQ
      let g' : Fin (m + 1) → ℤ := g + (reg y).lower - (reg x).lower
      have hbase_shift : freeShift g' (basePt x) = basePt y := by
        dsimp only [basePt, g']; rw [← hgx, ← freeShift_add, ← freeShift_add]
        congr 1; ext k; simp; ring
      by_cases hg'0 : g' = 0
      · have hbase_eq : basePt x = basePt y := by rw [← hbase_shift, hg'0, freeShift_zero]
        have hxy_shift : freeShift (-(reg y).lower - -(reg x).lower) x = y := by
          have hreg_y : (reg (freeShift g x)).lower = (reg y).lower := by rw [hgx]
          rw [← hgx]; congr 1; ext k; have hk := congr_fun hg'0 k; have hky := congr_fun hreg_y k
          simp only [g', Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hk
          simp only [Pi.sub_apply, Pi.neg_apply]; omega
        have hu_ne_v : -(reg x).lower ≠ -(reg y).lower := fun heq ↦ hxy <| by
          rw [← hxy_shift, heq, sub_self, freeShift_zero]
        have hnorm_eq : intVecSupNorm (-(reg y).lower - -(reg x).lower) =
            intLInfDist (-(reg x).lower) (-(reg y).lower) := by
          rw [intLInfDist_comm, intLInfDist_def, intVecSupNorm_def, intLInfNorm_def]
        rw [← hxy_shift, orbitDist_freeShift_eq, hnorm_eq]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hsep := hsep_diff i j hij (basePt x) (hbasePt_zero x) P hP Q (hbase_eq ▸ hQ)
          rw [setLInfDist_symm] at hsep
          exact_mod_cast (hd₀_le_d j).trans ((le_setLInfDist_iff.mp hsep) _ hu_mem _ hv_mem)
        · by_cases hPQ : P = Q
          · subst hPQ; exact_mod_cast (hchooseM i P hP_sub.2.1).2.1 _ huP _ hvQ hu_ne_v
          · have hsep := hsep_same i (basePt x) (hbasePt_zero x) P hP Q (hbase_eq ▸ hQ) hPQ
            exact_mod_cast (hd₀_le_d i).trans ((le_setLInfDist_iff.mp hsep) _ hu_mem _ hv_mem)
        · have hsep := hsep_diff j i hji (basePt x) (hbasePt_zero x) Q (hbase_eq ▸ hQ) P hP
          exact_mod_cast (hd₀_le_d i).trans ((le_setLInfDist_iff.mp hsep) _ hu_mem _ hv_mem)
      · rw [← hgx, orbitDist_freeShift_eq]
        have hdist_eq : intVecSupNorm g = intLInfDist (-(reg x).lower) (-(reg y).lower + g') := by
          simp only [intLInfDist_def, intVecSupNorm_def, intLInfNorm_def]; congr 1; ext k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, g']
          rw [show -(reg x).lower k - (-(reg y).lower k + (g k + (reg y).lower k -
            (reg x).lower k)) = -g k by ring, Int.natAbs_neg]
        rw [hdist_eq]
        have hvg'_mem : -(reg y).lower + g' ∈ (shiftRect g' Q).toSet :=
          mem_shiftRect_iff.mpr (by simpa using hv_mem)
        have hug'_mem : -(reg x).lower + (-g') ∈ (shiftRect (-g') P).toSet :=
          mem_shiftRect_iff.mpr (by simpa using hu_mem)
        rcases le_total j i with hji | hij
        · have hsep := hcross j i hji (basePt x) (basePt y) (hbasePt_zero x) (hbasePt_zero y)
            g' hbase_shift hg'0 P hP Q hQ
          exact_mod_cast (hd₀_le_d i).trans (le_setLInfDist_iff.mp hsep _ hu_mem _ hvg'_mem)
        · have hfg_neg : freeShift (-g') (basePt y) = basePt x := by
            rw [← hbase_shift, freeShift_neg_add]
          have hsep := hcross i j hij (basePt y) (basePt x) (hbasePt_zero y) (hbasePt_zero x)
            (-g') hfg_neg (neg_ne_zero.mpr hg'0) Q hQ P hP
          have hdist := le_setLInfDist_iff.mp hsep _ hv_mem _ hug'_mem
          have hsym : intLInfDist (-(reg y).lower) (-(reg x).lower + (-g')) =
              intLInfDist (-(reg x).lower) (-(reg y).lower + g') := by
            simp only [intLInfDist_def, intLInfNorm_def]; congr 1; ext k
            simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
            rw [show -(reg y).lower k - (-(reg x).lower k + -(g' k)) =
              -(-(reg x).lower k - (-(reg y).lower k + g' k)) by ring, Int.natAbs_neg]
          rw [hsym] at hdist; exact_mod_cast (hd₀_le_d j).trans hdist
    let D := 2 * D₁ + 2
    have hray_help : ∀ (i : Fin (m + 1)) (y : addFreePart Bool (Fin (m + 1) → ℤ)),
        ∃ c : ℤ, -(D₁ : ℤ) ≤ c ∧ c ≤ (D₁ : ℤ) ∧ freeShift (c • stdBasisVec (m + 1) i) y ∈ M := by
      intro i y; let y_R := basePt y; have hy0 := hzero y; have hy_sc := (reg y).natCast_sideCard i
      have hy_le := sideCard_le_D1_add_one hside y i
      have hy_low : -(D₁ : ℤ) ≤ (reg y).lower i ∧ (reg y).lower i ≤ 0 := by
        have := hy0 i; dsimp only [Pi.zero_apply] at this; omega
      let z₀ : Fin (m + 1) → ℤ := -(reg y).lower
      have hz₀_mem : z₀ ∈ (reg y_R).toSet := fun k ↦ by
        have hs := hshift y (reg y).lower (reg y).lower_mem_toSet; have h0k := hy0 k
        change (reg (freeShift (reg y).lower y)).lower k ≤ z₀ k ∧
          z₀ k ≤ (reg (freeShift (reg y).lower y)).upper k
        rw [hs.1, hs.2]; dsimp only [z₀, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h0k ⊢; omega
      obtain ⟨P, hP, a₀, ha₀⟩ := hcov i y_R (hbasePt_zero y) z₀ hz₀_mem
      have hP_sub := hsub i y_R (hbasePt_zero y) P hP
      obtain ⟨a₁, ha₁⟩ := (hchooseM i P hP_sub.2.1).2.2 _ ha₀
      let w : Fin (m + 1) → ℤ := z₀ + (a₀ + a₁) • stdBasisVec (m + 1) i
      have hw_choose : w ∈ chooseM i P := by simpa [w, add_smul, add_assoc] using ha₁
      have hw_reg : w ∈ (reg y_R).toSet := hP_sub.1 ((hchooseM i P hP_sub.2.1).1 hw_choose)
      have hyR_sc := (reg y_R).natCast_sideCard i; have hyR_le := sideCard_le_D1_add_one hside y_R i
      have hw_i : 0 ≤ w i ∧ w i ≤ (D₁ : ℤ) := by
        have hwi := hw_reg i; have h0 : (reg y_R).lower i = 0 := hbasePt_zero y i; omega
      have hsi : a₀ + a₁ = w i + (reg y).lower i := by
        have hwi_eq : w i = -(reg y).lower i + (a₀ + a₁) := by simp [w, z₀, stdBasisVec_self]
        omega
      refine ⟨a₀ + a₁, by omega, by omega, ?_⟩
      have hfy_eq : freeShift ((a₀ + a₁) • stdBasisVec (m + 1) i) y = freeShift w y_R := by
        dsimp only [y_R, basePt, w, z₀]; rw [← freeShift_add]; congr 1; ext k; simp
      rw [hfy_eq]; have hs_w := hshift y_R w hw_reg
      have hbase_w : basePt (freeShift w y_R) = y_R := by
        dsimp only [basePt]; rw [← freeShift_add, hs_w.1, sub_add_cancel,
          show (reg y_R).lower = 0 from funext (hbasePt_zero y), freeShift_zero]
      have hlow_w : -(reg (freeShift w y_R)).lower = w := by
        rw [hs_w.1]; ext k; simp [y_R, hbasePt_zero y k]
      exact ⟨i, P, hbase_w.symm ▸ hP, hlow_w.symm ▸ hw_choose⟩
    refine ⟨D, hd₀_le_D₁.trans (by omega), M, hM_clop, hM_sep, fun i x ↦ ?_⟩
    have hdir : ∀ s : ℤ, ∃ c : ℤ, -(D₁ : ℤ) ≤ c ∧ c ≤ (D₁ : ℤ) ∧
        freeShift ((s + c) • stdBasisVec (m + 1) i) x ∈ M := fun s ↦ by
      obtain ⟨c, hc1, hc2, hcM⟩ := hray_help i (freeShift (s • stdBasisVec (m + 1) i) x)
      exact ⟨c, hc1, hc2, by rw [add_comm s c, add_smul, freeShift_add]; exact hcM⟩
    obtain ⟨c₁, _, _, hM₁⟩ := hdir ((D₁ : ℤ) + 1)
    obtain ⟨c₂, _, _, hM₂⟩ := hdir (-((D₁ : ℤ) + 1))
    refine ⟨⟨((D₁ : ℤ) + 1 + c₁).toNat, by dsimp [D]; omega, ?_⟩,
      ⟨((D₁ : ℤ) + 1 - c₂).toNat, by dsimp [D]; omega, ?_⟩⟩
    · rwa [Int.toNat_of_nonneg (by omega)]
    · rwa [show (-(((D₁ : ℤ) + 1 - c₂).toNat : ℤ)) = -((D₁ : ℤ) + 1) + c₂ by
        rw [Int.toNat_of_nonneg (by omega)]; ring]

/-- Concrete non-vacuity witness for `Arxiv250200598.thm_main`: for $n = 2$ and $d_0 = 2$,
there exist $D \ge 2$ and a clopen $2$-separated ray-covering marker set
$M \subseteq F(2^{\mathbb{Z}^2})$ such that both $M$ and $M^c$ are nonempty. -/
theorem exists_witness_thm_main :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ M : Set (addFreePart Bool (Fin 2 → ℤ)),
      IsClopen M ∧ M.Nonempty ∧ Mᶜ.Nonempty ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℕ∞) ≤ orbitDist x y) ∧
      (∀ i : Fin 2, ∀ x : addFreePart Bool (Fin 2 → ℤ),
        (∃ a ≤ D, freeShift ((a : ℤ) • stdBasisVec 2 i) x ∈ M) ∧
        (∃ b ≤ D, freeShift ((-(b : ℤ)) • stdBasisVec 2 i) x ∈ M)) := by
  obtain ⟨D, hD, M, hM_clop, hM_sep, hM_cov⟩ := thm_main (n := 2) (d₀ := 2) (by decide) (by decide)
  have : Nontrivial (addFreePart Bool (Fin 2 → ℤ)) := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨a, _, haM⟩ := (hM_cov 0 x₀).1
  let y := freeShift ((a : ℤ) • stdBasisVec 2 0) x₀; let e₀ := stdBasisVec 2 0
  have he₀_ne : e₀ ≠ 0 := stdBasisVec_ne_zero 0
  have he₀_norm : intVecSupNorm e₀ = 1 := by
    refine le_antisymm ?_ (by simpa [e₀] using natAbs_le_intVecSupNorm e₀ 0)
    rw [intVecSupNorm_le_iff]; intro j
    by_cases hjk : j = 0 <;> [subst hjk; skip] <;> simp [e₀, stdBasisVec_ne, *]
  have hnot : freeShift e₀ y ∉ M := fun hmem ↦ by
    have hne : y ≠ freeShift e₀ y := fun heq ↦ he₀_ne (eq_zero_of_freeShift_eq heq.symm)
    have hdist := hM_sep y haM (freeShift e₀ y) hmem hne ⟨e₀, rfl⟩
    rw [orbitDist_freeShift_eq, he₀_norm] at hdist; norm_num at hdist
  exact ⟨D, hD, M, hM_clop, ⟨y, haM⟩, ⟨freeShift e₀ y, hnot⟩, hM_sep, hM_cov⟩

end MainTheorem

end Papers.arxiv_2502_00598
