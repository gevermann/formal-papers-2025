module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2509_16872.RibbonTiling

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# Refined Petrie Pieri Rule, Good-Pair Bijection, and Empty-Base Petrie Formula

Establishes the weight-preserving bijection between good orientations of $k$-Petrie graphs and
$k$-good pairs $(\nu, \Theta)$ for arbitrary skew shapes $\lambda / \mu$, characterizes 4-connected
components of horizontal strips, deduces the refined Petrie Pieri formula and dichotomy along with
its connected specialization, and proves the $k$-core / $k$-ribbon product formula for
$\mathrm{pet}_k(\lambda, \varnothing)$.

## Main declarations

- `orientCellTail`, `orientCellHead`, `orientCellHead_lt_orientCellTail_iff`,
  `orientHead_lt_orientTail_iff_of_lt`, `goodOrientationEquivGoodPair`,
  `length_ds_goodOrientationEquivGoodPair`, `length_tilings_goodOrientationEquivGoodPair`,
  `totalHeight_goodOrientationEquivGoodPair`, `signWeight_goodOrientationEquivGoodPair`.
- `IsCellFourAdj`, `skewCellGraph`, `IsConnectedSkewShape`,
  `reachable_skewCellGraph_iff_fst_eq_of_interlacedBy`,
  `ncard_supp_connectedComponentMk_of_interlacedBy`,
  `forall_connectedComponent_card_lt_iff_of_interlacedBy`.
- `petrieNumber_eq_sum_goodPair`, `refined_jjl_dichotomy`, `jjl_connected`,
  `IsRibbonChain`, `cheng_petrieNumber_bot`, `exists_disconnected_skewShape_petrieNumber_eq_one`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):

- `thm:Cheng-unused` (§1.1): `IsRibbonChain`, `cheng_petrieNumber_bot`.
- `thm:refinedJJL` (§1.3, proof in §5): `petrieNumber_eq_sum_goodPair`, `refined_jjl_dichotomy`,
  `jjl_connected` (connected specialization discussed in §1.1),
  `exists_disconnected_skewShape_petrieNumber_eq_one`.
- `prop:translation` (§5, `sec:Ribbon`, with `prop:initial` item 2):
  `goodOrientationEquivGoodPair`, `length_ds_goodOrientationEquivGoodPair`,
  `length_tilings_goodOrientationEquivGoodPair`, `totalHeight_goodOrientationEquivGoodPair`,
  `signWeight_goodOrientationEquivGoodPair`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset
open scoped GoodPair

section OrientationBijection
/-! ### 1. Upward Edges and Weight-Preserving Bijection with Good Pairs -/

/-- The integer tail cell of row `i` in the extended $k$-Petrie graph under orientation bit `b`. -/
def orientCellTail (k : ℕ) (lam : YoungDiagram) (i : ℕ) (b : Bool) : ℤ :=
  if b then rowCell lam i + (k : ℤ) else rowCell lam i

/-- Definitional formula for `orientCellTail`. -/
theorem orientCellTail_def (k : ℕ) (lam : YoungDiagram) (i : ℕ) (b : Bool) :
    orientCellTail k lam i b = if b then rowCell lam i + (k : ℤ) else rowCell lam i := (rfl)

/-- The integer head cell of row `i` in the extended $k$-Petrie graph under orientation bit `b`. -/
def orientCellHead (k : ℕ) (lam : YoungDiagram) (i : ℕ) (b : Bool) : ℤ :=
  if b then rowCell lam i else rowCell lam i + (k : ℤ)

/-- Definitional formula for `orientCellHead`. -/
theorem orientCellHead_def (k : ℕ) (lam : YoungDiagram) (i : ℕ) (b : Bool) :
    orientCellHead k lam i b = if b then rowCell lam i else rowCell lam i + (k : ℤ) := (rfl)

/-- Applying `clusterOfCell mu n` to `orientCellTail` recovers `orientTail` on
`skewPetrieEndpoints`. -/
@[simp, grind =]
theorem clusterOfCell_orientCellTail (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i : Fin n)
    (b : Bool) : clusterOfCell mu n (orientCellTail k lam i.1 b) =
      orientTail (skewPetrieEndpoints k lam mu n i) b := by
  cases b <;> simp [orientCellTail_def, skewPetrieEndpoints_def]

/-- For `1 ≤ k`, an oriented vertical edge in the extended $k$-Petrie graph points upward
(`orientCellHead < orientCellTail`) if and only if its orientation bit is `true`. -/
@[simp, grind =]
theorem orientCellHead_lt_orientCellTail_iff {k : ℕ} (hk : 1 ≤ k) (lam : YoungDiagram) (i : ℕ)
    (b : Bool) : orientCellHead k lam i b < orientCellTail k lam i b ↔ b = true := by
  cases b <;> simp [orientCellHead_def, orientCellTail_def]; omega

/-- On any non-loop edge `(skewPetrieEndpoints k lam mu n i).1 < .2`, the cluster-level
orientation points upward (`orientHead < orientTail`) if and only if `b = true`. -/
theorem orientHead_lt_orientTail_iff_of_lt {k : ℕ} {lam mu : YoungDiagram} {n : ℕ} {i : Fin n}
    (hlt : (skewPetrieEndpoints k lam mu n i).1 < (skewPetrieEndpoints k lam mu n i).2)
    (b : Bool) : orientHead (skewPetrieEndpoints k lam mu n i) b <
      orientTail (skewPetrieEndpoints k lam mu n i) b ↔ b = true := by
  cases b
  · simp only [orientHead_false, orientTail_false, Bool.false_eq_true, iff_false, not_lt]
    exact hlt.le
  · simp [hlt]

/-- Any strictly upward cluster-level edge in `skewPetrieEndpoints` has orientation bit `true`. -/
theorem eq_true_of_orientHead_lt_orientTail {k : ℕ} {lam mu : YoungDiagram} {n : ℕ} {i : Fin n}
    {b : Bool} (hlt : orientHead (skewPetrieEndpoints k lam mu n i) b <
      orientTail (skewPetrieEndpoints k lam mu n i) b) : b = true := by
  cases b
  · exact False.elim ((not_lt_of_ge (skewPetrieEndpoints_fst_le_snd k lam mu n i))
      (by simpa using hlt))
  · rfl

private theorem intBeta_top_eq {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    lam.intBetaNumber a = rimHookStartContent lam nu + ((lam.card - nu.card : ℕ) : ℤ) := by
  have h1 := h.card_add_betaNumber hab (Nat.lt_succ_self b)
  have hle := h.le_of_rimHookRows_eq_Icc hab; have hlt := h.card_lt; zify at h1
  rw [lam.betaNumber_eq_intBetaNumber_add (by omega : a < b + 1),
    nu.betaNumber_eq_intBetaNumber_add (Nat.lt_succ_self b),
    ← rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at h1; omega
private theorem eq_of_mayaSeq_eq {μ₁ μ₂ : YoungDiagram} (h : mayaSeq μ₁ = mayaSeq μ₂) :
    μ₁ = μ₂ :=
  (YoungDiagram.shiftedBetaSet_inj.mp <| Set.ext fun z ↦ by
    rw [← mayaSeq_eq_true_iff_mem_shiftedBetaSet, ← mayaSeq_eq_true_iff_mem_shiftedBetaSet, h]).2
private theorem isBaseGraph_iff_goodOrientation_false (k : ℕ) (nu mu : YoungDiagram) (n : ℕ) :
    IsBaseGraph k nu mu n ↔ IsGoodOrientation (skewPetrieEndpoints k nu mu n) (fun _ ↦ false) := by
  rw [isBaseGraph_iff_skewPetrieEndpoints_fst_eq, isGoodOrientation_iff_exists_perm]
  simp only [orientTail_false]; refine ⟨fun h ↦ ⟨Equiv.refl _, h⟩, fun ⟨τ, hτ⟩ ↦ ?_⟩
  have hsm : StrictMono τ := fun i j hij ↦ by
    have hm := monotone_skewPetrieEndpoints_fst k nu mu n hij.le; dsimp only at hm
    rw [hτ i, hτ j, Fin.castSucc_le_castSucc_iff] at hm
    exact lt_of_le_of_ne hm fun heq ↦ hij.ne (τ.injective heq)
  have hτ_id : ∀ i : Fin n, τ i = i := fun i ↦ le_antisymm (by
    by_contra! hlt
    have hc1 : #(univ.filter fun j : Fin n ↦ i ≤ j) ≤ #(univ.filter fun j : Fin n ↦ i < τ j) :=
      Finset.card_le_card fun j hj ↦ by
        rw [mem_filter] at hj ⊢
        exact ⟨mem_univ _, hj.2.eq_or_lt.elim (fun h ↦ h ▸ hlt) (fun h ↦ hlt.trans (hsm h))⟩
    have himg : (univ.filter fun j : Fin n ↦ i < τ j) =
        (univ.filter fun r : Fin n ↦ i < r).map ⟨τ.symm, τ.symm.injective⟩ := by
      ext j; simp [mem_filter]
    have hc2 : #(univ.filter fun r : Fin n ↦ i < r) < #(univ.filter fun j : Fin n ↦ i ≤ j) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.le⟩,
         fun h ↦ lt_irrefl i (mem_filter.mp (h ▸ mem_filter.mpr ⟨mem_univ _, le_rfl⟩)).2⟩)
    rw [himg, card_map] at hc1; omega) (hsm.id_le i)
  intro i; rw [hτ i, hτ_id i]
private theorem tail_perm_of_removeRimHook {k n : ℕ} {lam lam' mu : YoungDiagram}
    (hrim : lam.IsRimHook lam') (hcard : lam.card = lam'.card + k) {a b : ℕ}
    (hab : lam.rimHookRows lam' = Finset.Icc a b) (hbn : b < n)
    {σ' : Fin n → Bool} (hfalse : ∀ r : Fin n, a ≤ r.1 → σ' r = false) :
    let aFin : Fin n := ⟨a, (hrim.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩
    let bFin : Fin n := ⟨b, hbn⟩
    (∀ r : Fin n, orientTail (skewPetrieEndpoints k lam' mu n r) (σ' r) =
      orientTail (skewPetrieEndpoints k lam mu n (Fin.cycleIcc aFin bFin r))
        (Function.update σ' aFin true (Fin.cycleIcc aFin bFin r))) ∧
    (IsGoodOrientation (skewPetrieEndpoints k lam' mu n) σ' ↔
      IsGoodOrientation (skewPetrieEndpoints k lam mu n) (Function.update σ' aFin true)) := by
  have : NeZero n := ⟨by omega⟩; intro aFin bFin; let π := Fin.cycleIcc aFin bFin
  have hle_ab : aFin ≤ bFin := Fin.le_iff_val_le_val.mpr (hrim.le_of_rimHookRows_eq_Icc hab)
  have hrc := rowCell_removeRimHook_eq_update_comp_cycleIcc hrim hab hbn
  have hrc_a : rowCell lam a + (k : ℤ) = -rimHookStartContent lam lam' := by
    have htop := intBeta_top_eq hrim hab
    rw [show lam.card - lam'.card = k by omega] at htop; rw [rowCell_def]; omega
  have htail : ∀ r : Fin n, orientTail (skewPetrieEndpoints k lam' mu n r) (σ' r) =
      orientTail (skewPetrieEndpoints k lam mu n (π r))
        (Function.update σ' aFin true (π r)) := fun r ↦ by
    have hr_rc := congrFun hrc r; dsimp only [Function.comp_apply] at hr_rc
    rcases lt_or_ge r aFin with hra | hra
    · have hπ : π r = r := Fin.cycleIcc_of_lt hra
      rw [hπ, Function.update_of_ne hra.ne]; rw [hπ, Function.update_of_ne hra.ne] at hr_rc
      rw [skewPetrieEndpoints_def, skewPetrieEndpoints_def, hr_rc]
    · rcases lt_trichotomy r bFin with hrb | rfl | hrb
      · have hπ_gt : aFin < π r := by
          rw [Fin.lt_def, Fin.cycleIcc_of_ge_of_lt hra hrb, Fin.val_add, Fin.val_one',
            Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega : r.1 + 1 < n)]; exact Nat.lt_succ_of_le hra
        rw [hfalse r hra, Function.update_of_ne hπ_gt.ne', hfalse (π r) hπ_gt.le,
          orientTail_false, orientTail_false]; rw [Function.update_of_ne hπ_gt.ne'] at hr_rc
        rw [skewPetrieEndpoints_def, skewPetrieEndpoints_def, hr_rc]
      · have hπ_b : π bFin = aFin := Fin.cycleIcc_of_last hle_ab
        rw [hπ_b, hfalse bFin hle_ab, Function.update_self, orientTail_false, orientTail_true]
        rw [hπ_b, Function.update_self] at hr_rc
        rw [skewPetrieEndpoints_def, skewPetrieEndpoints_def, hr_rc, ← hrc_a]
      · have hra_gt : aFin < r := lt_of_le_of_lt hle_ab hrb
        have hπ_gt : π r = r := Fin.cycleIcc_of_gt hrb
        rw [hπ_gt, hfalse r hra, Function.update_of_ne hra_gt.ne', hfalse r hra]
        rw [hπ_gt, Function.update_of_ne hra_gt.ne'] at hr_rc
        rw [skewPetrieEndpoints_def, skewPetrieEndpoints_def, hr_rc]
  refine ⟨htail, ?_⟩; rw [isGoodOrientation_iff, isGoodOrientation_iff]
  refine ⟨fun ⟨hne, hinj⟩ ↦ ⟨fun s ↦ ?_, fun s₁ s₂ heq ↦ ?_⟩,
    fun ⟨hne, hinj⟩ ↦ ⟨fun r ↦ ?_, fun r₁ r₂ heq ↦ ?_⟩⟩
  · have hs := htail (π.symm s); rw [Equiv.apply_symm_apply] at hs; rw [← hs]; exact hne (π.symm s)
  · dsimp only at heq; have hs₁ := htail (π.symm s₁); have hs₂ := htail (π.symm s₂)
    rw [Equiv.apply_symm_apply] at hs₁ hs₂; rw [← hs₁, ← hs₂] at heq
    exact π.symm.injective (hinj heq)
  · rw [htail r]; exact hne (π r)
  · dsimp only at heq; rw [htail r₁, htail r₂] at heq; exact π.injective (hinj heq)
private theorem card_inversions_cycleIcc_of_gt {n : ℕ} {aFin bFin : Fin n} (hle : aFin ≤ bFin)
    {t : Fin n → Fin (n + 1)} (hgt : ∀ s : Fin n, aFin < s → s ≤ bFin → t s < t aFin) :
    #(univ.inversions t) = #(univ.inversions (t ∘ Fin.cycleIcc aFin bFin)) +
      (bFin.1 - aFin.1) := by
  cases n with
  | zero => exact Fin.elim0 aFin
  | succ m =>
    let π := Fin.cycleIcc aFin bFin
    have hsucc : (t ∘ π) ∘ bFin.succAbove = t ∘ aFin.succAbove := by
      rw [Function.comp_assoc, Fin.cycleIcc_comp_succAbove aFin bFin hle]
    have ht_b : (t ∘ π) bFin = t aFin := by simp [π, Fin.cycleIcc_of_last hle]
    have hleft : #{x : Fin (m + 1) | x < bFin ∧ (t ∘ π) bFin < (t ∘ π) x} =
        #{x : Fin (m + 1) | x < aFin ∧ t aFin < t x} := by
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and, ht_b, Function.comp_apply]
      rcases lt_or_ge x aFin with hxa | hxa
      · rw [Fin.cycleIcc_of_lt hxa]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨hxa, h⟩, fun ⟨_, h⟩ ↦ ⟨lt_of_lt_of_le hxa hle, h⟩⟩
      · refine ⟨fun ⟨hxb, hlt⟩ ↦ False.elim ?_, fun ⟨hxa', _⟩ ↦ False.elim (not_lt_of_ge hxa hxa')⟩
        let x1 : Fin (m + 1) := ⟨x.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hxb) bFin.2⟩
        have hcyc : π x = x1 := Fin.ext (by
          rw [Fin.cycleIcc_of_ge_of_lt hxa hxb, Fin.val_add, Fin.val_one',
            Nat.add_mod_mod, Nat.mod_eq_of_lt x1.2])
        rw [hcyc] at hlt; exact (not_lt_of_gt (hgt x1 (Fin.lt_def.mpr (by dsimp [x1]; omega))
          (Fin.le_iff_val_le_val.mpr (by dsimp [x1]; omega)))) hlt
    have hright : #{x : Fin (m + 1) | aFin < x ∧ t x < t aFin} =
        #{x : Fin (m + 1) | bFin < x ∧ (t ∘ π) x < (t ∘ π) bFin} + (bFin.1 - aFin.1) := by
      have hsplit : (univ.filter fun x : Fin (m + 1) ↦ aFin < x ∧ t x < t aFin) =
          (univ.filter fun x : Fin (m + 1) ↦ bFin < x ∧ (t ∘ π) x < (t ∘ π) bFin) ∪
            (univ.filter fun x : Fin (m + 1) ↦ aFin < x ∧ x ≤ bFin) := by
        ext x; simp only [mem_union, mem_filter, mem_univ, true_and, ht_b, Function.comp_apply]
        rcases le_or_gt x bFin with hxb | hxb
        · simp only [not_lt_of_ge hxb, false_and, false_or]
          exact ⟨fun ⟨hxa, _⟩ ↦ ⟨hxa, hxb⟩, fun ⟨hxa, _⟩ ↦ ⟨hxa, hgt x hxa hxb⟩⟩
        · rw [Fin.cycleIcc_of_gt hxb]; simp only [not_le_of_gt hxb, and_false, or_false]
          exact ⟨fun ⟨_, ht⟩ ↦ ⟨hxb, ht⟩, fun ⟨_, ht⟩ ↦ ⟨lt_of_le_of_lt hle hxb, ht⟩⟩
      have hdisj : Disjoint
          (univ.filter fun x : Fin (m + 1) ↦ bFin < x ∧ (t ∘ π) x < (t ∘ π) bFin)
          (univ.filter fun x : Fin (m + 1) ↦ aFin < x ∧ x ≤ bFin) :=
        disjoint_left.mpr fun _ hx1 hx2 ↦
          (not_le_of_gt (mem_filter.mp hx1).2.1) (mem_filter.mp hx2).2.2
      have hcard_mid : #(univ.filter fun x : Fin (m + 1) ↦ aFin < x ∧ x ≤ bFin) =
          bFin.1 - aFin.1 := by
        rw [← Nat.card_Ioc aFin.1 bFin.1]; exact Finset.card_bij (fun x _ ↦ x.1)
          (fun x hx ↦ Finset.mem_Ioc.mpr
            ⟨Fin.lt_def.mp (mem_filter.mp hx).2.1, Fin.le_iff_val_le_val.mp (mem_filter.mp hx).2.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ ⟨⟨r, lt_of_le_of_lt (Finset.mem_Ioc.mp hr).2 bFin.2⟩,
            mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioc.mp hr).1,
              Fin.le_iff_val_le_val.mpr (Finset.mem_Ioc.mp hr).2⟩, rfl⟩)
      rw [hsplit, card_union_of_disjoint hdisj, hcard_mid]
    have h1 := Finset.card_univ_inversions_eq_comp_succAbove t aFin
    have h2 := Finset.card_univ_inversions_eq_comp_succAbove (t ∘ π) bFin
    rw [hsucc, hleft] at h2; dsimp only [π] at h2 hright; omega
private structure MaxTrueStep (k n : ℕ) (lam mu : YoungDiagram) (i : Fin n) (σ : Fin n → Bool) where
  (lam' : YoungDiagram) (b : ℕ) (hbn : b < n) (hrim : lam.IsRimHook lam')
  (hcard : lam.card = lam'.card + k) (hab : lam.rimHookRows lam' = Finset.Icc i.1 b)
  (hstart : rimHookStartContent lam lam' = -(rowCell lam i.1 + (k : ℤ)))
  (hgood : IsGoodOrientation (skewPetrieEndpoints k lam' mu n) (Function.update σ i false))
private noncomputable def removeAtMaxTrue {k n : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (σ : GoodOrientation (skewPetrieEndpoints k lam mu n))
    {i : Fin n} (hi_true : σ.1 i = true) (hi_max : ∀ j : Fin n, i < j → σ.1 j = false) :
    MaxTrueStep k n lam mu i σ.1 := by
  have ⟨hne_last, hinj_σ⟩ := (isGoodOrientation_iff _ _).mp σ.2; let m : ℤ := rowCell lam i.1 + k
  have htail_ne : clusterOfCell mu n m ≠ Fin.last n := by
    have h := hne_last i; rwa [hi_true, orientTail_true, skewPetrieEndpoints_def] at h
  have hm_lt : m < (n : ℤ) := by
    by_contra! hge; exact htail_ne (clusterOfCell_eq_last_of_le mu m hge)
  have hmaya_false : mayaSeq lam (-m) = false := by
    rw [Bool.eq_false_iff, ne_eq]; intro htrue
    obtain ⟨j, hj⟩ := (mayaSeq_eq_true_iff_exists_rowCell hlam hm_lt).mp htrue
    have hij_lt : i < j := by
      by_contra! hji; have hm_le := (strictMono_rowCell lam).monotone (Fin.le_iff_val_le_val.mp hji)
      rw [hj] at hm_le; dsimp [m] at hm_le; omega
    have heq_tail : orientTail (skewPetrieEndpoints k lam mu n j) (σ.1 j) =
        orientTail (skewPetrieEndpoints k lam mu n i) (σ.1 i) := by
      rw [hi_max j hij_lt, hi_true, orientTail_false, orientTail_true, skewPetrieEndpoints_def,
        skewPetrieEndpoints_def, hj]
    exact hij_lt.ne (hinj_σ heq_tail).symm
  have hnot_range : lam.intBetaNumber i.1 - (k : ℤ) ∉ Set.range lam.intBetaNumber := by
    rintro ⟨r, hr⟩
    have hm_eq : -m = lam.intBetaNumber i.1 - (k : ℤ) := by dsimp [m]; rw [rowCell_def]; ring
    exact Bool.false_ne_true
      (hmaya_false ▸ (mayaSeq_eq_true_iff lam (-m)).mpr ⟨r, hr.trans hm_eq.symm⟩)
  let hex := (lam.exists_mem_and_hookLength_eq_iff i.1 hk).mpr hnot_range
  let col := Classical.choose hex; have ⟨hmem, hhook⟩ := Classical.choose_spec hex
  let lam' := lam.removeRimHook (i.1, col)
  have hrim : lam.IsRimHook lam' := YoungDiagram.isRimHook_removeRimHook hmem
  have hcard : lam.card = lam'.card + k := by
    have hc := YoungDiagram.card_removeRimHook_add_hookLength hmem
    dsimp only [lam', col] at *; rw [hhook] at hc; omega
  have hlt_col : i.1 < lam.colLen col := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hcol_le : lam.colLen col ≤ n := (lam.colLen_anti 0 col (Nat.zero_le col)).trans hlam
  let b := lam.colLen col - 1; have hbn : b < n := by omega
  have hab : lam.rimHookRows lam' = Finset.Icc i.1 b := YoungDiagram.rimHookRows_removeRimHook hmem
  have hstart : rimHookStartContent lam lam' = -m := by
    have htop := intBeta_top_eq hrim hab
    rw [show lam.card - lam'.card = k by omega] at htop; dsimp [m]; rw [rowCell_def]; omega
  have hfalse : ∀ r : Fin n, i.1 ≤ r.1 → Function.update σ.1 i false r = false := fun r hri ↦ by
    by_cases hrei : r = i
    · subst hrei; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hrei]; exact hi_max r (lt_of_le_of_ne hri (Ne.symm hrei))
  have hupd_back : Function.update (Function.update σ.1 i false) i true = σ.1 := by
    funext r; by_cases hrei : r = i
    · subst hrei; simp [hi_true]
    · simp [hrei]
  have hiff := (tail_perm_of_removeRimHook (mu := mu) hrim hcard hab hbn hfalse).2
  rw [hupd_back] at hiff; exact ⟨lam', b, hbn, hrim, hcard, hab, hstart, hiff.mpr σ.2⟩
private theorem filter_update_false_eq_erase {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (univ.filter fun j ↦ Function.update f i false j = true) =
      (univ.filter fun j ↦ f j = true).erase i := by
  ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]
private theorem max'_filter_true_spec {n : ℕ} {f : Fin n → Bool}
    (h : (univ.filter fun j : Fin n ↦ f j = true).Nonempty) :
    f ((univ.filter fun j ↦ f j = true).max' h) = true ∧
      ∀ j : Fin n, (univ.filter fun r ↦ f r = true).max' h < j → f j = false :=
  ⟨(mem_filter.mp (max'_mem _ h)).2, fun j hij ↦ by
    rw [Bool.eq_false_iff, ne_eq]
    exact fun htr ↦ (not_le_of_gt hij) (le_max' _ j (mem_filter.mpr ⟨mem_univ j, htr⟩))⟩
private def chainHeightSum : YoungDiagram → List YoungDiagram → ℕ
  | _, [] => 0
  | cur, next :: rest => next.rimHookHeight cur + chainHeightSum next rest
private theorem chainHeightSum_append_singleton (cur lam : YoungDiagram) (ds : List YoungDiagram) :
    chainHeightSum cur (ds ++ [lam]) =
      chainHeightSum cur ds + lam.rimHookHeight ((cur :: ds).getLast (List.cons_ne_nil _ _)) := by
  induction ds generalizing cur with
  | nil => simp [chainHeightSum]
  | cons d rest ih =>
    simp [chainHeightSum, ih d, List.getLast_cons (List.cons_ne_nil d rest), Nat.add_assoc]
private theorem isLeftJustifiedChain_snoc_iff {k : ℕ} {base lam cur lam' : YoungDiagram}
    {ds' : List YoungDiagram} (hlast : (cur :: ds').getLast (List.cons_ne_nil _ _) = lam') :
    IsLeftJustifiedChain k base lam cur (ds' ++ [lam]) ↔
      IsLeftJustifiedChain k base lam' cur ds' ∧ IsLeftJustifiedRimHook k base lam' lam ∧
      (ds' ≠ [] → rimHookStartContent lam lam' <
        rimHookStartContent lam' ((cur :: ds'.dropLast).getLast (List.cons_ne_nil _ _))) := by
  induction ds' generalizing cur with
  | nil =>
    rw [List.getLast_singleton] at hlast; subst hlast
    simp [isLeftJustifiedChain_cons, isLeftJustifiedChain_nil]
  | cons d rest ih =>
    cases rest with
    | nil =>
      rw [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
      simp only [List.cons_append, List.nil_append, isLeftJustifiedChain_cons, List.head?_cons,
        Option.mem_def, Option.some.injEq, forall_eq', List.head?_nil, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, isLeftJustifiedChain_nil, and_true,
        List.dropLast_singleton, List.getLast_singleton, ne_eq, List.cons_ne_nil,
        not_false_eq_true, forall_const]; tauto
    | cons d₂ rest' =>
      rw [List.getLast_cons (List.cons_ne_nil d (d₂ :: rest'))] at hlast
      have hlast2 : (cur :: (d :: d₂ :: rest').dropLast).getLast (List.cons_ne_nil _ _) =
          (d :: (d₂ :: rest').dropLast).getLast (List.cons_ne_nil _ _) := by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil d₂ rest')]
        exact List.getLast_cons (by simp)
      rw [List.cons_append, isLeftJustifiedChain_cons,
        isLeftJustifiedChain_cons k base lam' cur d (d₂ :: rest')]
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
      rw [← List.cons_append, hlast2, ih hlast]
      simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, forall_const]; tauto
private noncomputable def orientToGoodPair {k n : ℕ} (hk : 1 ≤ k) (mu : YoungDiagram)
    (hmu : mu.colLen 0 ≤ n) (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n)
    (σ : GoodOrientation (skewPetrieEndpoints k lam mu n)) :
    { p : GoodPair k lam mu // p.ds.length = σ.size ∧ chainHeightSum p.nu p.ds = σ.invCount ∧
      (∀ r : Fin n, (∀ j : Fin n, σ.1 j = true → rowCell lam j.1 + (k : ℤ) ≤ rowCell lam r.1) →
        p.nu.rowLen r.1 = lam.rowLen r.1) ∧
      (p.ds ≠ [] → ∃ imax : Fin n, σ.1 imax = true ∧
        rimHookStartContent lam ((p.nu :: p.ds.dropLast).getLast (List.cons_ne_nil _ _)) =
          -(rowCell lam imax.1 + (k : ℤ))) } :=
  if hS_ne : (univ.filter fun j : Fin n ↦ σ.1 j = true).Nonempty then by
    let imax := (univ.filter fun j : Fin n ↦ σ.1 j = true).max' hS_ne
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) imax.2)⟩
    have himax_true : σ.1 imax = true := (max'_filter_true_spec hS_ne).1
    have himax_max : ∀ j : Fin n, imax < j → σ.1 j = false := (max'_filter_true_spec hS_ne).2
    let R := removeAtMaxTrue hk hlam σ himax_true himax_max
    let σ' : GoodOrientation (skewPetrieEndpoints k R.lam' mu n) :=
      ⟨Function.update σ.1 imax false, R.hgood⟩
    have hsize_succ : σ.size = σ'.size + 1 := by
      rw [GoodOrientation.size_def, GoodOrientation.size_def,
        show (univ.filter fun j : Fin n ↦ σ'.1 j = true) = _ from
          filter_update_false_eq_erase σ.1 imax,
        card_erase_of_mem (mem_filter.mpr ⟨mem_univ imax, himax_true⟩)]
      have := card_pos.mpr hS_ne; omega
    have : σ'.size < σ.size := by omega
    have hlam' : R.lam'.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le R.hrim.le 0).trans hlam
    obtain ⟨p', hlen', hht', hrow_inv', hlast'⟩ := orientToGoodPair hk mu hmu R.lam' hlam' σ'
    let bFin : Fin n := ⟨R.b, R.hbn⟩
    have hle_ib : imax ≤ bFin := Fin.le_iff_val_le_val.mpr (R.hrim.le_of_rimHookRows_eq_Icc R.hab)
    have hrc := rowCell_removeRimHook_eq_update_comp_cycleIcc R.hrim R.hab R.hbn
    have hrc_b : rowCell R.lam' R.b = rowCell lam imax.1 + (k : ℤ) := by
      have hb_rc := congrFun hrc bFin; dsimp only [Function.comp_apply] at hb_rc
      rwa [Fin.cycleIcc_of_last hle_ib, Function.update_self, R.hstart, neg_neg] at hb_rc
    have hσ'_lt : ∀ j : Fin n, σ'.1 j = true → j < imax := fun j hj ↦ by
      dsimp only [σ'] at hj
      by_cases hji : j = imax
      · subst hji; simp at hj
      · rw [Function.update_of_ne hji] at hj
        exact lt_of_le_of_ne (le_max' _ j (mem_filter.mpr ⟨mem_univ j, hj⟩)) hji
    have hnu_b : p'.nu.rowLen R.b = R.lam'.rowLen R.b := hrow_inv' bFin fun j hj ↦ by
      have hji := hσ'_lt j hj; have hj_rc := congrFun hrc j
      dsimp only [Function.comp_apply] at hj_rc
      rw [Fin.cycleIcc_of_lt hji, Function.update_of_ne hji.ne] at hj_rc
      change rowCell R.lam' j.1 + (k : ℤ) ≤ rowCell R.lam' R.b
      rw [hj_rc, hrc_b]; have := strictMono_rowCell lam hji; omega
    have hstep : IsLeftJustifiedRimHook k p'.nu R.lam' lam :=
      (isLeftJustifiedRimHook_iff _ _ _ _).mpr
        ⟨R.hrim, R.hcard, by rw [rimHookBottomRow_eq_of_rimHookRows_eq_Icc R.hrim R.hab, hnu_b]⟩
    have hp'_last : (p'.nu :: p'.ds).getLast (List.cons_ne_nil _ _) = R.lam' :=
      (isLeftJustifiedChain_iff_pairwise _ _ _ _ _).mp p'.isLeftJustifiedChain |>.1
    have hord : p'.ds ≠ [] → rimHookStartContent lam R.lam' <
        rimHookStartContent R.lam'
          ((p'.nu :: p'.ds.dropLast).getLast (List.cons_ne_nil _ _)) := fun hne ↦ by
      obtain ⟨jmax, hj_true, hj_start⟩ := hlast' hne; have hji := hσ'_lt jmax hj_true
      have hj_rc := congrFun hrc jmax; dsimp only [Function.comp_apply] at hj_rc
      rw [Fin.cycleIcc_of_lt hji, Function.update_of_ne hji.ne] at hj_rc
      rw [R.hstart, hj_start, hj_rc]; have := strictMono_rowCell lam hji; omega
    have hch_lam : IsLeftJustifiedChain k p'.nu lam p'.nu (p'.ds ++ [lam]) :=
      (isLeftJustifiedChain_snoc_iff hp'_last).mpr ⟨p'.isLeftJustifiedChain, hstep, hord⟩
    let p : GoodPair k lam mu := GoodPair.mk p'.nu (p'.ds ++ [lam]) p'.interlaced hch_lam
    have hinv_eq : σ.invCount = σ'.invCount + lam.rimHookHeight R.lam' := by
      have hfalse : ∀ r : Fin n, imax.1 ≤ r.1 → σ'.1 r = false := fun r hri ↦ by
        dsimp only [σ']
        by_cases hrei : r = imax
        · subst hrei; exact Function.update_self _ _ _
        · rw [Function.update_of_ne hrei]; exact himax_max r (lt_of_le_of_ne hri (Ne.symm hrei))
      have hupd_back : Function.update σ'.1 imax true = σ.1 := by
        funext r; by_cases hrei : r = imax
        · subst hrei; simp [himax_true]
        · simp [σ', hrei]
      have ht_perm := (tail_perm_of_removeRimHook (mu := mu) R.hrim R.hcard R.hab R.hbn hfalse).1
      let t := fun j : Fin n ↦ orientTail (skewPetrieEndpoints k lam mu n j) (σ.1 j)
      let t' := fun j : Fin n ↦ orientTail (skewPetrieEndpoints k R.lam' mu n j) (σ'.1 j)
      have ht'_eq : t' = t ∘ Fin.cycleIcc imax bFin := funext fun r ↦ by
        have h1 := ht_perm r; rwa [hupd_back] at h1
      have ⟨_, hinj_σ⟩ := (isGoodOrientation_iff _ _).mp σ.2
      have hgt : ∀ x : Fin n, imax < x → x ≤ bFin → t x < t imax := fun x hxi hxb ↦ by
        let xprev : Fin n := ⟨x.1 - 1, by omega⟩
        have hxprev_lt : xprev < bFin := Fin.lt_def.mpr (by dsimp [xprev]; omega)
        have hxprev_ge : imax ≤ xprev := Fin.le_iff_val_le_val.mpr (by dsimp [xprev]; omega)
        have hxp1 : xprev.1 + 1 = x.1 := by dsimp [xprev]; omega
        have hπ_xp : Fin.cycleIcc imax bFin xprev = x := Fin.ext (by
          rw [Fin.cycleIcc_of_ge_of_lt hxprev_ge hxprev_lt, Fin.val_add, Fin.val_one',
            Nat.add_mod_mod, hxp1, Nat.mod_eq_of_lt x.2])
        have hrc_xp := congrFun hrc xprev; dsimp only [Function.comp_apply] at hrc_xp
        change Fin.cycleIcc imax bFin xprev = x at hπ_xp
        rw [hπ_xp, Function.update_of_ne hxi.ne'] at hrc_xp
        have hlt_rc : rowCell lam x.1 < rowCell lam imax.1 + (k : ℤ) := by
          have hsm_xp : rowCell R.lam' xprev.1 < rowCell R.lam' R.b :=
            strictMono_rowCell R.lam' hxprev_lt
          omega
        have hle_cl : t x ≤ t imax := by
          dsimp [t]; rw [himax_max x hxi, himax_true, orientTail_false, orientTail_true,
            skewPetrieEndpoints_def, skewPetrieEndpoints_def]
          exact monotone_clusterOfCell mu n hlt_rc.le
        exact lt_of_le_of_ne hle_cl fun heq ↦ hxi.ne' (hinj_σ heq)
      rw [GoodOrientation.invCount_def, GoodOrientation.invCount_def]
      change #(univ.inversions t) = #(univ.inversions t') + lam.rimHookHeight R.lam'
      rw [ht'_eq, card_inversions_cycleIcc_of_gt hle_ib hgt,
        YoungDiagram.rimHookHeight_eq_sub R.hab]
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · rw [GoodPair.ds_mk, List.length_append, List.length_singleton, hlen', hsize_succ]
    · rw [GoodPair.nu_mk, GoodPair.ds_mk, chainHeightSum_append_singleton, hp'_last, hht', hinv_eq]
    · intro r hr_cond; rw [GoodPair.nu_mk]; have hm_le := hr_cond imax himax_true
      have hb_lt_r : R.b < r.1 := by
        have hrow_b := YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc R.hab
          (R.hrim.le_of_rimHookRows_eq_Icc R.hab) le_rfl
        have hrc_lt : rowCell lam R.b < rowCell R.lam' R.b := by
          rw [rowCell_apply, rowCell_apply]; omega
        rw [hrc_b] at hrc_lt; by_contra! hrb
        exact (not_le_of_gt (lt_of_lt_of_le hrc_lt hm_le)) ((strictMono_rowCell lam).monotone hrb)
      have hr_gt_bFin : bFin < r := Fin.lt_def.mpr hb_lt_r
      have hr_gt_i : imax < r := lt_of_le_of_lt hle_ib hr_gt_bFin
      have hrc_r : rowCell R.lam' r.1 = rowCell lam r.1 := by
        have h1 := congrFun hrc r; dsimp only [Function.comp_apply] at h1
        rwa [Fin.cycleIcc_of_gt hr_gt_bFin, Function.update_of_ne hr_gt_i.ne'] at h1
      have hrl_eq : R.lam'.rowLen r.1 = lam.rowLen r.1 :=
        YoungDiagram.rowLen_eq_of_notMem_rimHookRows R.hrim.le (by rw [R.hab, mem_Icc]; omega)
      refine (hrow_inv' r fun j hj ↦ ?_).trans hrl_eq
      have hji := hσ'_lt j hj; have hj_rc := congrFun hrc j
      dsimp only [Function.comp_apply] at hj_rc
      rw [Fin.cycleIcc_of_lt hji, Function.update_of_ne hji.ne] at hj_rc
      have hj_tr : σ.1 j = true := by
        dsimp only [σ'] at hj; rwa [Function.update_of_ne hji.ne] at hj
      rw [hj_rc, hrc_r]; exact hr_cond j hj_tr
    · intro _; rw [GoodPair.nu_mk, GoodPair.ds_mk, List.dropLast_concat, hp'_last]
      exact ⟨imax, himax_true, R.hstart⟩
  else by
    have hall_false : σ.1 = fun _ ↦ false := funext fun j ↦ by
      rw [Bool.eq_false_iff, ne_eq]; exact fun htr ↦ hS_ne ⟨j, mem_filter.mpr ⟨mem_univ j, htr⟩⟩
    have hinter : lam.InterlacedBy mu := (isBaseGraph_iff_interlacedBy k hlam hmu).mp
      ((isBaseGraph_iff_goodOrientation_false k lam mu n).mpr (hall_false ▸ σ.2))
    let p₀ : GoodPair k lam mu := GoodPair.mk lam [] hinter (by simp)
    have hsize0 : σ.size = 0 := by
      rw [GoodOrientation.size_def, Finset.not_nonempty_iff_eq_empty.mp hS_ne, card_empty]
    have hinv0 : σ.invCount = 0 := by
      rw [GoodOrientation.invCount_def]
      have hmono : Monotone
          (fun j : Fin n ↦ orientTail (skewPetrieEndpoints k lam mu n j) (σ.1 j)) :=
        fun _ _ hj ↦ by
          simp only [hall_false, orientTail_false]
          exact monotone_skewPetrieEndpoints_fst k lam mu n hj
      rw [Finset.inversions_eq_empty_of_monotone hmono, card_empty]
    refine ⟨p₀, by simp [p₀, hsize0], by simp [p₀, chainHeightSum, hinv0],
      fun r _ ↦ by simp [p₀], fun hne ↦ by simp [p₀] at hne⟩
termination_by σ.size
private theorem orientToGoodPair_congr {k n : ℕ} (hk : 1 ≤ k) (mu : YoungDiagram)
    (hmu : mu.colLen 0 ≤ n) {lam₁ lam₂ : YoungDiagram} (hlam : lam₁ = lam₂)
    (h₁ : lam₁.colLen 0 ≤ n) (h₂ : lam₂.colLen 0 ≤ n)
    {σ₁ : GoodOrientation (skewPetrieEndpoints k lam₁ mu n)}
    {σ₂ : GoodOrientation (skewPetrieEndpoints k lam₂ mu n)} (hσ : σ₁.1 = σ₂.1) :
    (orientToGoodPair hk mu hmu lam₁ h₁ σ₁).1.nu =
      (orientToGoodPair hk mu hmu lam₂ h₂ σ₂).1.nu ∧
    (orientToGoodPair hk mu hmu lam₁ h₁ σ₁).1.ds =
      (orientToGoodPair hk mu hmu lam₂ h₂ σ₂).1.ds := by
  subst hlam; have : σ₁ = σ₂ := Subtype.ext hσ; subst this; exact ⟨rfl, rfl⟩
private noncomputable def goodPairToOrient {k n : ℕ} (hk : 1 ≤ k) (mu : YoungDiagram)
    (hmu : mu.colLen 0 ≤ n) (lam nu : YoungDiagram) (ds : List YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (hinter : nu.InterlacedBy mu)
    (hch : IsLeftJustifiedChain k nu lam nu ds) :
    { σ : GoodOrientation (skewPetrieEndpoints k lam mu n) // σ.size = ds.length ∧
      (ds ≠ [] → ∀ r : Fin n, σ.1 r = true → rowCell lam r.1 + (k : ℤ) ≤
        -rimHookStartContent lam ((nu :: ds.dropLast).getLast (List.cons_ne_nil _ _))) ∧
      (orientToGoodPair hk mu hmu lam hlam σ).1 = GoodPair.mk nu ds hinter hch } :=
  if hds : ds = [] then by
    subst hds; have hnu_eq : nu = lam := (isLeftJustifiedChain_nil k nu lam nu).mp hch
    subst hnu_eq
    let σ₀ : GoodOrientation (skewPetrieEndpoints k nu mu n) :=
      ⟨fun _ ↦ false, (isBaseGraph_iff_goodOrientation_false k nu mu n).mp
        ((isBaseGraph_iff_interlacedBy k hlam hmu).mpr hinter)⟩
    have hnot_ne : ¬ (univ.filter fun j : Fin n ↦ σ₀.1 j = true).Nonempty := by simp [σ₀]
    refine ⟨σ₀, by simp [σ₀, GoodOrientation.size_def], fun hne ↦ (hne rfl).elim, ?_⟩
    rw [orientToGoodPair, dite_eq_right hnot_ne]
  else by
    let ds' := ds.dropLast
    have hlast_ds : ds.getLast hds = lam :=
      (List.getLast_cons hds).symm.trans
        ((isLeftJustifiedChain_iff_pairwise k nu lam nu ds).mp hch).1
    have hds_eq : ds = ds' ++ [lam] := by
      rw [← hlast_ds]; exact (List.dropLast_append_getLast hds).symm
    have : ds'.length < ds.length := by
      have := congrArg List.length hds_eq; simp at this; omega
    let lam' := (nu :: ds').getLast (List.cons_ne_nil _ _)
    obtain ⟨hch', hstep, hord⟩ :=
      (isLeftJustifiedChain_snoc_iff (lam' := lam') rfl).mp (hds_eq ▸ hch)
    obtain ⟨hrim, hcard, _⟩ := (isLeftJustifiedRimHook_iff _ _ _ _).mp hstep
    have hlam' : lam'.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hrim.le 0).trans hlam
    obtain ⟨σ', hsize', hbound', hrec'⟩ := goodPairToOrient hk mu hmu lam' nu ds' hlam' hinter hch'
    let hex_ab := hrim.exists_rimHookRows_eq_Icc; let a := hex_ab.choose
    let b := hex_ab.choose_spec.choose; have hle_ab : a ≤ b := hex_ab.choose_spec.choose_spec.1
    have hab : lam.rimHookRows lam' = Icc a b := hex_ab.choose_spec.choose_spec.2
    have hbn : b < n := (hrim.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hlam
    have : NeZero n := ⟨by omega⟩
    let aFin : Fin n := ⟨a, hle_ab.trans_lt hbn⟩; let bFin : Fin n := ⟨b, hbn⟩
    have hrc := rowCell_removeRimHook_eq_update_comp_cycleIcc hrim hab hbn
    have hrc_a : rowCell lam a + (k : ℤ) = -rimHookStartContent lam lam' := by
      have htop := intBeta_top_eq hrim hab
      rw [show lam.card - lam'.card = k by omega] at htop; rw [rowCell_def]; omega
    have hstrict : ∀ r : Fin n, σ'.1 r = true →
        rowCell lam' r.1 + (k : ℤ) < -rimHookStartContent lam lam' := fun r hr ↦ by
      by_cases hds'_ne : ds' = []
      · rw [hds'_ne, List.length_nil] at hsize'
        have : 0 < σ'.size := by
          rw [GoodOrientation.size_def]; exact card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
        omega
      · have := hbound' hds'_ne r hr; have := hord hds'_ne; omega
    have hfalse : ∀ r : Fin n, a ≤ r.1 → σ'.1 r = false := fun r hra ↦ by
      rw [Bool.eq_false_iff, ne_eq]; intro htr
      have hlt_m := hstrict r htr; have hr_rc := congrFun hrc r
      dsimp only [Function.comp_apply] at hr_rc
      have hle_fin : aFin ≤ bFin := Fin.le_iff_val_le_val.mpr hle_ab
      rcases lt_trichotomy r bFin with hrb | rfl | hrb
      · have hπ_gt : aFin < Fin.cycleIcc aFin bFin r := by
          rw [Fin.lt_def, Fin.cycleIcc_of_ge_of_lt hra hrb, Fin.val_add, Fin.val_one',
            Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega : r.1 + 1 < n)]; exact Nat.lt_succ_of_le hra
        rw [Function.update_of_ne hπ_gt.ne'] at hr_rc
        have := strictMono_rowCell lam hπ_gt; dsimp only [aFin] at *; omega
      · rw [Fin.cycleIcc_of_last hle_fin, Function.update_self] at hr_rc; omega
      · have hb_rc := congrFun hrc bFin; dsimp only [Function.comp_apply] at hb_rc
        rw [Fin.cycleIcc_of_last hle_fin, Function.update_self] at hb_rc
        have := strictMono_rowCell lam' hrb; omega
    let σ : GoodOrientation (skewPetrieEndpoints k lam mu n) :=
      ⟨Function.update σ'.1 aFin true,
        (tail_perm_of_removeRimHook (mu := mu) hrim hcard hab hbn hfalse).2.mp σ'.2⟩
    have ha_false : σ'.1 aFin = false := hfalse aFin le_rfl
    have hS_ne : (univ.filter fun j : Fin n ↦ σ.1 j = true).Nonempty :=
      ⟨aFin, mem_filter.mpr ⟨mem_univ aFin, Function.update_self _ _ _⟩⟩
    have himax_eq : (univ.filter fun j : Fin n ↦ σ.1 j = true).max' hS_ne = aFin :=
      (max'_eq_iff _ _ aFin).mpr ⟨mem_filter.mpr ⟨mem_univ aFin, Function.update_self _ _ _⟩,
        fun r hr ↦ by
          by_contra! hgt; have htr := (mem_filter.mp hr).2
          rw [show σ.1 r = σ'.1 r from Function.update_of_ne hgt.ne' _ _, hfalse r hgt.le] at htr
          exact Bool.false_ne_true htr⟩
    have hsize_σ : σ.size = ds.length := by
      have hins : (univ.filter fun r : Fin n ↦ σ.1 r = true) =
          insert aFin (univ.filter fun r : Fin n ↦ σ'.1 r = true) := by
        ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, σ]
        by_cases hra : r = aFin
        · subst hra; simp
        · simp [hra]
      rw [GoodOrientation.size_def, hins, card_insert_of_notMem (by simp [ha_false]),
        ← GoodOrientation.size_def, hsize', hds_eq, List.length_append, List.length_singleton]
    refine ⟨σ, hsize_σ, fun _ r hr_tr ↦ ?_, ?_⟩
    · have hr_le : r ≤ aFin := by
        by_contra! hgt
        rw [show σ.1 r = σ'.1 r from Function.update_of_ne hgt.ne' _ _, hfalse r hgt.le] at hr_tr
        exact Bool.false_ne_true hr_tr
      have hm := (strictMono_rowCell lam).monotone (Fin.le_iff_val_le_val.mp hr_le)
      change rowCell lam r.1 + (k : ℤ) ≤ -rimHookStartContent lam lam'
      dsimp only [aFin] at hm; omega
    · rw [orientToGoodPair, dite_eq_left hS_ne]; dsimp only
      let R := removeAtMaxTrue hk hlam σ (max'_filter_true_spec hS_ne).1
        (max'_filter_true_spec hS_ne).2
      have hlam''_eq : R.lam' = lam' := eq_of_mayaSeq_eq <| funext fun z ↦ by
        rw [mayaSeq_removeRimHook R.hrim, mayaSeq_removeRimHook hrim]
        have hs_eq : rimHookStartContent lam R.lam' = rimHookStartContent lam lam' := by
          rw [R.hstart, himax_eq]; dsimp only [aFin]; omega
        have hc_eq : lam.card - R.lam'.card = lam.card - lam'.card := by have := R.hcard; omega
        rw [hs_eq, hc_eq]
      have hupd_eq : Function.update σ.1 ((univ.filter fun j : Fin n ↦ σ.1 j = true).max' hS_ne)
          false = σ'.1 := by
        rw [himax_eq]; funext r; by_cases hra : r = aFin
        · subst hra; simp [ha_false]
        · simp [σ, hra]
      obtain ⟨hc_nu, hc_ds⟩ := orientToGoodPair_congr hk mu hmu hlam''_eq
        ((YoungDiagram.colLen_le_of_le R.hrim.le 0).trans hlam) hlam'
        (σ₁ := ⟨Function.update σ.1 _ false, R.hgood⟩) (σ₂ := σ') hupd_eq
      apply GoodPair.ext
      · rw [GoodPair.nu_mk, hc_nu, hrec', GoodPair.nu_mk, GoodPair.nu_mk]
      · rw [GoodPair.ds_mk, hc_ds, hrec', GoodPair.ds_mk, GoodPair.ds_mk, ← hds_eq]
termination_by ds.length
private theorem orientToGoodPair_injective {k n : ℕ} (hk : 1 ≤ k) (mu : YoungDiagram)
    (hmu : mu.colLen 0 ≤ n) :
    ∀ (s : ℕ) (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n)
      (σ₁ σ₂ : GoodOrientation (skewPetrieEndpoints k lam mu n)), σ₁.size = s →
      (orientToGoodPair hk mu hmu lam hlam σ₁).1 = (orientToGoodPair hk mu hmu lam hlam σ₂).1 →
      σ₁ = σ₂
  | 0, lam, hlam, σ₁, σ₂, hs₁, heq => by
    have hs₂ : σ₂.size = 0 := by
      rw [← (orientToGoodPair hk mu hmu lam hlam σ₂).2.1, ← heq,
        (orientToGoodPair hk mu hmu lam hlam σ₁).2.1, hs₁]
    apply Subtype.ext; funext j
    have hf : ∀ (σ : GoodOrientation (skewPetrieEndpoints k lam mu n)),
        σ.size = 0 → σ.1 j = false := fun σ hs ↦ by
      rw [Bool.eq_false_iff, ne_eq]; intro htr
      have : 0 < σ.size := by
        rw [GoodOrientation.size_def]; exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, htr⟩⟩
      omega
    rw [hf σ₁ hs₁, hf σ₂ hs₂]
  | s + 1, lam, hlam, σ₁, σ₂, hs₁, heq => by
    have hs₂ : σ₂.size = s + 1 := by
      rw [← (orientToGoodPair hk mu hmu lam hlam σ₂).2.1, ← heq,
        (orientToGoodPair hk mu hmu lam hlam σ₁).2.1, hs₁]
    have hne₁ : (univ.filter fun j : Fin n ↦ σ₁.1 j = true).Nonempty := by
      rw [← card_pos, ← GoodOrientation.size_def]; omega
    have hne₂ : (univ.filter fun j : Fin n ↦ σ₂.1 j = true).Nonempty := by
      rw [← card_pos, ← GoodOrientation.size_def]; omega
    rw [orientToGoodPair, dite_eq_left hne₁, orientToGoodPair, dite_eq_left hne₂] at heq
    dsimp only at heq
    let i₁ := (univ.filter fun j : Fin n ↦ σ₁.1 j = true).max' hne₁
    let i₂ := (univ.filter fun j : Fin n ↦ σ₂.1 j = true).max' hne₂
    let R₁ := removeAtMaxTrue hk hlam σ₁ (max'_filter_true_spec hne₁).1
      (max'_filter_true_spec hne₁).2
    let R₂ := removeAtMaxTrue hk hlam σ₂ (max'_filter_true_spec hne₂).1
      (max'_filter_true_spec hne₂).2
    let l₁ : R₁.lam'.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le R₁.hrim.le 0).trans hlam
    let l₂ : R₂.lam'.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le R₂.hrim.le 0).trans hlam
    let σ'₁ : GoodOrientation (skewPetrieEndpoints k R₁.lam' mu n) :=
      ⟨Function.update σ₁.1 i₁ false, R₁.hgood⟩
    let σ'₂ : GoodOrientation (skewPetrieEndpoints k R₂.lam' mu n) :=
      ⟨Function.update σ₂.1 i₂ false, R₂.hgood⟩
    let r₁ := orientToGoodPair hk mu hmu R₁.lam' l₁ σ'₁
    let r₂ := orientToGoodPair hk mu hmu R₂.lam' l₂ σ'₂
    have hnu_eq : r₁.1.nu = r₂.1.nu := by simpa using congrArg GoodPair.nu heq
    have hds_eq : r₁.1.ds = r₂.1.ds := by
      have h := congrArg GoodPair.ds heq; rw [GoodPair.ds_mk, GoodPair.ds_mk] at h
      exact List.append_cancel_right h
    have hlam'_eq : R₁.lam' = R₂.lam' := by
      have hl₁ := (isLeftJustifiedChain_iff_pairwise _ _ _ _ _).mp r₁.1.isLeftJustifiedChain |>.1
      have hl₂ := (isLeftJustifiedChain_iff_pairwise _ _ _ _ _).mp r₂.1.isLeftJustifiedChain |>.1
      rw [← hl₁, ← hl₂, hnu_eq, hds_eq]
    have hi_eq : i₁ = i₂ := by
      have hs_eq : rimHookStartContent lam R₁.lam' = rimHookStartContent lam R₂.lam' := by
        rw [hlam'_eq]
      rw [R₁.hstart, R₂.hstart] at hs_eq
      exact Fin.ext ((strictMono_rowCell lam).injective (by dsimp only [i₁, i₂] at *; omega))
    let σ'₂_cast : GoodOrientation (skewPetrieEndpoints k R₁.lam' mu n) :=
      ⟨Function.update σ₂.1 i₂ false, hlam'_eq.symm ▸ R₂.hgood⟩
    obtain ⟨hc_nu, hc_ds⟩ := orientToGoodPair_congr hk mu hmu hlam'_eq l₁ l₂
      (σ₁ := σ'₂_cast) (σ₂ := σ'₂) rfl
    have hsize'₁ : σ'₁.size = s := by
      rw [GoodOrientation.size_def, show (univ.filter fun j : Fin n ↦ σ'₁.1 j = true) = _ from
        filter_update_false_eq_erase σ₁.1 i₁, card_erase_of_mem (max'_mem _ hne₁),
        ← GoodOrientation.size_def, hs₁]; rfl
    have hσ'_eq := orientToGoodPair_injective hk mu hmu s R₁.lam' l₁ σ'₁ σ'₂_cast hsize'₁
      (GoodPair.ext (hnu_eq.trans hc_nu.symm) (hds_eq.trans hc_ds.symm))
    apply Subtype.ext; funext j; by_cases hji : j = i₁
    · subst hji; have ht₁ := (max'_filter_true_spec hne₁).1
      have ht₂ := (max'_filter_true_spec hne₂).1; change σ₂.1 i₂ = true at ht₂
      rw [← hi_eq] at ht₂; rw [ht₁, ht₂]
    · have hji₂ : j ≠ i₂ := hi_eq ▸ hji
      have hval := congrFun (congrArg Subtype.val hσ'_eq) j
      dsimp only [σ'₁, σ'₂_cast] at hval
      rwa [Function.update_of_ne hji, Function.update_of_ne hji₂] at hval

/-- **Weight-preserving bijection** between good orientations of the $k$-Petrie graph
`skewPetrieEndpoints k lam mu n` and $k$-good pairs of $\lambda / \mu$. -/
noncomputable def goodOrientationEquivGoodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    {n : ℕ} (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n) :
    GoodOrientation (skewPetrieEndpoints k lam mu n) ≃ GoodPair k lam mu :=
  have hmu : mu.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hle 0).trans hn
  { toFun := fun σ ↦ (orientToGoodPair hk mu hmu lam hn σ).1
    invFun := fun p ↦
      (goodPairToOrient hk mu hmu lam p.nu p.ds hn p.interlaced p.isLeftJustifiedChain).1
    left_inv := fun σ ↦ by
      let p := (orientToGoodPair hk mu hmu lam hn σ).1
      let inv := goodPairToOrient hk mu hmu lam p.nu p.ds hn p.interlaced p.isLeftJustifiedChain
      exact orientToGoodPair_injective hk mu hmu inv.1.size lam hn inv.1 σ rfl
        (inv.2.2.2.trans (GoodPair.ext (GoodPair.nu_mk _ _ _ _) (GoodPair.ds_mk _ _ _ _)))
    right_inv := fun p ↦
      (goodPairToOrient hk mu hmu lam p.nu p.ds hn p.interlaced p.isLeftJustifiedChain).2.2.2.trans
        (GoodPair.ext (GoodPair.nu_mk _ _ _ _) (GoodPair.ds_mk _ _ _ _)) }

/-- Under `goodOrientationEquivGoodPair`, the diagram-chain length `ds.length` equals `σ.size`. -/
@[simp, grind =]
theorem length_ds_goodOrientationEquivGoodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    {n : ℕ} (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (σ : GoodOrientation (skewPetrieEndpoints k lam mu n)) :
    (goodOrientationEquivGoodPair hk hle hn σ).ds.length = σ.size :=
  (orientToGoodPair hk mu ((YoungDiagram.colLen_le_of_le hle 0).trans hn) lam hn σ).2.1

/-- Under `goodOrientationEquivGoodPair`, the number of $k$-ribbons equals `σ.size`. -/
theorem length_tilings_goodOrientationEquivGoodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    {n : ℕ} (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (σ : GoodOrientation (skewPetrieEndpoints k lam mu n)) :
    (goodOrientationEquivGoodPair hk hle hn σ).tilings.length = σ.size := by
  rw [GoodPair.length_tilings, length_ds_goodOrientationEquivGoodPair]

/-- Total ribbon height of a `GoodPair` expressed as the sum of `rimHookHeight` along `p.ds`. -/
theorem GoodPair.totalHeight_eq_sum_rimHookHeight {k : ℕ} {lam mu : YoungDiagram}
    (p : GoodPair k lam mu) :
    p.totalHeight = (((p.nu :: p.ds).zip p.ds).map fun xy ↦ xy.2.rimHookHeight xy.1).sum := by
  rw [GoodPair.totalHeight_def, GoodPair.tilings_def, GoodPair.stepPairs_def, GoodPair.chain_def]
  rw [List.map_map]
  suffices ∀ (cur : YoungDiagram) (ds : List YoungDiagram),
      IsLeftJustifiedChain k p.nu lam cur ds →
      (((cur :: ds).zip ds).map (ribbonHeight ∘ fun xy ↦ xy.2.cells \ xy.1.cells)) =
        (((cur :: ds).zip ds).map fun xy ↦ xy.2.rimHookHeight xy.1) by
    rw [this p.nu p.ds p.isLeftJustifiedChain]
  intro cur ds hch; induction ds generalizing cur with
  | nil => rfl
  | cons next rest ih =>
    rw [isLeftJustifiedChain_cons] at hch
    simp [ribbonHeight_sdiff_eq_rimHookHeight ((isLeftJustifiedRimHook_iff _ _ _ _).mp hch.1).1,
      ih next hch.2.2]
private theorem goodPair_totalHeight_eq_chainHeightSum {k : ℕ} {lam mu : YoungDiagram}
    (p : GoodPair k lam mu) : p.totalHeight = chainHeightSum p.nu p.ds := by
  rw [GoodPair.totalHeight_eq_sum_rimHookHeight]
  have : ∀ (cur : YoungDiagram) (ds : List YoungDiagram),
      (((cur :: ds).zip ds).map fun xy ↦ xy.2.rimHookHeight xy.1).sum = chainHeightSum cur ds := by
    intro cur ds; induction ds generalizing cur with
    | nil => rfl
    | cons d rest ih => simp [chainHeightSum, ih d]
  exact this p.nu p.ds

/-- Under `goodOrientationEquivGoodPair`, the total ribbon height equals `σ.invCount`. -/
@[simp, grind =]
theorem totalHeight_goodOrientationEquivGoodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    {n : ℕ} (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (σ : GoodOrientation (skewPetrieEndpoints k lam mu n)) :
    (goodOrientationEquivGoodPair hk hle hn σ).totalHeight = σ.invCount := by
  rw [goodPair_totalHeight_eq_chainHeightSum]
  exact (orientToGoodPair hk mu ((YoungDiagram.colLen_le_of_le hle 0).trans hn) lam hn σ).2.2.1

/-- Under `goodOrientationEquivGoodPair`, the signed ribbon weight equals `σ.weight`. -/
@[simp, grind =]
theorem signWeight_goodOrientationEquivGoodPair {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    {n : ℕ} (hle : mu ≤ lam) (hn : lam.colLen 0 ≤ n)
    (σ : GoodOrientation (skewPetrieEndpoints k lam mu n)) :
    (goodOrientationEquivGoodPair hk hle hn σ).signWeight = σ.weight := by
  rw [GoodPair.signWeight_eq_neg_one_pow, length_tilings_goodOrientationEquivGoodPair,
    totalHeight_goodOrientationEquivGoodPair, GoodOrientation.weight_def]

end OrientationBijection

section SkewCellGraph
/-! ### 2. 4-Adjacency Cell Graph and Horizontal-Strip Connected Components -/

/-- Orthogonal 4-adjacency on Young diagram cells `c₁, c₂ : ℕ × ℕ`. -/
def IsCellFourAdj (c₁ c₂ : ℕ × ℕ) : Prop :=
  (c₁.1 = c₂.1 ∧ Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) = 1) ∨
    (c₁.2 = c₂.2 ∧ Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 1)

/-- Unfolding characterization of `IsCellFourAdj`. -/
@[simp, grind =]
theorem isCellFourAdj_iff (c₁ c₂ : ℕ × ℕ) :
    IsCellFourAdj c₁ c₂ ↔ (c₁.1 = c₂.1 ∧ Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) = 1) ∨
      (c₁.2 = c₂.2 ∧ Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 1) := Iff.rfl
private theorem isCellFourAdj_symm {c₁ c₂ : ℕ × ℕ} (h : IsCellFourAdj c₁ c₂) :
    IsCellFourAdj c₂ c₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1.symm, by omega⟩;
    exact Or.inr ⟨h1.symm, by omega⟩]

/-- The induced 4-adjacency `SimpleGraph` on the skew shape cells `↥(nu.cells \ mu.cells)`. -/
def skewCellGraph (nu mu : YoungDiagram) : SimpleGraph ↥(nu.cells \ mu.cells) where
  Adj u v := IsCellFourAdj u.1 v.1
  symm := ⟨fun _ _ h ↦ isCellFourAdj_symm h⟩
  loopless := ⟨fun _ ↦ by simp [IsCellFourAdj]⟩

/-- Adjacency characterization in `skewCellGraph`. -/
@[simp, grind =]
theorem adj_skewCellGraph_iff (nu mu : YoungDiagram) (u v : ↥(nu.cells \ mu.cells)) :
    (skewCellGraph nu mu).Adj u v ↔ IsCellFourAdj u.1 v.1 := Iff.rfl

/-- A skew shape `lam / mu` is **connected** if `mu ≤ lam` and `skewCellGraph lam mu` is a
connected graph (nonempty with a single connected component). -/
def IsConnectedSkewShape (lam mu : YoungDiagram) : Prop :=
  mu ≤ lam ∧ (skewCellGraph lam mu).Connected

/-- Unfolding characterization of `IsConnectedSkewShape`. -/
@[simp, grind =]
theorem isConnectedSkewShape_iff (lam mu : YoungDiagram) :
    IsConnectedSkewShape lam mu ↔ mu ≤ lam ∧ (skewCellGraph lam mu).Connected := Iff.rfl

/-- When `nu.InterlacedBy mu` (`nu / mu` is a horizontal strip), two cells of
`nu.cells \ mu.cells` are reachable in `skewCellGraph nu mu` iff they lie in the same row. -/
theorem reachable_skewCellGraph_iff_fst_eq_of_interlacedBy {nu mu : YoungDiagram}
    (hint : nu.InterlacedBy mu) (u v : ↥(nu.cells \ mu.cells)) :
    (skewCellGraph nu mu).Reachable u v ↔ u.1.1 = v.1.1 := by
  refine ⟨fun hr ↦ ?_, fun hrow ↦ ?_⟩
  · obtain ⟨w⟩ := hr; induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      refine (?_ : a.1.1 = b.1.1).trans ih
      rcases a with ⟨⟨ra, ca⟩, ha⟩; rcases b with ⟨⟨rb, cb⟩, hb⟩
      rcases hadj with ⟨h1, _⟩ | ⟨hcol, hrow_abs⟩
      · exact h1
      · exfalso; dsimp at hcol hrow_abs
        have hva := Finset.mem_sdiff.mp ha; have hvb := Finset.mem_sdiff.mp hb
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hva hvb
        rcases le_or_gt ra rb with hab | hba
        · have hb_eq : rb = ra + 1 := by omega
          have := hint.rowLen_succ_le ra; rw [hb_eq, ← hcol] at hvb; omega
        · have ha_eq : ra = rb + 1 := by omega
          have := hint.rowLen_succ_le rb; rw [ha_eq, hcol] at hva; omega
  · suffices ∀ (i c₁ c₂ : ℕ), c₁ ≤ c₂ →
        ∀ (hc₁ : (i, c₁) ∈ nu.cells \ mu.cells) (hc₂ : (i, c₂) ∈ nu.cells \ mu.cells),
        (skewCellGraph nu mu).Reachable ⟨(i, c₁), hc₁⟩ ⟨(i, c₂), hc₂⟩ by
      rcases u with ⟨⟨i₁, c₁⟩, hu⟩; rcases v with ⟨⟨i₂, c₂⟩, hv⟩; dsimp at hrow; subst hrow
      exact (le_or_gt c₁ c₂).elim (fun hle ↦ this i₁ c₁ c₂ hle hu hv)
        (fun hgt ↦ (this i₁ c₂ c₁ hgt.le hv hu).symm)
    intro i c₁ c₂ hle
    obtain ⟨d, rfl⟩ : ∃ d, c₂ = c₁ + d := ⟨c₂ - c₁, (Nat.add_sub_cancel' hle).symm⟩
    induction d with
    | zero => intros; exact SimpleGraph.Reachable.rfl
    | succ d ih =>
      intro hc₁ hc₂; have hc₁' := Finset.mem_sdiff.mp hc₁; have hc₂' := Finset.mem_sdiff.mp hc₂
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hc₁' hc₂'
      have hmid : (i, c₁ + d) ∈ nu.cells \ mu.cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
      refine (ih (Nat.le_add_right c₁ d) hc₁ hmid).trans
        (SimpleGraph.Adj.reachable <| Or.inl ⟨rfl, ?_⟩)
      dsimp; rw [show (c₁ : ℤ) + d - ((c₁ : ℤ) + ((d : ℤ) + 1)) = -1 by ring]; rfl

/-- Connected components of `skewCellGraph nu mu` for a horizontal strip `nu / mu` are indexed by
row coordinates. -/
theorem connectedComponentMk_skewCellGraph_eq_iff_of_interlacedBy {nu mu : YoungDiagram}
    (hint : nu.InterlacedBy mu) (u v : ↥(nu.cells \ mu.cells)) :
    (skewCellGraph nu mu).connectedComponentMk u = (skewCellGraph nu mu).connectedComponentMk v ↔
      u.1.1 = v.1.1 := by
  rw [SimpleGraph.ConnectedComponent.eq, reachable_skewCellGraph_iff_fst_eq_of_interlacedBy hint]

/-- Every connected component `connectedComponentMk u` of a horizontal strip `nu / mu` has
cardinality `nu.rowLen u.1.1 - mu.rowLen u.1.1`. -/
theorem ncard_supp_connectedComponentMk_of_interlacedBy {nu mu : YoungDiagram}
    (hint : nu.InterlacedBy mu) (u : ↥(nu.cells \ mu.cells)) :
    Nat.card ((skewCellGraph nu mu).connectedComponentMk u) =
      nu.rowLen u.1.1 - mu.rowLen u.1.1 := by
  rw [← SimpleGraph.ConnectedComponent.ncard_supp]
  have hmem_col : ∀ j : ℕ,
      (u.1.1, j) ∈ nu.cells \ mu.cells ↔ mu.rowLen u.1.1 ≤ j ∧ j < nu.rowLen u.1.1 := fun j ↦ by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
  let S : Finset ↥(nu.cells \ mu.cells) :=
    (Finset.Ico (mu.rowLen u.1.1) (nu.rowLen u.1.1)).attach.map
      ⟨fun j ↦ ⟨(u.1.1, j.1), (hmem_col j.1).mpr (Finset.mem_Ico.mp j.2)⟩,
        fun _ _ h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2⟩
  have hsupp : ((skewCellGraph nu mu).connectedComponentMk u).supp = (S : Set _) := by
    ext ⟨⟨r, c⟩, hw⟩
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
      connectedComponentMk_skewCellGraph_eq_iff_of_interlacedBy hint, Finset.mem_coe, S,
      Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨fun hr ↦ ?_, fun ⟨⟨j, _⟩, hj⟩ ↦ by cases hj; rfl⟩
    subst hr; exact ⟨⟨c, Finset.mem_Ico.mpr ((hmem_col c).mp hw)⟩, rfl⟩
  rw [hsupp, Set.ncard_coe_finset, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- Under `1 ≤ k` and `nu.InterlacedBy mu`, every connected component of `skewCellGraph nu mu` has
cardinality `< k` if and only if `∀ i, nu.rowLen i < mu.rowLen i + k`. -/
theorem forall_connectedComponent_card_lt_iff_of_interlacedBy {k : ℕ} (hk : 1 ≤ k)
    {nu mu : YoungDiagram} (hint : nu.InterlacedBy mu) :
    (∀ C : (skewCellGraph nu mu).ConnectedComponent, Nat.card C < k) ↔
      ∀ i : ℕ, nu.rowLen i < mu.rowLen i + k := by
  rw [SimpleGraph.ConnectedComponent.forall]; refine ⟨fun hall i ↦ ?_, fun hall u ↦ ?_⟩
  · rcases lt_or_ge (mu.rowLen i) (nu.rowLen i) with hlt | hge
    · have hmem : (i, mu.rowLen i) ∈ nu.cells \ mu.cells := by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
      have hc := hall ⟨(i, mu.rowLen i), hmem⟩
      rw [ncard_supp_connectedComponentMk_of_interlacedBy hint] at hc; dsimp at hc; omega
    · omega
  · rw [ncard_supp_connectedComponentMk_of_interlacedBy hint]; have := hall u.1.1; omega

end SkewCellGraph

section RefinedJJL
/-! ### 3. Refined Petrie Pieri Formula, Dichotomy, and Connected Specialization -/

/-- **Signed-sum formula for Petrie numbers**: for `1 ≤ k` and arbitrary Young diagrams `lam, mu`,
$\mathrm{pet}_k(\lambda, \mu) = \sum_{p : \mathrm{GoodPair}\, k\, \lambda\, \mu}
p.\mathrm{signWeight}$. -/
theorem petrieNumber_eq_sum_goodPair {k : ℕ} (hk : 1 ≤ k) (lam mu : YoungDiagram) :
    petrieNumber k lam mu = ∑ p : GoodPair k lam mu, p.signWeight := by
  by_cases hle : mu ≤ lam
  · let n := lam.colLen 0; have hmu : mu.colLen 0 ≤ n := YoungDiagram.colLen_le_of_le hle 0
    rw [petrieNumber_eq_det hk lam mu le_rfl hmu]
    have hmat : petrieBlockMatrix k lam mu n = Matrix.of fun i j ↦
        intervalVec (skewPetrieEndpoints k lam mu n i).1
          (skewPetrieEndpoints k lam mu n i).2 j := by
      ext i j; rw [petrieBlockMatrix_apply_eq_interval, Matrix.of_apply,
        intervalVec_of_le (skewPetrieEndpoints_fst_le_snd k lam mu n i)]
    rw [hmat, det_intervalVec_eq_sum_goodOrientation]
    exact Fintype.sum_equiv (goodOrientationEquivGoodPair hk hle le_rfl) _ _
      fun σ ↦ (signWeight_goodOrientationEquivGoodPair hk hle le_rfl σ).symm
  · rw [petrieNumber_eq_zero_of_not_le k hle]
    have : IsEmpty (GoodPair k lam mu) :=
      ⟨fun p ↦ hle (p.le_nu_and_nu_le.1.trans p.le_nu_and_nu_le.2)⟩
    simp
private theorem refined_jjl_of_le {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} (hle : mu ≤ lam) :
    (∃ p₀ : GoodPair k lam mu, (∀ q : GoodPair k lam mu, q = p₀) ∧
      Fintype.card (GoodPair k lam mu) = 1 ∧ petrieNumber k lam mu = p₀.signWeight ∧
      p₀.signWeight ∈ ({-1, 1} : Set ℤ) ∧
      (∀ C : (skewCellGraph p₀.nu mu).ConnectedComponent, Nat.card C < k) ∧
      (∀ i : ℕ, p₀.nu.rowLen i < mu.rowLen i + k)) ∨
    ((Fintype.card (GoodPair k lam mu) = 0 ∨
        ∃ m ≥ 1, Fintype.card (GoodPair k lam mu) = 2 ^ m) ∧
      petrieNumber k lam mu = 0) := by
  let n := lam.colLen 0; let ep := skewPetrieEndpoints k lam mu n
  have hmu : mu.colLen 0 ≤ n := YoungDiagram.colLen_le_of_le hle 0
  have heq_card : Fintype.card (GoodPair k lam mu) = Fintype.card (GoodOrientation ep) :=
    Fintype.card_congr (goodOrientationEquivGoodPair hk hle le_rfl).symm
  have hmat : petrieBlockMatrix k lam mu n =
      Matrix.of fun i j ↦ intervalVec (ep i).1 (ep i).2 j := by
    ext i j; rw [petrieBlockMatrix_apply_eq_interval, Matrix.of_apply,
      intervalVec_of_le (skewPetrieEndpoints_fst_le_snd k lam mu n i)]
  by_cases hT : (petrieGraphOfEndpoints ep).IsTree
  · left; have hcard1 : Fintype.card (GoodPair k lam mu) = 1 :=
      heq_card.trans (card_goodOrientation_eq_one_of_isTree ep hT)
    obtain ⟨p₀, hp₀_uniq⟩ := Fintype.card_eq_one_iff.mp hcard1
    have : Subsingleton (GoodPair k lam mu) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hpet : petrieNumber k lam mu = p₀.signWeight := by
      rw [petrieNumber_eq_sum_goodPair hk lam mu]; exact Fintype.sum_subsingleton _ p₀
    have hpm : p₀.signWeight = -1 ∨ p₀.signWeight = 1 := by
      rw [GoodPair.signWeight_eq_neg_one_pow]
      exact (Nat.even_or_odd (p₀.tilings.length + p₀.totalHeight)).elim
        (fun hev ↦ Or.inr hev.neg_one_pow) (fun hodd ↦ Or.inl hodd.neg_one_pow)
    have hpet_ne : petrieNumber k lam mu ≠ 0 := by rw [hpet]; rcases hpm with h | h <;> omega
    have hrow_lt : ∀ i : ℕ, p₀.nu.rowLen i < mu.rowLen i + k := fun i ↦ by
      by_contra! hge; exact hpet_ne (petrieNumber_eq_zero_of_rowLen_ge hk
        (hge.trans (YoungDiagram.rowLen_le_of_le p₀.le_nu_and_nu_le.2 i)))
    exact ⟨p₀, hp₀_uniq, hcard1, hpet, by simpa using hpm,
      (forall_connectedComponent_card_lt_iff_of_interlacedBy hk p₀.interlaced).mpr hrow_lt,
      hrow_lt⟩
  · right; refine ⟨heq_card ▸ card_goodOrientation_eq_zero_or_two_pow ep hT, ?_⟩
    rw [petrieNumber_eq_det hk lam mu le_rfl hmu, hmat]
    exact not_not.mp (mt (det_intervalVec_ne_zero_iff_isTree ep).mp hT)

/-- **Refined Petrie Pieri dichotomy** for arbitrary skew shapes `lam / mu` (`1 ≤ k`): either
there is a unique $k$-good pair `p₀` (`∀ q, q = p₀`) with `petrieNumber k lam mu = p₀.signWeight ∈
{-1, 1}` and every connected component of `p₀.nu / mu` of size `< k`, or there are `0` or `2 ^ m`
(`m ≥ 1`) $k$-good pairs and `petrieNumber k lam mu = 0`. -/
theorem refined_jjl_dichotomy {k : ℕ} (hk : 1 ≤ k) (lam mu : YoungDiagram) :
    (∃ p₀ : GoodPair k lam mu, (∀ q : GoodPair k lam mu, q = p₀) ∧
      Fintype.card (GoodPair k lam mu) = 1 ∧ petrieNumber k lam mu = p₀.signWeight ∧
      p₀.signWeight ∈ ({-1, 1} : Set ℤ) ∧
      (∀ C : (skewCellGraph p₀.nu mu).ConnectedComponent, Nat.card C < k) ∧
      (∀ i : ℕ, p₀.nu.rowLen i < mu.rowLen i + k)) ∨
    ((Fintype.card (GoodPair k lam mu) = 0 ∨
        ∃ m ≥ 1, Fintype.card (GoodPair k lam mu) = 2 ^ m) ∧
      petrieNumber k lam mu = 0) := by
  by_cases hle : mu ≤ lam
  · exact refined_jjl_of_le hk hle
  · right
    have : IsEmpty (GoodPair k lam mu) :=
      ⟨fun p ↦ hle (p.le_nu_and_nu_le.1.trans p.le_nu_and_nu_le.2)⟩
    exact ⟨Or.inl Fintype.card_eq_zero, petrieNumber_eq_zero_of_not_le k hle⟩

/-- **Connected Petrie Pieri rule**: specialization of `refined_jjl_dichotomy` to connected skew
shapes (`IsConnectedSkewShape lam mu`). -/
theorem jjl_connected {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram}
    (hconn : IsConnectedSkewShape lam mu) :
    (∃ p₀ : GoodPair k lam mu, (∀ q : GoodPair k lam mu, q = p₀) ∧
      Fintype.card (GoodPair k lam mu) = 1 ∧ petrieNumber k lam mu = p₀.signWeight ∧
      p₀.signWeight ∈ ({-1, 1} : Set ℤ) ∧
      (∀ C : (skewCellGraph p₀.nu mu).ConnectedComponent, Nat.card C < k) ∧
      (∀ i : ℕ, p₀.nu.rowLen i < mu.rowLen i + k)) ∨
    ((Fintype.card (GoodPair k lam mu) = 0 ∨
        ∃ m ≥ 1, Fintype.card (GoodPair k lam mu) = 2 ^ m) ∧
      petrieNumber k lam mu = 0) :=
  refined_jjl_of_le hk hconn.1

end RefinedJJL

section ChengEmptyBase
/-! ### 4. Empty-Base Petrie Formula and Non-Vacuity Witnesses -/

/-- An arbitrary (not necessarily left-justified) $k$-ribbon chain `cur = λ₀ ≤ … ≤ λ_q = lam`. -/
def IsRibbonChain (k : ℕ) (lam : YoungDiagram) : YoungDiagram → List YoungDiagram → Prop
  | cur, [] => cur = lam
  | cur, next :: rest =>
    next.IsRimHook cur ∧ next.card = cur.card + k ∧ IsRibbonChain k lam next rest

/-- Evaluation of `IsRibbonChain` on the empty list. -/
@[simp, grind =]
theorem isRibbonChain_nil (k : ℕ) (lam cur : YoungDiagram) :
    IsRibbonChain k lam cur [] ↔ cur = lam := by rw [IsRibbonChain]

/-- Evaluation of `IsRibbonChain` on a cons list. -/
@[simp, grind =]
theorem isRibbonChain_cons (k : ℕ) (lam cur next : YoungDiagram) (rest : List YoungDiagram) :
    IsRibbonChain k lam cur (next :: rest) ↔
      next.IsRimHook cur ∧ next.card = cur.card + k ∧ IsRibbonChain k lam next rest := by
  rw [IsRibbonChain]
private theorem IsRibbonChain.le {k : ℕ} {lam cur : YoungDiagram} {ds : List YoungDiagram}
    (h : IsRibbonChain k lam cur ds) : cur ≤ lam := by
  induction ds generalizing cur with
  | nil => rw [isRibbonChain_nil] at h; exact h.le
  | cons next rest ih => rw [isRibbonChain_cons] at h; exact h.1.le.trans (ih h.2.2)
private theorem petrieNumber_bot_removeRimHook {k : ℕ} (hk : 1 ≤ k) {cur prev : YoungDiagram}
    (hrow0 : cur.rowLen 0 < k) (hrim : cur.IsRimHook prev) (hcard : cur.card = prev.card + k) :
    petrieNumber k cur ⊥ = (-1 : ℤ) ^ (cur.rimHookHeight prev + 1) * petrieNumber k prev ⊥ := by
  obtain ⟨a, b, hle, hab⟩ := hrim.exists_rimHookRows_eq_Icc
  let s := rimHookStartContent cur prev; let m := -s
  have htop := intBeta_top_eq hrim hab; have hdiff : cur.card - prev.card = k := by omega
  rw [hdiff] at htop
  have hm_pos : 1 ≤ m := by
    have := cur.intBetaNumber_apply a; have := cur.rowLen_anti 0 a (Nat.zero_le a)
    dsimp [m, s] at *; omega
  let n := max (cur.colLen 0) (m.toNat + k + 1)
  have hcur_n : cur.colLen 0 ≤ n := le_max_left _ _
  have hprev_n : prev.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hrim.le 0).trans hcur_n
  have hbn : b < n := (hrim.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hcur_n
  have hm_toNat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hdet_rel := det_petrieBlockMatrix_removeRimHook hrim k ⊥ hab hbn
  rw [petrieNumber_eq_det hk cur ⊥ hcur_n (by simp),
    petrieNumber_eq_det hk prev ⊥ hprev_n (by simp)]
  let P := petrieBlockMatrix k cur ⊥ n; let aFin : Fin n := ⟨a, hle.trans_lt hbn⟩
  let r_prev : Fin n → ℤ := fun j ↦
    if 0 ≤ s - (⊥ : YoungDiagram).intBetaNumber j.1 ∧
        s - (⊥ : YoungDiagram).intBetaNumber j.1 < (k : ℤ) then 1 else 0
  let r_sum : Fin n → ℤ := P aFin + r_prev
  have hr_sum_apply : ∀ j : Fin n,
      r_sum j = if m - (k : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < m + (k : ℤ) then 1 else 0 := fun j ↦ by
    dsimp [r_sum, P, r_prev, aFin]
    rw [petrieBlockMatrix_apply, YoungDiagram.intBetaNumber_apply (⊥ : YoungDiagram),
      YoungDiagram.rowLen_bot, Nat.cast_zero, zero_sub, htop]; dsimp [m]; split_ifs <;> omega
  have hdet_add : (Matrix.updateRow P aFin r_sum).det =
      P.det + (Matrix.updateRow P aFin r_prev).det := by
    have := Matrix.det_updateRow_add P aFin (P aFin) r_prev; rwa [Matrix.updateRow_eq_self] at this
  let c₁ : Fin n := ⟨m.toNat - 1, by have := le_max_right (cur.colLen 0) (m.toNat + k + 1); omega⟩
  let c₂ : Fin n := ⟨m.toNat, by have := le_max_right (cur.colLen 0) (m.toNat + k + 1); omega⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [c₁, c₂] at hv; omega
  have hdet_sum_zero : (Matrix.updateRow P aFin r_sum).det = 0 := by
    refine Matrix.det_zero_of_column_eq hc_ne fun i ↦ ?_
    have hc1 : (c₁.1 : ℤ) = m - 1 := by dsimp [c₁]; omega
    have hc2 : (c₂.1 : ℤ) = m := by dsimp [c₂]; exact hm_toNat
    by_cases hia : i = aFin
    · subst hia; simp only [Matrix.updateRow_self, hr_sum_apply, hc1, hc2]; split_ifs <;> omega
    · simp only [Matrix.updateRow_ne hia, P, petrieBlockMatrix_apply,
        YoungDiagram.intBetaNumber_apply (⊥ : YoungDiagram), YoungDiagram.rowLen_bot,
        Nat.cast_zero, zero_sub, sub_neg_eq_add, hc1, hc2]
      have hne_top : cur.intBetaNumber i.1 ≠ s + (k : ℤ) := fun heq ↦
        hia (Fin.ext (cur.strictAnti_intBetaNumber.injective (heq.trans htop.symm)))
      have hne_s : cur.intBetaNumber i.1 ≠ s := fun heq ↦ by
        have hm_true : mayaSeq cur s = true := (mayaSeq_eq_true_iff cur s).mpr ⟨i.1, heq⟩
        have hv := (hasVerticalEdge_removeRimHook hrim).2.1
        rw [hdiff, hasVerticalEdge_iff_mayaSeq, neg_neg] at hv; exact hv hm_true
      dsimp [m]; split_ifs <;> omega
  have hupd_neg : (Matrix.updateRow P aFin r_prev).det = -P.det := by linarith
  change P.det = _; rw [hdet_rel, hupd_neg]
  have hsq : (-1 : ℤ) ^ cur.rimHookHeight prev * (-1 : ℤ) ^ cur.rimHookHeight prev = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc P.det = ((-1 : ℤ) ^ cur.rimHookHeight prev * (-1 : ℤ) ^ cur.rimHookHeight prev) * P.det := by
          rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ (cur.rimHookHeight prev + 1) * ((-1 : ℤ) ^ cur.rimHookHeight prev * -P.det) := by
          rw [pow_succ]; ring
private theorem pCore_removeRimHook_eq {k : ℕ} (hk : 1 ≤ k) {lam lam' : YoungDiagram}
    (hrim : lam.IsRimHook lam') (hcard : lam.card = lam'.card + k) :
    (lam'.pCoreQuotientEquiv k hk).1 = (lam.pCoreQuotientEquiv k hk).1 := by
  have hk_diff : lam.card - lam'.card = k := by omega
  let s := rimHookStartContent lam lam'; let r₀_nat := (s % (k : ℤ)).toNat
  have hr₀_lt : r₀_nat < k := by
    have := Int.emod_nonneg s (by omega : (k : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos s (by omega : 0 < (k : ℤ)); dsimp [r₀_nat]; omega
  let q₀ := s / (k : ℤ)
  have hs_div : s = (k : ℤ) * q₀ + (r₀_nat : ℤ) := by
    have := Int.emod_nonneg s (by omega : (k : ℤ) ≠ 0)
    have := Int.mul_ediv_add_emod s (k : ℤ); dsimp [q₀, r₀_nat]; omega
  have hab := abacusRunner_removeRimHook hrim (r := r₀_nat) (q₀ := q₀)
    (by omega) (by rw [hk_diff]; exact hs_div)
  rw [hk_diff] at hab; obtain ⟨hq₀_not, hq₀1_mem, hrun_eq, hrun_other⟩ := hab
  let core := (lam.pCoreQuotientEquiv k hk).1; let Q := (lam.pCoreQuotientEquiv k hk).2
  let c := lam.pAbacusCharge k hk; let r₀ : Fin k := ⟨r₀_nat, hr₀_lt⟩
  have hQ_r₀ := lam.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv k hk r₀
  change lam.abacusRunner k r₀_nat = (Q r₀).shiftedBetaSet (c r₀) at hQ_r₀
  rw [hQ_r₀, YoungDiagram.mem_shiftedBetaSet_iff] at hq₀_not hq₀1_mem; obtain ⟨iQ, hiQ⟩ := hq₀1_mem
  obtain ⟨colQ, hmemQ, hhookQ⟩ := ((Q r₀).exists_mem_and_hookLength_eq_iff iQ le_rfl).mpr
    fun ⟨jQ, hjQ⟩ ↦ hq₀_not ⟨jQ, by push_cast at hjQ; linarith⟩
  let Q'₀ := (Q r₀).removeRimHook (iQ, colQ)
  have hrimQ : (Q r₀).IsRimHook Q'₀ := YoungDiagram.isRimHook_removeRimHook hmemQ
  have hcardQ : (Q r₀).card - Q'₀.card = 1 := by
    have hc := YoungDiagram.card_removeRimHook_add_hookLength hmemQ
    dsimp only [Q'₀]; rw [hhookQ] at hc; omega
  have htopQ := intBeta_top_eq hrimQ (YoungDiagram.rimHookRows_removeRimHook hmemQ)
  rw [hcardQ] at htopQ; push_cast at htopQ
  have hstartQ : rimHookStartContent (Q r₀) Q'₀ = q₀ - c r₀ := by linarith
  have hshiftQ : Q'₀.shiftedBetaSet (c r₀) =
      insert q₀ ((Q r₀).shiftedBetaSet (c r₀) \ {q₀ + 1}) := by
    ext q
    have hm : ∀ D : YoungDiagram, q ∈ D.shiftedBetaSet (c r₀) ↔ mayaSeq D (q - c r₀) = true :=
      fun D ↦ by
        rw [mayaSeq_eq_true_iff_mem_shiftedBetaSet, YoungDiagram.mem_shiftedBetaSet_iff,
          YoungDiagram.mem_shiftedBetaSet_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by linarith⟩, fun ⟨i, hi⟩ ↦ ⟨i, by linarith⟩⟩
    rw [hm Q'₀, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hm (Q r₀),
      mayaSeq_removeRimHook hrimQ, hcardQ, hstartQ]
    by_cases hq0 : q = q₀
    · subst hq0; simp
    · by_cases hq1 : q = q₀ + 1
      · subst hq1
        rw [ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (fun h ↦ (h (by push_cast; ring)).elim)]; simp [hq0]
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; simp [hq0, hq1]
  have heq_equiv : lam'.pCoreQuotientEquiv k hk = (core, Function.update Q r₀ Q'₀) := by
    rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
    refine ⟨c, fun r ↦ ?_,
      fun r ↦ lam.abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot k hk r⟩
    dsimp only; by_cases hrr₀ : r = r₀
    · subst hrr₀; rw [Function.update_self, hrun_eq, hQ_r₀, hshiftQ]
    · rw [Function.update_of_ne hrr₀, hrun_other r.1 r.2 (fun h ↦ hrr₀ (Fin.ext h)),
        lam.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv k hk r]
  rw [heq_equiv]
private theorem exists_ribbonChain_from_pCore {k : ℕ} (hk : 1 ≤ k) (lam : YoungDiagram) :
    ∃ ds : List YoungDiagram, IsRibbonChain k lam (lam.pCoreQuotientEquiv k hk).1.1 ds := by
  suffices ∀ m (lam : YoungDiagram), lam.card = m →
      ∃ ds : List YoungDiagram, IsRibbonChain k lam (lam.pCoreQuotientEquiv k hk).1.1 ds from
    this lam.card lam rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro lam hm; by_cases hcore : lam.IsCore k
    · have heq : lam.pCoreQuotientEquiv k hk = (⟨lam, hcore⟩, fun _ ↦ ⊥) := by
        rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
        exact ⟨lam.pAbacusCharge k hk,
          fun r ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore k hk hcore r,
          fun r ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore k hk hcore r⟩
      rw [heq]; exact ⟨[], rfl⟩
    · rw [YoungDiagram.isCore_iff_intBetaNumber_sub_mem hk] at hcore; push Not at hcore
      obtain ⟨i, hi⟩ := hcore
      obtain ⟨col, hmem, hhook⟩ := (lam.exists_mem_and_hookLength_eq_iff i hk).mpr hi
      let lam' := lam.removeRimHook (i, col)
      have hrim : lam.IsRimHook lam' := YoungDiagram.isRimHook_removeRimHook hmem
      have hcard : lam.card = lam'.card + k := by
        have hc := YoungDiagram.card_removeRimHook_add_hookLength hmem
        dsimp only [lam']; rw [hhook] at hc; omega
      obtain ⟨ds', hds'⟩ := ih lam'.card (by omega) lam' rfl
      rw [pCore_removeRimHook_eq hk hrim hcard] at hds'
      have happ : ∀ (cur : YoungDiagram) (ds₁ : List YoungDiagram),
          IsRibbonChain k lam' cur ds₁ → IsRibbonChain k lam cur (ds₁ ++ [lam]) := by
        intro cur ds₁ h₁; induction ds₁ generalizing cur with
        | nil => rw [isRibbonChain_nil] at h₁; subst h₁; simp [hrim, hcard]
        | cons nxt rst ihr =>
          rw [isRibbonChain_cons] at h₁; simp [isRibbonChain_cons, h₁.1, h₁.2.1, ihr nxt h₁.2.2]
      exact ⟨ds' ++ [lam], happ _ ds' hds'⟩
private theorem petrieNumber_bot_of_ribbonChain {k : ℕ} (hk : 1 ≤ k) {lam cur : YoungDiagram}
    {ds : List YoungDiagram} (hrow0 : lam.rowLen 0 < k) (hch : IsRibbonChain k lam cur ds) :
    petrieNumber k lam ⊥ =
      (((cur :: ds).zip ds).map fun xy ↦
          (-1 : ℤ) ^ (ribbonHeight (xy.2.cells \ xy.1.cells) + 1)).prod *
        petrieNumber k cur ⊥ := by
  induction ds generalizing cur with
  | nil => rw [isRibbonChain_nil] at hch; subst hch; simp
  | cons next rest ih =>
    rw [isRibbonChain_cons] at hch
    have hnext_row0 := lt_of_le_of_lt (YoungDiagram.rowLen_le_of_le hch.2.2.le 0) hrow0
    rw [ih hch.2.2, List.zip_cons_cons, List.map_cons, List.prod_cons,
      ribbonHeight_sdiff_eq_rimHookHeight hch.1,
      petrieNumber_bot_removeRimHook hk hnext_row0 hch.1 hch.2.1]; ring

/-- **Combinatorial formula for $\mathrm{pet}_k(\lambda, \varnothing)$**:
1. If `k ≤ lam.rowLen 0`, then `petrieNumber k lam ⊥ = 0`.
2. If `lam.rowLen 0 < k`, let `core := (lam.pCoreQuotientEquiv k hk).1.1` be the $k$-core of `lam`:
   - if `1 < core.colLen 0` (`core` has more than one part), `petrieNumber k lam ⊥ = 0`;
   - if `core.colLen 0 ≤ 1` (`core` has at most one part), then for **any** $k$-ribbon tiling
     `IsRibbonChain k lam core ds` of `lam / core`,
     `petrieNumber k lam ⊥ = ∏ j, (-1) ^ (ht(λ^j / λ^{j-1}) + 1)`. -/
theorem cheng_petrieNumber_bot {k : ℕ} (hk : 1 ≤ k) (lam : YoungDiagram) :
    (k ≤ lam.rowLen 0 → petrieNumber k lam ⊥ = 0) ∧
    (lam.rowLen 0 < k →
      let core := (lam.pCoreQuotientEquiv k hk).1.1
      (1 < core.colLen 0 → petrieNumber k lam ⊥ = 0) ∧
      (core.colLen 0 ≤ 1 → ∀ ds : List YoungDiagram, IsRibbonChain k lam core ds →
        petrieNumber k lam ⊥ = (((core :: ds).zip ds).map fun xy ↦
          (-1 : ℤ) ^ (ribbonHeight (xy.2.cells \ xy.1.cells) + 1)).prod)) := by
  refine ⟨fun hge ↦ petrieNumber_eq_zero_of_rowLen_ge hk (i := 0) (by simpa using hge),
    fun hlt ↦ ?_⟩
  intro core; have hcore_prop : core.IsCore k := (lam.pCoreQuotientEquiv k hk).1.2
  obtain ⟨ds₀, hds₀⟩ := exists_ribbonChain_from_pCore hk lam
  refine ⟨fun hgt1 ↦ ?_, fun hle1 ds hds ↦ ?_⟩
  · have hcore_zero : petrieNumber k core ⊥ = 0 := by
      rw [petrieNumber_eq_sum_goodPair hk core ⊥]
      have : IsEmpty (GoodPair k core ⊥) := ⟨fun p ↦ by
        rcases eq_or_ne p.ds [] with hds_nil | hcons
        · have hnu_eq : p.nu = core := by
            have hch := p.isLeftJustifiedChain; rwa [hds_nil, isLeftJustifiedChain_nil] at hch
          have hint := hnu_eq ▸ p.interlaced
          have hr1 : core.rowLen 1 = 0 := by simpa using hint.rowLen_succ_le 0
          have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt1); omega
        · have hl_eq : p.ds.getLast hcons = core := (List.getLast_cons hcons).symm.trans
            ((isLeftJustifiedChain_iff_pairwise k p.nu core p.nu p.ds).mp p.isLeftJustifiedChain).1
          let ds' := p.ds.dropLast
          have hds_eq : p.ds = ds' ++ [core] :=
            (List.dropLast_append_getLast hcons).symm.trans (congrArg (ds' ++ [·]) hl_eq)
          have hch := hds_eq ▸ p.isLeftJustifiedChain
          obtain ⟨_, hstep, _⟩ := (isLeftJustifiedChain_snoc_iff
            (lam' := (p.nu :: ds').getLast (List.cons_ne_nil _ _)) rfl).mp hch
          obtain ⟨hrim, hcard, _⟩ := (isLeftJustifiedRimHook_iff _ _ _ _).mp hstep
          obtain ⟨x, hx, _⟩ := (core.exists_isRimHook_card_add_iff_exists_hookLength k).mp
            ⟨_, hrim, hcard.symm⟩
          exact (YoungDiagram.isCore_iff.mp hcore_prop x hx) ⟨1, by omega⟩⟩
      simp
    rw [petrieNumber_bot_of_ribbonChain hk hlt hds₀, hcore_zero, mul_zero]
  · have hcore_one : petrieNumber k core ⊥ = 1 := by
      have hcore_row0 : core.rowLen 0 < k :=
        lt_of_le_of_lt (YoungDiagram.rowLen_le_of_le hds₀.le 0) hlt
      rw [petrieNumber_eq_det hk core ⊥ hle1 (by simp)]
      have h00 : petrieBlockMatrix k core ⊥ 1 0 0 = 1 := by
        rw [petrieBlockMatrix_apply, ite_eq_left_iff.mpr]; intro hnot; exfalso; apply hnot
        simp only [YoungDiagram.intBetaNumber_apply, Fin.val_zero, Nat.cast_zero, sub_zero,
          YoungDiagram.rowLen_bot]; omega
      rw [Matrix.det_fin_one, h00]
    rw [petrieNumber_bot_of_ribbonChain hk hlt hds, hcore_one, mul_one]

/-- Non-vacuity witness on a nonempty disconnected skew shape (`mu < lam`): `lam = (3, 1, 1)`
over `mu = (2)` with `k = 2` is disconnected (`¬ IsConnectedSkewShape lam mu`) yet has
`petrieNumber 2 lam mu = 1` and a unique good pair. -/
theorem exists_disconnected_skewShape_petrieNumber_eq_one :
    ∃ lam mu : YoungDiagram, mu < lam ∧ (lam.cells \ mu.cells).Nonempty ∧
      ¬ IsConnectedSkewShape lam mu ∧
      petrieNumber 2 lam mu = 1 ∧ Fintype.card (GoodPair 2 lam mu) = 1 := by
  let mu := YoungDiagram.horizontal 2
  let lam := YoungDiagram.ofRowLensFin ![3, 1, 1] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  have hlam0 : lam.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hlam1 : lam.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hlam2 : lam.rowLen 2 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 2
  have hlam_ge : ∀ r ≥ 3, lam.rowLen r = 0 := fun r hr ↦
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hr
  have hmu0 : mu.rowLen 0 = 2 := YoungDiagram.rowLen_horizontal_zero 2
  have hmu_succ : ∀ r : ℕ, mu.rowLen (r + 1) = 0 := YoungDiagram.rowLen_horizontal_succ 2
  have hle : mu ≤ lam := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    rcases i with _ | i <;> [rw [hmu0, hlam0]; rw [hmu_succ i]] <;> omega
  have hu : (0, 2) ∈ lam.cells \ mu.cells := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hlam0, hmu0]; omega
  have hne_cells : (lam.cells \ mu.cells).Nonempty := ⟨(0, 2), hu⟩
  have hlt : mu < lam := lt_of_le_of_ne hle fun h ↦ by rw [h] at hu; simp at hu
  have hnot_conn : ¬ IsConnectedSkewShape lam mu := by
    intro ⟨_, hconn⟩
    have hv : (1, 0) ∈ lam.cells \ mu.cells := by
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hlam1, hmu_succ 0]; omega
    have hiso : ∀ u w : ↥(lam.cells \ mu.cells),
        (skewCellGraph lam mu).Walk u w → u.1 = (0, 2) → w.1 = (0, 2) := by
      intro u w wk; induction wk with
      | nil => exact id
      | @cons a b _ hadj _ _ =>
        intro ha; exfalso; have hb := Finset.mem_sdiff.mp b.2
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hb
        rw [adj_skewCellGraph_iff, isCellFourAdj_iff, ha] at hadj
        rcases b with ⟨⟨r, col⟩, _⟩; dsimp at hb hadj
        rcases r with _ | _ | _ | r <;>
          [rw [hlam0, hmu0] at hb; rw [hlam1, hmu_succ 0] at hb;
           rw [hlam2, hmu_succ 1] at hb; rw [hlam_ge (r + 3) (by omega)] at hb] <;> omega
    obtain ⟨wk⟩ := hconn.preconnected ⟨(0, 2), hu⟩ ⟨(1, 0), hv⟩
    have := hiso _ _ wk rfl; simp at this
  have hcol_lam : lam.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hcol_mu : mu.colLen 0 ≤ 3 := by
    rw [YoungDiagram.colLen_horizontal_of_lt (by decide : 0 < 2)]; omega
  have hpet : petrieNumber 2 lam mu = 1 := by
    rw [petrieNumber_eq_det (by decide : 1 ≤ 2) lam mu hcol_lam hcol_mu, Matrix.det_fin_three]
    have hmu1 := hmu_succ 0; have hmu2 := hmu_succ 1
    simp [petrieBlockMatrix_apply, YoungDiagram.intBetaNumber_apply,
      hlam0, hlam1, hlam2, hmu0, hmu1, hmu2]
  have hcard1 : Fintype.card (GoodPair 2 lam mu) = 1 := by
    rcases refined_jjl_dichotomy (by decide : 1 ≤ 2) lam mu with ⟨_, _, hc1, _⟩ | ⟨_, hz⟩
    · exact hc1
    · omega
  exact ⟨lam, mu, hlt, hne_cells, hnot_conn, hpet, hcard1⟩

end ChengEmptyBase

end Papers.arxiv_2509_16872

end
