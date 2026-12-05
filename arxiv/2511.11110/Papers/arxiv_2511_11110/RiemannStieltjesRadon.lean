module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.RiemannStieltjesOriented

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split Additivity, Translation Invariance, and Smooth Radon-Nikodym Formula

This module establishes hyperrectangle split additivity, rectangular increment telescoping,
translation invariance, and the smooth multi-parameter Radon-Nikodym theorem (Theorem 3.1)
for Riemann-Stieltjes integrals under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.hasOrientedRSIntegral_eq_add_of_split`,
  `Papers.arxiv_2511_11110.rsIntegral_eq_add_of_split`, and
  `Papers.arxiv_2511_11110.rectIncrement_rsIntegral_of_le`: single-coordinate split
  additivity and rectangular increment telescoping across `rsIntegral`.
* `Papers.arxiv_2511_11110.hasOrientedSubRSIntegral_translate_iff`,
  `Papers.arxiv_2511_11110.hasOrientedRSIntegral_translate_iff`, and
  `Papers.arxiv_2511_11110.rsIntegral_translate`: translation invariance of oriented
  Riemann-Stieltjes integrals.
* `Papers.arxiv_2511_11110.orientedSubBoxIntegral`,
  `Papers.arxiv_2511_11110.hasSubUnrestrictedRSIntegral_eq_subBoxSetIntegral_mul_mixedPartial`,
  `Papers.arxiv_2511_11110.hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial`,
  `Papers.arxiv_2511_11110.subRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial`,
  `Papers.arxiv_2511_11110.hasOrientedRSIntegral_eq_orientedIntegral_mul_mixedPartial`,
  `Papers.arxiv_2511_11110.rsIntegral_eq_orientedIntegral_mul_mixedPartial`, and
  `Papers.arxiv_2511_11110.hasUnrestrictedRSIntegral_eq_integral_mul_mixedPartial`:
  Theorem 3.1 equating multiple Riemann-Stieltjes integrals with
  Lebesgue integrals against mixed partial derivatives.

## Source correspondence

* Theorem 3.1 (`\label{lemma:radon}`, `versio6.tex`, lines 472–498):
  `hasSubUnrestrictedRSIntegral_eq_subBoxSetIntegral_mul_mixedPartial`,
  `hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial`,
  `subRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial`,
  `hasOrientedRSIntegral_eq_orientedIntegral_mul_mixedPartial`,
  `rsIntegral_eq_orientedIntegral_mul_mixedPartial`,
  `hasUnrestrictedRSIntegral_eq_integral_mul_mixedPartial`.
* Section 4 translation and split identities (`versio6.tex`, lines 1051, 1057–1067, 1234):
  `hasOrientedSubRSIntegral_translate_iff`, `hasOrientedRSIntegral_translate_iff`,
  `rsIntegral_translate`, `hasOrientedRSIntegral_eq_add_of_split`,
  `rsIntegral_eq_add_of_split`, `rectIncrement_rsIntegral_of_le`.

## Formalization Notes and formalization notes

* Theorem 3.1 (`\label{lemma:radon}`, `versio6.tex`, lines 472–498, in `arXiv:2511.11110`)
  states only that the top-order mixed partial `f_t` exists and is continuous on `[s, t]`,
  yet claims `d_u f(r) = f_{t_u}(r) dr_u` for all `u ⊆ {1, ..., N}`. Continuity of `f_t` alone
  does not imply existence, continuity, or integrability of lower-order mixed partials `f_{t_u}`:
  on `[0, 1]^2`, `oscillatorySnd2D` is continuous with both first partials everywhere and
  identically zero second-order mixed partials in both orders
  (`mixedPartial_univ_oscillatorySnd2D`), yet `mixedPartial {1} oscillatorySnd2D` fails to be
  continuous on `[0, 1]^2` and fails to be integrable along `{1}`
  (`not_integrable_mixedPartial_singleton_oscillatorySnd2D`). Stating Theorem 3.1 with
  `HasContMixedPartialsOn` along `v` (or `Finset.univ`) supplies the required lower-order mixed
  partial regularity.
-/

public section

open scoped ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2511_11110

section SplitTranslationAndRadon

variable {N : ℕ}

private def castBounds1D {a b a' b' : ℝ} (ha : a = a') (hb : b = b')
    (P : Partition1D a b) : Partition1D a' b' where
  n := P.n
  pts := P.pts
  first_eq := ha ▸ P.first_eq
  last_eq := hb ▸ P.last_eq
  mono := P.mono

private theorem isStrict_castBounds1D {a b a' b' : ℝ} (ha : a = a') (hb : b = b')
    {P : Partition1D a b} (hP : IsStrictPartition1D P) :
    IsStrictPartition1D (castBounds1D ha hb P) := by
  rw [isStrictPartition1D_iff] at hP ⊢
  exact hP

private theorem mesh_castBounds1D {a b a' b' : ℝ} (ha : a = a') (hb : b = b')
    (P : Partition1D a b) : (castBounds1D ha hb P).mesh = P.mesh := by
  subst ha; subst hb; rfl

private theorem eq_castBounds1D {a b a' b' : ℝ} {ha : a = a'} {hb : b = b'}
    {A : Partition1D a' b'} {B : Partition1D a b} (h : A = castBounds1D ha hb B)
    (k : Fin A.n) (k' : Fin B.n) (hk : k.1 = k'.1) :
    A.lower k = B.lower k' ∧ A.upper k = B.upper k' := by
  subst h
  refine ⟨Eq.trans (Partition1D.lower_apply _ k) ?_, Eq.trans (Partition1D.upper_apply _ k) ?_⟩
  · rw [Partition1D.lower_apply]; exact congrArg B.pts (Fin.ext (by simp [Fin.val_castSucc, hk]))
  · rw [Partition1D.upper_apply]; exact congrArg B.pts (Fin.ext (by simp [Fin.val_succ, hk]))

private def join1D {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b) :
    Partition1D a b where
  n := Q₂.n + Q₁.n
  pts := fun idx ↦
    if hidx : idx.1 ≤ Q₂.n then Q₂.pts ⟨idx.1, Nat.lt_succ_of_le hidx⟩
    else Q₁.pts ⟨idx.1 - Q₂.n, by omega⟩
  first_eq := by simp [Q₂.first_eq]
  last_eq := by
    by_cases h1 : Q₂.n + Q₁.n ≤ Q₂.n
    · have hq1 : Q₁.n = 0 := by omega
      have hlast : (⟨Q₂.n + Q₁.n, Nat.lt_succ_of_le h1⟩ : Fin (Q₂.n + 1)) = Fin.last Q₂.n :=
        Fin.ext (by simp [hq1])
      have h0 : (Fin.last Q₁.n : Fin (Q₁.n + 1)) = 0 := Fin.ext (by simp [hq1])
      simp only [Fin.val_last, h1, ↓reduceDIte]
      rw [hlast, Q₂.last_eq, ← Q₁.first_eq, ← h0, Q₁.last_eq]
    · simp only [Fin.val_last, h1, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact Q₁.last_eq
  mono := fun x y hxy ↦ by
    have hxy_val : x.1 ≤ y.1 := hxy
    by_cases hx : x.1 ≤ Q₂.n <;> by_cases hy : y.1 ≤ Q₂.n
    · simp only [hx, hy, ↓reduceDIte]
      exact Q₂.mono (Fin.mk_le_mk.mpr hxy_val)
    · simp only [hx, hy, ↓reduceDIte]
      have hle1 : Q₂.pts ⟨x.1, Nat.lt_succ_of_le hx⟩ ≤ m := by
        have h := Q₂.mono (Fin.le_last ⟨x.1, Nat.lt_succ_of_le hx⟩)
        rwa [Q₂.last_eq] at h
      have hle2 : m ≤ Q₁.pts ⟨y.1 - Q₂.n, by omega⟩ := by
        have h := Q₁.mono (Fin.zero_le (⟨y.1 - Q₂.n, by omega⟩ : Fin (Q₁.n + 1)))
        rwa [Q₁.first_eq] at h
      exact hle1.trans hle2
    · exact absurd (hxy_val.trans hy) hx
    · simp only [hx, hy, ↓reduceDIte]
      exact Q₁.mono (Fin.mk_le_mk.mpr (by omega))

private theorem join1D_pts_le {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b)
    (i : Fin ((join1D Q₂ Q₁).n + 1)) (hi : i.1 ≤ Q₂.n) :
    (join1D Q₂ Q₁).pts i = Q₂.pts ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  change (if hidx : i.1 ≤ Q₂.n then Q₂.pts ⟨i.1, Nat.lt_succ_of_le hidx⟩
    else Q₁.pts ⟨i.1 - Q₂.n, by omega⟩) = _
  simp only [hi, ↓reduceDIte]

private theorem join1D_pts_gt {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b)
    (i : Fin ((join1D Q₂ Q₁).n + 1)) (hi : ¬ i.1 ≤ Q₂.n) :
    (join1D Q₂ Q₁).pts i = Q₁.pts ⟨i.1 - Q₂.n, by
      have hi2 : i.1 < Q₂.n + Q₁.n + 1 := i.2; omega⟩ := by
  have hi2 : i.1 < Q₂.n + Q₁.n + 1 := i.2
  change (if hidx : i.1 ≤ Q₂.n then Q₂.pts ⟨i.1, Nat.lt_succ_of_le hidx⟩
    else Q₁.pts ⟨i.1 - Q₂.n, by omega⟩) = _
  simp only [hi, ↓reduceDIte]

private theorem isStrict_join1D {a m b : ℝ} {Q₂ : Partition1D a m} {Q₁ : Partition1D m b}
    (hQ₂ : IsStrictPartition1D Q₂) (hQ₁ : IsStrictPartition1D Q₁) :
    IsStrictPartition1D (join1D Q₂ Q₁) := by
  rw [isStrictPartition1D_iff] at hQ₁ hQ₂ ⊢
  intro x y hxy
  have hlt_val : x.1 < y.1 := hxy
  by_cases hx : x.1 ≤ Q₂.n <;> by_cases hy : y.1 ≤ Q₂.n
  · rw [join1D_pts_le Q₂ Q₁ x hx, join1D_pts_le Q₂ Q₁ y hy]
    exact hQ₂ (Fin.mk_lt_mk.mpr hlt_val)
  · rw [join1D_pts_le Q₂ Q₁ x hx, join1D_pts_gt Q₂ Q₁ y hy]
    have hle1 : Q₂.pts ⟨x.1, Nat.lt_succ_of_le hx⟩ ≤ m := by
      have h := Q₂.mono (Fin.le_last ⟨x.1, Nat.lt_succ_of_le hx⟩)
      rwa [Q₂.last_eq] at h
    have hpos : 0 < y.1 - Q₂.n := by omega
    have hy_lt : y.1 - Q₂.n < Q₁.n + 1 := by
      have hy' : y.1 < Q₂.n + Q₁.n + 1 := y.2
      omega
    have hlt2 : m < Q₁.pts ⟨y.1 - Q₂.n, hy_lt⟩ := by
      have h := hQ₁ (Fin.mk_lt_mk.mpr hpos : (0 : Fin (Q₁.n + 1)) < ⟨y.1 - Q₂.n, hy_lt⟩)
      change Q₁.pts 0 < _ at h
      rwa [Q₁.first_eq] at h
    exact hle1.trans_lt hlt2
  · exact absurd (hlt_val.le.trans hy) hx
  · rw [join1D_pts_gt Q₂ Q₁ x hx, join1D_pts_gt Q₂ Q₁ y hy]
    exact hQ₁ (Fin.mk_lt_mk.mpr (by omega))

private theorem mesh_join1D_le {a m b : ℝ} {Q₂ : Partition1D a m} {Q₁ : Partition1D m b}
    (hQ₁_pos : 0 < Q₁.n) : (join1D Q₂ Q₁).mesh ≤ max Q₂.mesh Q₁.mesh := by
  rw [(join1D Q₂ Q₁).mesh_le_iff (le_max_of_le_left Q₂.mesh_nonneg)]
  intro k
  have hk_lt : k.1 < Q₂.n + Q₁.n := k.2
  rw [Partition1D.upper_apply, Partition1D.lower_apply]
  by_cases hk : k.1 < Q₂.n
  · have hk1 : k.castSucc.1 ≤ Q₂.n := Nat.le_of_lt hk
    have hk2 : k.succ.1 ≤ Q₂.n := hk
    rw [join1D_pts_le Q₂ Q₁ k.succ hk2, join1D_pts_le Q₂ Q₁ k.castSucc hk1]
    have h := (Q₂.abs_sub_le_mesh ⟨k.1, hk⟩).trans (le_max_left _ Q₁.mesh)
    rwa [Partition1D.upper_apply, Partition1D.lower_apply] at h
  · have hnot1 : ¬ k.succ.1 ≤ Q₂.n := by simp only [Fin.val_succ]; omega
    by_cases hkeq : k.1 = Q₂.n
    · have hk1 : k.castSucc.1 ≤ Q₂.n := by simp [hkeq]
      rw [join1D_pts_gt Q₂ Q₁ k.succ hnot1, join1D_pts_le Q₂ Q₁ k.castSucc hk1]
      have hpt1 : Q₂.pts ⟨k.castSucc.1, Nat.lt_succ_of_le hk1⟩ = Q₁.pts 0 := by
        have heq : (⟨k.castSucc.1, Nat.lt_succ_of_le hk1⟩ : Fin (Q₂.n + 1)) =
            Fin.last Q₂.n := Fin.ext hkeq
        rw [heq, Q₂.last_eq, Q₁.first_eq]
      rw [hpt1]
      have hsub_lt : k.succ.1 - Q₂.n < Q₁.n + 1 := by simp only [Fin.val_succ]; omega
      have heq1 : (⟨k.succ.1 - Q₂.n, hsub_lt⟩ : Fin (Q₁.n + 1)) =
          (⟨0, hQ₁_pos⟩ : Fin Q₁.n).succ := Fin.ext (by simp [Fin.val_succ, hkeq])
      rw [heq1]
      have h := (Q₁.abs_sub_le_mesh ⟨0, hQ₁_pos⟩).trans (le_max_right Q₂.mesh _)
      rwa [Partition1D.upper_apply, Partition1D.lower_apply] at h
    · have hk1 : ¬ k.castSucc.1 ≤ Q₂.n := by simp only [Fin.val_castSucc]; omega
      rw [join1D_pts_gt Q₂ Q₁ k.succ hnot1, join1D_pts_gt Q₂ Q₁ k.castSucc hk1]
      have hk' : k.1 - Q₂.n < Q₁.n := by omega
      have hsub1 : k.succ.1 - Q₂.n < Q₁.n + 1 := by simp only [Fin.val_succ]; omega
      have hsub2 : k.castSucc.1 - Q₂.n < Q₁.n + 1 := by simp only [Fin.val_castSucc]; omega
      have h1 : (⟨k.succ.1 - Q₂.n, hsub1⟩ : Fin (Q₁.n + 1)) =
          (⟨k.1 - Q₂.n, hk'⟩ : Fin Q₁.n).succ := Fin.ext (by simp [Fin.val_succ]; omega)
      have h2 : (⟨k.castSucc.1 - Q₂.n, hsub2⟩ : Fin (Q₁.n + 1)) =
          (⟨k.1 - Q₂.n, hk'⟩ : Fin Q₁.n).castSucc := Fin.ext (by simp [Fin.val_castSucc])
      rw [h1, h2]
      have h := (Q₁.abs_sub_le_mesh ⟨k.1 - Q₂.n, hk'⟩).trans (le_max_right Q₂.mesh _)
      rwa [Partition1D.upper_apply, Partition1D.lower_apply] at h

private theorem lower_join1D_inl {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b)
    (k : Fin Q₂.n) :
    (join1D Q₂ Q₁).lower ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)⟩ = Q₂.lower k := by
  rw [Partition1D.lower_apply, Partition1D.lower_apply]
  have hk1 : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)⟩ :
      Fin ((join1D Q₂ Q₁).n)).castSucc.1 ≤ Q₂.n := Nat.le_of_lt k.2
  rw [join1D_pts_le Q₂ Q₁ _ hk1]
  rfl

private theorem upper_join1D_inl {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b)
    (k : Fin Q₂.n) :
    (join1D Q₂ Q₁).upper ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)⟩ = Q₂.upper k := by
  rw [Partition1D.upper_apply, Partition1D.upper_apply]
  have hk2 : (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)⟩ :
      Fin ((join1D Q₂ Q₁).n)).succ.1 ≤ Q₂.n := k.2
  rw [join1D_pts_le Q₂ Q₁ _ hk2]
  rfl

private theorem lower_join1D_inr {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b)
    (k : Fin Q₁.n) :
    (join1D Q₂ Q₁).lower ⟨Q₂.n + k.1, Nat.add_lt_add_left k.2 _⟩ = Q₁.lower k := by
  rw [Partition1D.lower_apply, Partition1D.lower_apply]
  by_cases hk0 : k.1 = 0
  · have hle0 : (⟨Q₂.n + k.1, Nat.add_lt_add_left k.2 _⟩ :
        Fin ((join1D Q₂ Q₁).n)).castSucc.1 ≤ Q₂.n := by simp [hk0]
    rw [join1D_pts_le Q₂ Q₁ _ hle0]
    have hlast : (⟨(⟨Q₂.n + k.1, Nat.add_lt_add_left k.2 _⟩ :
        Fin ((join1D Q₂ Q₁).n)).castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (Q₂.n + 1)) =
        Fin.last Q₂.n := Fin.ext (by simp [hk0])
    have hzero : k.castSucc = 0 := Fin.ext (by simp [hk0])
    rw [hlast, Q₂.last_eq, hzero, Q₁.first_eq]
  · have hnot : ¬ (⟨Q₂.n + k.1, Nat.add_lt_add_left k.2 _⟩ :
        Fin ((join1D Q₂ Q₁).n)).castSucc.1 ≤ Q₂.n := by simp only [Fin.val_castSucc]; omega
    rw [join1D_pts_gt Q₂ Q₁ _ hnot]
    congr 1; apply Fin.ext; simp

private theorem upper_join1D_inr {a m b : ℝ} (Q₂ : Partition1D a m) (Q₁ : Partition1D m b)
    (k : Fin Q₁.n) :
    (join1D Q₂ Q₁).upper ⟨Q₂.n + k.1, Nat.add_lt_add_left k.2 _⟩ = Q₁.upper k := by
  rw [Partition1D.upper_apply, Partition1D.upper_apply]
  have hnot : ¬ (⟨Q₂.n + k.1, Nat.add_lt_add_left k.2 _⟩ :
      Fin ((join1D Q₂ Q₁).n)).succ.1 ≤ Q₂.n := by simp only [Fin.val_succ]; omega
  rw [join1D_pts_gt Q₂ Q₁ _ hnot]
  congr 1; apply Fin.ext; simp [Fin.val_succ]; omega

private noncomputable def splitJoinSub {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m : ℝ}
    (P₁ : SubGridPartition v (Function.update s j m) t)
    (P₂ : SubGridPartition v s (Function.update t j m)) : SubGridPartition v s t :=
  fun q ↦
    if hq : q.1 = j then
      let Q₁ := castBounds1D (Function.update_self j m s) rfl (P₁ ⟨j, hju⟩)
      let Q₂ := castBounds1D rfl (Function.update_self j m t) (P₂ ⟨j, hju⟩)
      castBounds1D (by rw [hq]) (by rw [hq]) (join1D Q₂ Q₁)
    else
      (castBounds1D (by simp [Function.update, hq]) rfl (P₁ q)).refine
        (castBounds1D rfl (by simp [Function.update, hq]) (P₂ q))

private def splitRightSub {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m : ℝ}
    (P₁ : SubGridPartition v (Function.update s j m) t)
    (Q : SubGridPartition v s t) : SubGridPartition v (Function.update s j m) t :=
  fun q ↦
    if hq : q.1 = j then
      castBounds1D (by simp [Function.update, hq]) (by rw [hq])
        (castBounds1D (Function.update_self j m s) rfl (P₁ ⟨j, hju⟩))
    else castBounds1D (by simp [Function.update, hq]) rfl (Q q)

private def splitLeftSub {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m : ℝ}
    (P₂ : SubGridPartition v s (Function.update t j m))
    (Q : SubGridPartition v s t) : SubGridPartition v s (Function.update t j m) :=
  fun q ↦
    if hq : q.1 = j then
      castBounds1D (by rw [hq]) (by simp [Function.update, hq])
        (castBounds1D rfl (Function.update_self j m t) (P₂ ⟨j, hju⟩))
    else castBounds1D rfl (by simp [Function.update, hq]) (Q q)

private theorem isStrict_splitJoinSub {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m : ℝ}
    {P₁ : SubGridPartition v (Function.update s j m) t}
    {P₂ : SubGridPartition v s (Function.update t j m)}
    (hP₁ : IsStrictSubGridPartition P₁) (hP₂ : IsStrictSubGridPartition P₂) :
    IsStrictSubGridPartition (splitJoinSub hju P₁ P₂) := by
  rw [isStrictSubGridPartition_iff]; intro q
  by_cases hq : q.1 = j
  · simp only [splitJoinSub, eq_true hq, ↓reduceDIte]
    exact isStrict_castBounds1D _ _ (isStrict_join1D
      (isStrict_castBounds1D _ _ ((isStrictSubGridPartition_iff.mp hP₂) ⟨j, hju⟩))
      (isStrict_castBounds1D _ _ ((isStrictSubGridPartition_iff.mp hP₁) ⟨j, hju⟩)))
  · simp only [splitJoinSub, eq_false hq, ↓reduceDIte]
    exact Partition1D.isStrictPartition1D_refine _ _

private theorem mesh_splitJoinSub_lt {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m δ₀ : ℝ} (hmt_lt : m < t j)
    {P₁ : SubGridPartition v (Function.update s j m) t}
    {P₂ : SubGridPartition v s (Function.update t j m)}
    (hP₁m : P₁.mesh < δ₀) (hP₂m : P₂.mesh < δ₀) :
    (splitJoinSub hju P₁ P₂).mesh < δ₀ := by
  have hne : v.attach.Nonempty := ⟨⟨j, hju⟩, Finset.mem_attach _ _⟩
  simp only [SubGridPartition.mesh_def, eq_true hne, ↓reduceDIte, Finset.sup'_lt_iff]
  intro q _
  by_cases hq : q.1 = j
  · simp only [splitJoinSub, eq_true hq, ↓reduceDIte, mesh_castBounds1D]
    let Q₁ := castBounds1D (Function.update_self j m s) rfl (P₁ ⟨j, hju⟩)
    let Q₂ := castBounds1D rfl (Function.update_self j m t) (P₂ ⟨j, hju⟩)
    have hQ₁m : Q₁.mesh < δ₀ :=
      ((mesh_castBounds1D _ _ _).le.trans (P₁.coord_mesh_le ⟨j, hju⟩)).trans_lt hP₁m
    have hQ₂m : Q₂.mesh < δ₀ :=
      ((mesh_castBounds1D _ _ _).le.trans (P₂.coord_mesh_le ⟨j, hju⟩)).trans_lt hP₂m
    exact (mesh_join1D_le (Q₁.pos_of_lt hmt_lt)).trans_lt (max_lt hQ₂m hQ₁m)
  · simp only [splitJoinSub, eq_false hq, ↓reduceDIte]
    have hle := Partition1D.mesh_refine_le_left
      (castBounds1D (by simp [Function.update, hq]) rfl (P₁ q))
      (castBounds1D rfl (by simp [Function.update, hq]) (P₂ q))
    rw [mesh_castBounds1D] at hle
    exact hle.trans_lt ((P₁.coord_mesh_le q).trans_lt hP₁m)

private theorem isStrict_splitRightSub {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m : ℝ}
    {P₁ : SubGridPartition v (Function.update s j m) t} {Q : SubGridPartition v s t}
    (hP₁ : IsStrictSubGridPartition P₁) (hQ : IsStrictSubGridPartition Q) :
    IsStrictSubGridPartition (splitRightSub hju P₁ Q) := by
  rw [isStrictSubGridPartition_iff]; intro q
  by_cases hq : q.1 = j
  · simp only [splitRightSub, eq_true hq, ↓reduceDIte]
    exact isStrict_castBounds1D _ _ (isStrict_castBounds1D _ _
      ((isStrictSubGridPartition_iff.mp hP₁) ⟨j, hju⟩))
  · simp only [splitRightSub, eq_false hq, ↓reduceDIte]
    exact isStrict_castBounds1D _ _ ((isStrictSubGridPartition_iff.mp hQ) q)

private theorem isStrict_splitLeftSub {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m : ℝ}
    {P₂ : SubGridPartition v s (Function.update t j m)} {Q : SubGridPartition v s t}
    (hP₂ : IsStrictSubGridPartition P₂) (hQ : IsStrictSubGridPartition Q) :
    IsStrictSubGridPartition (splitLeftSub hju P₂ Q) := by
  rw [isStrictSubGridPartition_iff]; intro q
  by_cases hq : q.1 = j
  · simp only [splitLeftSub, eq_true hq, ↓reduceDIte]
    exact isStrict_castBounds1D _ _ (isStrict_castBounds1D _ _
      ((isStrictSubGridPartition_iff.mp hP₂) ⟨j, hju⟩))
  · simp only [splitLeftSub, eq_false hq, ↓reduceDIte]
    exact isStrict_castBounds1D _ _ ((isStrictSubGridPartition_iff.mp hQ) q)

private theorem mesh_splitRightSub_lt {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m δ₀ : ℝ}
    {P₁ : SubGridPartition v (Function.update s j m) t} {Q : SubGridPartition v s t}
    (hP₁m : P₁.mesh < δ₀) (hQm : Q.mesh < δ₀) :
    (splitRightSub hju P₁ Q).mesh < δ₀ := by
  have hne : v.attach.Nonempty := ⟨⟨j, hju⟩, Finset.mem_attach _ _⟩
  simp only [SubGridPartition.mesh_def, eq_true hne, ↓reduceDIte, Finset.sup'_lt_iff]
  intro q _
  by_cases hq : q.1 = j
  · simp only [splitRightSub, eq_true hq, ↓reduceDIte, mesh_castBounds1D]
    exact (P₁.coord_mesh_le ⟨j, hju⟩).trans_lt hP₁m
  · simp only [splitRightSub, eq_false hq, ↓reduceDIte, mesh_castBounds1D]
    exact (Q.coord_mesh_le q).trans_lt hQm

private theorem mesh_splitLeftSub_lt {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    {s t : Fin N → ℝ} {m δ₀ : ℝ}
    {P₂ : SubGridPartition v s (Function.update t j m)} {Q : SubGridPartition v s t}
    (hP₂m : P₂.mesh < δ₀) (hQm : Q.mesh < δ₀) :
    (splitLeftSub hju P₂ Q).mesh < δ₀ := by
  have hne : v.attach.Nonempty := ⟨⟨j, hju⟩, Finset.mem_attach _ _⟩
  simp only [SubGridPartition.mesh_def, eq_true hne, ↓reduceDIte, Finset.sup'_lt_iff]
  intro q _
  by_cases hq : q.1 = j
  · simp only [splitLeftSub, eq_true hq, ↓reduceDIte, mesh_castBounds1D]
    exact (P₂.coord_mesh_le ⟨j, hju⟩).trans_lt hP₂m
  · simp only [splitLeftSub, eq_false hq, ↓reduceDIte, mesh_castBounds1D]
    exact (Q.coord_mesh_le q).trans_lt hQm

private theorem subProdRSSum_splitJoinSub_eq_add {v : Finset (Fin N)} {j : Fin N} (hju : j ∈ v)
    (g f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) (m : ℝ)
    (P₁ : SubGridPartition v (Function.update s j m) t)
    (P₂ : SubGridPartition v s (Function.update t j m)) :
    let Q := splitJoinSub hju P₁ P₂
    let R₁ := splitRightSub hju P₁ Q
    let R₂ := splitLeftSub hju P₂ Q
    subProdRSSum v g f z Q (fun q k ↦ (Q q).lower k) =
      subProdRSSum v g f z R₂ (fun q k ↦ (R₂ q).lower k) +
        subProdRSSum v g f z R₁ (fun q k ↦ (R₁ q).lower k) := by
  intro Q R₁ R₂
  let jMem : v := ⟨j, hju⟩
  let Q₁ := castBounds1D (Function.update_self j m s) rfl (P₁ jMem)
  let Q₂ := castBounds1D rfl (Function.update_self j m t) (P₂ jMem)
  let w : Finset (Fin N) := v.erase j
  let Qw : SubGridPartition w s t := fun q ↦ Q ⟨q.1, Finset.mem_of_mem_erase q.2⟩
  have hjMem_eq : jMem.1 = j := rfl
  have hQn_j : (Q jMem).n = Q₂.n + Q₁.n := by
    simp only [Q, splitJoinSub, eq_true hjMem_eq, ↓reduceDIte]; rfl
  have hR1n_j : (R₁ jMem).n = Q₁.n := by
    simp only [R₁, splitRightSub, eq_true hjMem_eq, ↓reduceDIte]; rfl
  have hR2n_j : (R₂ jMem).n = Q₂.n := by
    simp only [R₂, splitLeftSub, eq_true hjMem_eq, ↓reduceDIte]; rfl
  have hR1n_ne : ∀ {q : v}, q.1 ≠ j → (R₁ q).n = (Q q).n := fun hq ↦ by
    simp only [R₁, splitRightSub, eq_false hq, ↓reduceDIte, castBounds1D]
  have hR2n_ne : ∀ {q : v}, q.1 ≠ j → (R₂ q).n = (Q q).n := fun hq ↦ by
    simp only [R₂, splitLeftSub, eq_false hq, ↓reduceDIte, castBounds1D]
  let eQ : Q.Idx ≃ (Fin Q₂.n ⊕ Fin Q₁.n) × Qw.Idx :=
    { toFun := fun c ↦
        let cj : Fin (Q₂.n + Q₁.n) := Fin.cast hQn_j (c jMem)
        let s_idx : Fin Q₂.n ⊕ Fin Q₁.n :=
          if hcj : cj.1 < Q₂.n then Sum.inl ⟨cj.1, hcj⟩
          else Sum.inr ⟨cj.1 - Q₂.n, by have := cj.2; omega⟩
        (s_idx, fun q ↦ c ⟨q.1, Finset.mem_of_mem_erase q.2⟩)
      invFun := fun ⟨s_idx, c'⟩ q ↦
        if hq : q.1 = j then
          let idx : Fin (Q₂.n + Q₁.n) := match s_idx with
            | Sum.inl k2 => ⟨k2.1, by omega⟩
            | Sum.inr k1 => ⟨Q₂.n + k1.1, by omega⟩
          Fin.cast (by subst hq; exact hQn_j.symm) idx
        else c' ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
      left_inv := fun c ↦ funext fun q ↦ by
        by_cases hq : q.1 = j
        · have hqj : q = jMem := Subtype.ext hq; subst hqj
          have hcj : (c jMem).1 < Q₂.n + Q₁.n := hQn_j ▸ (c jMem).2
          simp only [eq_true hjMem_eq, ↓reduceDIte]
          split_ifs with hlt
          · apply Fin.ext; simp [Fin.val_cast]
          · simp only [Fin.val_cast] at hlt
            apply Fin.ext; simp [Fin.val_cast]; omega
        · simp [hq]
      right_inv := fun ⟨s_idx, c'⟩ ↦ by
        refine Prod.ext ?_ (funext fun q ↦ ?_)
        · cases s_idx with
          | inl k2 => simp [jMem, k2.2]
          | inr k1 =>
              have hnot : ¬ Q₂.n + k1.1 < Q₂.n := by omega
              simp [jMem, hnot]
        · have hqj : q.1 ≠ j := Finset.ne_of_mem_erase q.2; simp [hqj] }
  let e₁ : R₁.Idx ≃ Fin Q₁.n × Qw.Idx :=
    { toFun := fun c ↦
        (Fin.cast hR1n_j (c jMem),
          fun q ↦ Fin.cast (hR1n_ne (Finset.ne_of_mem_erase q.2))
            (c ⟨q.1, Finset.mem_of_mem_erase q.2⟩))
      invFun := fun ⟨k1, c'⟩ q ↦
        if hq : q.1 = j then Fin.cast (by subst hq; exact hR1n_j.symm) k1
        else Fin.cast (hR1n_ne hq).symm (c' ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩)
      left_inv := fun c ↦ funext fun q ↦ by
        by_cases hq : q.1 = j
        · have hqj : q = jMem := Subtype.ext hq; subst hqj; simp [hjMem_eq]
        · simp [hq]
      right_inv := fun ⟨k1, c'⟩ ↦
        Prod.ext (by simp [jMem]) (funext fun q ↦ by
          have hqj : q.1 ≠ j := Finset.ne_of_mem_erase q.2; simp [hqj]) }
  let e₂ : R₂.Idx ≃ Fin Q₂.n × Qw.Idx :=
    { toFun := fun c ↦
        (Fin.cast hR2n_j (c jMem),
          fun q ↦ Fin.cast (hR2n_ne (Finset.ne_of_mem_erase q.2))
            (c ⟨q.1, Finset.mem_of_mem_erase q.2⟩))
      invFun := fun ⟨k2, c'⟩ q ↦
        if hq : q.1 = j then Fin.cast (by subst hq; exact hR2n_j.symm) k2
        else Fin.cast (hR2n_ne hq).symm (c' ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩)
      left_inv := fun c ↦ funext fun q ↦ by
        by_cases hq : q.1 = j
        · have hqj : q = jMem := Subtype.ext hq; subst hqj; simp [hjMem_eq]
        · simp [hq]
      right_inv := fun ⟨k2, c'⟩ ↦
        Prod.ext (by simp [jMem]) (funext fun q ↦ by
          have hqj : q.1 ≠ j := Finset.ne_of_mem_erase q.2; simp [hqj]) }
  rw [subProdRSSum_def, subProdRSSum_def, subProdRSSum_def,
    subRSSum_def, subRSSum_def, subRSSum_def,
    ← Equiv.sum_comp eQ.symm, ← Equiv.sum_comp e₂.symm, ← Equiv.sum_comp e₁.symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hQj_eq : Q jMem = castBounds1D rfl rfl (join1D Q₂ Q₁) := by
    simp only [Q, splitJoinSub, eq_true hjMem_eq, ↓reduceDIte]; rfl
  have hR2j_eq : R₂ jMem = castBounds1D rfl (Function.update_self j m t).symm Q₂ := by
    simp only [R₂, splitLeftSub, eq_true hjMem_eq, ↓reduceDIte]; rfl
  have hR1j_eq : R₁ jMem = castBounds1D (Function.update_self j m s).symm rfl Q₁ := by
    simp only [R₁, splitRightSub, eq_true hjMem_eq, ↓reduceDIte]; rfl
  congr 1
  · refine Finset.sum_congr rfl fun k2 _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
    let cQ := eQ.symm (Sum.inl k2, c')
    let c2 := e₂.symm (k2, c')
    have hcQ_val : (cQ jMem).1 = k2.1 := by
      simp only [cQ, eQ, Equiv.coe_fn_symm_mk, eq_true hjMem_eq, ↓reduceDIte, Fin.val_cast]
    have hc2_val : (c2 jMem).1 = k2.1 := by
      simp only [c2, e₂, Equiv.coe_fn_symm_mk, eq_true hjMem_eq, ↓reduceDIte, Fin.val_cast]
    have hlow2 : ∀ q : v, (Q q).lower (cQ q) = (R₂ q).lower (c2 q) := fun q ↦ by
      by_cases hq : q.1 = j
      · have hqj : q = jMem := Subtype.ext hq; subst hqj
        have hL := (eq_castBounds1D hQj_eq (cQ jMem)
          ⟨k2.1, Nat.lt_of_lt_of_le k2.2 (Nat.le_add_right _ _)⟩ hcQ_val).1
        have hR := (eq_castBounds1D hR2j_eq (c2 jMem) k2 hc2_val).1
        exact hL.trans ((lower_join1D_inl Q₂ Q₁ k2).trans hR.symm)
      · have hR2_ne : R₂ q = castBounds1D rfl (by simp [Function.update, hq]) (Q q) := by
          simp only [R₂, splitLeftSub, eq_false hq, ↓reduceDIte]
        have hc_ne : (cQ q).1 = (c2 q).1 := by
          simp only [cQ, c2, eQ, e₂, Equiv.coe_fn_symm_mk, eq_false hq, ↓reduceDIte, Fin.val_cast]
        exact (eq_castBounds1D hR2_ne (c2 q) (cQ q) hc_ne.symm).1.symm
    have hup2 : ∀ q : v, (Q q).upper (cQ q) = (R₂ q).upper (c2 q) := fun q ↦ by
      by_cases hq : q.1 = j
      · have hqj : q = jMem := Subtype.ext hq; subst hqj
        have hL := (eq_castBounds1D hQj_eq (cQ jMem)
          ⟨k2.1, Nat.lt_of_lt_of_le k2.2 (Nat.le_add_right _ _)⟩ hcQ_val).2
        have hR := (eq_castBounds1D hR2j_eq (c2 jMem) k2 hc2_val).2
        exact hL.trans ((upper_join1D_inl Q₂ Q₁ k2).trans hR.symm)
      · have hR2_ne : R₂ q = castBounds1D rfl (by simp [Function.update, hq]) (Q q) := by
          simp only [R₂, splitLeftSub, eq_false hq, ↓reduceDIte]
        have hc_ne : (cQ q).1 = (c2 q).1 := by
          simp only [cQ, c2, eQ, e₂, Equiv.coe_fn_symm_mk, eq_false hq, ↓reduceDIte, Fin.val_cast]
        exact (eq_castBounds1D hR2_ne (c2 q) (cQ q) hc_ne.symm).2.symm
    have hpt : prodTagPoint Q z (fun q k ↦ (Q q).lower k) cQ =
        prodTagPoint R₂ z (fun q k ↦ (R₂ q).lower k) c2 := by
      ext i; by_cases hiv : i ∈ v
      · rw [prodTagPoint_of_mem Q _ _ _ hiv, prodTagPoint_of_mem R₂ _ _ _ hiv]
        exact hlow2 ⟨i, hiv⟩
      · rw [prodTagPoint_of_notMem Q _ _ _ hiv, prodTagPoint_of_notMem R₂ _ _ _ hiv]
    have hinc : subRectIncrement v f (Q.cellLower cQ z) (Q.cellUpper cQ z) z =
        subRectIncrement v f (R₂.cellLower c2 z) (R₂.cellUpper c2 z) z :=
      subRectIncrement_congr (fun _ ↦ rfl)
        (fun i hi ↦ by
          rw [Q.cellLower_of_mem cQ z hi, R₂.cellLower_of_mem c2 z hi]; exact hlow2 ⟨i, hi⟩)
        (fun i hi ↦ by
          rw [Q.cellUpper_of_mem cQ z hi, R₂.cellUpper_of_mem c2 z hi]; exact hup2 ⟨i, hi⟩)
        (fun _ _ ↦ rfl)
    rw [hpt, hinc]
  · refine Finset.sum_congr rfl fun k1 _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
    let cQ := eQ.symm (Sum.inr k1, c')
    let c1 := e₁.symm (k1, c')
    have hcQ_val : (cQ jMem).1 = Q₂.n + k1.1 := by
      simp only [cQ, eQ, Equiv.coe_fn_symm_mk, eq_true hjMem_eq, ↓reduceDIte, Fin.val_cast]
    have hc1_val : (c1 jMem).1 = k1.1 := by
      simp only [c1, e₁, Equiv.coe_fn_symm_mk, eq_true hjMem_eq, ↓reduceDIte, Fin.val_cast]
    have hlow1 : ∀ q : v, (Q q).lower (cQ q) = (R₁ q).lower (c1 q) := fun q ↦ by
      by_cases hq : q.1 = j
      · have hqj : q = jMem := Subtype.ext hq; subst hqj
        have hL := (eq_castBounds1D hQj_eq (cQ jMem)
          ⟨Q₂.n + k1.1, Nat.add_lt_add_left k1.2 _⟩ hcQ_val).1
        have hR := (eq_castBounds1D hR1j_eq (c1 jMem) k1 hc1_val).1
        exact hL.trans ((lower_join1D_inr Q₂ Q₁ k1).trans hR.symm)
      · have hR1_ne : R₁ q = castBounds1D (by simp [Function.update, hq]) rfl (Q q) := by
          simp only [R₁, splitRightSub, eq_false hq, ↓reduceDIte]
        have hc_ne : (cQ q).1 = (c1 q).1 := by
          simp only [cQ, c1, eQ, e₁, Equiv.coe_fn_symm_mk, eq_false hq, ↓reduceDIte, Fin.val_cast]
        exact (eq_castBounds1D hR1_ne (c1 q) (cQ q) hc_ne.symm).1.symm
    have hup1 : ∀ q : v, (Q q).upper (cQ q) = (R₁ q).upper (c1 q) := fun q ↦ by
      by_cases hq : q.1 = j
      · have hqj : q = jMem := Subtype.ext hq; subst hqj
        have hL := (eq_castBounds1D hQj_eq (cQ jMem)
          ⟨Q₂.n + k1.1, Nat.add_lt_add_left k1.2 _⟩ hcQ_val).2
        have hR := (eq_castBounds1D hR1j_eq (c1 jMem) k1 hc1_val).2
        exact hL.trans ((upper_join1D_inr Q₂ Q₁ k1).trans hR.symm)
      · have hR1_ne : R₁ q = castBounds1D (by simp [Function.update, hq]) rfl (Q q) := by
          simp only [R₁, splitRightSub, eq_false hq, ↓reduceDIte]
        have hc_ne : (cQ q).1 = (c1 q).1 := by
          simp only [cQ, c1, eQ, e₁, Equiv.coe_fn_symm_mk, eq_false hq, ↓reduceDIte, Fin.val_cast]
        exact (eq_castBounds1D hR1_ne (c1 q) (cQ q) hc_ne.symm).2.symm
    have hpt : prodTagPoint Q z (fun q k ↦ (Q q).lower k) cQ =
        prodTagPoint R₁ z (fun q k ↦ (R₁ q).lower k) c1 := by
      ext i; by_cases hiv : i ∈ v
      · rw [prodTagPoint_of_mem Q _ _ _ hiv, prodTagPoint_of_mem R₁ _ _ _ hiv]
        exact hlow1 ⟨i, hiv⟩
      · rw [prodTagPoint_of_notMem Q _ _ _ hiv, prodTagPoint_of_notMem R₁ _ _ _ hiv]
    have hinc : subRectIncrement v f (Q.cellLower cQ z) (Q.cellUpper cQ z) z =
        subRectIncrement v f (R₁.cellLower c1 z) (R₁.cellUpper c1 z) z :=
      subRectIncrement_congr (fun _ ↦ rfl)
        (fun i hi ↦ by
          rw [Q.cellLower_of_mem cQ z hi, R₁.cellLower_of_mem c1 z hi]; exact hlow1 ⟨i, hi⟩)
        (fun i hi ↦ by
          rw [Q.cellUpper_of_mem cQ z hi, R₁.cellUpper_of_mem c1 z hi]; exact hup1 ⟨i, hi⟩)
        (fun _ _ ↦ rfl)
    rw [hpt, hinc]

/-- Split additivity for restricted sub-grid Riemann-Stieltjes integrals on `s ≤ t` along a
coordinate `j ∈ v` at an intermediate point `m ∈ [s j, t j]`, whenever all three integrals exist. -/
private theorem hasSubRestrictedRSIntegral_eq_add_of_split {v : Finset (Fin N)} {j : Fin N}
    (hju : j ∈ v) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} {m I I₁ I₂ : ℝ}
    (hmt : m ≤ t j)
    (h : HasSubRestrictedRSIntegral v g f s t z I)
    (h₁ : HasSubRestrictedRSIntegral v g f (Function.update s j m) t z I₁)
    (h₂ : HasSubRestrictedRSIntegral v g f s (Function.update t j m) z I₂) :
    I = I₁ + I₂ := by
  have hv : v.Nonempty := ⟨j, hju⟩
  by_cases hsj : s j = m
  · have hs_eq : Function.update s j m = s := by
      ext i; by_cases hij : i = j <;> simp [Function.update, hij, hsj]
    rw [hs_eq] at h₁
    have hst2 : ∀ k ∈ v, s k ≤ Function.update t j m k := by
      rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv] at h₂; exact h₂.1
    have hI₂ : I₂ = 0 :=
      h₂.unique ((hasSubRestrictedRSIntegral_of_eq_iff hv hst2 ⟨j, hju, by simp [hsj]⟩).mpr rfl)
    rw [h.unique h₁, hI₂, add_zero]
  · by_cases hmtj : m = t j
    · have ht_eq : Function.update t j m = t := by
        ext i; by_cases hij : i = j <;> simp [Function.update, hij, hmtj]
      rw [ht_eq] at h₂
      have hst1 : ∀ k ∈ v, Function.update s j m k ≤ t k := by
        rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv] at h₁; exact h₁.1
      have hI₁ : I₁ = 0 :=
        h₁.unique ((hasSubRestrictedRSIntegral_of_eq_iff hv hst1 ⟨j, hju, by simp [hmtj]⟩).mpr rfl)
      rw [h.unique h₂, hI₁, zero_add]
    · have hmt_lt : m < t j := lt_of_le_of_ne hmt hmtj
      rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv] at h h₁ h₂
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      rw [Real.dist_eq]
      obtain ⟨δ, hδ, hP⟩ := h.2 (ε / 3) (by positivity)
      obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 3) (by positivity)
      let δ₀ : ℝ := min δ (min δ₁ δ₂)
      have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min hδ₁ hδ₂)
      obtain ⟨P₁, hP₁s, hP₁m⟩ := SubGridPartition.exists_strict_mesh_lt h₁.1 hδ₀
      obtain ⟨P₂, hP₂s, hP₂m⟩ := SubGridPartition.exists_strict_mesh_lt h₂.1 hδ₀
      let Q := splitJoinSub hju P₁ P₂
      let R₁ := splitRightSub hju P₁ Q
      let R₂ := splitLeftSub hju P₂ Q
      have hQs := isStrict_splitJoinSub hju hP₁s hP₂s
      have hQm : Q.mesh < δ₀ := mesh_splitJoinSub_lt hju hmt_lt hP₁m hP₂m
      have hR₁s := isStrict_splitRightSub hju hP₁s hQs
      have hR₂s := isStrict_splitLeftSub hju hP₂s hQs
      have hR₁m : R₁.mesh < δ₁ :=
        (mesh_splitRightSub_lt hju hP₁m hQm).trans_le
          (le_trans (min_le_right δ _) (min_le_left δ₁ δ₂))
      have hR₂m : R₂.mesh < δ₂ :=
        (mesh_splitLeftSub_lt hju hP₂m hQm).trans_le
          (le_trans (min_le_right δ _) (min_le_right δ₁ δ₂))
      have hsum_eq := subProdRSSum_splitJoinSub_eq_add hju g f s t z m P₁ P₂
      have hb := hP Q hQs (hQm.trans_le (min_le_left _ _)) _ (isValidProdSubTag_lower Q)
      have hb₁ := hP₁ R₁ hR₁s hR₁m _ (isValidProdSubTag_lower R₁)
      have hb₂ := hP₂ R₂ hR₂s hR₂m _ (isValidProdSubTag_lower R₂)
      dsimp only at hsum_eq
      rw [hsum_eq] at hb
      have htri1 := abs_sub_le I
        (subProdRSSum v g f z R₂ (fun m k ↦ (R₂ m).lower k) +
          subProdRSSum v g f z R₁ (fun m k ↦ (R₁ m).lower k))
        (I₂ + I₁)
      have htri2 := abs_sub_le
        (subProdRSSum v g f z R₂ (fun m k ↦ (R₂ m).lower k) +
          subProdRSSum v g f z R₁ (fun m k ↦ (R₁ m).lower k))
        (I₂ + subProdRSSum v g f z R₁ (fun m k ↦ (R₁ m).lower k))
        (I₂ + I₁)
      rw [add_comm I₂ I₁] at htri1
      rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, add_comm I₂ I₁] at htri2
      linarith [abs_sub_comm I
        (subProdRSSum v g f z R₂ (fun m k ↦ (R₂ m).lower k) +
          subProdRSSum v g f z R₁ (fun m k ↦ (R₁ m).lower k))]

/-- Single-coordinate split additivity for full oriented Riemann-Stieltjes integrals when
`s ≤ t`, `m ∈ [s j, t j]`, and all three integrals exist (`I = I₁ + I₂`). -/
theorem hasOrientedRSIntegral_eq_add_of_split (j : Fin N) {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} {m I I₁ I₂ : ℝ} (hst : ∀ i, s i ≤ t i) (hsm : s j ≤ m) (hmt : m ≤ t j)
    (h : HasOrientedRSIntegral g f s t I)
    (h₁ : HasOrientedRSIntegral g f (Function.update s j m) t I₁)
    (h₂ : HasOrientedRSIntegral g f s (Function.update t j m) I₂) :
    I = I₁ + I₂ := by
  have hst₁ : ∀ i, Function.update s j m i ≤ t i := fun i ↦ by
    by_cases hij : i = j <;> simp [Function.update, hij, hmt, hst i]
  have hst₂ : ∀ i, s i ≤ Function.update t j m i := fun i ↦ by
    by_cases hij : i = j <;> simp [Function.update, hij, hsm, hst i]
  rw [hasOrientedRSIntegral_of_le_iff hst, hasRestrictedRSIntegral_def] at h
  rw [hasOrientedRSIntegral_of_le_iff hst₁, hasRestrictedRSIntegral_def] at h₁
  rw [hasOrientedRSIntegral_of_le_iff hst₂, hasRestrictedRSIntegral_def] at h₂
  have h2' := h₂.congr_box (z₂ := t) ⟨j, Finset.mem_univ j⟩ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  exact hasSubRestrictedRSIntegral_eq_add_of_split (Finset.mem_univ j) hmt h h₁ h2'

/-- Canonical `rsIntegral` split identity along coordinate `j` when `s ≤ t`, `m ∈ [s j, t j]`,
and all three integrals exist. -/
theorem rsIntegral_eq_add_of_split (j : Fin N) {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} {m : ℝ} (hst : ∀ i, s i ≤ t i) (hsm : s j ≤ m) (hmt : m ≤ t j)
    (h : ∃ I, HasOrientedRSIntegral g f s t I)
    (h₁ : ∃ I₁, HasOrientedRSIntegral g f (Function.update s j m) t I₁)
    (h₂ : ∃ I₂, HasOrientedRSIntegral g f s (Function.update t j m) I₂) :
    rsIntegral g f s t =
      rsIntegral g f (Function.update s j m) t + rsIntegral g f s (Function.update t j m) :=
  hasOrientedRSIntegral_eq_add_of_split j hst hsm hmt
    (hasOrientedRSIntegral_rsIntegral h) (hasOrientedRSIntegral_rsIntegral h₁)
    (hasOrientedRSIntegral_rsIntegral h₂)

/-- Coordinatewise split telescoping of `rectIncrement` across `rsIntegral`: for `a ≤ x ≤ y`
coordinatewise, `rectIncrement (fun z ↦ rsIntegral g f a z) x y` equals `rsIntegral g f x y`
whenever the oriented integrals over all intermediate boxes exist. -/
theorem rectIncrement_rsIntegral_of_le {g f : (Fin N → ℝ) → ℝ} {a x y : Fin N → ℝ}
    (hax : ∀ i, a i ≤ x i) (hxy : ∀ i, x i ≤ y i)
    (hex : ∀ s t : Fin N → ℝ, (∀ i, a i ≤ s i) → (∀ i, s i ≤ t i) → (∀ i, t i ≤ y i) →
      ∃ I, HasOrientedRSIntegral g f s t I) :
    rectIncrement (fun z ↦ rsIntegral g f a z) x y = rsIntegral g f x y := by
  have hsub : ∀ (u : Finset (Fin N)) (r : Fin N → ℝ),
      (∀ i ∉ u, a i ≤ r i ∧ r i ≤ y i) →
      subRectIncrement u (fun z ↦ rsIntegral g f a z) x y r =
        rsIntegral g f (coordSplice u x a) (coordSplice u y r) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro r _
        simp
    | insert j w hj ih =>
        intro r hr
        rw [subRectIncrement_insert hj, coordDiff_apply]
        have hr_w1 : ∀ i ∉ w, a i ≤ Function.update r j (y j) i ∧
            Function.update r j (y j) i ≤ y i := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp [(hax i).trans (hxy i)]
          · simpa [Function.update, hij] using
              hr i (fun h ↦ hi ((Finset.mem_insert.mp h).resolve_left hij))
        have hr_w2 : ∀ i ∉ w, a i ≤ Function.update r j (x j) i ∧
            Function.update r j (x j) i ≤ y i := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp [hax i, hxy i]
          · simpa [Function.update, hij] using
              hr i (fun h ↦ hi ((Finset.mem_insert.mp h).resolve_left hij))
        rw [ih _ hr_w1, ih _ hr_w2]
        let S₁ := coordSplice w x a
        let T₁ := coordSplice w y (Function.update r j (y j))
        have hS₁_a : ∀ i, a i ≤ S₁ i := fun i ↦ by
          by_cases hiw : i ∈ w <;> simp [S₁, hiw, hax i]
        have hT₁_y : ∀ i, T₁ i ≤ y i := fun i ↦ by
          by_cases hiw : i ∈ w
          · simp [T₁, hiw]
          · by_cases hij : i = j
            · subst hij; simp [T₁, hiw]
            · simp [T₁, hiw, Function.update, hij, (hr i (by simp [hiw, hij])).2]
        have hS₁_T₁ : ∀ i, S₁ i ≤ T₁ i := fun i ↦ by
          by_cases hiw : i ∈ w
          · simp [S₁, T₁, hiw, hxy i]
          · by_cases hij : i = j
            · subst hij; simp [S₁, T₁, hiw, (hax i).trans (hxy i)]
            · simp [S₁, T₁, hiw, Function.update, hij, (hr i (by simp [hiw, hij])).1]
        have hS₁j : S₁ j = a j := by simp [S₁, hj]
        have hT₁j : T₁ j = y j := by simp [T₁, hj]
        have hS₁_up_a : ∀ i, a i ≤ Function.update S₁ j (x j) i := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [hax i]
          · simpa [Function.update, hij] using hS₁_a i
        have hS₁_up_T₁ : ∀ i, Function.update S₁ j (x j) i ≤ T₁ i := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [hT₁j, hxy i]
          · simpa [Function.update, hij] using hS₁_T₁ i
        have hS₁_T₁_up : ∀ i, S₁ i ≤ Function.update T₁ j (x j) i := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [hS₁j, hax i]
          · simpa [Function.update, hij] using hS₁_T₁ i
        have hT₁_up_y : ∀ i, Function.update T₁ j (x j) i ≤ y i := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [hxy i]
          · simpa [Function.update, hij] using hT₁_y i
        have hsplit := rsIntegral_eq_add_of_split j hS₁_T₁ (hS₁j ▸ hax j) (hT₁j ▸ hxy j)
          (hex S₁ T₁ hS₁_a hS₁_T₁ hT₁_y)
          (hex (Function.update S₁ j (x j)) T₁ hS₁_up_a hS₁_up_T₁ hT₁_y)
          (hex S₁ (Function.update T₁ j (x j)) hS₁_a hS₁_T₁_up hT₁_up_y)
        have hS_eq : Function.update S₁ j (x j) = coordSplice (insert j w) x a := by
          ext i; by_cases hij : i = j
          · subst hij; simp [S₁]
          · by_cases hiw : i ∈ w <;> simp [S₁, Function.update, hij, hiw]
        have hT_eq : T₁ = coordSplice (insert j w) y r := by
          ext i; by_cases hij : i = j
          · subst hij; simp [T₁, hj]
          · by_cases hiw : i ∈ w <;> simp [T₁, Function.update, hij, hiw]
        have hT2_eq : Function.update T₁ j (x j) =
            coordSplice w y (Function.update r j (x j)) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [T₁, hj]
          · by_cases hiw : i ∈ w <;> simp [T₁, Function.update, hij, hiw]
        rw [hS_eq, hT2_eq] at hsplit
        dsimp only [S₁, T₁] at hsplit
        rw [← hT_eq]
        dsimp only [T₁]
        linarith
  rw [← subRectIncrement_univ _ x y x]
  simpa using hsub Finset.univ x (fun _ h ↦ (h (Finset.mem_univ _)).elim)

/-- Translation invariance of `HasOrientedSubRSIntegral`: shifting both functions by `h`
preserves oriented Riemann-Stieltjes integrability and its value over `[s, t]`. -/
theorem hasOrientedSubRSIntegral_translate_iff (v : Finset (Fin N)) (g f : (Fin N → ℝ) → ℝ)
    (s t z h : Fin N → ℝ) (I : ℝ) :
    HasOrientedSubRSIntegral v (fun r ↦ g (r + h)) (fun r ↦ f (r + h)) s t z I ↔
      HasOrientedSubRSIntegral v g f (s + h) (t + h) (z + h) I := by
  by_cases hv : v = ∅
  · subst hv; simp
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv_ne,
      hasOrientedSubRSIntegral_of_nonempty_iff hv_ne]
    have hsign : orientationSign v s t = orientationSign v (s + h) (t + h) := by
      simp only [orientationSign_def]; congr 2; ext i; simp [add_lt_add_iff_right]
    have hinf : (s + h) ⊓ (t + h) = (s ⊓ t) + h := by ext i; simp [min_add]
    have hsup : (s + h) ⊔ (t + h) = (s ⊔ t) + h := by ext i; simp [max_add]
    rw [← hsign, hinf, hsup]
    let shift1D : ∀ {a b : ℝ} (c : ℝ), Partition1D a b ≃ Partition1D (a + c) (b + c) :=
      fun {a b} c ↦
        { toFun := fun P1 ↦
            { n := P1.n
              pts := fun i ↦ P1.pts i + c
              first_eq := by simp [P1.first_eq]
              last_eq := by simp [P1.last_eq]
              mono := fun _ _ hij ↦ by linarith [P1.mono hij] }
          invFun := fun P2 ↦
            { n := P2.n
              pts := fun i ↦ P2.pts i - c
              first_eq := by simp [P2.first_eq]
              last_eq := by simp [P2.last_eq]
              mono := fun _ _ hij ↦ by linarith [P2.mono hij] }
          left_inv := fun P1 ↦ by cases P1; simp
          right_inv := fun P2 ↦ by cases P2; simp }
    have hmesh1D : ∀ {a b : ℝ} (c : ℝ) (P1 : Partition1D a b),
        (shift1D c P1).mesh = P1.mesh := fun {a b} c P1 ↦ by
      refine le_antisymm ?_ ?_
      · rw [(shift1D c P1).mesh_le_iff P1.mesh_nonneg]
        intro k
        have hlow : (shift1D c P1).lower k = P1.lower k + c := by
          rw [Partition1D.lower_apply, Partition1D.lower_apply]; rfl
        have hup : (shift1D c P1).upper k = P1.upper k + c := by
          rw [Partition1D.upper_apply, Partition1D.upper_apply]; rfl
        rw [hlow, hup, add_sub_add_right_eq_sub]
        exact P1.abs_sub_le_mesh k
      · rw [P1.mesh_le_iff (shift1D c P1).mesh_nonneg]
        intro k
        have hlow : (shift1D c P1).lower k = P1.lower k + c := by
          rw [Partition1D.lower_apply, Partition1D.lower_apply]; rfl
        have hup : (shift1D c P1).upper k = P1.upper k + c := by
          rw [Partition1D.upper_apply, Partition1D.upper_apply]; rfl
        rw [← add_sub_add_right_eq_sub (P1.upper k) (P1.lower k) c, ← hup, ← hlow]
        exact (shift1D c P1).abs_sub_le_mesh k
    let shiftSub : SubGridPartition v (s ⊓ t) (s ⊔ t) ≃
        SubGridPartition v ((s ⊓ t) + h) ((s ⊔ t) + h) :=
      { toFun := fun P m ↦ shift1D (h m.1) (P m)
        invFun := fun P m ↦ (shift1D (h m.1)).symm (P m)
        left_inv := fun P ↦ funext fun m ↦ (shift1D (h m.1)).left_inv (P m)
        right_inv := fun P ↦ funext fun m ↦ (shift1D (h m.1)).right_inv (P m) }
    have hshift_mesh : ∀ P, (shiftSub P).mesh = P.mesh := fun P ↦ by
      refine le_antisymm ?_ ?_
      · rw [(shiftSub P).mesh_le_iff P.mesh_nonneg]
        intro m; exact (hmesh1D _ _).trans_le (P.coord_mesh_le m)
      · rw [P.mesh_le_iff (shiftSub P).mesh_nonneg]
        intro m; exact (hmesh1D _ _).symm.trans_le ((shiftSub P).coord_mesh_le m)
    have hshift_strict : ∀ P, IsStrictSubGridPartition (shiftSub P) ↔ IsStrictSubGridPartition P :=
      fun P ↦ by
        simp only [isStrictSubGridPartition_iff, isStrictPartition1D_iff]
        refine forall_congr' fun m ↦ ⟨fun hm i j hij ↦ ?_, fun hm i j hij ↦ ?_⟩
        · have := hm hij; dsimp [shiftSub, shift1D] at this; linarith
        · dsimp [shiftSub, shift1D]; linarith [hm hij]
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne,
      hasSubRestrictedRSIntegral_of_nonempty_iff hv_ne]
    constructor
    · intro ⟨hst_le, hlim⟩
      refine ⟨fun m hm ↦ ?_, fun ε hε ↦ ?_⟩
      · rw [Pi.add_apply, Pi.add_apply]; linarith [hst_le m hm]
      obtain ⟨δ, hδ, hP⟩ := hlim ε hε
      refine ⟨δ, hδ, fun Q hQs hQm τ hτ ↦ ?_⟩
      let P := shiftSub.symm Q
      have hQ_eq : shiftSub P = Q := shiftSub.apply_symm_apply Q
      have hPs : IsStrictSubGridPartition P := (hshift_strict P).mp (hQ_eq.symm ▸ hQs)
      have hPm : P.mesh < δ := by rwa [← hshift_mesh P, hQ_eq]
      let τ' : ∀ m : v, Fin (P m).n → ℝ := fun m k ↦ τ m k - h m.1
      have hτ' : IsValidProdSubTag P τ' := isValidProdSubTag_iff.mpr fun m k ↦ by
        have hk := isValidProdSubTag_iff.mp hτ m k
        have hlow : (P m).lower k = (Q m).lower k - h m.1 := by
          rw [Partition1D.lower_apply, Partition1D.lower_apply]; rfl
        have hup : (P m).upper k = (Q m).upper k - h m.1 := by
          rw [Partition1D.upper_apply, Partition1D.upper_apply]; rfl
        rw [hlow, hup]
        exact ⟨sub_le_sub_right hk.1 _, sub_le_sub_right hk.2 _⟩
      have hsum : subProdRSSum v (fun r ↦ g (r + h)) (fun r ↦ f (r + h)) z P τ' =
          subProdRSSum v g f (z + h) Q τ := by
        rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hpt : prodTagPoint P z τ' c + h = prodTagPoint Q (z + h) τ c := by
          ext i; by_cases hi : i ∈ v
          · rw [Pi.add_apply, prodTagPoint_of_mem P z τ' c hi,
              prodTagPoint_of_mem Q (z + h) τ c hi]
            dsimp [τ']; ring
          · rw [Pi.add_apply, prodTagPoint_of_notMem P z τ' c hi,
              prodTagPoint_of_notMem Q (z + h) τ c hi, Pi.add_apply]
        have hinc : subRectIncrement v (fun r ↦ f (r + h)) (P.cellLower c z) (P.cellUpper c z) z =
            subRectIncrement v f (Q.cellLower c (z + h)) (Q.cellUpper c (z + h)) (z + h) := by
          rw [subRectIncrement_def, subRectIncrement_def]
          refine Finset.sum_congr rfl fun w _ ↦ congrArg ((-1 : ℝ) ^ w.card * ·) (congrArg f ?_)
          ext i; by_cases hi : i ∈ v
          · rw [Pi.add_apply, coordSplice_of_mem _ _ hi, coordSplice_of_mem _ _ hi]
            by_cases hiw : i ∈ w
            · rw [coordSplice_of_mem _ _ hiw, coordSplice_of_mem _ _ hiw,
                P.cellLower_of_mem c z hi, Q.cellLower_of_mem c (z + h) hi]
              have hlow : (P ⟨i, hi⟩).lower (c ⟨i, hi⟩) = (Q ⟨i, hi⟩).lower (c ⟨i, hi⟩) - h i := by
                rw [Partition1D.lower_apply, Partition1D.lower_apply]; rfl
              rw [hlow]; ring
            · rw [coordSplice_of_notMem _ _ hiw, coordSplice_of_notMem _ _ hiw,
                P.cellUpper_of_mem c z hi, Q.cellUpper_of_mem c (z + h) hi]
              have hup : (P ⟨i, hi⟩).upper (c ⟨i, hi⟩) = (Q ⟨i, hi⟩).upper (c ⟨i, hi⟩) - h i := by
                rw [Partition1D.upper_apply, Partition1D.upper_apply]; rfl
              rw [hup]; ring
          · simp [hi]
        rw [hpt, hinc]
      rw [← hsum]
      exact hP P hPs hPm τ' hτ'
    · intro ⟨hst_le, hlim⟩
      refine ⟨fun m hm ↦ le_of_add_le_add_right (hst_le m hm), fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hQ⟩ := hlim ε hε
      refine ⟨δ, hδ, fun P hPs hPm τ hτ ↦ ?_⟩
      let Q := shiftSub P
      have hQs : IsStrictSubGridPartition Q := (hshift_strict P).mpr hPs
      have hQm : Q.mesh < δ := by rwa [show Q.mesh = P.mesh from hshift_mesh P]
      let τ' : ∀ m : v, Fin (Q m).n → ℝ := fun m k ↦ τ m k + h m.1
      have hτ' : IsValidProdSubTag Q τ' := isValidProdSubTag_iff.mpr fun m k ↦ by
        have hk := isValidProdSubTag_iff.mp hτ m k
        have hlow : (Q m).lower k = (P m).lower k + h m.1 := by
          rw [Partition1D.lower_apply, Partition1D.lower_apply]; rfl
        have hup : (Q m).upper k = (P m).upper k + h m.1 := by
          rw [Partition1D.upper_apply, Partition1D.upper_apply]; rfl
        rw [hlow, hup]
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have hsum : subProdRSSum v (fun r ↦ g (r + h)) (fun r ↦ f (r + h)) z P τ =
          subProdRSSum v g f (z + h) Q τ' := by
        rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hpt : prodTagPoint P z τ c + h = prodTagPoint Q (z + h) τ' c := by
          ext i; by_cases hi : i ∈ v
          · rw [Pi.add_apply, prodTagPoint_of_mem P z τ c hi,
              prodTagPoint_of_mem Q (z + h) τ' c hi]
          · rw [Pi.add_apply, prodTagPoint_of_notMem P z τ c hi,
              prodTagPoint_of_notMem Q (z + h) τ' c hi, Pi.add_apply]
        have hinc : subRectIncrement v (fun r ↦ f (r + h)) (P.cellLower c z) (P.cellUpper c z) z =
            subRectIncrement v f (Q.cellLower c (z + h)) (Q.cellUpper c (z + h)) (z + h) := by
          rw [subRectIncrement_def, subRectIncrement_def]
          refine Finset.sum_congr rfl fun w _ ↦ congrArg ((-1 : ℝ) ^ w.card * ·) (congrArg f ?_)
          ext i; by_cases hi : i ∈ v
          · rw [Pi.add_apply, coordSplice_of_mem _ _ hi, coordSplice_of_mem _ _ hi]
            by_cases hiw : i ∈ w
            · rw [coordSplice_of_mem _ _ hiw, coordSplice_of_mem _ _ hiw,
                P.cellLower_of_mem c z hi, Q.cellLower_of_mem c (z + h) hi]
              rw [Partition1D.lower_apply, Partition1D.lower_apply]; rfl
            · rw [coordSplice_of_notMem _ _ hiw, coordSplice_of_notMem _ _ hiw,
                P.cellUpper_of_mem c z hi, Q.cellUpper_of_mem c (z + h) hi]
              rw [Partition1D.upper_apply, Partition1D.upper_apply]; rfl
          · simp [hi]
        rw [hpt, hinc]
      rw [hsum]
      exact hQ Q hQs hQm τ' hτ'

theorem hasOrientedRSIntegral_translate_iff (g f : (Fin N → ℝ) → ℝ) (s t h : Fin N → ℝ) (I : ℝ) :
    HasOrientedRSIntegral (fun r ↦ g (r + h)) (fun r ↦ f (r + h)) s t I ↔
      HasOrientedRSIntegral g f (s + h) (t + h) I := by
  rw [hasOrientedRSIntegral_def, hasOrientedRSIntegral_def]
  exact hasOrientedSubRSIntegral_translate_iff Finset.univ g f s t t h I

theorem rsIntegral_translate (g f : (Fin N → ℝ) → ℝ) (s t h : Fin N → ℝ) :
    rsIntegral (fun r ↦ g (r + h)) (fun r ↦ f (r + h)) s t = rsIntegral g f (s + h) (t + h) := by
  classical
  by_cases hex : ∃ I, HasOrientedRSIntegral g f (s + h) (t + h) I
  · obtain ⟨I, hI⟩ := hex
    rw [hI.rsIntegral_eq, ((hasOrientedRSIntegral_translate_iff g f s t h I).mpr hI).rsIntegral_eq]
  · have hex' : ¬ ∃ I, HasOrientedRSIntegral (fun r ↦ g (r + h)) (fun r ↦ f (r + h)) s t I :=
      fun ⟨I, hI⟩ ↦ hex ⟨I, (hasOrientedRSIntegral_translate_iff g f s t h I).mp hI⟩
    rw [rsIntegral_def, subRSIntegral_def, rsIntegral_def, subRSIntegral_def]
    simp only [hasOrientedRSIntegral_def] at hex hex'
    simp only [hex', hex, ↓reduceDIte]

/-- Oriented sub-box Lebesgue integral along `v` with anchor `z`, carrying the orientation sign
`orientationSign v s t` over `subBoxIcc v (s ⊓ t) (s ⊔ t)`. -/
noncomputable def orientedSubBoxIntegral (v : Finset (Fin N)) (g : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) : ℝ :=
  orientationSign v s t * subBoxSetIntegral v g (s ⊓ t) (s ⊔ t) z

theorem orientedSubBoxIntegral_def (v : Finset (Fin N)) (g : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) :
    orientedSubBoxIntegral v g s t z =
      orientationSign v s t * subBoxSetIntegral v g (s ⊓ t) (s ⊔ t) z := by
  rw [orientedSubBoxIntegral]

@[simp]
theorem orientedSubBoxIntegral_empty (g : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    orientedSubBoxIntegral ∅ g s t z = g z := by
  simp [orientedSubBoxIntegral]

theorem orientedSubBoxIntegral_of_le (v : Finset (Fin N)) (g : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (hst : ∀ m ∈ v, s m ≤ t m) (z : Fin N → ℝ) :
    orientedSubBoxIntegral v g s t z = subBoxSetIntegral v g s t z := by
  rw [orientedSubBoxIntegral, orientationSign_of_le hst, one_mul]
  exact subBoxSetIntegral_congr g (fun m hm ↦ inf_eq_left.mpr (hst m hm))
    (fun m hm ↦ sup_eq_right.mpr (hst m hm)) (fun _ _ ↦ rfl)

/-- Smooth Radon-Nikodym formula for unrestricted sub-grid Riemann-Stieltjes integrals on
`s ≤ t`: if `f` has continuous mixed partials along `v` on `hyperrect s t` and `g` is continuous
on `hyperrect s t`, then `g` is unrestricted Riemann-Stieltjes integrable with respect to `f`
along `v` at anchor `z ∈ hyperrect s t` with value
`subBoxSetIntegral v (fun r ↦ g r * mixedPartial v f r) s t z`. -/
theorem hasSubUnrestrictedRSIntegral_eq_subBoxSetIntegral_mul_mixedPartial {v : Finset (Fin N)}
    (hv : v.Nonempty) {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t))
    (hf : HasContMixedPartialsOn v f (hyperrect s t)) (hz : z ∈ hyperrect s t) :
    HasSubUnrestrictedRSIntegral v g f s t z
      (subBoxSetIntegral v (fun r ↦ g r * mixedPartial v f r) s t z) := by
  have hst : ∀ m, s m ≤ t m := fun m ↦
    (mem_hyperrect_iff.mp hz m).1.trans (mem_hyperrect_iff.mp hz m).2
  have huc_g : UniformContinuousOn g (hyperrect s t) :=
    (isCompact_hyperrect s t).uniformContinuousOn_of_continuous hg
  have hf_cont : ContinuousOn (mixedPartial v f) (hyperrect s t) :=
    hf.continuousOn_mixedPartial Subset.rfl
  have hfg_cont : ContinuousOn (fun r ↦ g r * mixedPartial v f r) (hyperrect s t) :=
    hg.mul hf_cont
  let V : ℝ := subBoxSetIntegral v (fun r ↦ |mixedPartial v f r|) s t z
  have hV_nonneg : 0 ≤ V := by
    dsimp only [V]
    rw [subBoxSetIntegral_def, subBoxIcc_def]
    exact setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun _ _ ↦ abs_nonneg _
  rw [hasSubUnrestrictedRSIntegral_of_nonempty_iff hv]
  refine ⟨fun m _ ↦ hst m, fun ε hε ↦ ?_⟩
  let η : ℝ := ε / (V + 1)
  have hV1 : 0 < V + 1 := by linarith
  have hη_pos : 0 < η := div_pos hε hV1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc_g η hη_pos
  refine ⟨δ, hδ_pos, fun P _ hPm ξ hξ ↦ ?_⟩
  have hadd := sum_subBoxSetIntegral_cells v hfg_cont hz P
  rw [subRSSum_def, ← hadd, ← Finset.sum_sub_distrib]
  have hcell : ∀ c : P.Idx,
      |g (ξ c) * subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z -
          subBoxSetIntegral v (fun r ↦ g r * mixedPartial v f r)
            (P.cellLower c z) (P.cellUpper c z) z| ≤
        η * subBoxSetIntegral v (fun r ↦ |mixedPartial v f r|)
          (P.cellLower c z) (P.cellUpper c z) z := by
    intro c
    have hsa_c : ∀ i ∈ v, s i ≤ P.cellLower c z i := fun i hi ↦ by
      rw [P.cellLower_of_mem c z hi]; exact ((P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)).1
    have hab_c : ∀ i ∈ v, P.cellLower c z i ≤ P.cellUpper c z i := fun i _ ↦
      P.cellLower_le_cellUpper c z i
    have hbt_c : ∀ i ∈ v, P.cellUpper c z i ≤ t i := fun i hi ↦ by
      rw [P.cellUpper_of_mem c z hi]; exact ((P ⟨i, hi⟩).upper_mem_Icc (c ⟨i, hi⟩)).2
    have hftc := subRectIncrement_eq_subBoxSetIntegral_mixedPartial v hf hz hsa_c hab_c hbt_c
    rw [hftc, subBoxSetIntegral_def, subBoxSetIntegral_def, subBoxSetIntegral_def]
    let Jc := subBoxIcc v (P.cellLower c z) (P.cellUpper c z)
    have hmeasJc : MeasurableSet Jc := by
      dsimp only [Jc]; rw [subBoxIcc_def]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hint1 : IntegrableOn (fun u ↦ g (ξ c) * mixedPartial v f (subBoxSplice v z u)) Jc :=
      ((integrableOn_subBoxIcc hf_cont hz hsa_c hbt_c).const_mul (g (ξ c)))
    have hint2 : IntegrableOn (fun u ↦ g (subBoxSplice v z u) *
        mixedPartial v f (subBoxSplice v z u)) Jc :=
      integrableOn_subBoxIcc hfg_cont hz hsa_c hbt_c
    have hint_abs : IntegrableOn (fun u ↦ η * |mixedPartial v f (subBoxSplice v z u)|) Jc :=
      (integrableOn_subBoxIcc (continuous_abs.comp_continuousOn hf_cont) hz hsa_c hbt_c).const_mul η
    rw [← MeasureTheory.integral_const_mul, ← integral_sub hint1 hint2]
    have hξ_mem : ξ c ∈ hyperrect s t := by
      have hm := isValidSubTag_iff.mp hξ c
      rw [mem_hyperrect_iff] at hm ⊢
      intro i
      by_cases hi : i ∈ v
      · have := hm i
        exact ⟨(hsa_c i hi).trans this.1, this.2.trans (hbt_c i hi)⟩
      · have := hm i
        rw [P.cellLower_of_notMem c z hi, P.cellUpper_of_notMem c z hi] at this
        have hzi := mem_hyperrect_iff.mp hz i
        exact ⟨hzi.1.trans this.1, this.2.trans hzi.2⟩
    have hbd_u : ∀ u ∈ Jc,
        ‖g (ξ c) * mixedPartial v f (subBoxSplice v z u) -
            g (subBoxSplice v z u) * mixedPartial v f (subBoxSplice v z u)‖ ≤
          η * |mixedPartial v f (subBoxSplice v z u)| := by
      intro u hu
      have hu_mem : subBoxSplice v z u ∈ hyperrect s t :=
        subBoxSplice_mem_hyperrect hz hsa_c hbt_c hu
      have hdist : dist (ξ c) (subBoxSplice v z u) < δ := by
        refine lt_of_le_of_lt ?_ hPm
        rw [dist_pi_le_iff P.mesh_nonneg]
        intro i
        have hξi := mem_hyperrect_iff.mp (isValidSubTag_iff.mp hξ c) i
        by_cases hi : i ∈ v
        · have hu' : u ∈ subBoxIcc v (P.cellLower c z) (P.cellUpper c z) := hu
          rw [subBoxIcc_def] at hu'
          have hui := Set.mem_univ_pi.mp hu' ⟨i, hi⟩
          rw [P.cellLower_of_mem c z hi, P.cellUpper_of_mem c z hi] at hξi hui
          have hsp : subBoxSplice v z u i = u ⟨i, hi⟩ := by
            rw [subBoxSplice_def]; simp only [hi, ↓reduceDIte]
          rw [hsp, Real.dist_eq, abs_le]
          have hdiff_le := ((le_abs_self _).trans
            ((P ⟨i, hi⟩).abs_sub_le_mesh (c ⟨i, hi⟩))).trans (P.coord_mesh_le ⟨i, hi⟩)
          exact ⟨by linarith [hξi.1, hui.2], by linarith [hξi.2, hui.1]⟩
        · rw [P.cellLower_of_notMem c z hi, P.cellUpper_of_notMem c z hi] at hξi
          have hξ_eq : ξ c i = z i := le_antisymm hξi.2 hξi.1
          have hsp : subBoxSplice v z u i = z i := by
            rw [subBoxSplice_def]; simp only [hi, ↓reduceDIte]
          rw [hξ_eq, hsp, dist_self]
          exact P.mesh_nonneg
      have hg_diff : |g (ξ c) - g (subBoxSplice v z u)| < η :=
        Real.dist_eq _ _ ▸ hδ _ hξ_mem _ hu_mem hdist
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hg_diff.le (abs_nonneg _)
    calc
      |∫ u in Jc, (g (ξ c) * mixedPartial v f (subBoxSplice v z u) -
          g (subBoxSplice v z u) * mixedPartial v f (subBoxSplice v z u))| ≤
          ∫ u in Jc, ‖g (ξ c) * mixedPartial v f (subBoxSplice v z u) -
            g (subBoxSplice v z u) * mixedPartial v f (subBoxSplice v z u)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Jc, η * |mixedPartial v f (subBoxSplice v z u)| :=
        setIntegral_mono_on (hint1.sub hint2).norm hint_abs hmeasJc hbd_u
      _ = η * ∫ u in Jc, |mixedPartial v f (subBoxSplice v z u)| :=
        MeasureTheory.integral_const_mul _ _
  have hsum_V : (∑ c : P.Idx, subBoxSetIntegral v (fun r ↦ |mixedPartial v f r|)
      (P.cellLower c z) (P.cellUpper c z) z) = V :=
    sum_subBoxSetIntegral_cells v (continuous_abs.comp_continuousOn hf_cont) hz P
  calc
    |∑ c : P.Idx, (g (ξ c) * subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z -
        subBoxSetIntegral v (fun r ↦ g r * mixedPartial v f r)
          (P.cellLower c z) (P.cellUpper c z) z)| ≤
        ∑ c : P.Idx, η * subBoxSetIntegral v (fun r ↦ |mixedPartial v f r|)
          (P.cellLower c z) (P.cellUpper c z) z :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ hcell c)
    _ = η * V := by rw [← Finset.mul_sum, hsum_V]
    _ < η * (V + 1) := mul_lt_mul_of_pos_left (lt_add_one V) hη_pos
    _ = ε := by dsimp [η]; field_simp [hV1.ne']

/-- Smooth Radon-Nikodym formula for oriented sub-grid Riemann-Stieltjes integrals over arbitrary
endpoint pairs `s, t : Fin N → ℝ`. -/
theorem hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial {v : Finset (Fin N)}
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hf : HasContMixedPartialsOn v f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    HasOrientedSubRSIntegral v g f s t z
      (orientedSubBoxIntegral v (fun r ↦ g r * mixedPartial v f r) s t z) := by
  by_cases hv : v = ∅
  · subst hv; simp
  · have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
    rw [hasOrientedSubRSIntegral_of_nonempty_iff hv_ne, orientedSubBoxIntegral,
      ← mul_assoc, orientationSign_mul_self, one_mul]
    exact (hasSubUnrestrictedRSIntegral_eq_subBoxSetIntegral_mul_mixedPartial hv_ne hg hf
      hz).to_restricted

theorem subRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial {v : Finset (Fin N)}
    {g f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hf : HasContMixedPartialsOn v f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hz : z ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    subRSIntegral v g f s t z =
      orientedSubBoxIntegral v (fun r ↦ g r * mixedPartial v f r) s t z :=
  (hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial hg hf hz).subRSIntegral_eq

/-- Full-dimensional oriented Radon-Nikodym formula: for continuous `g` and
`HasContMixedPartialsOn Finset.univ f` on `hyperrect (s ⊓ t) (s ⊔ t)`,
`HasOrientedRSIntegral g f s t` holds with value
`orientationSign Finset.univ s t * ∫_[s⊓t, s⊔t] g f_t`. -/
theorem hasOrientedRSIntegral_eq_orientedIntegral_mul_mixedPartial {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hf : HasContMixedPartialsOn Finset.univ f (hyperrect (s ⊓ t) (s ⊔ t))) :
    HasOrientedRSIntegral g f s t
      (orientationSign Finset.univ s t *
        ∫ r in hyperrect (s ⊓ t) (s ⊔ t), g r * mixedPartial Finset.univ f r) := by
  have hz : t ∈ hyperrect (s ⊓ t) (s ⊔ t) := right_mem_hyperrect_inf_sup s t
  have h := hasOrientedSubRSIntegral_eq_orientedSubBoxIntegral_mul_mixedPartial hg hf hz
  rw [hasOrientedRSIntegral_def]
  rwa [orientedSubBoxIntegral_def, subBoxSetIntegral_univ_eq_integral_hyperrect] at h

theorem rsIntegral_eq_orientedIntegral_mul_mixedPartial {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hg : ContinuousOn g (hyperrect (s ⊓ t) (s ⊔ t)))
    (hf : HasContMixedPartialsOn Finset.univ f (hyperrect (s ⊓ t) (s ⊔ t))) :
    rsIntegral g f s t =
      orientationSign Finset.univ s t *
        ∫ r in hyperrect (s ⊓ t) (s ⊔ t), g r * mixedPartial Finset.univ f r :=
  (hasOrientedRSIntegral_eq_orientedIntegral_mul_mixedPartial hg hf).rsIntegral_eq

/-- Unrestricted Radon-Nikodym theorem on `s ≤ t` for full-dimensional `HasUnrestrictedRSIntegral`:
`∫_s^t g(r) df(r) = ∫_{[s, t]} g(r) f_t(r) dr`. -/
theorem hasUnrestrictedRSIntegral_eq_integral_mul_mixedPartial {g f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hst : ∀ m, s m ≤ t m) (hg : ContinuousOn g (hyperrect s t))
    (hf : HasContMixedPartialsOn Finset.univ f (hyperrect s t)) :
    HasUnrestrictedRSIntegral g f s t
      (∫ r in hyperrect s t, g r * mixedPartial Finset.univ f r) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [hasUnrestrictedRSIntegral_def, h1, hasSubUnrestrictedRSIntegral_empty_iff]
    have hrect : hyperrect (s : Fin 0 → ℝ) t = Set.univ := by ext x; simp
    have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      change Measure.pi _ _ = 1; rw [Measure.pi_univ]; simp
    have hcon : (fun r : Fin 0 → ℝ ↦ g r * mixedPartial ∅ f r) = fun _ ↦ g t * f t := by
      ext r; simp [Subsingleton.elim r t]
    rw [hrect, hcon, setIntegral_univ, MeasureTheory.integral_const]
    simp [hvol, Measure.real]
  · have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have h := hasSubUnrestrictedRSIntegral_eq_subBoxSetIntegral_mul_mixedPartial huniv hg hf
      (right_mem_hyperrect hst)
    rw [hasUnrestrictedRSIntegral_def]
    rwa [subBoxSetIntegral_univ_eq_integral_hyperrect] at h

/-- Sharpness witness for lower-order mixed partial regularity: `oscillatorySnd2D` is continuous
on `ℝ^2` with everywhere-vanishing second-order mixed partial
`mixedPartial Finset.univ oscillatorySnd2D`, yet `oscillatorySnd2D` fails to have continuous
`{1}`-mixed partial derivatives on `[0, 1]^2` and `mixedPartial {1} oscillatorySnd2D` is not
Lebesgue integrable over the `{1}`-edge `[0, 1]`. Consequently the `{1}`-sub-box Lebesgue integral
against `mixedPartial {1} oscillatorySnd2D` defaults to `0`, whereas the unrestricted `{1}`
Riemann-Stieltjes integral of `1` with respect to `oscillatorySnd2D` exists with value
`Real.sin 1 ≠ 0`. -/
theorem not_integrable_mixedPartial_singleton_oscillatorySnd2D :
    Continuous oscillatorySnd2D ∧
      mixedPartial (Finset.univ : Finset (Fin 2)) oscillatorySnd2D = (fun _ ↦ 0) ∧
      ¬ HasContMixedPartialsOn ({1} : Finset (Fin 2)) oscillatorySnd2D (hyperrect 0 1) ∧
      ¬ IntegrableOn
        (fun p : ({1} : Finset (Fin 2)) → ℝ ↦
          mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D (subBoxSplice {1} 1 p))
        (subBoxIcc ({1} : Finset (Fin 2)) 0 1) ∧
      subBoxSetIntegral ({1} : Finset (Fin 2))
        (fun r ↦ 1 * mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D r) 0 1 1 = 0 ∧
      HasSubUnrestrictedRSIntegral ({1} : Finset (Fin 2))
        (fun _ ↦ 1) oscillatorySnd2D 0 1 1 (Real.sin 1) ∧
      Real.sin 1 ≠ 0 := by
  have hnotInt : ¬ IntegrableOn
      (fun p : ({1} : Finset (Fin 2)) → ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D (subBoxSplice {1} 1 p))
      (subBoxIcc ({1} : Finset (Fin 2)) 0 1) := by
    intro hint
    let _ : Unique ↥({1} : Finset (Fin 2)) :=
      { default := ⟨1, Finset.mem_singleton_self 1⟩
        uniq := fun ⟨i, hi⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hi) }
    let e : (↥({1} : Finset (Fin 2)) → ℝ) ≃ᵐ ℝ :=
      MeasurableEquiv.funUnique ↥({1} : Finset (Fin 2)) ℝ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique ↥({1} : Finset (Fin 2)) ℝ
    have hpre : e.symm ⁻¹' subBoxIcc ({1} : Finset (Fin 2)) 0 1 = Set.Icc (0 : ℝ) 1 := by
      ext c
      simp only [Set.mem_preimage, subBoxIcc_def, Set.mem_univ_pi, Set.mem_Icc, e]
      constructor
      · intro h
        simpa using h ⟨1, Finset.mem_singleton_self 1⟩
      · intro hc ⟨i, hi⟩
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1
        simpa using hc
    have hfun : (fun c : ℝ ↦
        mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D
          (subBoxSplice {1} 1 (e.symm c))) =
        deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by
      ext c
      rw [mixedPartial_singleton, coordDeriv_apply]
      have hsp : subBoxSplice ({1} : Finset (Fin 2)) 1 (e.symm c) 1 = c := by
        rw [subBoxSplice_def]
        simp [e]
      have hupd : (fun c' : ℝ ↦
          oscillatorySnd2D (Function.update (subBoxSplice {1} 1 (e.symm c)) 1 c')) =
          TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by
        ext c'; simp
      rw [hupd, hsp]
    have hint_Icc : IntegrableOn (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive)
        (Set.Icc (0 : ℝ) 1) := by
      rw [← hfun, ← hpre]
      exact (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hint
    have hint_Ioc : IntegrableOn (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive)
        (Set.Ioc (0 : ℝ) 1) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mp hint_Icc
    exact TauCeti.BoxIntegral.Examples.not_intervalIntegrable_deriv_oscillatoryPrimitive
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hint_Ioc)
  have hnotSmooth :
      ¬ HasContMixedPartialsOn ({1} : Finset (Fin 2)) oscillatorySnd2D (hyperrect 0 1) := by
    intro hf
    have hf_cont : ContinuousOn (mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D)
        (hyperrect 0 1) :=
      hf.continuousOn_mixedPartial Subset.rfl
    exact hnotInt (integrableOn_subBoxIcc hf_cont (right_mem_hyperrect (fun _ ↦ zero_le_one))
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl))
  have hsubInt_zero : subBoxSetIntegral ({1} : Finset (Fin 2))
      (fun r ↦ 1 * mixedPartial ({1} : Finset (Fin 2)) oscillatorySnd2D r) 0 1 1 = 0 := by
    rw [subBoxSetIntegral_def]
    simp only [one_mul]
    exact MeasureTheory.integral_undef hnotInt
  have hRS : HasSubUnrestrictedRSIntegral ({1} : Finset (Fin 2))
      (fun _ ↦ 1) oscillatorySnd2D 0 1 1 (Real.sin 1) := by
    have h := hasSubUnrestrictedRSIntegral_one ({1} : Finset (Fin 2)) oscillatorySnd2D
      (s := 0) (t := 1) 1 (fun _ _ ↦ zero_le_one)
    have hinc : subRectIncrement ({1} : Finset (Fin 2)) oscillatorySnd2D 0 1 1 = Real.sin 1 := by
      rw [subRectIncrement_singleton, coordDiff_apply]
      simp [TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_one,
        TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_zero]
    rwa [hinc] at h
  have hsin_ne : Real.sin 1 ≠ 0 := by
    have hpos : 0 < Real.sin 1 := by
      rw [← TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_one]
      exact TauCeti.BoxIntegral.Examples.oscillatoryPrimitive_one_pos
    exact hpos.ne'
  exact ⟨continuous_oscillatorySnd2D, mixedPartial_univ_oscillatorySnd2D, hnotSmooth, hnotInt,
    hsubInt_zero, hRS, hsin_ne⟩

end SplitTranslationAndRadon

end Papers.arxiv_2511_11110

end
