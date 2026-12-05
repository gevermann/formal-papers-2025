module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Self-sustained oscillations in discrete-time relay feedback systems",
   arXiv:2504.05941, https://arxiv.org/abs/2504.05941. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_05941/README.md.
-/

public import Papers.arxiv_2504_05941.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Cyclic Variation Preservation Lemma and Counterexample to Appendix Lemma VB.2

This module proves Lemma `\label{lem:sign_PM}` (`main.tex:218-223`): for any `v : Fin n → ℝ`
with `S_c^+(v) ≤ 2` and any `w : Fin n → ℝ` with `S_c^-(Δ_c w) ≤ 2`, the circulant output
`H_{\sign(v)} w` satisfies `S_c^-(Δ_c H_{\sign(v)} w) ≤ 2`.

We prove `lem_sign_PM` directly from the sign-pattern classification of `S_c^+(v) ≤ 2` and the
adjacent-sum variation bound `IsCyclicUnimodal.cyclicWeakSignChanges_adjSum_sub_le_two`,
bypassing Appendix Lemma `\label{lem:VB_2}` (`main.tex:607-614`, citing Grussler 2025), for
which we also formalize an explicit `n = 5` counterexample `lem_VB_2_counterexample` (logged in
`README.md#formalization-notes`).

## Source correspondence

* `main.tex`:
  - Lemma `lem:sign_PM` (`main.tex:218-223`, proof `main.tex:628-658`) -> `lem_sign_PM`
  - Appendix Lemma `lem:VB_2` (`main.tex:607-614`) -> `lem_VB_2_counterexample` (counterexample)

## Formalization Notes

* `lem_VB_2_counterexample` documents that the literal hypothesis of Appendix Lemma `lem:VB_2`
  (`main.tex:607-614`) admits counterexamples (`n = 5`, `v = [1, 1, 1, -2, 2]`,
  `w = [-3, 4, 3, 0, 0]`). Lemma `lem:sign_PM` and all downstream results hold unconditionally
  without invoking `lem:VB_2`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_05941

private lemma finRotate_pow_sub {n : ℕ} (k : ℕ) (i j : Fin n) :
    (finRotate n ^ k) (i - j) = (finRotate n ^ k) i - j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    have hsub_mod : ∀ a b : Fin n, ((a - b : Fin n).1 : ℤ) ≡ (a.1 : ℤ) - (b.1 : ℤ) [ZMOD n] := by
      intro a b
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rcases le_or_gt b a with hba | hab
      · rw [Fin.coe_sub_iff_le.mpr hba]
        have : ((a.1 - b.1 : ℕ) : ℤ) - ((a.1 : ℤ) - (b.1 : ℤ)) = 0 := by omega
        rw [this, Int.zero_emod]
      · rw [Fin.coe_sub_iff_lt.mpr hab]
        have hdiff : ((n + a.1 - b.1 : ℕ) : ℤ) - ((a.1 : ℤ) - (b.1 : ℤ)) = (n : ℤ) := by
          have : b.1 < n := b.2; omega
        rw [hdiff, Int.emod_self]
    have h1 : (((finRotate n ^ k) (i - j)).1 : ℤ) ≡ (i.1 : ℤ) - (j.1 : ℤ) + (k : ℤ) [ZMOD n] := by
      simp only [Fin.coe_finRotate_pow]
      have hmod : ((((i - j).1 + k) % n : ℕ) : ℤ) ≡ ((i - j).1 : ℤ) + (k : ℤ) [ZMOD n] := by
        rw [Int.ModEq]
        push_cast
        exact Int.emod_emod _ _
      exact hmod.trans ((hsub_mod i j).add_right (k : ℤ))
    have h2 : (((finRotate n ^ k) i - j).1 : ℤ) ≡ (i.1 : ℤ) - (j.1 : ℤ) + (k : ℤ) [ZMOD n] := by
      have hs := hsub_mod ((finRotate n ^ k) i) j
      simp only [Fin.coe_finRotate_pow] at hs
      have hmod : ((((i.1 + k) % n : ℕ) : ℤ) - (j.1 : ℤ)) ≡
          ((i.1 : ℤ) + (k : ℤ)) - (j.1 : ℤ) [ZMOD n] := by
        refine Int.ModEq.sub_right _ ?_
        rw [Int.ModEq]
        push_cast
        exact Int.emod_emod _ _
      have heq : ((i.1 : ℤ) + (k : ℤ)) - (j.1 : ℤ) = (i.1 : ℤ) - (j.1 : ℤ) + (k : ℤ) := by ring
      exact hs.trans (heq ▸ hmod)
    have h12 := h1.trans h2.symm
    rw [Int.ModEq] at h12
    have hl : (((finRotate n ^ k) (i - j)).1 : ℤ) < (n : ℤ) :=
      by exact_mod_cast ((finRotate n ^ k) (i - j)).2
    have hr : (((finRotate n ^ k) i - j).1 : ℤ) < (n : ℤ) :=
      by exact_mod_cast ((finRotate n ^ k) i - j).2
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hl,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hr] at h12
    exact Fin.ext (by exact_mod_cast h12)

private lemma circulant_comp_finRotate_pow_mulVec {n : ℕ} (a w : Fin n → ℝ) (k : ℕ) :
    Matrix.circulant (a ∘ ⇑(finRotate n ^ k)) *ᵥ w =
      (Matrix.circulant a *ᵥ w) ∘ ⇑(finRotate n ^ k) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Function.comp_apply,
    finRotate_pow_sub]

private lemma fin_sub_finRotate_pow_add {n : ℕ} (hn : 0 < n) (a b : ℕ) (i : Fin n) :
    (finRotate n ^ a) (i - ⟨b % n, Nat.mod_lt b hn⟩) =
      i - ⟨((n + b) - a % n) % n, Nat.mod_lt _ hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (((finRotate n ^ a) (i - ⟨b % n, Nat.mod_lt b hn⟩)).1 : ℤ) ≡
      (i.1 : ℤ) - (b : ℤ) + (a : ℤ) [ZMOD n] := by
    simp only [Fin.coe_finRotate_pow]
    have hmod1 : ((((i - ⟨b % n, Nat.mod_lt b hn⟩).1 + a) % n : ℕ) : ℤ) ≡
        ((i - ⟨b % n, Nat.mod_lt b hn⟩).1 : ℤ) + (a : ℤ) [ZMOD n] := by
      rw [Int.ModEq]; push_cast; exact Int.emod_emod _ _
    have hsub : ((i - ⟨b % n, Nat.mod_lt b hn⟩).1 : ℤ) ≡ (i.1 : ℤ) - (b : ℤ) [ZMOD n] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rcases le_or_gt (b % n) i.1 with hbi | hib
      · rw [Fin.coe_sub_iff_le.mpr hbi]
        have hd : ((i.1 - b % n : ℕ) : ℤ) - ((i.1 : ℤ) - (b : ℤ)) =
            (b : ℤ) - (b % n : ℕ) := by omega
        rw [hd]
        exact Int.emod_eq_zero_of_dvd ⟨(b / n : ℕ), by
          have := Nat.div_add_mod b n; zify at this ⊢; linarith⟩
      · rw [Fin.coe_sub_iff_lt.mpr hib]
        have hd : ((n + i.1 - b % n : ℕ) : ℤ) - ((i.1 : ℤ) - (b : ℤ)) =
            (n : ℤ) + ((b : ℤ) - (b % n : ℕ)) := by
          have := Nat.mod_lt b hn; omega
        rw [hd]
        exact Int.emod_eq_zero_of_dvd ⟨(1 + (b / n : ℕ) : ℤ), by
          have := Nat.div_add_mod b n; zify at this ⊢; linarith⟩
    exact hmod1.trans (hsub.add_right (a : ℤ))
  have h2 : ((i - ⟨((n + b) - a % n) % n, Nat.mod_lt _ hn⟩).1 : ℤ) ≡
      (i.1 : ℤ) - (b : ℤ) + (a : ℤ) [ZMOD n] := by
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    set m := ((n + b) - a % n) % n
    have hm_lt : m < n := Nat.mod_lt _ hn
    have hcongr : (m : ℤ) ≡ (b : ℤ) - (a : ℤ) [ZMOD n] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have ha_lt := Nat.mod_lt a hn
      have ha_div := Nat.div_add_mod a n
      have hdiv_m := Nat.div_add_mod (n + b - a % n) n
      have hm_def : m = (n + b - a % n) % n := rfl
      have hm_eq : (m : ℤ) - ((b : ℤ) - (a : ℤ)) =
          ((a / n + 1 : ℕ) : ℤ) * (n : ℤ) - (((n + b - a % n) / n : ℕ) : ℤ) * (n : ℤ) := by
        rw [hm_def]
        zify [show a % n ≤ n + b by omega] at hdiv_m ha_div ⊢
        linarith
      exact Int.emod_eq_zero_of_dvd ⟨((a / n + 1 : ℕ) : ℤ) - (((n + b - a % n) / n : ℕ) : ℤ),
        by rw [hm_eq]; ring⟩
    rcases le_or_gt m i.1 with hmi | him
    · rw [Fin.coe_sub_iff_le.mpr hmi]
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hcongr
      have hd : (((i.1 - m : ℕ) : ℤ) - ((i.1 : ℤ) - (b : ℤ) + (a : ℤ))) =
          -(((m : ℤ) - ((b : ℤ) - (a : ℤ)))) := by omega
      rw [hd]
      exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero hcongr))
    · rw [Fin.coe_sub_iff_lt.mpr him]
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hcongr
      have hd : (((n + i.1 - m : ℕ) : ℤ) - ((i.1 : ℤ) - (b : ℤ) + (a : ℤ))) =
          (n : ℤ) - (((m : ℤ) - ((b : ℤ) - (a : ℤ)))) := by omega
      rw [hd]
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hcongr
      exact Int.emod_eq_zero_of_dvd ⟨1 - t, by rw [ht]; ring⟩
  have h12 := h1.trans h2.symm
  rw [Int.ModEq] at h12
  have hl : (((finRotate n ^ a) (i - ⟨b % n, Nat.mod_lt b hn⟩)).1 : ℤ) < (n : ℤ) :=
    by exact_mod_cast ((finRotate n ^ a) _).2
  have hr : ((i - ⟨((n + b) - a % n) % n, Nat.mod_lt _ hn⟩).1 : ℤ) < (n : ℤ) :=
    by exact_mod_cast (i - ⟨((n + b) - a % n) % n, Nat.mod_lt _ hn⟩).2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hl,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hr] at h12
  exact Fin.ext (by exact_mod_cast h12)

private lemma finRotate_pow_eq_sub {n : ℕ} (hn : 0 < n) (a : ℕ) (i : Fin n) :
    (finRotate n ^ a) i = i - ⟨(n - a % n) % n, Nat.mod_lt _ hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := fin_sub_finRotate_pow_add hn a 0 i
  have h0 : (⟨0 % n, Nat.mod_lt 0 hn⟩ : Fin n) = 0 := by ext; simp
  rwa [h0, sub_zero, Nat.add_zero] at h

private lemma sum_Ico_sub_finRotate_inv {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (i : Fin n)
    {a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    ∑ k ∈ Finset.Ico a b,
        (w (i - ((finRotate n).symm ⟨k % n, Nat.mod_lt k hn⟩)) -
          w (i - ⟨k % n, Nat.mod_lt k hn⟩)) =
      w (i - ((finRotate n).symm ⟨a % n, Nat.mod_lt a hn⟩)) -
        w (i - ⟨(b - 1) % n, Nat.mod_lt _ hn⟩) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
      (finRotate n).symm ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ = ⟨k % n, Nat.mod_lt k hn⟩ := by
    intro k hk
    apply (finRotate n).injective
    simp only [Equiv.apply_symm_apply]
    ext
    rw [Fin.coe_finRotate_eq_ite]
    simp only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < n)]
    split_ifs <;> omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  induction d with
  | zero =>
    have h1 : a + 1 - 1 = a := by omega
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add, h1]
  | succ d ih =>
    have hlt1 : a < a + 1 + d := by omega
    have hle_sum : a ≤ a + 1 + d := by omega
    rw [show a.succ + (d + 1) = (a + 1 + d) + 1 by omega, Finset.sum_Ico_succ_top hle_sum]
    have ih' := ih hlt1 (by omega)
    rw [show a.succ + d = a + 1 + d by omega] at ih'
    rw [ih']
    have heq_pred := hstep (a + d) (by omega)
    have hfin1 : (⟨(a + 1 + d - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(a + d) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext (congrArg (· % n) (by omega))
    have hfin2 : (⟨(a + 1 + d) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(a + d + 1) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext (congrArg (· % n) (by omega))
    have hfin3 : (⟨(a + 1 + d + 1 - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(a + d + 1) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext (congrArg (· % n) (by omega))
    rw [hfin1, hfin2, heq_pred, hfin3]
    ring

private lemma circulant_mulVec_comm {n : ℕ} (a b : Fin n → ℝ) :
    Matrix.circulant a *ᵥ b = Matrix.circulant b *ᵥ a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    refine Fintype.sum_bijective (fun j : Fin n ↦ i - j) (Equiv.subLeft i).bijective _ _
      fun j ↦ ?_
    rw [sub_sub_cancel, mul_comm]

private lemma lem_sign_PM_caseA {n : ℕ} (hn4 : 4 ≤ n) (θ : ℤˣ) (z : ℕ) (hz2 : z ≤ 2)
    (w : Fin n → ℝ) (hw : Matrix.IsCyclicUnimodal w) :
    Matrix.cyclicWeakSignChanges
      (Matrix.cyclicForwardDiff
        (Matrix.circulant (fun i : Fin n ↦ if i.1 < n - z then (θ : ℝ) else 0) *ᵥ w)) ≤ 2 := by
  have hn : 0 < n := by omega
  let a : Fin n → ℝ := fun i ↦ if i.1 < n - z then (θ : ℝ) else 0
  change Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (Matrix.circulant a *ᵥ w)) ≤ 2
  rw [(Matrix.cyclicForwardDiff_circulant_mulVec a w).2]
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2) with rfl | rfl | rfl
  · have hda : Matrix.cyclicForwardDiff a = 0 := by
      ext i
      simp only [Matrix.cyclicForwardDiff_apply, a, Nat.sub_zero, Pi.zero_apply,
        i.2, ↓reduceIte, (finRotate n i).2, sub_self]
    rw [hda, Matrix.circulant_zero, Matrix.zero_mulVec, Matrix.cyclicWeakSignChanges_zero]
    exact Nat.zero_le 2
  · have hda : ∀ x : Fin n, Matrix.cyclicForwardDiff a x =
        if x.1 = n - 2 then -(θ : ℝ) else if x.1 = n - 1 then (θ : ℝ) else 0 := by
      intro x
      have hx := x.2
      rw [Matrix.cyclicForwardDiff_apply]
      dsimp only [a]
      rw [Fin.coe_finRotate_eq_ite]
      split_ifs <;> (try omega) <;> ring
    have hmul : Matrix.circulant (Matrix.cyclicForwardDiff a) *ᵥ w =
        ((-(θ : ℝ)) • Matrix.cyclicForwardDiff w) ∘ ⇑(finRotate n ^ 1) := by
      rw [circulant_mulVec_comm]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul]
      simp_rw [hda, mul_comm (w _)]
      let k₂ : Fin n := ⟨n - 2, by omega⟩
      let k₁ : Fin n := ⟨n - 1, by omega⟩
      have hk12 : k₁ ≠ k₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
      have hsplit : ∑ x : Fin n,
          (if x.1 = n - 2 then -(θ : ℝ) else if x.1 = n - 1 then (θ : ℝ) else 0) * w (i - x) =
          -(θ : ℝ) * w (i - k₂) + (θ : ℝ) * w (i - k₁) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₂),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk12, Finset.mem_univ k₁⟩)]
        have hzero : ∑ x ∈ (Finset.univ.erase k₂).erase k₁,
            (if x.1 = n - 2 then -(θ : ℝ) else if x.1 = n - 1 then (θ : ℝ) else 0) *
              w (i - x) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_erase.mp hx1.2
            have hne1 : x.1 ≠ n - 1 := fun h ↦ hx1.1 (Fin.ext h)
            have hne2 : x.1 ≠ n - 2 := fun h ↦ hx2.1 (Fin.ext h)
            simp [hne1, hne2]
        rw [hzero, add_zero]
        have hk2v : k₂.1 = n - 2 := rfl
        have hk1v : k₁.1 = n - 1 := rfl
        rw [hk2v, hk1v]
        simp [show n - 1 ≠ n - 2 by omega]
      rw [hsplit]
      have hj1 : (finRotate n ^ 1) i = i - k₁ := by
        have h := finRotate_pow_eq_sub hn 1 i
        simpa [k₁, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : n - 1 < n)] using h
      have hj2 : finRotate n ((finRotate n ^ 1) i) = i - k₂ := by
        change (finRotate n ^ 2) i = i - k₂
        have h := finRotate_pow_eq_sub hn 2 i
        simpa [k₂, Nat.mod_eq_of_lt (by omega : 2 < n),
          Nat.mod_eq_of_lt (by omega : n - 2 < n)] using h
      rw [Matrix.cyclicForwardDiff_apply, ← hj2, ← hj1]
      ring
    rw [hmul, Matrix.cyclicWeakSignChanges_comp_finRotate_pow,
      Matrix.cyclicWeakSignChanges_smul_of_ne_zero (neg_ne_zero.mpr (by exact_mod_cast θ.ne_zero))]
    exact (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal w).mpr hw
  · have hda : ∀ x : Fin n, Matrix.cyclicForwardDiff a x =
        if x.1 = n - 3 then -(θ : ℝ) else if x.1 = n - 1 then (θ : ℝ) else 0 := by
      intro x
      have hx := x.2
      rw [Matrix.cyclicForwardDiff_apply]
      dsimp only [a]
      rw [Fin.coe_finRotate_eq_ite]
      split_ifs <;> (try omega) <;> ring
    have hadj := hw.cyclicWeakSignChanges_adjSum_sub_le_two 2 (d₁ := 0) (d₂ := 0)
      (by omega) (by omega)
    have hmul : Matrix.circulant (Matrix.cyclicForwardDiff a) *ᵥ w =
        (((θ : ℝ) / 2) • (fun j : Fin n ↦
          (w j + w ((finRotate n ^ 0) j)) -
            (w ((finRotate n ^ 2) j) + w ((finRotate n ^ (2 + 0)) j)))) ∘
          ⇑(finRotate n ^ 1) := by
      rw [circulant_mulVec_comm]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, pow_zero, Equiv.Perm.one_apply, add_zero]
      simp_rw [hda, mul_comm (w _)]
      let k₃ : Fin n := ⟨n - 3, by omega⟩
      let k₁ : Fin n := ⟨n - 1, by omega⟩
      have hk13 : k₁ ≠ k₃ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [k₁, k₃] at this; omega
      have hsplit : ∑ x : Fin n,
          (if x.1 = n - 3 then -(θ : ℝ) else if x.1 = n - 1 then (θ : ℝ) else 0) * w (i - x) =
          -(θ : ℝ) * w (i - k₃) + (θ : ℝ) * w (i - k₁) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₃),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk13, Finset.mem_univ k₁⟩)]
        have hzero : ∑ x ∈ (Finset.univ.erase k₃).erase k₁,
            (if x.1 = n - 3 then -(θ : ℝ) else if x.1 = n - 1 then (θ : ℝ) else 0) *
              w (i - x) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_erase.mp hx1.2
            have hne1 : x.1 ≠ n - 1 := fun h ↦ hx1.1 (Fin.ext h)
            have hne3 : x.1 ≠ n - 3 := fun h ↦ hx2.1 (Fin.ext h)
            simp [hne1, hne3]
        rw [hzero, add_zero]
        have hk3v : k₃.1 = n - 3 := rfl
        have hk1v : k₁.1 = n - 1 := rfl
        rw [hk3v, hk1v]
        simp [show n - 1 ≠ n - 3 by omega]
      rw [hsplit]
      have hj1 : (finRotate n ^ 1) i = i - k₁ := by
        have h := finRotate_pow_eq_sub hn 1 i
        simpa [k₁, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : n - 1 < n)] using h
      have hj3 : (finRotate n ^ 2) ((finRotate n ^ 1) i) = i - k₃ := by
        change (finRotate n ^ 2 * finRotate n ^ 1) i = i - k₃
        have hpow : (finRotate n ^ 2 * finRotate n ^ 1) i = (finRotate n ^ 3) i := by
          rw [← pow_add]
        rw [hpow]
        have h := finRotate_pow_eq_sub hn 3 i
        simpa [k₃, Nat.mod_eq_of_lt (by omega : 3 < n),
          Nat.mod_eq_of_lt (by omega : n - 3 < n)] using h
      rw [← hj3, ← hj1]
      ring
    rw [hmul, Matrix.cyclicWeakSignChanges_comp_finRotate_pow,
      Matrix.cyclicWeakSignChanges_smul_of_ne_zero (by
        have hth : (θ : ℝ) ≠ 0 := by exact_mod_cast θ.ne_zero
        exact div_ne_zero hth (by norm_num))]
    exact hadj

private lemma lem_sign_PM_caseB (p q z₁ z₂ : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hz1 : z₁ ≤ 1) (hz2 : z₂ ≤ 1)
    (w : Fin (p + z₁ + q + z₂) → ℝ) (hw : Matrix.IsCyclicUnimodal w) :
    Matrix.cyclicWeakSignChanges
      (Matrix.cyclicForwardDiff (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ w)) ≤ 2 := by
  let n : ℕ := p + z₁ + q + z₂
  have hn : 0 < n := by dsimp [n]; omega
  have : NeZero n := ⟨hn.ne'⟩
  rw [(Matrix.cyclicForwardDiff_circulant_mulVec (fourBlockSign p z₁ q z₂) w).2]
  have hmul : ∀ i : Fin n,
      (Matrix.circulant (Matrix.cyclicForwardDiff (fourBlockSign p z₁ q z₂)) *ᵥ w) i =
        (w (i - ⟨(n - 1) % n, Nat.mod_lt _ hn⟩) +
          w (i - ⟨(p + z₁ + q - 1) % n, Nat.mod_lt _ hn⟩)) -
        (w (i - ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) +
          w (i - ⟨(p + z₁ - 1) % n, Nat.mod_lt _ hn⟩)) := fun i ↦ by
    rw [circulant_mulVec_comm]
    change ∑ j : Fin n, w (i - j) * Matrix.cyclicForwardDiff (fourBlockSign p z₁ q z₂) j = _
    simp only [Matrix.cyclicForwardDiff_apply]
    simp_rw [mul_comm (w _), sub_mul]
    rw [Finset.sum_sub_distrib]
    have hreidx : ∑ j : Fin n, fourBlockSign p z₁ q z₂ (finRotate n j) * w (i - j) =
        ∑ k : Fin n, fourBlockSign p z₁ q z₂ k * w (i - (finRotate n).symm k) := by
      refine Fintype.sum_bijective (finRotate n) (finRotate n).bijective _ _ fun j ↦ ?_
      simp
    change (∑ j : Fin n, fourBlockSign p z₁ q z₂ (finRotate n j) * w (i - j)) -
        (∑ j : Fin n, fourBlockSign p z₁ q z₂ j * w (i - j)) = _
    rw [hreidx, ← Finset.sum_sub_distrib]
    have hsplit : ∑ k : Fin n,
          (fourBlockSign p z₁ q z₂ k * w (i - (finRotate n).symm k) -
            fourBlockSign p z₁ q z₂ k * w (i - k)) =
        (∑ k ∈ Finset.Ico 0 p,
          (w (i - (finRotate n).symm ⟨k % n, Nat.mod_lt k hn⟩) -
            w (i - ⟨k % n, Nat.mod_lt k hn⟩))) -
        (∑ k ∈ Finset.Ico (p + z₁) (p + z₁ + q),
          (w (i - (finRotate n).symm ⟨k % n, Nat.mod_lt k hn⟩) -
            w (i - ⟨k % n, Nat.mod_lt k hn⟩))) := by
      have hrange : ∑ k : Fin n,
          (fourBlockSign p z₁ q z₂ k * w (i - (finRotate n).symm k) -
            fourBlockSign p z₁ q z₂ k * w (i - k)) =
          ∑ k ∈ Finset.range n,
            ((if k < p then
              w (i - (finRotate n).symm ⟨k % n, Nat.mod_lt k hn⟩) -
                w (i - ⟨k % n, Nat.mod_lt k hn⟩)
            else 0) -
            (if p + z₁ ≤ k ∧ k < p + z₁ + q then
              w (i - (finRotate n).symm ⟨k % n, Nat.mod_lt k hn⟩) -
                w (i - ⟨k % n, Nat.mod_lt k hn⟩)
            else 0)) := by
        refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1)
          (fun k _ ↦ Finset.mem_range.mpr k.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
          fun k _ ↦ ?_
        have hmod : (⟨k.1 % n, Nat.mod_lt k.1 hn⟩ : Fin n) = k :=
          Fin.ext (Nat.mod_eq_of_lt k.2)
        rw [hmod, fourBlockSign_apply]
        rcases lt_or_ge k.1 p with hkp | hpk
        · have h2 : ¬ (p + z₁ ≤ k.1 ∧ k.1 < p + z₁ + q) := by omega
          simp [hkp, h2]
        · rcases lt_or_ge k.1 (p + z₁) with hkz1 | hz1k
          · simp [not_lt_of_ge hpk, hkz1]
          · rcases lt_or_ge k.1 (p + z₁ + q) with hkq | hqk
            · simp [not_lt_of_ge hpk, not_lt_of_ge hz1k, hz1k, hkq]
              ring
            · simp [not_lt_of_ge hpk, not_lt_of_ge hz1k, not_lt_of_ge hqk]
      rw [hrange, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        have hfilt : (Finset.range n).filter (fun k ↦ k < p) = Finset.Ico 0 p := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          dsimp [n]; omega
        refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ hfilt ▸ hk) (fun _ _ _ _ h ↦ h)
          (fun k hk ↦ ⟨k, hfilt.symm ▸ hk, rfl⟩) (fun _ _ ↦ rfl)
      · rw [← Finset.sum_filter]
        have hfilt : (Finset.range n).filter (fun k ↦ p + z₁ ≤ k ∧ k < p + z₁ + q) =
            Finset.Ico (p + z₁) (p + z₁ + q) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          dsimp [n]; omega
        refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ hfilt ▸ hk) (fun _ _ _ _ h ↦ h)
          (fun k hk ↦ ⟨k, hfilt.symm ▸ hk, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsplit]
    have ht1 := sum_Ico_sub_finRotate_inv hn w i (a := 0) (b := p) hp (by dsimp [n]; omega)
    have ht2 := sum_Ico_sub_finRotate_inv hn w i (a := p + z₁) (b := p + z₁ + q)
      (by omega) (by dsimp [n]; omega)
    have hpred0 : (finRotate n).symm ⟨0 % n, Nat.mod_lt 0 hn⟩ =
        ⟨(n - 1) % n, Nat.mod_lt _ hn⟩ := by
      apply (finRotate n).injective
      ext
      simp only [Equiv.apply_symm_apply, Fin.coe_finRotate_eq_ite, Nat.zero_mod, Fin.val_mk]
      rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      split_ifs <;> omega
    have hpred_pz : (finRotate n).symm ⟨(p + z₁) % n, Nat.mod_lt _ hn⟩ =
        ⟨(p + z₁ - 1) % n, Nat.mod_lt _ hn⟩ := by
      apply (finRotate n).injective
      ext
      simp only [Equiv.apply_symm_apply, Fin.coe_finRotate_eq_ite]
      rw [Nat.mod_eq_of_lt (by dsimp [n]; omega), Nat.mod_eq_of_lt (by dsimp [n]; omega)]
      split_ifs <;> (dsimp [n] at *; omega)
    rw [ht1, ht2, hpred0, hpred_pz]
    ring
  have hadj := hw.cyclicWeakSignChanges_adjSum_sub_le_two (q + z₂) (d₁ := z₂) (d₂ := z₁)
    hz2 hz1
  have hcomp : Matrix.circulant (Matrix.cyclicForwardDiff (fourBlockSign p z₁ q z₂)) *ᵥ w =
      (fun j : Fin n ↦
        (w j + w ((finRotate n ^ z₂) j)) -
          (w ((finRotate n ^ (q + z₂)) j) + w ((finRotate n ^ (q + z₂ + z₁)) j))) ∘
        ⇑(finRotate n ^ 1) := by
    ext i
    rw [hmul i]
    simp only [Function.comp_apply]
    have hn2 : 2 ≤ n := by dsimp [n]; omega
    have hj0 : (finRotate n ^ 1) i = i - ⟨(n - 1) % n, Nat.mod_lt _ hn⟩ := by
      have h := finRotate_pow_eq_sub hn 1 i
      rwa [Nat.mod_eq_of_lt (by omega : 1 < n)] at h
    have hj_z2 : (finRotate n ^ z₂) ((finRotate n ^ 1) i) =
        i - ⟨(p + z₁ + q - 1) % n, Nat.mod_lt _ hn⟩ := by
      change (finRotate n ^ z₂ * finRotate n ^ 1) i = _
      have hpow : (finRotate n ^ z₂ * finRotate n ^ 1) i = (finRotate n ^ (z₂ + 1)) i := by
        rw [← pow_add]
      rw [hpow]
      have h := finRotate_pow_eq_sub hn (z₂ + 1) i
      have hmod : (n - (z₂ + 1) % n) % n = (p + z₁ + q - 1) % n := by
        rcases (by omega : z₂ = 0 ∨ z₂ = 1) with h0 | h1
        · subst h0
          rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.mod_eq_of_lt (by omega : 1 < n),
            show p + z₁ + q - 1 = n - 1 by dsimp [n]]
        · subst h1
          rcases eq_or_lt_of_le (by dsimp [n]; omega : 2 ≤ n) with heq | hlt2
          · have hmod2 : (1 + 1) % n = 0 := by rw [← heq]
            rw [hmod2, Nat.sub_zero, Nat.mod_self]
            have hpq : p + z₁ + q - 1 = 0 := by dsimp [n] at heq; omega
            rw [hpq, Nat.zero_mod]
          · rw [Nat.mod_eq_of_lt hlt2, show n - (1 + 1) = p + z₁ + q - 1 by dsimp [n]; omega]
      simpa [hmod] using h
    have hj_r : (finRotate n ^ (q + z₂)) ((finRotate n ^ 1) i) =
        i - ⟨(p + z₁ - 1) % n, Nat.mod_lt _ hn⟩ := by
      change (finRotate n ^ (q + z₂) * finRotate n ^ 1) i = _
      have hpow : (finRotate n ^ (q + z₂) * finRotate n ^ 1) i =
          (finRotate n ^ (q + z₂ + 1)) i := by
        rw [← pow_add]
      rw [hpow]
      have h := finRotate_pow_eq_sub hn (q + z₂ + 1) i
      have hmod : (n - (q + z₂ + 1) % n) % n = (p + z₁ - 1) % n := by
        have hlt : q + z₂ + 1 ≤ n := by dsimp [n]; omega
        rcases eq_or_lt_of_le hlt with heq | hlt'
        · have hpz : p + z₁ = 1 := by dsimp [n] at heq; omega
          rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, hpz, Nat.sub_self, Nat.zero_mod]
        · rw [Nat.mod_eq_of_lt hlt', show n - (q + z₂ + 1) = p + z₁ - 1 by dsimp [n]; omega]
      simpa [hmod] using h
    have hj_rz1 : (finRotate n ^ (q + z₂ + z₁)) ((finRotate n ^ 1) i) =
        i - ⟨(p - 1) % n, Nat.mod_lt _ hn⟩ := by
      change (finRotate n ^ (q + z₂ + z₁) * finRotate n ^ 1) i = _
      have hpow : (finRotate n ^ (q + z₂ + z₁) * finRotate n ^ 1) i =
          (finRotate n ^ (q + z₂ + z₁ + 1)) i := by
        rw [← pow_add]
      rw [hpow]
      have h := finRotate_pow_eq_sub hn (q + z₂ + z₁ + 1) i
      have hmod : (n - (q + z₂ + z₁ + 1) % n) % n = (p - 1) % n := by
        have hlt : q + z₂ + z₁ + 1 ≤ n := by dsimp [n]; omega
        rcases eq_or_lt_of_le hlt with heq | hlt'
        · have hp1 : p = 1 := by dsimp [n] at heq; omega
          rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, hp1, Nat.sub_self, Nat.zero_mod]
        · rw [Nat.mod_eq_of_lt hlt', show n - (q + z₂ + z₁ + 1) = p - 1 by dsimp [n]; omega]
      simpa [hmod] using h
    rw [← hj_rz1, ← hj_r, ← hj_z2, ← hj0]
    ring
  rw [hcomp, Matrix.cyclicWeakSignChanges_comp_finRotate_pow]
  exact hadj

/-- Lemma `\label{lem:sign_PM}` (`main.tex:218-223`): if `v : Fin n → ℝ` satisfies `S_c^+(v) ≤ 2`
and `w : Fin n → ℝ` satisfies `S_c^-(Δ_c w) ≤ 2`, then `S_c^-(Δ_c H_{\sign(v)} w) ≤ 2`. -/
theorem lem_sign_PM {n : ℕ} {v w : Fin n → ℝ} (hv : Matrix.cyclicStrongSignChanges v ≤ 2)
    (hw : Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff w) ≤ 2) :
    Matrix.cyclicWeakSignChanges
      (Matrix.cyclicForwardDiff (Matrix.circulant (relayVec v) *ᵥ w)) ≤ 2 := by
  rcases le_or_gt n 3 with hn3 | hn4
  · exact Matrix.cyclicWeakSignChanges_le_two_of_le_three hn3 _
  · have hn : 0 < n := by omega
    have hw_uni : Matrix.IsCyclicUnimodal w :=
      (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal w).mp hw
    rcases Matrix.exists_finRotate_sign_eq_of_cyclicStrongSignChanges_le_two hn4 hv with
      ⟨k, θ, z, hz2, _, hsig⟩ | ⟨k, p, q, z₁, z₂, hp, hq, hz1, hz2, hsum, hsig⟩
    · have hrot_eq : relayVec v ∘ ⇑(finRotate n ^ k.1) =
          fun i : Fin n ↦ if i.1 < n - z then (θ : ℝ) else 0 := by
        ext i
        have hi := hsig i
        simp only [Function.comp_apply] at hi
        simp only [Function.comp_apply, relayVec_apply, relay_def, hi]
        split_ifs
        · rcases Int.units_eq_one_or θ with rfl | rfl <;> simp
        · simp
      rw [← Matrix.cyclicWeakSignChanges_comp_finRotate_pow _ k.1,
        ← Matrix.cyclicForwardDiff_comp_finRotate_pow _ k.1,
        ← circulant_comp_finRotate_pow_mulVec, hrot_eq]
      exact lem_sign_PM_caseA hn4 θ z hz2 w hw_uni
    · subst hsum
      have hrot_eq : relayVec v ∘ ⇑(finRotate (p + z₁ + q + z₂) ^ k.1) =
          fourBlockSign p z₁ q z₂ := by
        ext i
        have hi := hsig i
        simp only [Function.comp_apply] at hi
        simp only [Function.comp_apply, relayVec_apply, relay_def, hi, fourBlockSign_apply]
        split_ifs <;> norm_num
      rw [← Matrix.cyclicWeakSignChanges_comp_finRotate_pow _ k.1,
        ← Matrix.cyclicForwardDiff_comp_finRotate_pow _ k.1,
        ← circulant_comp_finRotate_pow_mulVec, hrot_eq]
      exact lem_sign_PM_caseB p q z₁ z₂ hp hq hz1 hz2 w hw_uni

/-- Counterexample to the literal statement of Appendix Lemma `\label{lem:VB_2}`
(`main.tex:607-614`, citing Grussler 2025): for `n = 5`, `v = [1, 1, 1, -2, 2]`, and
`w = [-3, 4, 3, 0, 0]`, `S_c^-(Δ_c v) ≤ 2`, `(Δ_c v_t)^2 ≥ Δ_c v_{t-1} Δ_c v_{t+1}` holds for all
`t`, and `S_c^-(Δ_c w) ≤ 2`, yet `4 ≤ S_c^-(Δ_c (H_v w))`. -/
theorem lem_VB_2_counterexample :
    ∃ (v w : Fin 5 → ℝ),
      Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff v) ≤ 2 ∧
      (∀ t : Fin 5,
        Matrix.cyclicForwardDiff v (t - 1) * Matrix.cyclicForwardDiff v (t + 1) ≤
          (Matrix.cyclicForwardDiff v t) ^ 2) ∧
      Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff w) ≤ 2 ∧
      ¬ Matrix.cyclicWeakSignChanges
          (Matrix.cyclicForwardDiff (Matrix.circulant v *ᵥ w)) ≤ 2 := by
  let v : Fin 5 → ℝ := ![1, 1, 1, -2, 2]
  let w : Fin 5 → ℝ := ![-3, 4, 3, 0, 0]
  refine ⟨v, w, ?_, ?_, ?_, ?_⟩
  · refine (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal v).mpr ?_
    rw [Matrix.isCyclicUnimodal_def]
    refine Or.inr ⟨⟨4, by omega⟩, ⟨0, by omega⟩, ?_, ?_⟩
    · intro i j hij hjm
      change j.1 ≤ 0 at hjm
      have hi0 : i = 0 := Fin.ext (by dsimp; have : i.1 ≤ j.1 := hij; omega)
      have hj0 : j = 0 := Fin.ext (by dsimp; omega)
      subst hi0; subst hj0; exact le_rfl
    · intro i j _ hij
      have hrot4 : ∀ t : Fin 5, (finRotate 5 ^ 4) t =
          match t with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 := fun t ↦ by
        fin_cases t <;> decide
      fin_cases i <;> fin_cases j <;> simp [v, hrot4] at hij ⊢ <;> norm_num
  · intro t
    fin_cases t <;> simp [v, Matrix.cyclicForwardDiff_apply] <;> norm_num
  · refine (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal w).mpr ?_
    rw [Matrix.isCyclicUnimodal_def]
    refine Or.inr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
    · intro i j hij hjm
      fin_cases i <;> fin_cases j <;> simp [w] at hij hjm ⊢; norm_num
    · intro i j hmi hij
      fin_cases i <;> fin_cases j <;> simp [w] at hmi hij ⊢; norm_num
  · intro hle
    let y := Matrix.cyclicForwardDiff (Matrix.circulant v *ᵥ w)
    have hy_eval : ∀ k : Fin 5, y k =
        match k with | 0 => 8 | 1 => -3 | 2 => 9 | 3 => -24 | 4 => 10 := fun k ↦ by
      fin_cases k <;>
        (simp [y, v, w, Matrix.cyclicForwardDiff_apply, Matrix.mulVec, dotProduct,
          Matrix.circulant_apply, Fin.sum_univ_five]; norm_num)
    have h4 : 4 ≤ Matrix.cyclicWeakSignChanges y :=
      (Matrix.four_le_cyclicWeakSignChanges_iff y).mpr
        ⟨0, 1, 2, 3, 1, by decide, by decide, by decide,
          by simp [hy_eval 0], by simp [hy_eval 1], by simp [hy_eval 2], by simp [hy_eval 3]⟩
    have hle' : Matrix.cyclicWeakSignChanges y ≤ 2 := hle
    omega

end Papers.arxiv_2504_05941
