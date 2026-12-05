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

public import Papers.arxiv_2504_05941.VariationLemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Open-Loop Variation Preservation and Non-Oscillation for Zero Relative Degree

This module formalizes the open-loop invariance, positive/negative balance necessity, and
relative-degree-zero non-oscillation results from Section 5 of Kang Tong, Christian Grussler,
and Michelle S. Chong, *Self-sustained oscillations in discrete-time relay feedback systems*
(`arXiv:2504.05941`):

* `openLoop` (`\eqref{eq:dt_rfs_without_delay}`, `\eqref{eq:open_loop_rfs}`): the open-loop map
  `o(t) = -\mathcal{C}_g(\sign(u))(t)` and its circulant representation
  `o^P = -H_{\overline{g}^P} \sign(u^P)`.
* `circulant_fourBlockSign_mulVec_apply`: evaluation of `H_{fourBlockSign p z₁ q z₂} *ᵥ w` as a
  difference of `p`-term and `q`-term block sums.
* `exists_fourBlockSign_of_isUnimodal_of_posCount_eq_negCount`: balanced unimodal oscillation
  patterns rotate to `fourBlockSign p z₁ p z₂`.
* `lem_Mickey_pres` (`\label{lem:Mickey_pres}`, `main.tex:230-240`): if `1 < P`, `g` satisfies
  `IsMonoDecImpulse`, and `u` satisfies `IsUnimodalOscillationPattern`, then `S_c^-(Δ_c o^P) ≤ 2`
  and `S_c^-(o^P) ≤ 2`, and if additionally `P_p(u^P) = P_n(u^P)`, then `S_c^+(o^P) ≤ 2` and
  `o` also satisfies `IsUnimodalOscillationPattern`.
* `thm_osci_pres_open_loop` (`\label{thm:osci_pres_open_loop}`, `main.tex:246-259`): if
  `P_p(u^P) = P_p(o^P)` and `P_n(u^P) = P_n(o^P)`, then `P_p(u^P) = P_n(u^P)`, and if
  `P_z(u^P) = 0` then `P = 2 P_p(u^P) = 2 P_p(o^P)`.
* `thm_non_oscillation` (`\label{thm:non_oscillation}`, `main.tex:265-267`): if `g` satisfies
  `IsMonoDecImpulse` with `0 < g 0`, no `u` satisfies `IsUnimodalOscillationPattern` and
  `u = -\mathcal{C}_g(\sign(u))`.

## Source correspondence

* `main.tex`:
  - Equations `eq:dt_rfs_without_delay`, `eq:open_loop_rfs` (`main.tex:214-234`) -> `openLoop`,
    `truncation_openLoop_eq_circulant`
  - Lemma `lem:Mickey_pres` (`main.tex:230-240`, proof `main.tex:661-703`) -> `lem_Mickey_pres`
  - Theorem `thm:osci_pres_open_loop` (`main.tex:246-259`, proof `main.tex:706-736`) ->
    `thm_osci_pres_open_loop`
  - Theorem `thm:non_oscillation` (`main.tex:265-267`, proof `main.tex:739-756`) ->
    `thm_non_oscillation`

## Formalization Notes

None in the results proved in this file; in `lem_Mickey_pres`, the degenerate `P = 2, 3` cases are
proved alongside `4 ≤ P`, and in `thm_osci_pres_open_loop` the `q = 0` (`posCount` or `negCount`
zero) boundary cases are also handled explicitly.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_05941

/-! ### 1. Open-Loop Map and Circulant Identities -/

/-- The open-loop relay-convolution response `o(t) = -\mathcal{C}_g(\sign(u))(t)`
(`\eqref{eq:dt_rfs_without_delay}`). -/
noncomputable def openLoop (g u : ℤ → ℝ) (t : ℤ) : ℝ :=
  -conv g (fun s ↦ relay (u s)) t

/-- Definitional expansion of `openLoop`. -/
theorem openLoop_def (g u : ℤ → ℝ) (t : ℤ) :
    openLoop g u t = -conv g (fun s ↦ relay (u s)) t := by
  rw [openLoop]

/-- Evaluation of `openLoop` at an integer time `t`. -/
@[simp]
theorem openLoop_apply (g u : ℤ → ℝ) (t : ℤ) :
    openLoop g u t = -conv g (fun s ↦ relay (u s)) t := by
  rw [openLoop]

/-- Negating the input signal negates the open-loop output. -/
theorem openLoop_neg_right (g u : ℤ → ℝ) (t : ℤ) : openLoop g (-u) t = -openLoop g u t := by
  have hfn : (fun s : ℤ ↦ relay ((-u) s)) = -(fun s : ℤ ↦ relay (u s)) := by
    ext s; simp
  rw [openLoop_apply, openLoop_apply, hfn, conv_neg_right, neg_neg]

/-- If `u` is `P`-periodic and `g ∈ ℓ₁`, then `openLoop g u` is `P`-periodic. -/
theorem periodic_openLoop {g u : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) : Function.Periodic (openLoop g u) (P : ℤ) := by
  have hs : Function.Periodic (fun s : ℤ ↦ relay (u s)) (P : ℤ) := fun s ↦ by
    simp [hu s]
  intro t
  rw [openLoop_apply, openLoop_apply, periodic_conv hg hP hs t]

/-- Circulant matrix representations `o^P = -H_{\overline{g}^P} \sign(u^P)` and
`o^P = -H_{\sign(u^P)} \overline{g}^P` (`\eqref{eq:open_loop_rfs}`). -/
theorem truncation_openLoop_eq_circulant {g u : ℤ → ℝ} (hg : Memℓp g 1) {P : ℕ} (hP : 0 < P)
    (hu : Function.Periodic u (P : ℤ)) :
    truncation P (openLoop g u) =
        -(Matrix.circulant (truncation P (periodicSum g P)) *ᵥ relayVec (truncation P u)) ∧
      truncation P (openLoop g u) =
        -(Matrix.circulant (relayVec (truncation P u)) *ᵥ truncation P (periodicSum g P)) := by
  have hs : Function.Periodic (fun s : ℤ ↦ relay (u s)) (P : ℤ) := fun s ↦ by
    simp [hu s]
  obtain ⟨h1, h2⟩ := truncation_conv_eq_circulant hg hP hs
  rw [← relayVec_truncation] at h1 h2
  have htr : truncation P (openLoop g u) = -truncation P (conv g (fun s ↦ relay (u s))) := by
    ext i; simp
  rw [htr]
  exact ⟨congrArg Neg.neg h1, congrArg Neg.neg h2⟩

/-! ### 2. Circulant Block Helpers -/

private lemma finRotate_pow_sub_local {n : ℕ} (k : ℕ) (i j : Fin n) :
    (finRotate n ^ k) (i - j) = (finRotate n ^ k) i - j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    have hsub_mod : ∀ a b : Fin n,
        ((a - b : Fin n).1 : ℤ) ≡ (a.1 : ℤ) - (b.1 : ℤ) [ZMOD n] := by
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
        rw [Int.ModEq]; push_cast; exact Int.emod_emod _ _
      exact hmod.trans ((hsub_mod i j).add_right (k : ℤ))
    have h2 : (((finRotate n ^ k) i - j).1 : ℤ) ≡ (i.1 : ℤ) - (j.1 : ℤ) + (k : ℤ) [ZMOD n] := by
      have hs := hsub_mod ((finRotate n ^ k) i) j
      simp only [Fin.coe_finRotate_pow] at hs
      have hmod : ((((i.1 + k) % n : ℕ) : ℤ) - (j.1 : ℤ)) ≡
          ((i.1 : ℤ) + (k : ℤ)) - (j.1 : ℤ) [ZMOD n] := by
        refine Int.ModEq.sub_right _ ?_
        rw [Int.ModEq]; push_cast; exact Int.emod_emod _ _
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

private lemma finRotate_pow_symm_sub_local {n : ℕ} (k : ℕ) (i j : Fin n) :
    (finRotate n ^ k).symm (i - j) = (finRotate n ^ k).symm i - j := by
  apply (finRotate n ^ k).injective
  rw [Equiv.apply_symm_apply, finRotate_pow_sub_local, Equiv.apply_symm_apply]

private lemma circulant_comp_finRotate_pow_mulVec_local {n : ℕ} (a w : Fin n → ℝ) (k : ℕ) :
    Matrix.circulant (a ∘ ⇑(finRotate n ^ k)) *ᵥ w =
      (Matrix.circulant a *ᵥ w) ∘ ⇑(finRotate n ^ k) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Function.comp_apply,
    finRotate_pow_sub_local]

/-- Entrywise evaluation of `Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ w` as the difference
between the `p`-term positive block sum and the `q`-term negative block sum. -/
theorem circulant_fourBlockSign_mulVec_apply {p z₁ q z₂ : ℕ}
    (w : Fin (p + z₁ + q + z₂) → ℝ) (i : Fin (p + z₁ + q + z₂)) :
    (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ w) i =
      (∑ j : Fin p, w (i - ⟨j.1, by omega⟩)) -
        (∑ j : Fin q, w (i - ⟨p + z₁ + j.1, by omega⟩)) := by
  let P := p + z₁ + q + z₂
  have hP : 0 < P := i.pos
  have : NeZero P := ⟨hP.ne'⟩
  have hcomm : (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ w) i =
      ∑ k : Fin P, fourBlockSign p z₁ q z₂ k * w (i - k) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    refine Fintype.sum_bijective (fun k : Fin P ↦ i - k) (Equiv.subLeft i).bijective _ _
      fun k ↦ ?_
    rw [sub_sub_cancel, mul_comm]
  rw [hcomm]
  change ∑ k : Fin (p + z₁ + q + z₂), fourBlockSign p z₁ q z₂ k * w (i - k) = _
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  have hz2 : ∑ j : Fin z₂,
      fourBlockSign p z₁ q z₂ (Fin.natAdd (p + z₁ + q) j) *
        w (i - Fin.natAdd (p + z₁ + q) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [fourBlockSign_apply, show ¬ p + z₁ + q + j.1 < p by omega,
        show ¬ p + z₁ + q + j.1 < p + z₁ by omega,
        show ¬ p + z₁ + q + j.1 < p + z₁ + q by omega]
  have hz1 : ∑ j : Fin z₁,
      fourBlockSign p z₁ q z₂ (Fin.castAdd z₂ (Fin.castAdd q (Fin.natAdd p j))) *
        w (i - Fin.castAdd z₂ (Fin.castAdd q (Fin.natAdd p j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [fourBlockSign_apply, show ¬ p + j.1 < p by omega, show p + j.1 < p + z₁ by omega]
  have hp_sum : ∑ j : Fin p,
      fourBlockSign p z₁ q z₂ (Fin.castAdd z₂ (Fin.castAdd q (Fin.castAdd z₁ j))) *
        w (i - Fin.castAdd z₂ (Fin.castAdd q (Fin.castAdd z₁ j))) =
      ∑ j : Fin p, w (i - ⟨j.1, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [fourBlockSign_apply, Fin.val_castAdd, j.2, ↓reduceIte, one_mul]
      rfl
  have hq_sum : ∑ j : Fin q,
      fourBlockSign p z₁ q z₂ (Fin.castAdd z₂ (Fin.natAdd (p + z₁) j)) *
        w (i - Fin.castAdd z₂ (Fin.natAdd (p + z₁) j)) =
      ∑ j : Fin q, -w (i - ⟨p + z₁ + j.1, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [fourBlockSign_apply, Fin.val_castAdd, Fin.val_natAdd,
        show ¬ p + z₁ + j.1 < p by omega, ↓reduceIte,
        show ¬ p + z₁ + j.1 < p + z₁ by omega, show p + z₁ + j.1 < p + z₁ + q by omega,
        neg_mul, one_mul]
      rfl
  rw [hz2, add_zero, hz1, add_zero, hp_sum, hq_sum, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma sum_circulant_fourBlockSign_mulVec {p z₁ q z₂ : ℕ}
    (w : Fin (p + z₁ + q + z₂) → ℝ) :
    ∑ i : Fin (p + z₁ + q + z₂), (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ w) i =
      ((p : ℝ) - (q : ℝ)) * ∑ i : Fin (p + z₁ + q + z₂), w i := by
  let P := p + z₁ + q + z₂
  rcases Nat.eq_zero_or_pos P with hP0 | hP
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hz1 : z₁ = 0 := by omega
    have hz2 : z₂ = 0 := by omega
    subst hp0; subst hq0; subst hz1; subst hz2
    simp
  · have : NeZero P := ⟨hP.ne'⟩
    simp_rw [circulant_fourBlockSign_mulVec_apply]
    rw [Finset.sum_sub_distrib]
    have hconst : ∀ (k : ℕ) (hk : k < P),
        ∑ i : Fin P, w (i - ⟨k, hk⟩) = ∑ i : Fin P, w i := fun k hk ↦
      Fintype.sum_bijective (fun i : Fin P ↦ i - ⟨k, hk⟩)
        (Equiv.subRight (⟨k, hk⟩ : Fin P)).bijective _ _ fun _ ↦ rfl
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
      arg 2
      ext x
      rw [hconst _ (by omega)]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
      arg 2
      ext x
      rw [hconst _ (by omega)]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring

private lemma sum_fourBlockSign (p z₁ q z₂ : ℕ) :
    ∑ i : Fin (p + z₁ + q + z₂), fourBlockSign p z₁ q z₂ i = (p : ℝ) - (q : ℝ) := by
  let P := p + z₁ + q + z₂
  rcases Nat.eq_zero_or_pos P with hP0 | hP
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hz1 : z₁ = 0 := by omega
    have hz2 : z₂ = 0 := by omega
    subst hp0; subst hq0; subst hz1; subst hz2
    simp
  · have : NeZero P := ⟨hP.ne'⟩
    have h1 : ∑ i : Fin P,
        (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ fun _ ↦ (1 : ℝ)) i =
        (P : ℝ) * ∑ k : Fin P, fourBlockSign p z₁ q z₂ k := by
      have hmul : ∀ i : Fin P,
          (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ fun _ ↦ (1 : ℝ)) i =
            ∑ k : Fin P, fourBlockSign p z₁ q z₂ k := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, mul_one]
        exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun _ ↦ rfl
      simp_rw [hmul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h2 := sum_circulant_fourBlockSign_mulVec (p := p) (z₁ := z₁) (q := q) (z₂ := z₂)
      (fun _ ↦ (1 : ℝ))
    change ∑ i : Fin P, (Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ fun _ ↦ 1) i =
        ((p : ℝ) - (q : ℝ)) * ∑ i : Fin P, (1 : ℝ) at h2
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h2
    rw [mul_comm ((p : ℝ) - (q : ℝ)) (P : ℝ)] at h2
    have hPnz : (P : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hPnz (h1.symm.trans h2)

open Fin.NatCast in
private lemma lem_Mickey_adj_contradiction {p z₁ z₂ : ℕ} (hp : 1 ≤ p) (hz1 : z₁ ≤ 1) (hz2 : z₂ ≤ 1)
    (hP4 : 4 ≤ p + z₁ + p + z₂) {h : Fin (p + z₁ + p + z₂) → ℝ} (hh : StrictAnti h)
    {x₀ : Fin (p + z₁ + p + z₂)} :
    let P := p + z₁ + p + z₂
    let y : Fin P → ℝ := fun x ↦
      (∑ j : Fin p, h (x - ⟨j.1, by omega⟩)) -
        (∑ j : Fin p, h (x - ⟨p + z₁ + j.1, by omega⟩))
    ¬ (y ((finRotate P).symm x₀) = 0 ∧ y x₀ = 0) ∧
      ∃ t : Fin P, y ((finRotate P).symm t) + y t ≠ 0 := by
  intro P y
  have hP : 0 < P := by omega
  have : NeZero P := ⟨hP.ne'⟩
  let y' : Fin P → ℝ := fun x ↦
    (∑ j ∈ Finset.range p, h (x - (j : Fin P))) -
      (∑ j ∈ Finset.range p, h (x - ((p + z₁ + j : ℕ) : Fin P)))
  have hy_eq : ∀ x : Fin P, y x = y' x := fun x ↦ by
    have hmk : ∀ {k : ℕ} (hk : k < P), (⟨k, hk⟩ : Fin P) = (k : Fin P) := fun hk ↦ by
      ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    have hlhs1 : (∑ j : Fin p, h (x - ⟨j.1, by omega⟩)) =
        ∑ j : Fin p, h (x - (j.1 : Fin P)) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (fun a ↦ h (x - a)) (hmk (by omega))
    have hlhs2 : (∑ j : Fin p, h (x - ⟨p + z₁ + j.1, by omega⟩)) =
        ∑ j : Fin p, h (x - ((p + z₁ + j.1 : ℕ) : Fin P)) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (fun a ↦ h (x - a)) (hmk (by omega))
    dsimp only [y, y']
    congr 1
    · rw [hlhs1, Fin.sum_univ_eq_sum_range (fun j ↦ h (x - (j : Fin P))) p]
    · rw [hlhs2, Fin.sum_univ_eq_sum_range (fun j ↦ h (x - ((p + z₁ + j : ℕ) : Fin P))) p]
  have hsub_le : ∀ (x : Fin P) {k : ℕ} (hk : k < P), k ≤ x.1 →
      (x - (k : Fin P)).1 = x.1 - k := fun x k hk hkx ↦ by
    have hnat : (k : Fin P) = ⟨k, hk⟩ := by ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    rw [hnat, Fin.coe_sub_iff_le.mpr (show (⟨k, hk⟩ : Fin P) ≤ x from hkx)]
  have hsub_lt : ∀ (x : Fin P) {k : ℕ} (hk : k < P), x.1 < k →
      (x - (k : Fin P)).1 = P + x.1 - k := fun x k hk hxk ↦ by
    have hnat : (k : Fin P) = ⟨k, hk⟩ := by ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    rw [hnat, Fin.coe_sub_iff_lt.mpr (show x < (⟨k, hk⟩ : Fin P) from hxk)]
  have hsub_pz2 : ∀ x : Fin P,
      x - ((p + z₁ + p : ℕ) : Fin P) = x + (z₂ : Fin P) := fun x ↦ by
    have h0 : ((p + z₁ + p : ℕ) : Fin P) + (z₂ : Fin P) = 0 := by
      rw [← Nat.cast_add, show p + z₁ + p + z₂ = P by rfl, Fin.natCast_self]
    have hneg : -((p + z₁ + p : ℕ) : Fin P) = (z₂ : Fin P) :=
      neg_eq_of_add_eq_zero_right h0
    rw [sub_eq_add_neg, hneg]
  have hadd_z2_val : ∀ x : Fin P, x.1 < p + z₁ + p → (x + (z₂ : Fin P)).1 = x.1 + z₂ :=
    fun x hx ↦ by
      have hz2P : z₂ < P := by dsimp [P]; omega
      have hxz : x.1 + z₂ < P := by dsimp [P]; omega
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hz2P, Nat.mod_eq_of_lt hxz]
  have hdiff_eq : ∀ x : Fin P,
      y' x - y' ((finRotate P).symm x) =
        (h x - h (x - ((p + z₁ : ℕ) : Fin P))) +
          (h (x - ((p + z₁ + p : ℕ) : Fin P)) - h (x - (p : Fin P))) := fun x ↦ by
    dsimp only [y']
    rw [finRotate_symm_apply]
    have htele : ∀ a : ℕ,
        (∑ j ∈ Finset.range p, h (x - ((a + j : ℕ) : Fin P))) -
          (∑ j ∈ Finset.range p, h ((x - 1) - ((a + j : ℕ) : Fin P))) =
          h (x - (a : Fin P)) - h (x - ((a + p : ℕ) : Fin P)) := fun a ↦ by
      have hshift : ∀ j ∈ Finset.range p,
          h ((x - 1) - ((a + j : ℕ) : Fin P)) = h (x - ((a + (j + 1) : ℕ) : Fin P)) :=
        fun j _ ↦ by
          congr 1
          push_cast
          abel
      rw [Finset.sum_congr rfl hshift, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun j ↦ h (x - ((a + j : ℕ) : Fin P))) p, Nat.add_zero]
    have h1 := htele 0
    simp only [Nat.zero_add, Nat.cast_zero, sub_zero] at h1
    have h2 := htele (p + z₁)
    linarith
  have hsum_at_p : 0 < y ((finRotate P).symm ⟨p, by omega⟩) + y ⟨p, by omega⟩ := by
    let xp : Fin P := ⟨p, by omega⟩
    let xpm : Fin P := ⟨p - 1, by omega⟩
    have hxps : (finRotate P).symm xp = xpm := by
      apply (finRotate P).injective
      rw [Equiv.apply_symm_apply]
      ext
      rw [Fin.coe_finRotate_of_add_one_lt (by change p - 1 + 1 < P; omega)]
      simp [xp, xpm]; omega
    rw [hxps, hy_eq, hy_eq]
    rcases (by omega : z₁ = 0 ∨ z₁ = 1) with rfl | rfl
    · have hp2 : 2 ≤ p := by dsimp [P] at hP4; omega
      let p' := p - 1
      have hp_succ : p = p' + 1 := by omega
      have h_pos1 : ∑ j ∈ Finset.range p, h (xpm - (j : Fin P)) =
          (∑ j ∈ Finset.range p', h ((j + 1 : ℕ) : Fin P)) + h (0 : Fin P) := by
        have hcongr : ∑ j ∈ Finset.range p, h (xpm - (j : Fin P)) =
            ∑ j ∈ Finset.range p, h ((p - 1 - j : ℕ) : Fin P) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjlt := Finset.mem_range.mp hj
            congr 1; ext
            rw [hsub_le xpm (by omega) (by dsimp [xpm]; omega),
              Fin.val_natCast, Nat.mod_eq_of_lt (by omega : p - 1 - j < P)]
        rw [hcongr, Finset.sum_range_reflect (fun j ↦ h (j : Fin P)) p, hp_succ,
          Finset.sum_range_succ']
        simp
      have h_pos2 : ∑ j ∈ Finset.range p, h (xp - (j : Fin P)) =
          (∑ j ∈ Finset.range p', h ((j + 1 : ℕ) : Fin P)) + h (p : Fin P) := by
        have hcongr : ∑ j ∈ Finset.range p, h (xp - (j : Fin P)) =
            ∑ j ∈ Finset.range p, h ((p - 1 - j + 1 : ℕ) : Fin P) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjlt := Finset.mem_range.mp hj
            congr 1; ext
            rw [hsub_le xp (by omega) (by dsimp [xp]; omega),
              Fin.val_natCast, Nat.mod_eq_of_lt (by omega : p - 1 - j + 1 < P)]
            dsimp [xp]; omega
        rw [hcongr, Finset.sum_range_reflect (fun j ↦ h ((j + 1 : ℕ) : Fin P)) p, hp_succ,
          Finset.sum_range_succ]
      have h_neg1 : ∑ j ∈ Finset.range p, h (xpm - ((p + 0 + j : ℕ) : Fin P)) =
          (∑ j ∈ Finset.range p', h ((p + z₂ + (j + 1) : ℕ) : Fin P)) +
            h ((p + z₂ : ℕ) : Fin P) := by
        have hcongr : ∑ j ∈ Finset.range p, h (xpm - ((p + 0 + j : ℕ) : Fin P)) =
            ∑ j ∈ Finset.range p, h ((p + z₂ + (p - 1 - j) : ℕ) : Fin P) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjlt := Finset.mem_range.mp hj
            congr 1; ext
            rw [hsub_lt xpm (by dsimp [P]; omega) (by dsimp [xpm]; omega),
              Fin.val_natCast,
              Nat.mod_eq_of_lt (by dsimp [P]; omega : p + z₂ + (p - 1 - j) < P)]
            dsimp [P, xpm]; omega
        rw [hcongr, Finset.sum_range_reflect (fun j ↦ h ((p + z₂ + j : ℕ) : Fin P)) p, hp_succ,
          Finset.sum_range_succ']
        simp
      have h_neg2 : ∑ j ∈ Finset.range p, h (xp - ((p + 0 + j : ℕ) : Fin P)) =
          (∑ j ∈ Finset.range p', h ((p + z₂ + (j + 1) : ℕ) : Fin P)) + h (0 : Fin P) := by
        have hsplit : ∑ j ∈ Finset.range p, h (xp - ((p + 0 + j : ℕ) : Fin P)) =
            (∑ j ∈ Finset.range p', h (xp - ((p + 0 + (j + 1) : ℕ) : Fin P))) +
              h (xp - ((p + 0 + 0 : ℕ) : Fin P)) := by
          nth_rw 1 [hp_succ]
          exact Finset.sum_range_succ' (fun j ↦ h (xp - ((p + 0 + j : ℕ) : Fin P))) p'
        have h0 : xp - ((p + 0 + 0 : ℕ) : Fin P) = (0 : Fin P) := by
          ext
          rw [hsub_le xp (k := p + 0 + 0) (by omega) (by dsimp [xp]; omega)]
          simp [xp]
        have hrest : ∑ j ∈ Finset.range p', h (xp - ((p + 0 + (j + 1) : ℕ) : Fin P)) =
            ∑ j ∈ Finset.range p', h ((p + z₂ + (j + 1) : ℕ) : Fin P) := by
          have hcongr : ∑ j ∈ Finset.range p', h (xp - ((p + 0 + (j + 1) : ℕ) : Fin P)) =
              ∑ j ∈ Finset.range p', h ((p + z₂ + (p' - 1 - j + 1) : ℕ) : Fin P) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hjlt := Finset.mem_range.mp hj
              congr 1; ext
              rw [hsub_lt xp (by dsimp [P]; omega) (by dsimp [xp]; omega),
                Fin.val_natCast,
                Nat.mod_eq_of_lt (by dsimp [P]; omega : p + z₂ + (p' - 1 - j + 1) < P)]
              dsimp [P, xp]; omega
          rw [hcongr, Finset.sum_range_reflect (fun j ↦ h ((p + z₂ + (j + 1) : ℕ) : Fin P)) p']
        rw [hsplit, h0, hrest]
      dsimp only [y']
      rw [h_pos1, h_pos2, h_neg1, h_neg2]
      have h_p_le : h ((p + z₂ : ℕ) : Fin P) ≤ h (p : Fin P) := by
        rcases (by omega : z₂ = 0 ∨ z₂ = 1) with rfl | rfl
        · simp
        · refine (hh ?_).le
          rw [Fin.lt_def, Fin.val_natCast, Fin.val_natCast,
            Nat.mod_eq_of_lt (by omega : p < P),
            Nat.mod_eq_of_lt (by dsimp [P]; omega : p + 1 < P)]
          omega
      have h_sum_pos : 0 < ∑ j ∈ Finset.range p',
          (h ((j + 1 : ℕ) : Fin P) - h ((p + z₂ + (j + 1) : ℕ) : Fin P)) := by
        refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
        have hjlt := Finset.mem_range.mp hj
        refine sub_pos.mpr (hh ?_)
        rw [Fin.lt_def, Fin.val_natCast, Fin.val_natCast,
          Nat.mod_eq_of_lt (by omega : j + 1 < P),
          Nat.mod_eq_of_lt (by dsimp [P]; omega : p + z₂ + (j + 1) < P)]
        omega
      rw [Finset.sum_sub_distrib] at h_sum_pos
      linarith
    · have h1 : 0 < y' xpm := by
        dsimp only [y']
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr hp⟩
        have hjlt := Finset.mem_range.mp hj
        refine sub_pos.mpr (hh ?_)
        rw [Fin.lt_def, hsub_le xpm (by omega) (by dsimp [xpm]; omega),
          hsub_lt xpm (by dsimp [P]; omega) (by dsimp [xpm]; omega)]
        dsimp [P, xpm]; omega
      have h2 : 0 < y' xp := by
        dsimp only [y']
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr hp⟩
        have hjlt := Finset.mem_range.mp hj
        refine sub_pos.mpr (hh ?_)
        rw [Fin.lt_def, hsub_le xp (by omega) (by dsimp [xp]; omega),
          hsub_lt xp (by dsimp [P]; omega) (by dsimp [xp]; omega)]
        dsimp [P, xp]; omega
      linarith
  have hsum_at_last : z₂ = 1 →
      y ((finRotate P).symm ⟨P - 1, by omega⟩) + y ⟨P - 1, by omega⟩ < 0 := fun hz2eq ↦ by
    subst hz2eq
    let xl : Fin P := ⟨P - 1, by omega⟩
    let xlm : Fin P := ⟨P - 2, by omega⟩
    have hxls : (finRotate P).symm xl = xlm := by
      apply (finRotate P).injective
      rw [Equiv.apply_symm_apply]
      ext
      rw [Fin.coe_finRotate_of_add_one_lt (by change P - 2 + 1 < P; omega)]
      simp [xl, xlm]; omega
    rw [hxls, hy_eq, hy_eq]
    have h1 : y' xlm < 0 := by
      dsimp only [y']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_neg (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr hp⟩
      have hjlt := Finset.mem_range.mp hj
      refine sub_neg.mpr (hh ?_)
      rw [Fin.lt_def, hsub_le xlm (by omega) (by dsimp [P, xlm]; omega),
        hsub_le xlm (by dsimp [P]; omega) (by dsimp [P, xlm]; omega)]
      dsimp [P, xlm]; omega
    have h2 : y' xl < 0 := by
      dsimp only [y']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_neg (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr hp⟩
      have hjlt := Finset.mem_range.mp hj
      refine sub_neg.mpr (hh ?_)
      rw [Fin.lt_def, hsub_le xl (by omega) (by dsimp [P, xl]; omega),
        hsub_le xl (by dsimp [P]; omega) (by dsimp [P, xl]; omega)]
      dsimp [P, xl]; omega
    linarith
  refine ⟨?_, ⟨p, by omega⟩, ne_of_gt hsum_at_p⟩
  rintro ⟨hprev, hcur⟩
  rw [hy_eq] at hprev hcur
  rcases lt_trichotomy x₀.1 p with hltp | heqp | hgtp
  · have hpos : 0 < y' x₀ - y' ((finRotate P).symm x₀) := by
      rw [hdiff_eq x₀]
      have h_a : h (x₀ - ((p + z₁ : ℕ) : Fin P)) < h x₀ := by
        refine hh ?_
        rw [Fin.lt_def, hsub_lt x₀ (by dsimp [P]; omega) (by omega)]
        dsimp [P]; omega
      have h_b : h (x₀ - (p : Fin P)) < h (x₀ - ((p + z₁ + p : ℕ) : Fin P)) := by
        refine hh ?_
        rw [Fin.lt_def, hsub_pz2 x₀, hadd_z2_val x₀ (by omega),
          hsub_lt x₀ (by dsimp [P]; omega) hltp]
        dsimp [P]; omega
      linarith
    linarith
  · have hxe : x₀ = ⟨p, by omega⟩ := Fin.ext heqp
    rw [← hy_eq, hxe] at hprev hcur
    linarith
  · rcases lt_or_ge x₀.1 (P - z₂) with hltP | hgeP
    · have hneg : y' x₀ - y' ((finRotate P).symm x₀) < 0 := by
        rw [hdiff_eq x₀]
        have h_a : h x₀ < h (x₀ - ((p + z₁ : ℕ) : Fin P)) := by
          refine hh ?_
          rw [Fin.lt_def, hsub_le x₀ (by dsimp [P]; omega) (by omega)]
          omega
        have h_b : h (x₀ - ((p + z₁ + p : ℕ) : Fin P)) < h (x₀ - (p : Fin P)) := by
          refine hh ?_
          rw [Fin.lt_def, hsub_pz2 x₀, hadd_z2_val x₀ (by dsimp [P] at hltP; omega),
            hsub_le x₀ (by dsimp [P]; omega) hgtp.le]
          omega
        linarith
      linarith
    · have hz2eq : z₂ = 1 := by
        have := x₀.2; dsimp [P] at this hgeP; omega
      have hxe : x₀ = ⟨P - 1, by omega⟩ := by
        ext; have := x₀.2; dsimp [P] at *; omega
      rw [← hy_eq, hxe] at hprev hcur
      have hlt := hsum_at_last hz2eq
      linarith

/-! ### 3. Sign-Pattern Factoring and Main Results -/

/-- Any balanced unimodal oscillation pattern (`P_p(u^P) = P_n(u^P)`) rotates to the four-block
sign pattern `fourBlockSign p z₁ p z₂` with `1 ≤ p` and `z₁, z₂ ≤ 1`. -/
theorem exists_fourBlockSign_of_isUnimodal_of_posCount_eq_negCount
    {P : ℕ} {u : ℤ → ℝ} (hu : IsUnimodalOscillationPattern P u)
    (hbal : posCount (truncation P u) = negCount (truncation P u)) :
    ∃ (k : Fin P) (p z₁ z₂ : ℕ) (hsum : p + z₁ + p + z₂ = P),
      1 ≤ p ∧ z₁ ≤ 1 ∧ z₂ ≤ 1 ∧
      relayVec (truncation P u) ∘ ⇑(finRotate P ^ k.1) =
        fun i : Fin P ↦ fourBlockSign p z₁ p z₂ (Fin.cast hsum.symm i) := by
  have hnz_u : truncation P u ≠ 0 := by
    intro h0
    have h2 := hu.cyclicWeakSignChanges_diff
    rw [h0, Matrix.cyclicForwardDiff_zero, Matrix.cyclicWeakSignChanges_zero] at h2
    omega
  have hw_u : Matrix.cyclicWeakSignChanges (truncation P u) = 2 := by
    obtain ⟨m, hm⟩ := Matrix.even_cyclicWeakSignChanges (truncation P u)
    have hle : Matrix.cyclicWeakSignChanges (truncation P u) ≤ 2 :=
      (Matrix.cyclicWeakSignChanges_le_cyclicStrongSignChanges _).trans
        hu.cyclicStrongSignChanges.le
    by_contra hne2
    have hw0 : Matrix.cyclicWeakSignChanges (truncation P u) = 0 := by omega
    obtain ⟨θ, hθ⟩ := (Matrix.cyclicWeakSignChanges_eq_zero_iff _).mp hw0
    have hz_both : posCount (truncation P u) = 0 ∧ negCount (truncation P u) = 0 := by
      classical
      rcases Int.units_eq_one_or θ with rfl | rfl
      · have hn0 : negCount (truncation P u) = 0 := by
          rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          exact absurd (hθ i hi.ne) (by rw [sign_eq_neg_one_iff.mpr hi]; decide)
        exact ⟨hbal.trans hn0, hn0⟩
      · have hp0 : posCount (truncation P u) = 0 := by
          rw [posCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          exact absurd (hθ i hi.ne') (by rw [sign_eq_one_iff.mpr hi]; decide)
        exact ⟨hp0, hbal.symm.trans hp0⟩
    have hall0 : truncation P u = 0 := by
      classical
      ext i
      rcases lt_trichotomy (truncation P u i) 0 with hlt | heq | hgt
      · have hpos : 0 < negCount (truncation P u) := by
          rw [negCount_def, Finset.card_pos]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        omega
      · exact heq
      · have hpos : 0 < posCount (truncation P u) := by
          rw [posCount_def, Finset.card_pos]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
        omega
    exact hnz_u hall0
  obtain ⟨k, p, q, z₁, z₂, hp, hq, hz1, hz2, hsum_P, hsig⟩ :=
    Matrix.exists_finRotate_sign_eq_of_cyclicWeak_eq_two_of_strong_le_two hw_u
      hu.cyclicStrongSignChanges.le
  have hrot_eq : relayVec (truncation P u) ∘ ⇑(finRotate P ^ k.1) =
      fun i : Fin P ↦ fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i) := by
    ext i
    have hi := hsig i
    simp only [Function.comp_apply] at hi
    simp only [Function.comp_apply, relayVec_apply, relay_def, hi, fourBlockSign_apply,
      Fin.val_cast]
    split_ifs <;> norm_num
  have hp_eq_q : p = q := by
    have hsum_v : ∑ i : Fin P, relayVec (truncation P u) i = 0 := by
      rw [sum_relayVec_eq_posCount_sub_negCount, hbal, sub_self]
    have hsum_rot : ∑ i : Fin P,
        fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i) = 0 := by
      rw [← hrot_eq]
      exact (Fintype.sum_equiv (finRotate P ^ k.1)
        (fun i ↦ relayVec (truncation P u) ((finRotate P ^ k.1) i))
        (fun i ↦ relayVec (truncation P u) i) (fun _ ↦ rfl)).trans hsum_v
    have hsum_fb : ∑ i : Fin P, fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i) =
        (p : ℝ) - (q : ℝ) :=
      (Fintype.sum_equiv (finCongr hsum_P.symm) _ (fourBlockSign p z₁ q z₂) (fun _ ↦ rfl)).trans
        (sum_fourBlockSign p z₁ q z₂)
    have heq_r : (p : ℝ) = (q : ℝ) := sub_eq_zero.mp (hsum_fb.symm.trans hsum_rot)
    exact_mod_cast heq_r
  subst hp_eq_q
  exact ⟨k, p, z₁, z₂, hsum_P, hp, hz1, hz2, hrot_eq⟩

/-- Lemma `\label{lem:Mickey_pres}` (`main.tex:230-240`): if `1 < P`, `g` satisfies
`IsMonoDecImpulse`, `u` satisfies `IsUnimodalOscillationPattern`, and
`o(t) = -\mathcal{C}_g(\sign(u))(t)`, then `S_c^-(Δ_c o^P) ≤ 2` and `S_c^-(o^P) ≤ 2`. If
additionally `P_p(u^P) = P_n(u^P)`, then `S_c^+(o^P) ≤ 2` and `o` satisfies
`IsUnimodalOscillationPattern`. -/
theorem lem_Mickey_pres {P : ℕ} (hP : 1 < P) {g u : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) (hu : IsUnimodalOscillationPattern P u) :
    let oP := truncation P (openLoop g u)
    (Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff oP) ≤ 2 ∧
      Matrix.cyclicWeakSignChanges oP ≤ 2) ∧
    (posCount (truncation P u) = negCount (truncation P u) →
      Matrix.cyclicStrongSignChanges oP ≤ 2 ∧ IsUnimodalOscillationPattern P (openLoop g u)) := by
  intro oP
  have hP_pos : 0 < P := by omega
  have hcirc := truncation_openLoop_eq_circulant hg.memℓp hP_pos hu.periodic
  have hdiff_le : Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff oP) ≤ 2 := by
    change Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (truncation P (openLoop g u))) ≤ 2
    rw [hcirc.2, Matrix.cyclicForwardDiff_neg, Matrix.cyclicWeakSignChanges_neg]
    exact lem_sign_PM hu.cyclicStrongSignChanges.le
      (hg.cyclicWeakSignChanges_diff_periodicSum hP_pos)
  have hoP_uni : Matrix.IsCyclicUnimodal oP :=
    (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal oP).mp hdiff_le
  have hw_le : Matrix.cyclicWeakSignChanges oP ≤ 2 := hoP_uni.cyclicWeakSignChanges_le_two
  refine ⟨⟨hdiff_le, hw_le⟩, fun hbal ↦ ?_⟩
  obtain ⟨k, p, z₁, z₂, hsum_P, hp, hz1, hz2, hrot_eq⟩ :=
    exists_fourBlockSign_of_isUnimodal_of_posCount_eq_negCount hu hbal
  subst hsum_P
  let P' := p + z₁ + p + z₂
  have hrot_eq' : relayVec (truncation P' u) ∘ ⇑(finRotate P' ^ k.1) = fourBlockSign p z₁ p z₂ := by
    ext i; exact congrFun hrot_eq i
  obtain ⟨r_g, hr_g⟩ := hg.exists_shift_strictAnti_periodicSum hP_pos
  let h : Fin P' → ℝ := truncation P' (periodicSum g P') ∘ ⇑(finRotate P' ^ r_g.1)
  have hh : StrictAnti h := hr_g
  let s : Fin P' ≃ Fin P' := (finRotate P' ^ r_g.1).symm
  have hgbar_eq : ∀ x : Fin P', truncation P' (periodicSum g P') x = h (s x) := fun x ↦ by
    simp [h, s]
  have hy_rot : oP ∘ ⇑(finRotate P' ^ k.1) =
      -(Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ truncation P' (periodicSum g P')) := by
    change truncation P' (openLoop g u) ∘ ⇑(finRotate P' ^ k.1) = _
    rw [hcirc.2]
    ext i
    simp only [Function.comp_apply, Pi.neg_apply]
    congr 1
    have hc := congrFun (circulant_comp_finRotate_pow_mulVec_local (relayVec (truncation P' u))
      (truncation P' (periodicSum g P')) k.1) i
    rw [hrot_eq'] at hc
    exact hc.symm
  have hs_sub : ∀ x j : Fin P', s (x - j) = s x - j := fun x j ↦
    finRotate_pow_symm_sub_local r_g.1 x j
  have hs_comm : ∀ t : Fin P', s (finRotate P' t) = finRotate P' (s t) := fun t ↦ by
    apply (finRotate P' ^ r_g.1).injective
    have hc := DFunLike.congr_fun (Commute.pow_self (finRotate P') r_g.1) (s t)
    dsimp [s] at hc ⊢
    rw [Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply] at hc
    exact hc.symm
  have hy_eval : ∀ t : Fin P',
      oP ((finRotate P' ^ k.1) t) =
        -((∑ j : Fin p, h (s t - ⟨j.1, by omega⟩)) -
          (∑ j : Fin p, h (s t - ⟨p + z₁ + j.1, by omega⟩))) := fun t ↦ by
    have h1 := congrFun hy_rot t
    simp only [Function.comp_apply, Pi.neg_apply] at h1
    rw [h1, circulant_fourBlockSign_mulVec_apply]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgbar_eq, hs_sub]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgbar_eq, hs_sub]
  have hs_le : Matrix.cyclicStrongSignChanges oP ≤ 2 := by
    rcases le_or_gt P' 3 with hle3 | hge4
    · exact Matrix.cyclicStrongSignChanges_le_two_of_le_three hle3 oP
    · by_contra hgt
      push Not at hgt
      obtain ⟨j, hj0, hj1⟩ := hoP_uni.exists_adj_eq_zero_of_two_lt_cyclicStrongSignChanges hgt
      let t : Fin P' := (finRotate P' ^ k.1).symm j
      have hcomm : (finRotate P' ^ k.1) (finRotate P' t) = finRotate P' j := by
        have hc := DFunLike.congr_fun (Commute.pow_self (finRotate P') k.1) t
        simp only [Equiv.Perm.mul_apply] at hc
        have hjt : (finRotate P' ^ k.1) t = j := Equiv.apply_symm_apply _ j
        rw [hc, hjt]
      have ht0 : oP ((finRotate P' ^ k.1) t) = 0 := by simpa [t] using hj0
      have ht1 : oP ((finRotate P' ^ k.1) (finRotate P' t)) = 0 := by
        rw [hcomm]; exact hj1
      rw [hy_eval t, neg_eq_zero] at ht0
      rw [hy_eval (finRotate P' t), neg_eq_zero] at ht1
      let x₀ : Fin P' := s (finRotate P' t)
      have hx_prev : s t = (finRotate P').symm x₀ := by
        exact ((finRotate P').eq_symm_apply.mpr (hs_comm t).symm)
      rw [hx_prev] at ht0
      exact (lem_Mickey_adj_contradiction hp hz1 hz2 hge4 hh (x₀ := x₀)).1 ⟨ht0, ht1⟩
  have hoP_nz : oP ≠ 0 := by
    rcases le_or_gt P' 3 with hle3 | hge4
    · have hp1 : p = 1 := by dsimp [P'] at hle3; omega
      subst hp1
      intro h0
      have hz1_lt : 1 + z₁ < P' := by dsimp [P']; omega
      have hev := congrArg (fun f ↦ f ((finRotate P' ^ k.1) ⟨0, hP_pos⟩)) h0
      have hy0 := hy_eval ⟨0, hP_pos⟩
      rw [hev, Pi.zero_apply] at hy0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, add_zero,
        Finset.sum_singleton] at hy0
      have hsub_eq := hh.injective (sub_eq_zero.mp (neg_eq_zero.mp hy0.symm))
      have harg_eq : (⟨0, hP_pos⟩ : Fin P') = ⟨1 + z₁, hz1_lt⟩ := sub_right_inj.mp hsub_eq
      have hval : (0 : ℕ) = 1 + z₁ := congrArg Fin.val harg_eq
      omega
    · obtain ⟨t, ht⟩ := (lem_Mickey_adj_contradiction hp hz1 hz2 hge4 hh (x₀ := ⟨p, by omega⟩)).2
      intro h0
      have hts := congrArg
        (fun f ↦ f ((finRotate P' ^ k.1) ((finRotate P').symm (s.symm t)))) h0
      have htc := congrArg (fun f ↦ f ((finRotate P' ^ k.1) (s.symm t))) h0
      have hs_symm : s ((finRotate P').symm (s.symm t)) = (finRotate P').symm t := by
        refine (finRotate P').eq_symm_apply.mpr ?_
        rw [← hs_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hs_app : s (s.symm t) = t := Equiv.apply_symm_apply s t
      have hy1 := hy_eval ((finRotate P').symm (s.symm t))
      have hy2 := hy_eval (s.symm t)
      rw [hs_symm, hts, Pi.zero_apply] at hy1
      rw [hs_app, htc, Pi.zero_apply] at hy2
      dsimp only at ht
      exact ht (by rw [neg_eq_zero.mp hy1.symm, neg_eq_zero.mp hy2.symm, add_zero])
  have hoP_sum : ∑ i : Fin P', oP i = 0 := by
    have hsum_rot : ∑ i : Fin P', oP ((finRotate P' ^ k.1) i) = ∑ i : Fin P', oP i :=
      Fintype.sum_equiv (finRotate P' ^ k.1) _ _ fun _ ↦ rfl
    rw [← hsum_rot]
    have heq : ∑ i : Fin P', oP ((finRotate P' ^ k.1) i) =
        -∑ i : Fin P', (Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ
          truncation P' (periodicSum g P')) i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrFun hy_rot i
    rw [heq, sum_circulant_fourBlockSign_mulVec, sub_self, zero_mul, neg_zero]
  have hpos_neg : (∃ i₀ : Fin P', 0 < oP i₀) ∧ (∃ i₁ : Fin P', oP i₁ < 0) := by
    have hex_nz : ∃ i : Fin P', oP i ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hoP_nz (funext hno)
    obtain ⟨i, hi⟩ := hex_nz
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨?_, ⟨i, hlt⟩⟩
      by_contra hno
      push Not at hno
      have hneg : ∑ j : Fin P', oP j < 0 :=
        Finset.sum_neg' (fun j _ ↦ hno j) ⟨i, Finset.mem_univ _, hlt⟩
      exact hneg.ne hoP_sum
    · refine ⟨⟨i, hgt⟩, ?_⟩
      by_contra hno
      push Not at hno
      have hpos : 0 < ∑ j : Fin P', oP j :=
        Finset.sum_pos' (fun j _ ↦ hno j) ⟨i, Finset.mem_univ _, hgt⟩
      exact hpos.ne' hoP_sum
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := hpos_neg
  have hw_ge2 : 2 ≤ Matrix.cyclicWeakSignChanges oP :=
    (Matrix.two_le_cyclicWeakSignChanges_iff oP).mpr
      ⟨i₀, i₁, 1, by simpa using sign_eq_one_iff.mpr hi₀,
        by simpa using sign_eq_neg_one_iff.mpr hi₁⟩
  have hs2 : Matrix.cyclicStrongSignChanges oP = 2 :=
    le_antisymm hs_le (hw_ge2.trans (Matrix.cyclicWeakSignChanges_le_cyclicStrongSignChanges oP))
  have hdiff_nz : Matrix.cyclicForwardDiff oP ≠ 0 := by
    intro h0
    have hconst : ∀ j : Fin P', oP j = oP i₀ := by
      have hstep : ∀ m : ℕ, oP ((finRotate P' ^ m) i₀) = oP i₀ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          have hd := congrFun h0 ((finRotate P' ^ m) i₀)
          rw [Matrix.cyclicForwardDiff_apply, Pi.zero_apply, sub_eq_zero] at hd
          exact hd.trans ih
      exfalso
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (finRotate P' ^ m) i₀ = i₁ := by
        refine ⟨(i₁.1 + P' - i₀.1) % P', ?_⟩
        ext
        simp only [Fin.coe_finRotate_pow]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i₀.1 + (i₁.1 + P' - i₀.1) = i₁.1 + P' by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
      have heq := hstep m
      rw [hm] at heq
      linarith
    exact (hi₁.trans hi₀).ne (hconst i₁)
  have hdiff_pos_neg :
      (∃ j₀ : Fin P', 0 < Matrix.cyclicForwardDiff oP j₀) ∧
        (∃ j₁ : Fin P', Matrix.cyclicForwardDiff oP j₁ < 0) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin P', Matrix.cyclicForwardDiff oP j ≠ 0 := by
      by_contra hno; push Not at hno; exact hdiff_nz (funext hno)
    have hsum0 : ∑ k : Fin P', Matrix.cyclicForwardDiff oP k = 0 :=
      Matrix.sum_cyclicForwardDiff oP
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · refine ⟨?_, ⟨j, hlt⟩⟩
      by_contra hno; push Not at hno
      have hneg : ∑ k : Fin P', Matrix.cyclicForwardDiff oP k < 0 :=
        Finset.sum_neg' (fun k _ ↦ hno k) ⟨j, Finset.mem_univ _, hlt⟩
      exact hneg.ne hsum0
    · refine ⟨⟨j, hgt⟩, ?_⟩
      by_contra hno; push Not at hno
      have hpos : 0 < ∑ k : Fin P', Matrix.cyclicForwardDiff oP k :=
        Finset.sum_pos' (fun k _ ↦ hno k) ⟨j, Finset.mem_univ _, hgt⟩
      exact hpos.ne' hsum0
  obtain ⟨⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩⟩ := hdiff_pos_neg
  have hdiff_ge2 : 2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff oP) :=
    (Matrix.two_le_cyclicWeakSignChanges_iff _).mpr
      ⟨j₀, j₁, 1, by simpa using sign_eq_one_iff.mpr hj₀,
        by simpa using sign_eq_neg_one_iff.mpr hj₁⟩
  have hdiff2 : Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff oP) = 2 :=
    le_antisymm hdiff_le hdiff_ge2
  refine ⟨hs_le, ?_⟩
  rw [isUnimodalOscillationPattern_def]
  exact ⟨hP_pos, periodic_openLoop hg.memℓp hP_pos hu.periodic, hdiff2, hs2⟩

open Fin.NatCast in
private lemma openLoop_posCount_le_negCount_of_neg_lt_pos {P : ℕ} (_hP : 1 < P)
    {g u : ℤ → ℝ} (hg : IsMonoDecImpulse g) (hu : IsUnimodalOscillationPattern P u)
    (hp_eq : posCount (truncation P u) = posCount (truncation P (openLoop g u)))
    (hn_eq : negCount (truncation P u) = negCount (truncation P (openLoop g u)))
    (hlt : negCount (truncation P u) < posCount (truncation P u)) : False := by
  have hP_pos : 0 < P := hu.pos_period
  let uP := truncation P u
  let oP := truncation P (openLoop g u)
  let gbar := truncation P (periodicSum g P)
  have hcirc := truncation_openLoop_eq_circulant hg.memℓp hP_pos hu.periodic
  have hgbar_pos : ∀ i : Fin P, 0 < gbar i := fun i ↦ by
    dsimp [gbar]; rw [truncation_apply]; exact hg.periodicSum_pos hP_pos (i : ℤ)
  rcases Nat.eq_zero_or_pos (negCount uP) with hq0 | hq_pos
  · have hu_nonneg : ∀ i : Fin P, 0 ≤ relayVec uP i := fun i ↦ by
      by_contra hneg
      push Not at hneg
      rw [relayVec_apply] at hneg
      have hlt0 : uP i < 0 := relay_neg_iff.mp hneg
      have hc : 0 < negCount uP := by
        classical
        rw [negCount_def, Finset.card_pos]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
      omega
    have hex_pos : ∃ i : Fin P, 0 < relayVec uP i := by
      classical
      have hc : 0 < posCount uP := by change 0 < posCount (truncation P u); omega
      rw [posCount_def, Finset.card_pos] at hc
      obtain ⟨i, hi⟩ := hc
      refine ⟨i, ?_⟩
      rw [relayVec_apply]
      exact relay_pos_iff.mpr (Finset.mem_filter.mp hi).2
    have hoP_neg : ∀ i : Fin P, oP i < 0 := fun i ↦ by
      change truncation P (openLoop g u) i < 0
      rw [hcirc.1, Pi.neg_apply, neg_lt_zero, Matrix.mulVec, dotProduct]
      obtain ⟨j₀, hj₀⟩ := hex_pos
      have hterm_nn : ∀ j : Fin P,
          0 ≤ Matrix.circulant (truncation P (periodicSum g P)) i j *
            relayVec (truncation P u) j := fun j ↦ by
        rw [Matrix.circulant_apply]
        exact mul_nonneg (hgbar_pos (i - j)).le (hu_nonneg j)
      have hj₀_pos :
          0 < Matrix.circulant (truncation P (periodicSum g P)) i j₀ *
            relayVec (truncation P u) j₀ := by
        rw [Matrix.circulant_apply]
        exact mul_pos (hgbar_pos (i - j₀)) hj₀
      exact Finset.sum_pos' (fun j _ ↦ hterm_nn j) ⟨j₀, Finset.mem_univ _, hj₀_pos⟩
    have hp_o0 : posCount oP = 0 := by
      classical
      rw [posCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact not_lt_of_gt (hoP_neg i)
    have hcontra : posCount uP = 0 := hp_eq.trans hp_o0
    change posCount (truncation P u) = 0 at hcontra
    omega
  · have hpos_pos : 0 < posCount uP := by change 0 < posCount (truncation P u); omega
    have hex_pos_neg : (∃ i₀ : Fin P, 0 < uP i₀) ∧ (∃ i₁ : Fin P, uP i₁ < 0) := by
      classical
      have hpos_pos' : 0 < (Finset.univ.filter fun i : Fin P ↦ 0 < uP i).card := by
        rwa [← posCount_def]
      have hq_pos' : 0 < (Finset.univ.filter fun i : Fin P ↦ uP i < 0).card := by
        rwa [← negCount_def]
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos_pos'
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hq_pos'
      exact ⟨⟨i₀, (Finset.mem_filter.mp hi₀).2⟩, ⟨i₁, (Finset.mem_filter.mp hi₁).2⟩⟩
    obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := hex_pos_neg
    have hw_ge2 : 2 ≤ Matrix.cyclicWeakSignChanges uP :=
      (Matrix.two_le_cyclicWeakSignChanges_iff uP).mpr
        ⟨i₀, i₁, 1, by simpa using sign_eq_one_iff.mpr hi₀,
          by simpa using sign_eq_neg_one_iff.mpr hi₁⟩
    have hw2 : Matrix.cyclicWeakSignChanges uP = 2 :=
      le_antisymm ((Matrix.cyclicWeakSignChanges_le_cyclicStrongSignChanges _).trans
        hu.cyclicStrongSignChanges.le) hw_ge2
    obtain ⟨k, p, q, z₁, z₂, hp, hq, hz1, hz2, hsum_P, hsig⟩ :=
      Matrix.exists_finRotate_sign_eq_of_cyclicWeak_eq_two_of_strong_le_two hw2
        hu.cyclicStrongSignChanges.le
    have hrot_eq : relayVec uP ∘ ⇑(finRotate P ^ k.1) =
        fun i : Fin P ↦ fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i) := by
      ext i
      have hi := hsig i
      simp only [Function.comp_apply] at hi
      simp only [Function.comp_apply, relayVec_apply, relay_def, hi, fourBlockSign_apply,
        Fin.val_cast]
      split_ifs <;> norm_num
    have hpq_counts : p = posCount uP ∧ q = negCount uP := by
      have hp_eq' : posCount (relayVec uP ∘ ⇑(finRotate P ^ k.1)) = posCount uP := by
        rw [posCount_comp_finRotate_pow, posCount_relayVec]
      have hn_eq' : negCount (relayVec uP ∘ ⇑(finRotate P ^ k.1)) = negCount uP := by
        rw [negCount_comp_finRotate_pow, negCount_relayVec]
      rw [hrot_eq] at hp_eq' hn_eq'
      classical
      rw [posCount_def] at hp_eq'
      rw [negCount_def] at hn_eq'
      have hp_card : (Finset.univ.filter fun i : Fin P ↦
          0 < fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i)).card = p := by
        have hfilt : Finset.univ.filter (fun i : Fin P ↦
            0 < fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i)) =
            Finset.univ.filter (fun i : Fin P ↦ i.1 < p) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fourBlockSign_apply,
            Fin.val_cast]
          split_ifs <;> constructor <;> intro h <;> linarith
        rw [hfilt]
        refine Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩) |>.trans
          (Finset.card_range p)
      have hq_card : (Finset.univ.filter fun i : Fin P ↦
          fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i) < 0).card = q := by
        have hfilt : Finset.univ.filter (fun i : Fin P ↦
            fourBlockSign p z₁ q z₂ (Fin.cast hsum_P.symm i) < 0) =
            Finset.univ.filter (fun i : Fin P ↦ p + z₁ ≤ i.1 ∧ i.1 < p + z₁ + q) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fourBlockSign_apply,
            Fin.val_cast]
          split_ifs <;> constructor <;> intro h <;> first | omega | linarith
        rw [hfilt]
        refine Finset.card_bij (fun i _ ↦ i.1 - (p + z₁))
          (fun i hi ↦ Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hi).2; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hi₁).2.1
            have h2 := (Finset.mem_filter.mp hi₂).2.1
            omega))
          (fun m hm ↦ ⟨⟨p + z₁ + m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hm' := Finset.mem_range.mp hm
              dsimp
              omega⟩,
            by dsimp; omega⟩) |>.trans (Finset.card_range q)
      exact ⟨hp_card.symm.trans hp_eq', hq_card.symm.trans hn_eq'⟩
    have hqp : q < p := by
      dsimp only [uP] at hpq_counts
      omega
    subst hsum_P
    let P' := p + z₁ + q + z₂
    have hrot_eq' : relayVec (truncation P' u) ∘ ⇑(finRotate P' ^ k.1) =
        fourBlockSign p z₁ q z₂ := by
      ext i; exact congrFun hrot_eq i
    have hy_rot : oP ∘ ⇑(finRotate P' ^ k.1) =
        -(Matrix.circulant (fourBlockSign p z₁ q z₂) *ᵥ gbar) := by
      change truncation P' (openLoop g u) ∘ ⇑(finRotate P' ^ k.1) = _
      rw [hcirc.2]
      ext i
      simp only [Function.comp_apply, Pi.neg_apply]
      congr 1
      have hc := congrFun (circulant_comp_finRotate_pow_mulVec_local (relayVec (truncation P' u))
        gbar k.1) i
      rw [hrot_eq'] at hc
      exact hc.symm
    let r : ℕ := if z₁ = 0 ∧ z₂ = 0 then q else q + 1
    let off_pos : ℕ := r - q - z₂
    let off_neg : ℕ := p + z₁ - r
    have hoff_pos_le : off_pos + q ≤ p := by dsimp [off_pos, r]; split_ifs <;> omega
    have hoff_neg_le : off_neg + q ≤ p := by dsimp [off_neg, r]; split_ifs <;> omega
    have hr_lt : r < P' := by dsimp [r, P']; split_ifs <;> omega
    have hsum_neg_all : ∀ i : Fin P',
        oP ((finRotate P' ^ k.1) i) + oP ((finRotate P' ^ k.1) ((finRotate P' ^ r) i)) < 0 := by
      intro i
      have : NeZero P' := ⟨hP_pos.ne'⟩
      have hi1 := congrFun hy_rot i
      have hi2 := congrFun hy_rot ((finRotate P' ^ r) i)
      simp only [Function.comp_apply, Pi.neg_apply] at hi1 hi2
      rw [hi1, hi2, circulant_fourBlockSign_mulVec_apply, circulant_fourBlockSign_mulVec_apply]
      have hmk : ∀ {m : ℕ} (hm : m < P'), (⟨m, hm⟩ : Fin P') = (m : Fin P') := fun hm ↦ by
        ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt hm]
      have hfin_eq_range : ∀ (n : ℕ) (_hn : n ≤ P') (w₀ : Fin P') (a : ℕ) (ha : a + n ≤ P'),
          (∑ j : Fin n, gbar (w₀ - ⟨a + j.1, by omega⟩)) =
            ∑ j ∈ Finset.range n, gbar (w₀ - ((a + j : ℕ) : Fin P')) := fun n _ w₀ a ha ↦ by
        have hlhs : (∑ j : Fin n, gbar (w₀ - ⟨a + j.1, by omega⟩)) =
            ∑ j : Fin n, gbar (w₀ - ((a + j.1 : ℕ) : Fin P')) :=
          Finset.sum_congr rfl fun j _ ↦ congrArg (fun idx ↦ gbar (w₀ - idx)) (hmk (by omega))
        rw [hlhs, Fin.sum_univ_eq_sum_range (fun j ↦ gbar (w₀ - ((a + j : ℕ) : Fin P'))) n]
      let S1 := ∑ j ∈ Finset.range p, gbar (i - (j : Fin P'))
      let T1 := ∑ j ∈ Finset.range q, gbar (i - ((p + z₁ + j : ℕ) : Fin P'))
      let S2 := ∑ j ∈ Finset.range p, gbar ((finRotate P' ^ r) i - (j : Fin P'))
      let T2 := ∑ j ∈ Finset.range q, gbar ((finRotate P' ^ r) i - ((p + z₁ + j : ℕ) : Fin P'))
      have hS1_eq : (∑ j : Fin p, gbar (i - ⟨j.1, by omega⟩)) = S1 := by
        simpa [S1] using hfin_eq_range p (by dsimp [P']; omega) i 0 (by dsimp [P']; omega)
      have hT1_eq : (∑ j : Fin q, gbar (i - ⟨p + z₁ + j.1, by omega⟩)) = T1 :=
        hfin_eq_range q (by dsimp [P']; omega) i (p + z₁) (by dsimp [P']; omega)
      have hS2_eq : (∑ j : Fin p, gbar ((finRotate P' ^ r) i - ⟨j.1, by omega⟩)) = S2 := by
        simpa [S2] using
          hfin_eq_range p (by dsimp [P']; omega) ((finRotate P' ^ r) i) 0 (by dsimp [P']; omega)
      have hT2_eq : (∑ j : Fin q, gbar ((finRotate P' ^ r) i - ⟨p + z₁ + j.1, by omega⟩)) = T2 :=
        hfin_eq_range q (by dsimp [P']; omega) ((finRotate P' ^ r) i) (p + z₁)
          (by dsimp [P']; omega)
      rw [hS1_eq, hT1_eq, hS2_eq, hT2_eq]
      have hrot_add : (finRotate P' ^ r) i = i + (r : Fin P') := by
        ext; rw [Fin.coe_finRotate_pow, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
      have hcancel1 : T1 = ∑ j ∈ Finset.range q,
          gbar ((finRotate P' ^ r) i - ((off_pos + j : ℕ) : Fin P')) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [hrot_add]
        have hstep : r + (p + z₁ + j) = P' + (off_pos + j) := by
          dsimp [P', off_pos, r]; split_ifs <;> omega
        have hcast_eq : ((p + z₁ + j : ℕ) : Fin P') + (r : Fin P') =
            ((off_pos + j : ℕ) : Fin P') := by
          rw [← Nat.cast_add, add_comm (p + z₁ + j) r, hstep, Nat.cast_add, Fin.natCast_self,
            zero_add]
        rw [← hcast_eq]
        abel
      have hcancel2 : T2 = ∑ j ∈ Finset.range q, gbar (i - ((off_neg + j : ℕ) : Fin P')) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [hrot_add]
        have hstep : p + z₁ + j = r + (off_neg + j) := by
          dsimp [off_neg, r]; split_ifs <;> omega
        have hcast_eq : ((p + z₁ + j : ℕ) : Fin P') =
            (r : Fin P') + ((off_neg + j : ℕ) : Fin P') := by
          rw [hstep, Nat.cast_add]
        rw [hcast_eq]
        abel
      have hsplit_S1 : S1 =
          (∑ j ∈ Finset.range off_neg, gbar (i - (j : Fin P'))) +
            (∑ j ∈ Finset.range q, gbar (i - ((off_neg + j : ℕ) : Fin P'))) +
            (∑ j ∈ Finset.range (p - (off_neg + q)),
              gbar (i - ((off_neg + q + j : ℕ) : Fin P'))) := by
        dsimp only [S1]
        have hp_eq' : p = (off_neg + q) + (p - (off_neg + q)) := by omega
        conv_lhs => rw [hp_eq', Finset.sum_range_add, Finset.sum_range_add]
      have hsplit_S2 : S2 =
          (∑ j ∈ Finset.range off_pos, gbar ((finRotate P' ^ r) i - (j : Fin P'))) +
            (∑ j ∈ Finset.range q, gbar ((finRotate P' ^ r) i - ((off_pos + j : ℕ) : Fin P'))) +
            (∑ j ∈ Finset.range (p - (off_pos + q)),
              gbar ((finRotate P' ^ r) i - ((off_pos + q + j : ℕ) : Fin P'))) := by
        dsimp only [S2]
        have hp_eq' : p = (off_pos + q) + (p - (off_pos + q)) := by omega
        conv_lhs => rw [hp_eq', Finset.sum_range_add, Finset.sum_range_add]
      have hS1_gt : 0 < S1 - T2 := by
        rw [hcancel2, hsplit_S1]
        rcases Nat.eq_zero_or_pos off_neg with h0 | hpos_off
        · have hdiff_pos : 0 < p - (off_neg + q) := by omega
          have hp2_sum : 0 < ∑ j ∈ Finset.range (p - (off_neg + q)),
              gbar (i - ((off_neg + q + j : ℕ) : Fin P')) :=
            Finset.sum_pos (fun j _ ↦ hgbar_pos _) ⟨0, Finset.mem_range.mpr hdiff_pos⟩
          have hp1_nn : 0 ≤ ∑ j ∈ Finset.range off_neg, gbar (i - (j : Fin P')) :=
            Finset.sum_nonneg fun j _ ↦ (hgbar_pos _).le
          linarith
        · have hp1_sum : 0 < ∑ j ∈ Finset.range off_neg, gbar (i - (j : Fin P')) :=
            Finset.sum_pos (fun j _ ↦ hgbar_pos _) ⟨0, Finset.mem_range.mpr hpos_off⟩
          have hp2_nn : 0 ≤ ∑ j ∈ Finset.range (p - (off_neg + q)),
              gbar (i - ((off_neg + q + j : ℕ) : Fin P')) :=
            Finset.sum_nonneg fun j _ ↦ (hgbar_pos _).le
          linarith
      have hS2_ge : 0 ≤ S2 - T1 := by
        rw [hcancel1, hsplit_S2]
        have hp1_nn : 0 ≤ ∑ j ∈ Finset.range off_pos,
            gbar ((finRotate P' ^ r) i - (j : Fin P')) :=
          Finset.sum_nonneg fun j _ ↦ (hgbar_pos _).le
        have hp2_nn : 0 ≤ ∑ j ∈ Finset.range (p - (off_pos + q)),
            gbar ((finRotate P' ^ r) i - ((off_pos + q + j : ℕ) : Fin P')) :=
          Finset.sum_nonneg fun j _ ↦ (hgbar_pos _).le
        linarith
      change -(S1 - T1) + -(S2 - T2) < 0
      linarith
    have hcard_le : posCount oP ≤ negCount oP := by
      classical
      rw [posCount_def, negCount_def]
      let f : Fin P' → Fin P' := fun j ↦
        (finRotate P' ^ k.1) ((finRotate P' ^ r) ((finRotate P' ^ k.1).symm j))
      refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      · have hj_pos : 0 < oP j := (Finset.mem_filter.mp hj).2
        have hsum_neg := hsum_neg_all ((finRotate P' ^ k.1).symm j)
        have heq_j : (finRotate P' ^ k.1) ((finRotate P' ^ k.1).symm j) = j :=
          Equiv.apply_symm_apply _ j
        rw [heq_j] at hsum_neg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; linarith⟩
      · exact (finRotate P' ^ k.1).symm.injective
          ((finRotate P' ^ r).injective ((finRotate P' ^ k.1).injective h))
    have hpos_o : posCount oP = posCount uP := hp_eq.symm
    have hneg_o : negCount oP = negCount uP := hn_eq.symm
    omega

/-- Theorem `\label{thm:osci_pres_open_loop}` (`main.tex:246-259`): if `1 < P`, `g` satisfies
`IsMonoDecImpulse`, `u` satisfies `IsUnimodalOscillationPattern`, and `P_p(u^P) = P_p(o^P)` and
`P_n(u^P) = P_n(o^P)`, then `P_p(u^P) = P_n(u^P)`. If additionally `P_z(u^P) = 0`, then
`P = 2 P_p(u^P) = 2 P_p(o^P)`. -/
theorem thm_osci_pres_open_loop {P : ℕ} (hP : 1 < P) {g u : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) (hu : IsUnimodalOscillationPattern P u)
    (hp_eq : posCount (truncation P u) = posCount (truncation P (openLoop g u)))
    (hn_eq : negCount (truncation P u) = negCount (truncation P (openLoop g u))) :
    posCount (truncation P u) = negCount (truncation P u) ∧
      (zeroCount (truncation P u) = 0 →
        P = 2 * posCount (truncation P u) ∧ P = 2 * posCount (truncation P (openLoop g u))) := by
  have hbal : posCount (truncation P u) = negCount (truncation P u) := by
    rcases lt_trichotomy (posCount (truncation P u)) (negCount (truncation P u)) with
      hlt | heq | hgt
    · exfalso
      have hne_u : negCount (truncation P (-u)) < posCount (truncation P (-u)) := by
        simpa [truncation_neg, posCount_neg, negCount_neg] using hlt
      have ho_neg : truncation P (openLoop g (-u)) = -truncation P (openLoop g u) := by
        ext i; rw [truncation_apply, openLoop_neg_right]; simp
      have hp_neg : posCount (truncation P (-u)) = posCount (truncation P (openLoop g (-u))) := by
        simpa [truncation_neg, ho_neg, posCount_neg] using hn_eq
      have hn_neg : negCount (truncation P (-u)) = negCount (truncation P (openLoop g (-u))) := by
        simpa [truncation_neg, ho_neg, negCount_neg] using hp_eq
      exact openLoop_posCount_le_negCount_of_neg_lt_pos hP hg hu.neg hp_neg hn_neg hne_u
    · exact heq
    · exact absurd hgt (fun hgt' ↦
        openLoop_posCount_le_negCount_of_neg_lt_pos hP hg hu hp_eq hn_eq hgt')
  refine ⟨hbal, fun hz0 ↦ ?_⟩
  have htot := posCount_add_negCount_add_zeroCount (truncation P u)
  omega

/-- Theorem `\label{thm:non_oscillation}` (`main.tex:265-267`): if `g` satisfies
`IsMonoDecImpulse` and `0 < g 0`, then there does not exist `u` satisfying
`IsUnimodalOscillationPattern P u` and `u = -\mathcal{C}_g(\sign(u))`. -/
theorem thm_non_oscillation {g : ℤ → ℝ} (hg : IsMonoDecImpulse g) (hg0 : 0 < g 0) :
    ¬ ∃ (P : ℕ) (u : ℤ → ℝ),
      IsUnimodalOscillationPattern P u ∧ ∀ t : ℤ, u t = -conv g (fun s ↦ relay (u s)) t := by
  rintro ⟨P, u, hu, hfp⟩
  have hP : 1 < P := hu.one_lt_period
  have hP_pos : 0 < P := hu.pos_period
  have hu_open : u = openLoop g u := funext fun t ↦ by simp [openLoop_apply, hfp t]
  have hp_eq : posCount (truncation P u) = posCount (truncation P (openLoop g u)) := by
    rw [← hu_open]
  have hn_eq : negCount (truncation P u) = negCount (truncation P (openLoop g u)) := by
    rw [← hu_open]
  have hbal : posCount (truncation P u) = negCount (truncation P u) :=
    (thm_osci_pres_open_loop hP hg hu hp_eq hn_eq).1
  obtain ⟨k, p, z₁, z₂, hsum_P, hp, hz1, hz2, hrot_eq⟩ :=
    exists_fourBlockSign_of_isUnimodal_of_posCount_eq_negCount hu hbal
  subst hsum_P
  let P' := p + z₁ + p + z₂
  have hrot_eq' : relayVec (truncation P' u) ∘ ⇑(finRotate P' ^ k.1) = fourBlockSign p z₁ p z₂ := by
    ext i; exact congrFun hrot_eq i
  have hcirc := (truncation_openLoop_eq_circulant hg.memℓp hP_pos hu.periodic).2
  have hu_circ : truncation P' u ∘ ⇑(finRotate P' ^ k.1) =
      -(Matrix.circulant (fourBlockSign p z₁ p z₂) *ᵥ truncation P' (periodicSum g P')) := by
    have h1 : truncation P' u = truncation P' (openLoop g u) := by
      ext i; simp [hfp (i : ℤ)]
    rw [h1, hcirc]
    ext i
    simp only [Function.comp_apply, Pi.neg_apply]
    congr 1
    have hc := congrFun (circulant_comp_finRotate_pow_mulVec_local (relayVec (truncation P' u))
      (truncation P' (periodicSum g P')) k.1) i
    rw [hrot_eq'] at hc
    exact hc.symm
  let idx : Fin P' := ⟨p - 1, by dsimp [P']; omega⟩
  have hu_pos : 0 < (truncation P' u ∘ ⇑(finRotate P' ^ k.1)) idx := by
    have hrelay : relay ((truncation P' u ∘ ⇑(finRotate P' ^ k.1)) idx) = 1 := by
      have h1 := congrFun hrot_eq' idx
      simp only [Function.comp_apply, relayVec_apply, fourBlockSign_apply] at h1
      simpa [idx, show p - 1 < p by omega] using h1
    exact relay_pos_iff.mp (hrelay ▸ zero_lt_one)
  have hanti : StrictAnti (truncation P' (periodicSum g P')) :=
    hg.strictAnti_periodicSum_of_zero_lt hg0 hP_pos
  have hu_neg : (truncation P' u ∘ ⇑(finRotate P' ^ k.1)) idx < 0 := by
    have : NeZero P' := ⟨hP_pos.ne'⟩
    have hev := congrFun hu_circ idx
    rw [hev, Pi.neg_apply, circulant_fourBlockSign_mulVec_apply, neg_lt_zero, sub_pos]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j _ ↦ hanti ?_
    rw [Fin.lt_def,
      Fin.coe_sub_iff_le.mpr (by change j.1 ≤ idx.1; dsimp [idx]; omega),
      Fin.coe_sub_iff_lt.mpr (by change idx.1 < p + z₁ + j.1; dsimp [idx]; omega)]
    dsimp [P', idx]; omega
  exact not_lt_of_gt hu_pos hu_neg

end Papers.arxiv_2504_05941
