module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aurora Hiveley, "Experimenting with Permutation Wordle", arXiv:2506.23452,
https://arxiv.org/abs/2506.23452 (published in Journal of Integer Sequences, Vol. 29 (2026),
Article 26.1.7). Original paper copyright (c) 2025 Aurora Hiveley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CycleIndep
public import Papers.arxiv_2506_23452.RhoOne

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst Cubic Coefficients (`cyclicShiftLeft`) and Closed-Form Evaluation

Formalization of Section 4.3 (`\label{sub:worstcubic}`): Theorem 4.9 (`\label{thm:worstcubic}`),
Theorem 4.10 (`\label{thm:csl_rho2}`), Theorem 4.11 (`\label{thm:worstrho2}`), Equation (2) for
`[x³] f_{CSL}(x)`, and the `3 ≤ n ≤ 8` numerical sequence `1, 7, 51, 263, 1100, 4093` from Aurora
Hiveley, *Experimenting with Permutation Wordle* (`main.tex`,
`arXiv:2506.23452`).

## Main declarations

- `firstHitWinCount_two_cyclicShiftLeft_of_three_le`, `firstHitWinCount_two_cyclicShiftLeft`:
  Theorem 4.10 (`|{\pi \mid \rho_{CSL}(\pi) = 2}| = L_n - n - 1`).
- `firstHitWinCount_two_cyclicShiftLeft_lt`: Theorem 4.11
  (`|{\pi \mid \rho_{CSL}(\pi) = 2}| < |{\pi \mid \rho_S(\pi) = 2}|` for every inductive
  strategy `S ≠ CSL` of length `n ≥ 4`).
- `coeff_three_genPoly_cyclicShiftLeft_lt`: Theorem 4.9 (`[x³] f_{CSL}(x) < [x³] f_S(x)` for every
  inductive strategy `S ≠ CSL` of length `n ≥ 4`).
- `coeff_three_genPoly_cyclicShiftLeft_eq`, `coeff_three_genPoly_cyclicShiftLeft_rat_eq`,
  `coeff_three_genPoly_cyclicShiftLeft_range`, `exists_inductive_ne_cyclicShiftLeft`,
  `table2_cs_csl_fin4_fin5`: Equation (2) closed forms for `[x³] f_{CSL}(x)`, non-vacuity witness,
  and concrete evaluations for `3 ≤ n ≤ 8` and Table 2 (`n = 4, 5`).

## Source correspondence (`main.tex`)

- `\label{sub:worstcubic}`, `\label{thm:csl_rho2}`:
  `firstHitWinCount_two_cyclicShiftLeft_of_three_le`, `firstHitWinCount_two_cyclicShiftLeft`.
- `\label{thm:worstrho2}`: `firstHitWinCount_two_cyclicShiftLeft_lt`.
- `\label{thm:worstcubic}`: `coeff_three_genPoly_cyclicShiftLeft_lt`,
  `coeff_three_genPoly_cyclicShiftLeft_eq`, `coeff_three_genPoly_cyclicShiftLeft_rat_eq`,
  `coeff_three_genPoly_cyclicShiftLeft_range`, `exists_inductive_ne_cyclicShiftLeft`, and
  `table2_cs_csl_fin4_fin5`.
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

/-! ### Theorem 4.10: Round-2 first-hit count (`ρ = 2`) for `cyclicShiftLeft` -/

section CyclicShiftLeftRhoTwo

private lemma finRotate_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) :
    finRotate n u = u + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_ne u (Fin.last (m + 1)) with rfl | hne
  · rw [finRotate_last, Fin.last_add_one]
  · ext
    rw [coe_finRotate, ite_eq_right hne, Fin.val_add_one_of_lt]
    simp only [Fin.lt_def, Fin.val_last]
    have := u.isLt
    have : u.val ≠ m + 1 := fun hv ↦ hne (Fin.ext hv)
    omega

private lemma finRotate_apply_inv {n : ℕ} (y : Fin n) : finRotate n ((finRotate n)⁻¹ y) = y :=
  Equiv.apply_symm_apply (finRotate n) y

private lemma finRotate_symm_eq_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (y : Fin n) :
    (finRotate n)⁻¹ y = y - 1 := by
  apply (finRotate n).injective
  rw [finRotate_apply_inv, finRotate_eq_add_one hn, sub_add_cancel]

private lemma finRotate_symm_ne_cyclePred_iff_isIndepSet {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {I : Finset (Fin n)} (hI : 2 ≤ I.card) :
    (∀ y ∈ I, (finRotate n)⁻¹ y ≠ cyclePred I y) ↔
      (SimpleGraph.cycleGraph n).IsIndepSet (I : Set (Fin n)) := by
  rw [SimpleGraph.isIndepSet_cycleGraph_iff (by omega) I]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · intro h u hu hu1
    let y : Fin (m + 3) := u + 1
    have hy : y ∈ I := hu1
    have hrot_y : (finRotate (m + 3))⁻¹ y = u := by
      rw [finRotate_symm_eq_sub_one (by omega)]; exact add_sub_cancel_right u 1
    refine h y hy (hrot_y.trans ?_)
    rcases eq_or_ne u (Fin.last (m + 2)) with rfl | hne
    · have hy0 : y = 0 := Fin.last_add_one (m + 2)
      have hle : Fin.last (m + 2) ≤ cyclePred I y :=
        le_cyclePred_of_min hI hy (fun w _ ↦ by rw [hy0]; exact Fin.zero_le w) hu
      exact le_antisymm hle (Fin.le_last _)
    · have hu_lt_val : u.val < m + 2 := by
        have := u.isLt
        have : u.val ≠ m + 2 := fun hv ↦ hne (Fin.ext hv)
        omega
      have hy_val : y.val = u.val + 1 := Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)
      have hu_lt_y : u < y := by rw [Fin.lt_def, hy_val]; omega
      have hpred_lt : cyclePred I y < y := cyclePred_lt_of_exists_lt hI hy ⟨u, hu, hu_lt_y⟩
      have hu_le : u ≤ cyclePred I y := le_cyclePred_of_lt hI hy hu hu_lt_y
      have h1 := Fin.lt_def.mp hpred_lt
      have h2 := Fin.le_def.mp hu_le
      exact (Fin.ext (by omega) : cyclePred I y = u).symm
  · intro hind y hy heq
    have hu_mem : (finRotate (m + 3))⁻¹ y ∈ I := heq ▸ cyclePred_mem hy
    have hsucc_mem : (finRotate (m + 3))⁻¹ y + 1 ∈ I := by
      rw [← finRotate_eq_add_one (by omega), finRotate_apply_inv]
      exact hy
    exact hind _ hu_mem hsucc_mem

/-- For `n ≥ 3`, the number of permutations guessed by `cyclicShiftLeft n` in `3` guesses with
first correct entry at round `2` equals `Nat.lucas n - n - 1`. -/
theorem firstHitWinCount_two_cyclicShiftLeft_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cyclicShiftLeft n).firstHitWinCount 2 = Nat.lucas n - n - 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [firstHitWinCount_two_eq_card_legal hn (cyclicShiftLeft n) (cyclicShiftLeft_isInductive n),
    ← SimpleGraph.card_filter_isIndepSet_cycleGraph_ge_two (by omega)]
  congr 1; ext I
  simp only [cyclicShiftLeft_component_self, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h2, _, hlegal⟩
    exact ⟨(finRotate_symm_ne_cyclePred_iff_isIndepSet hn h2).mp hlegal, h2⟩
  · rintro ⟨hind, h2⟩
    exact ⟨h2, SimpleGraph.card_le_pred_of_isIndepSet_cycleGraph (by omega) hind,
      (finRotate_symm_ne_cyclePred_iff_isIndepSet hn h2).mpr hind⟩

/-- Theorem 4.10: for `n ≥ 4`, `|\{\pi \mid \rho_{CSL}(\pi) = 2\}| = L_n - n - 1`. -/
theorem firstHitWinCount_two_cyclicShiftLeft {n : ℕ} (hn : 4 ≤ n) :
    (cyclicShiftLeft n).firstHitWinCount 2 = Nat.lucas n - n - 1 :=
  firstHitWinCount_two_cyclicShiftLeft_of_three_le (by omega)

end CyclicShiftLeftRhoTwo

/-! ### Theorem 4.11 & Theorem 4.9: Strict suboptimality of `cyclicShiftLeft` at cubic order -/

section Suboptimality

private lemma cycle_pow_zero_injective {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)}
    (hcyc : σ.IsCycle) (hsupp : σ.support = Finset.univ) :
    Function.Injective (fun r : Fin n ↦ (σ ^ r.val) 0) := by
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  have hpow_fix : ∀ k : ℕ, (σ ^ k) 0 = 0 → n ∣ k := by
    intro k hk0
    have hpow_one : σ ^ k = 1 := by
      ext x
      by_cases hx : x ∈ σ.support
      · have h0supp : σ 0 ≠ 0 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ (0 : Fin n))
        have hxsupp : σ x ≠ x := Equiv.Perm.mem_support.mp hx
        obtain ⟨m, rfl⟩ := hcyc.exists_pow_eq h0supp hxsupp
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hk0,
          Equiv.Perm.one_apply]
      · rw [Equiv.Perm.notMem_support] at hx
        rw [Equiv.Perm.one_apply]
        clear hk0
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Fin.ext ih, hx]
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hpow_one
  intro r₁ r₂ heq
  dsimp only at heq
  rcases le_total r₁.val r₂.val with hle | hle
  · have hdiff : (σ ^ (r₂.val - r₁.val)) 0 = 0 := by
      have h1 : (σ ^ r₁.val) ((σ ^ (r₂.val - r₁.val)) 0) = (σ ^ r₁.val) 0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, heq]
      exact (σ ^ r₁.val).injective h1
    have hdvd := hpow_fix (r₂.val - r₁.val) hdiff
    have hlt := r₂.isLt
    have hsub : r₂.val - r₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  · have hdiff : (σ ^ (r₁.val - r₂.val)) 0 = 0 := by
      have h1 : (σ ^ r₂.val) ((σ ^ (r₁.val - r₂.val)) 0) = (σ ^ r₂.val) 0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, ← heq]
      exact (σ ^ r₂.val).injective h1
    have hdvd := hpow_fix (r₁.val - r₂.val) hdiff
    have hlt := r₁.isLt
    have hsub : r₁.val - r₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)

private noncomputable def cycleOrderEquiv {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)}
    (hcyc : σ.IsCycle) (hsupp : σ.support = Finset.univ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun r : Fin n ↦ (σ ^ r.val) 0)
    (Finite.injective_iff_bijective.mp (cycle_pow_zero_injective hcyc hsupp))

private lemma apply_cycleOrderEquiv_finRotate {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hcyc : σ.IsCycle) (hsupp : σ.support = Finset.univ) (r : Fin n) :
    cycleOrderEquiv hcyc hsupp (finRotate n r) = σ (cycleOrderEquiv hcyc hsupp r) := by
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_ne r (Fin.last (m + 1)) with rfl | hne
  · rw [finRotate_last]
    change (σ ^ 0) 0 = σ ((σ ^ (m + 1)) 0)
    have hpow_one : σ ^ (m + 1 + 1) = 1 := by
      simpa [hord] using pow_orderOf_eq_one σ
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hpow_one, pow_zero]
  · change (σ ^ (finRotate (m + 2) r).val) 0 = σ ((σ ^ r.val) 0)
    have hval : (finRotate (m + 2) r).val = r.val + 1 := by
      rw [coe_finRotate, ite_eq_right hne]
    rw [hval, pow_succ', Equiv.Perm.mul_apply]

private lemma add_one_le_lucas {n : ℕ} (hn : 4 ≤ n) : n + 1 ≤ Nat.lucas n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have h3 : Nat.lucas 3 = 4 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
    have h4 : Nat.lucas 4 = 7 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, h3]
    rw [Nat.zero_add]; omega
  | succ k ih =>
    have hpos := Nat.one_le_lucas (k + 3)
    have hstep : Nat.lucas (k + 1 + 4) = Nat.lucas (k + 3) + Nat.lucas (k + 4) := by
      rw [show k + 1 + 4 = (k + 3) + 2 from rfl, Nat.lucas_add_two,
        show k + 3 + 1 = k + 4 from rfl]
    rw [hstep]
    omega

/-- Theorem 4.11: for `n ≥ 4` and any inductive strategy `S ≠ cyclicShiftLeft n`,
`|\{\pi \mid \rho_{CSL}(\pi) = 2\}| < |\{\pi \mid \rho_S(\pi) = 2\}|`. -/
theorem firstHitWinCount_two_cyclicShiftLeft_lt {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hS : S.IsInductive) (hne : S ≠ cyclicShiftLeft n) :
    (cyclicShiftLeft n).firstHitWinCount 2 < S.firstHitWinCount 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [firstHitWinCount_two_cyclicShiftLeft hn, firstHitWinCount_two_eq_card_legal (by omega) S hS]
  let σ : Equiv.Perm (Fin n) := S.component n (by omega) le_rfl
  obtain ⟨hcyc, hsupp⟩ := hS.1 n (by omega) le_rfl
  have hσ_der : σ ∈ derangements (Fin n) := hS.1.isDeranged n (by omega) le_rfl
  let p : Fin n ≃ Fin n := cycleOrderEquiv hcyc hsupp
  let Indep : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun J : Finset (Fin n) ↦
      (SimpleGraph.cycleGraph n).IsIndepSet (J : Set (Fin n)) ∧ 2 ≤ J.card
  let Legal : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) ↦
      2 ≤ I.card ∧ I.card ≤ n - 1 ∧
        ∀ y ∈ I, S.component n (by omega) le_rfl y ≠ cyclePred I y
  let mapP : Finset (Fin n) ↪ Finset (Fin n) :=
    ⟨fun J ↦ J.map p.toEmbedding, fun _ _ h ↦ Finset.map_injective _ h⟩
  have hmapP (J : Finset (Fin n)) : mapP J = J.map p.toEmbedding := rfl
  have hsub : Indep.map mapP ⊆ Legal := by
    intro I hI
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_map.mp hI
    obtain ⟨hind, hJ2⟩ := (Finset.mem_filter.mp hJ).2
    rw [hmapP]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hJ2, ?_, fun y hy heq ↦ ?_⟩
    · rw [Finset.card_map]
      exact SimpleGraph.card_le_pred_of_isIndepSet_cycleGraph (by omega) hind
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      simp only [Equiv.coe_toEmbedding] at heq ⊢
      have hmem_pred : p r ∈ J.map p.toEmbedding := Finset.mem_map_of_mem _ hr
      have hmem_σ : σ (p r) ∈ J.map p.toEmbedding := by
        change σ (p r) = cyclePred (J.map p.toEmbedding) (p r) at heq
        rw [heq]; exact cyclePred_mem hmem_pred
      rw [← apply_cycleOrderEquiv_finRotate (by omega) hcyc hsupp r, Finset.mem_map] at hmem_σ
      obtain ⟨r', hr', hr'_eq⟩ := hmem_σ
      simp only [Equiv.coe_toEmbedding] at hr'_eq
      have hrot_mem : finRotate n r ∈ J := by
        rw [← p.injective hr'_eq]; exact hr'
      rw [finRotate_eq_add_one (by omega)] at hrot_mem
      exact (SimpleGraph.isIndepSet_cycleGraph_iff (by omega) J).mp hind r hr hrot_mem
  have hσ_ne_inv : σ ≠ (finRotate n)⁻¹ := fun htop ↦
    hne (S.eq_cyclicShiftLeft_of_isInductive_of_component_eq hS (by omega) htop)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin n, σ y₀ ≠ (finRotate n)⁻¹ y₀ := by
    by_contra hall; push Not at hall; exact hσ_ne_inv (Equiv.ext hall)
  let b : Fin n := (finRotate n)⁻¹ y₀
  let c : Fin n := σ y₀
  let Istar : Finset (Fin n) := {y₀, b, c}
  have hb_ne_y₀ : b ≠ y₀ :=
    ((Equiv.Perm.inv_mem_derangements_iff (finRotate n)).mpr
      ((cyclicShift_isCyclic n).isDeranged n (by omega) le_rfl)) y₀
  have hc_ne_y₀ : c ≠ y₀ := hσ_der y₀
  have hc_ne_b : c ≠ b := hy₀
  have hIstar_card : Istar.card = 3 := by
    have hnot : y₀ ∉ ({b, c} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hb_ne_y₀.symm, hc_ne_y₀.symm⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hc_ne_b.symm]
  have hIstar3 : 2 ≤ Istar.card := by omega
  have hpred_y₀ : cyclePred Istar y₀ = b := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases eq_or_ne y₀ 0 with rfl | hy0_ne
    · have hb_last : b = Fin.last (m + 3) := by
        apply (finRotate (m + 4)).injective
        rw [finRotate_apply_inv, finRotate_last]
      have hle : Fin.last (m + 3) ≤ cyclePred Istar 0 :=
        le_cyclePred_of_min hIstar3 (Finset.mem_insert_self _ _) (fun _ _ ↦ Fin.zero_le _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h0eq : cyclePred Istar 0 = Fin.last (m + 3) := le_antisymm (Fin.le_last _) hle
      exact h0eq.trans hb_last.symm
    · have hb_val : b.val + 1 = y₀.val := by
        have hrot_b : (finRotate (m + 4) b).val = y₀.val :=
          congrArg Fin.val (finRotate_apply_inv y₀)
        have hb_ne_last : b ≠ Fin.last (m + 3) := fun hlast ↦
          hy0_ne (by
            have : finRotate (m + 4) b = 0 := hlast ▸ finRotate_last
            exact (finRotate_apply_inv y₀).symm.trans this)
        rw [coe_finRotate, ite_eq_right hb_ne_last] at hrot_b
        exact hrot_b
      have hb_lt : b < y₀ := by rw [Fin.lt_def]; omega
      have hpred_lt : cyclePred Istar y₀ < y₀ :=
        cyclePred_lt_of_exists_lt hIstar3 (Finset.mem_insert_self _ _)
          ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb_lt⟩
      have hb_le : b ≤ cyclePred Istar y₀ :=
        le_cyclePred_of_lt hIstar3 (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hb_lt
      have h1 := Fin.lt_def.mp hpred_lt
      have h2 := Fin.le_def.mp hb_le
      exact Fin.ext (by omega)
  have hpred_c : cyclePred Istar c = y₀ := by
    have hmem := cyclePred_mem (I := Istar)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact h1
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rcases eq_or_ne y₀ 0 with rfl | hy0_ne
      · have hb_last : b = Fin.last (m + 3) := by
          apply (finRotate (m + 4)).injective
          rw [finRotate_apply_inv, finRotate_last]
        have h0_lt_c : (0 : Fin (m + 4)) < c :=
          Nat.pos_of_ne_zero fun hv ↦ hc_ne_y₀ (Fin.ext hv)
        have hpred_lt := cyclePred_lt_of_exists_lt (I := Istar) hIstar3
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          ⟨0, Finset.mem_insert_self _ _, h0_lt_c⟩
        rw [h2, hb_last] at hpred_lt
        exact not_lt_of_ge (Fin.le_last c) hpred_lt
      · have hb_val : b.val + 1 = y₀.val := by
          have hrot_b : (finRotate (m + 4) b).val = y₀.val :=
            congrArg Fin.val (finRotate_apply_inv y₀)
          have hb_ne_last : b ≠ Fin.last (m + 3) := fun hlast ↦
            hy0_ne (by
              have : finRotate (m + 4) b = 0 := hlast ▸ finRotate_last
              exact (finRotate_apply_inv y₀).symm.trans this)
          rw [coe_finRotate, ite_eq_right hb_ne_last] at hrot_b
          exact hrot_b
        rcases lt_or_gt_of_ne hc_ne_y₀ with hc_lt | hy0_lt_c
        · have hc_le_b : c ≤ b := by
            have := Fin.lt_def.mp hc_lt; rw [Fin.le_def]; omega
          have hmin : ∀ w ∈ Istar, c ≤ w := by
            intro w hw; simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact le_of_lt hc_lt
            · exact hc_le_b
            · exact le_rfl
          have hy0_le := le_cyclePred_of_min hIstar3
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            hmin (Finset.mem_insert_self y₀ _)
          rw [h2, Fin.le_def] at hy0_le
          omega
        · have hy0_le_pred := le_cyclePred_of_lt hIstar3
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            (Finset.mem_insert_self _ _) hy0_lt_c
          rw [h2, Fin.le_def] at hy0_le_pred
          omega
    · exact absurd h3 (cyclePred_ne_self hIstar3
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hpred_b : cyclePred Istar b = c := by
    have hmem := cyclePred_mem (I := Istar)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rcases eq_or_ne y₀ 0 with rfl | hy0_ne
      · have hb_last : b = Fin.last (m + 3) := by
          apply (finRotate (m + 4)).injective
          rw [finRotate_apply_inv, finRotate_last]
        have hc_lt_b : c < b := by
          rw [hb_last]; exact lt_of_le_of_ne (Fin.le_last c) (hb_last ▸ hc_ne_b)
        have hc_le := le_cyclePred_of_lt hIstar3
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          hc_lt_b
        rw [h1] at hc_le
        exact hc_ne_y₀ (le_antisymm hc_le (Fin.zero_le c))
      · have hb_val : b.val + 1 = y₀.val := by
          have hrot_b : (finRotate (m + 4) b).val = y₀.val :=
            congrArg Fin.val (finRotate_apply_inv y₀)
          have hb_ne_last : b ≠ Fin.last (m + 3) := fun hlast ↦
            hy0_ne (by
              have : finRotate (m + 4) b = 0 := hlast ▸ finRotate_last
              exact (finRotate_apply_inv y₀).symm.trans this)
          rw [coe_finRotate, ite_eq_right hb_ne_last] at hrot_b
          exact hrot_b
        rcases lt_or_gt_of_ne hc_ne_y₀ with hc_lt | hy0_lt_c
        · have hc_lt_b : c < b := by
            have := Fin.lt_def.mp hc_lt; rw [Fin.lt_def]; omega
          have hpred_lt := cyclePred_lt_of_exists_lt hIstar3
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              hc_lt_b⟩
          rw [h1, Fin.lt_def] at hpred_lt
          omega
        · have hmin : ∀ w ∈ Istar, b ≤ w := by
            intro w hw; simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · rw [Fin.le_def]; omega
            · exact le_rfl
            · have := Fin.lt_def.mp hy0_lt_c; rw [Fin.le_def]; omega
          have hc_le := le_cyclePred_of_min hIstar3
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hmin
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rw [h1] at hc_le
          exact not_lt_of_ge hc_le hy0_lt_c
    · exact absurd h2 (cyclePred_ne_self hIstar3
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact h3
  have hIstar_mem : Istar ∈ Legal := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, fun y hy ↦ ?_⟩
    change σ y ≠ cyclePred Istar y
    simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [hpred_y₀]; exact hc_ne_b
    · rw [hpred_b]; exact fun hσb ↦ hb_ne_y₀ (σ.injective hσb)
    · rw [hpred_c]; exact hS.1.component_sq_ne_self (by omega) le_rfl y₀
  have hIstar_not_img : Istar ∉ Indep.map mapP := by
    intro hmem
    obtain ⟨J, hJ, hJ_eq⟩ := Finset.mem_map.mp hmem
    obtain ⟨hind, _⟩ := (Finset.mem_filter.mp hJ).2
    rw [hmapP] at hJ_eq
    have hy₀_mem : y₀ ∈ J.map p.toEmbedding := hJ_eq ▸ Finset.mem_insert_self _ _
    have hc_mem : σ y₀ ∈ J.map p.toEmbedding :=
      hJ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨r, hr, hpr⟩ := Finset.mem_map.mp hy₀_mem
    simp only [Equiv.coe_toEmbedding] at hpr hc_mem
    rw [← hpr, ← apply_cycleOrderEquiv_finRotate (by omega) hcyc hsupp r, Finset.mem_map] at hc_mem
    obtain ⟨r', hr', hpr'⟩ := hc_mem
    simp only [Equiv.coe_toEmbedding] at hpr'
    have hrot_mem : finRotate n r ∈ J := by rw [← p.injective hpr']; exact hr'
    rw [finRotate_eq_add_one (by omega)] at hrot_mem
    exact (SimpleGraph.isIndepSet_cycleGraph_iff (by omega) J).mp hind r hr hrot_mem
  have hlt_card : (Indep.map mapP).card < Legal.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
      hIstar_not_img (heq ▸ hIstar_mem)⟩)
  rw [Finset.card_map] at hlt_card
  exact (SimpleGraph.card_filter_isIndepSet_cycleGraph_ge_two (by omega)).symm.trans_lt hlt_card

/-- Theorem 4.9: for every strategy length `n ≥ 4` and every inductive strategy
`S ≠ cyclicShiftLeft n`, `[x³] f_{CSL}(x) < [x³] f_S(x)`. -/
theorem coeff_three_genPoly_cyclicShiftLeft_lt {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hS : S.IsInductive) (hne : S ≠ cyclicShiftLeft n) :
    (cyclicShiftLeft n).genPoly.coeff 3 < S.genPoly.coeff 3 := by
  rw [(cyclicShiftLeft n).coeff_genPoly_eq_winningCount 3, S.coeff_genPoly_eq_winningCount 3,
    (cyclicShiftLeft n).winningCount_three_eq_sum_firstHitWinCount (by omega),
    S.winningCount_three_eq_sum_firstHitWinCount (by omega)]
  have h1CSL := firstHitWinCount_one_eq hn (cyclicShiftLeft n) (cyclicShiftLeft_isInductive n)
  have h1S := firstHitWinCount_one_eq hn S hS
  have h1_eq : (cyclicShiftLeft n).firstHitWinCount 1 = S.firstHitWinCount 1 := by omega
  have h2_lt := firstHitWinCount_two_cyclicShiftLeft_lt hn S hS hne
  have h3_eq : (cyclicShiftLeft n).firstHitWinCount 3 = S.firstHitWinCount 3 := by
    rw [firstHitWinCount_three_eq_one (by omega) (cyclicShiftLeft n) (cyclicShiftLeft_isCyclic n),
      firstHitWinCount_three_eq_one (by omega) S hS.1]
  omega

/-- Equation (2) (natural-number form): for every `n ≥ 4`,
`2 * [x³] f_{CSL}(x) + (n + 2) * 2^(n + 1) = 2 * 3^n + n^2 + 3n + 2 L_n + 2`. -/
theorem coeff_three_genPoly_cyclicShiftLeft_eq {n : ℕ} (hn : 4 ≤ n) :
    2 * (cyclicShiftLeft n).genPoly.coeff 3 + (n + 2) * 2 ^ (n + 1) =
      2 * 3 ^ n + n ^ 2 + 3 * n + 2 * Nat.lucas n + 2 := by
  rw [(cyclicShiftLeft n).coeff_genPoly_eq_winningCount 3,
    (cyclicShiftLeft n).winningCount_three_eq_sum_firstHitWinCount (by omega),
    firstHitWinCount_two_cyclicShiftLeft hn,
    firstHitWinCount_three_eq_one (by omega) (cyclicShiftLeft n) (cyclicShiftLeft_isCyclic n)]
  have h1 := firstHitWinCount_one_eq hn (cyclicShiftLeft n) (cyclicShiftLeft_isInductive n)
  have hluc := add_one_le_lucas hn
  omega

/-- Equation (2) (rational form): for every `n ≥ 4`,
`[x³] f_{CSL}(x) = 1 + (1 - 2^{n+1} + 3^n + n^2/2 + 5n/2 - n \cdot 2^n) + (L_n - n - 1)`. -/
theorem coeff_three_genPoly_cyclicShiftLeft_rat_eq {n : ℕ} (hn : 4 ≤ n) :
    ((cyclicShiftLeft n).genPoly.coeff 3 : ℚ) =
      1 + (1 - 2 ^ (n + 1) + 3 ^ n + (n : ℚ) ^ 2 / 2 + 5 * (n : ℚ) / 2 - (n : ℚ) * 2 ^ n) +
        ((Nat.lucas n : ℚ) - n - 1) := by
  have hid := congrArg (Nat.cast (R := ℚ)) (coeff_three_genPoly_cyclicShiftLeft_eq hn)
  push_cast at hid
  have hpow : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_succ]; ring
  have hhalf : ((cyclicShiftLeft n).genPoly.coeff 3 : ℚ) =
      ((2 * 3 ^ n + (n : ℚ) ^ 2 + 3 * (n : ℚ) + 2 * (Nat.lucas n : ℚ) + 2) -
        ((n : ℚ) + 2) * 2 ^ (n + 1)) / 2 := by
    linarith
  rw [hhalf, hpow]
  ring

end Suboptimality

/-! ### Concrete cubic coefficients (`3 ≤ n ≤ 8`) and Table 2 checks -/

section ConcreteChecks

private lemma lucas_three_to_eight :
    Nat.lucas 3 = 4 ∧ Nat.lucas 4 = 7 ∧ Nat.lucas 5 = 11 ∧
      Nat.lucas 6 = 18 ∧ Nat.lucas 7 = 29 ∧ Nat.lucas 8 = 47 := by
  have h3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have h4 : Nat.lucas 4 = 7 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, h3]
  have h5 : Nat.lucas 5 = 11 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.lucas_add_two, h3, h4]
  have h6 : Nat.lucas 6 = 18 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, Nat.lucas_add_two, h4, h5]
  have h7 : Nat.lucas 7 = 29 := by
    rw [show (7 : ℕ) = 5 + 2 from rfl, Nat.lucas_add_two, h5, h6]
  have h8 : Nat.lucas 8 = 47 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, Nat.lucas_add_two, h6, h7]
  exact ⟨h3, h4, h5, h6, h7, h8⟩

/-- Concrete values of `[x³] f_{CSL}(x)` for `3 ≤ n ≤ 8`: `1, 7, 51, 263, 1100, 4093`. -/
theorem coeff_three_genPoly_cyclicShiftLeft_range :
    (cyclicShiftLeft 3).genPoly.coeff 3 = 1 ∧
      (cyclicShiftLeft 4).genPoly.coeff 3 = 7 ∧
      (cyclicShiftLeft 5).genPoly.coeff 3 = 51 ∧
      (cyclicShiftLeft 6).genPoly.coeff 3 = 263 ∧
      (cyclicShiftLeft 7).genPoly.coeff 3 = 1100 ∧
      (cyclicShiftLeft 8).genPoly.coeff 3 = 4093 := by
  obtain ⟨_, hl4, hl5, hl6, hl7, hl8⟩ := lucas_three_to_eight
  have h3 : (cyclicShiftLeft 3).genPoly.coeff 3 = 1 :=
    (coeff_three_genPoly_fin_three (cyclicShiftLeft_isCyclic 3)).1
  have h4 : (cyclicShiftLeft 4).genPoly.coeff 3 = 7 := by
    have heq := coeff_three_genPoly_cyclicShiftLeft_eq (by decide : 4 ≤ 4)
    rw [hl4] at heq; norm_num at heq; linarith
  have h5 : (cyclicShiftLeft 5).genPoly.coeff 3 = 51 := by
    have heq := coeff_three_genPoly_cyclicShiftLeft_eq (by decide : 4 ≤ 5)
    rw [hl5] at heq; norm_num at heq; linarith
  have h6 : (cyclicShiftLeft 6).genPoly.coeff 3 = 263 := by
    have heq := coeff_three_genPoly_cyclicShiftLeft_eq (by decide : 4 ≤ 6)
    rw [hl6] at heq; norm_num at heq; linarith
  have h7 : (cyclicShiftLeft 7).genPoly.coeff 3 = 1100 := by
    have heq := coeff_three_genPoly_cyclicShiftLeft_eq (by decide : 4 ≤ 7)
    rw [hl7] at heq; norm_num at heq; linarith
  have h8 : (cyclicShiftLeft 8).genPoly.coeff 3 = 4093 := by
    have heq := coeff_three_genPoly_cyclicShiftLeft_eq (by decide : 4 ≤ 8)
    rw [hl8] at heq; norm_num at heq; linarith
  exact ⟨h3, h4, h5, h6, h7, h8⟩

/-- Non-vacuity witness for Theorems 4.9 and 4.11: `cyclicShift 4` is an inductive strategy of
length `4` distinct from `cyclicShiftLeft 4`. -/
theorem exists_inductive_ne_cyclicShiftLeft :
    ∃ S : Strategy 4, S.IsInductive ∧ S ≠ cyclicShiftLeft 4 := by
  refine ⟨cyclicShift 4, cyclicShift_isInductive 4, fun heq ↦ ?_⟩
  have h := congrArg (fun S : Strategy 4 ↦ S.component 4 (by decide) le_rfl) heq
  rw [cyclicShift_component, cyclicShiftLeft_component_self] at h
  exact absurd h (by decide)

/-- Table 2 (`n = 4, 5`) linear, quadratic, and cubic coefficients for `CS` and `CSL`. -/
theorem table2_cs_csl_fin4_fin5 :
    (cyclicShift 4).genPoly.coeff 1 = 1 ∧
      (cyclicShift 4).genPoly.coeff 2 = 11 ∧
      (cyclicShift 4).genPoly.coeff 3 = 11 ∧
      (cyclicShiftLeft 4).genPoly.coeff 1 = 1 ∧
      (cyclicShiftLeft 4).genPoly.coeff 2 = 11 ∧
      (cyclicShiftLeft 4).genPoly.coeff 3 = 7 ∧
      (cyclicShift 5).genPoly.coeff 1 = 1 ∧
      (cyclicShift 5).genPoly.coeff 2 = 26 ∧
      (cyclicShift 5).genPoly.coeff 3 = 66 ∧
      (cyclicShiftLeft 5).genPoly.coeff 1 = 1 ∧
      (cyclicShiftLeft 5).genPoly.coeff 2 = 26 ∧
      (cyclicShiftLeft 5).genPoly.coeff 3 = 51 := by
  have hcs4 : (cyclicShift 4).genPoly.coeff 3 = 11 := by
    rw [(cyclicShift 4).coeff_genPoly_eq_winningCount 3,
      (cyclicShift 4).winningCount_three_eq_sum_firstHitWinCount (by decide),
      firstHitWinCount_two_cyclicShift (by decide),
      firstHitWinCount_three_eq_one (by decide) (cyclicShift 4) (cyclicShift_isCyclic 4)]
    have h1 := firstHitWinCount_one_eq (by decide) (cyclicShift 4) (cyclicShift_isInductive 4)
    norm_num at h1 ⊢; linarith
  have hcs5 : (cyclicShift 5).genPoly.coeff 3 = 66 := by
    rw [(cyclicShift 5).coeff_genPoly_eq_winningCount 3,
      (cyclicShift 5).winningCount_three_eq_sum_firstHitWinCount (by decide),
      firstHitWinCount_two_cyclicShift (by decide),
      firstHitWinCount_three_eq_one (by decide) (cyclicShift 5) (cyclicShift_isCyclic 5)]
    have h1 := firstHitWinCount_one_eq (by decide) (cyclicShift 5) (cyclicShift_isInductive 5)
    norm_num at h1 ⊢; linarith
  refine ⟨coeff_one_genPoly _, ?_, hcs4, coeff_one_genPoly _, ?_,
    coeff_three_genPoly_cyclicShiftLeft_range.2.1, coeff_one_genPoly _, ?_, hcs5,
    coeff_one_genPoly _, ?_, coeff_three_genPoly_cyclicShiftLeft_range.2.2.1⟩
  · rw [coeff_two_genPoly _ (cyclicShift_isCyclic 4).isDeranged]; decide
  · rw [coeff_two_genPoly _ (cyclicShiftLeft_isCyclic 4).isDeranged]; decide
  · rw [coeff_two_genPoly _ (cyclicShift_isCyclic 5).isDeranged]; decide
  · rw [coeff_two_genPoly _ (cyclicShiftLeft_isCyclic 5).isDeranged]; decide

end ConcreteChecks

end Papers.arxiv_2506_23452
