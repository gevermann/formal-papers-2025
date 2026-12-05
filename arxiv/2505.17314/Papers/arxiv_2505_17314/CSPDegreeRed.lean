module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPDegreeRedOne
public import Papers.arxiv_2505_17314.CSPDegreeRedEmit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.5: Reducing the Degree (`article.tex:505–514`)

Proves **Lemma 4.5** (*Reducing the Degree*) of `arXiv:2505.17314` under standard Lean axioms:

- `reducing_degree` and `reducing_degree_family`: if `3 ≤ familyDegree F`, `0 < ε`, and
  `MaxCSPInLinearPlusRate F k ((k : ℝ) - ε)`, then `1 ≤ k` and there exist a ternary Boolean
  predicate `φ' : (Fin 3 → Bool) → Bool` with `charDeg φ' = 3` (`F' = [ConstraintPred.mk 3 φ']`,
  `familyDegree F' = 3`, `familyMaxArity F' = 3`) and `0 < ε'` (`ε' ≤ min ε (1 / 2)`) such that
  `MaxCSPInLinearPlusRate F' k ((k : ℝ) - ε')`.
- `reducing_degree_min`: dual `MinCSPInLinearPlusRate` formulation via `CSPDuality`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma degRed_time_le_main {k n m' M_ψ N_ψ r_pipe C_B K_s C_5γ T_small_c t_s : ℕ}
    {ε' : ℝ} (hk2 : 2 ≤ k) (hn1 : 1 ≤ n) (hε'_le : ε' ≤ 1 / 2)
    (hM_ψ : M_ψ ≤ (8 * k + 25) * (n + m' + 4))
    (hN_ψ : N_ψ ≤ 5 * n)
    (hC5γ : (5 : ℝ) ^ ((k : ℝ) - ε') < (C_5γ : ℝ))
    (hts : (t_s : ℝ) ≤ (K_s : ℝ) * ((M_ψ : ℝ) + (N_ψ : ℝ) ^ ((k : ℝ) - ε'))) :
    let K_tot := T_small_c + 30 + 2 * r_pipe + 40 * C_B +
      K_s * (40 * k + 130 + max C_5γ 1) + 50
    ((30 + r_pipe + (7 * C_B * (n + m' + 4) + r_pipe + 15 + t_s) : ℕ) : ℝ) ≤
      (K_tot : ℝ) * ((m' : ℝ) + (n : ℝ) ^ ((k : ℝ) - ε')) := by
  intro K_tot
  set γ : ℝ := (k : ℝ) - ε'
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hγ_ge1 : (1 : ℝ) ≤ γ := by dsimp [γ]; linarith
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hKs0 : (0 : ℝ) ≤ (K_s : ℝ) := Nat.cast_nonneg K_s
  have hCB0 : (0 : ℝ) ≤ (C_B : ℝ) := Nat.cast_nonneg C_B
  have hrp0 : (0 : ℝ) ≤ (r_pipe : ℝ) := Nat.cast_nonneg r_pipe
  have hTs0 : (0 : ℝ) ≤ (T_small_c : ℝ) := Nat.cast_nonneg T_small_c
  have h1_le_nγ : (1 : ℝ) ≤ (n : ℝ) ^ γ := by
    rw [← Real.rpow_zero (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn_real (by linarith)
  have hn_le_nγ : (n : ℝ) ≤ (n : ℝ) ^ γ := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn_real hγ_ge1
  have hnm4_le : ((n + m' + 4 : ℕ) : ℝ) ≤ (m' : ℝ) + 5 * (n : ℝ) ^ γ := by
    push_cast; linarith
  have hM_real : (M_ψ : ℝ) ≤ ((40 * k + 130 : ℕ) : ℝ) * ((m' : ℝ) + (n : ℝ) ^ γ) := by
    have h1 : (M_ψ : ℝ) ≤ ((8 * k + 25 : ℕ) : ℝ) * ((n + m' + 4 : ℕ) : ℝ) := by
      exact_mod_cast hM_ψ
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hnm4_le (Nat.cast_nonneg _))
    push_cast at h2 ⊢
    nlinarith
  have hN_rpow : (N_ψ : ℝ) ^ γ ≤ ((max C_5γ 1 : ℕ) : ℝ) * ((m' : ℝ) + (n : ℝ) ^ γ) := by
    have hN_le5 : (N_ψ : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast hN_ψ
    have h1 : (N_ψ : ℝ) ^ γ ≤ ((max C_5γ 1 : ℕ) : ℝ) * (n : ℝ) ^ γ := by
      calc (N_ψ : ℝ) ^ γ
          ≤ (5 * (n : ℝ)) ^ γ := Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le5 (by linarith)
        _ = (5 : ℝ) ^ γ * (n : ℝ) ^ γ := Real.mul_rpow (by positivity) hn_pos
        _ ≤ (C_5γ : ℝ) * (n : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right hC5γ.le (Real.rpow_nonneg hn_pos γ)
        _ ≤ ((max C_5γ 1 : ℕ) : ℝ) * (n : ℝ) ^ γ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos γ)
            exact_mod_cast le_max_left C_5γ 1
    have hmax0 : (0 : ℝ) ≤ ((max C_5γ 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hts_le : (t_s : ℝ) ≤
      (K_s : ℝ) * ((40 * k + 130 + max C_5γ 1 : ℕ) : ℝ) * ((m' : ℝ) + (n : ℝ) ^ γ) := by
    have hsum : (M_ψ : ℝ) + (N_ψ : ℝ) ^ γ ≤
        ((40 * k + 130 + max C_5γ 1 : ℕ) : ℝ) * ((m' : ℝ) + (n : ℝ) ^ γ) := by
      push_cast at hM_real hN_rpow ⊢; linarith
    exact hts.trans ((mul_le_mul_of_nonneg_left hsum hKs0).trans_eq (by ring))
  have hpre_le : ((30 + r_pipe + (7 * C_B * (n + m' + 4) + r_pipe + 15) : ℕ) : ℝ) ≤
      ((30 + 2 * r_pipe + 40 * C_B + 50 : ℕ) : ℝ) * ((m' : ℝ) + (n : ℝ) ^ γ) := by
    push_cast at hnm4_le ⊢
    nlinarith
  dsimp only [K_tot]
  push_cast at hts_le hpre_le ⊢
  nlinarith

private lemma degRed_time_le_small {k n m' r_pipe C_B K_s C_5γ T_small_c : ℕ}
    {ε' : ℝ} (hk2 : 2 ≤ k) (hn1 : 1 ≤ n) (hε'_le : ε' ≤ 1 / 2) :
    let K_tot := T_small_c + 30 + 2 * r_pipe + 40 * C_B +
      K_s * (40 * k + 130 + max C_5γ 1) + 50
    ((T_small_c * (m' + 1) + 20 : ℕ) : ℝ) ≤
      (K_tot : ℝ) * ((m' : ℝ) + (n : ℝ) ^ ((k : ℝ) - ε')) := by
  intro K_tot
  set γ : ℝ := (k : ℝ) - ε'
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm_pos : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
  have hTs0 : (0 : ℝ) ≤ (T_small_c : ℝ) := Nat.cast_nonneg T_small_c
  have h1_le_nγ : (1 : ℝ) ≤ (n : ℝ) ^ γ := by
    rw [← Real.rpow_zero (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn_real (by dsimp [γ]; linarith)
  have hK_ge : (T_small_c : ℝ) + 20 ≤ (K_tot : ℝ) := by
    have : T_small_c + 20 ≤ K_tot := by dsimp only [K_tot]; omega
    exact_mod_cast this
  have hm1_le : (m' : ℝ) + 1 ≤ (m' : ℝ) + (n : ℝ) ^ γ := by linarith
  calc ((T_small_c * (m' + 1) + 20 : ℕ) : ℝ)
      = (T_small_c : ℝ) * ((m' : ℝ) + 1) + 20 := by push_cast; ring
    _ ≤ (T_small_c : ℝ) * ((m' : ℝ) + 1) + 20 * ((m' : ℝ) + 1) := by linarith
    _ = ((T_small_c : ℝ) + 20) * ((m' : ℝ) + 1) := by ring
    _ ≤ (K_tot : ℝ) * ((m' : ℝ) + (n : ℝ) ^ γ) :=
        mul_le_mul hK_ge hm1_le (by linarith) (Nat.cast_nonneg K_tot)

/-- Lemma 4.5 (`article.tex:505–514`, *Reducing the Degree*): if `3 ≤ familyDegree F`, `0 < ε`, and
`MaxCSPInLinearPlusRate F k ((k : ℝ) - ε)`, then `1 ≤ k` and there exist a ternary Boolean
predicate `φ' : (Fin 3 → Bool) → Bool` with `charDeg φ' = 3` and `0 < ε'` (`ε' ≤ min ε (1 / 2)`)
such that `F' = [ConstraintPred.mk 3 φ']` (`familyDegree F' = 3`, `familyMaxArity F' = 3`)
satisfies `MaxCSPInLinearPlusRate F' k ((k : ℝ) - ε')`. -/
theorem reducing_degree {F : ConstraintFamily} {k : ℕ} {ε : ℝ}
    (hdeg : 3 ≤ familyDegree F) (hε : 0 < ε)
    (hsolv : MaxCSPInLinearPlusRate F k ((k : ℝ) - ε)) :
    1 ≤ k ∧ ∃ (φ' : (Fin 3 → Bool) → Bool) (ε' : ℝ),
      charDeg φ' = 3 ∧ 0 < ε' ∧ ε' ≤ min ε (1 / 2) ∧
      familyDegree [ConstraintPred.mk 3 φ'] = 3 ∧
      familyMaxArity [ConstraintPred.mk 3 φ'] = 3 ∧
      MaxCSPInLinearPlusRate [ConstraintPred.mk 3 φ'] k ((k : ℝ) - ε') := by
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    exact not_maxCSPInLinearPlusRate_zero_of_neg hε (by simpa using hsolv)
  refine ⟨hk1, ?_⟩
  obtain ⟨idx₀, hidx₀_deg⟩ := exists_charDeg_eq_familyDegree (by omega : 0 < familyDegree F)
  have hdeg_φ : 3 ≤ charDeg (F[idx₀]).pred := hidx₀_deg.symm ▸ hdeg
  obtain ⟨S₀, σ, _, hdeg_φ'⟩ := exists_pinZero_restrict_charDeg_eq_three hdeg_φ
  let φ := (F[idx₀]).pred
  let φ' : (Fin 3 → Bool) → Bool :=
    fun y ↦ φ (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false)
  have hfam_deg : familyDegree [ConstraintPred.mk 3 φ'] = 3 := by
    change max (charDeg φ') 0 = 3; rw [hdeg_φ']; rfl
  have hfam_ar : familyMaxArity [ConstraintPred.mk 3 φ'] = 3 := rfl
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le12 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_leε : ε' ≤ ε := min_le_left _ _
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    refine ⟨φ', ε', hdeg_φ', hε'_pos, le_rfl, hfam_deg, hfam_ar,
      maxCSPInLinearPlusRate_one_ternary φ' (by push_cast; linarith)⟩
  · have hk2 : 2 ≤ k := by omega
    have hsolv' : MaxCSPInLinearPlusRate F k ((k : ℝ) - ε') :=
      hsolv.mono (by linarith)
    obtain ⟨A, hA⟩ := exists_finset_pred_ne_zero (by omega : 1 ≤ charDeg (F[idx₀]).pred)
    obtain ⟨kW_s, r_s, p_sub, time_s, K_s, hkW_s, hK_s, hp_sub, hb_sub⟩ := hsolv'
    let r_pipe := max 20 r_s
    have hr7 : 7 ≤ r_pipe := by dsimp [r_pipe]; omega
    have hrs_le : r_s ≤ r_pipe := le_max_right _ _
    have h20_le : 20 ≤ r_pipe := le_max_left _ _
    let pre_pipe : Code .standard r_pipe :=
      (degRedEmitCode idx₀ S₀ σ A k).rename (Fin.castLE h20_le)
    let p_pipe : Program .standard r_pipe :=
      composeCleanProg hr7 hrs_le pre_pipe ⟨2, by omega⟩ ⟨19, by omega⟩ p_sub
    let R_full := r_pipe + 8
    have h10_le : 10 ≤ r_pipe := le_trans (by decide : 10 ≤ 20) h20_le
    let ρ : Fin 12 → Fin R_full := fun i ↦
      if i.val = 0 then ⟨r_pipe, by omega⟩
      else if i.val = 1 then ⟨r_pipe + 1, by omega⟩
      else ⟨i.val - 2, by have := i.isLt; omega⟩
    have hρ_inj : Function.Injective ρ := fun i j hEq ↦ by
      have hv : (ρ i).val = (ρ j).val := congrArg Fin.val hEq
      dsimp only [ρ] at hv
      have hi := i.isLt; have hj := j.isLt
      refine Fin.ext ?_
      split_ifs at hv <;> dsimp only at hv <;> omega
    let rFlag : Fin R_full := ⟨r_pipe, by omega⟩
    let rAux1 : Fin R_full := ⟨r_pipe + 1, by omega⟩
    let rAux2 : Fin R_full := ⟨r_pipe + 2, by omega⟩
    let rRes : Fin R_full := ⟨r_pipe + 3, by omega⟩
    let rAns : Fin R_full := ⟨r_pipe + 4, by omega⟩
    let rN_c : Fin R_full := ⟨0, by omega⟩
    let rM_c : Fin R_full := ⟨1, by omega⟩
    let rW_c : Fin R_full := ⟨2, by omega⟩
    let rTmp_c : Fin R_full := ⟨3, by omega⟩
    let rOne_c : Fin R_full := ⟨4, by omega⟩
    let largeAux : Code .standard R_full :=
      .seq (.op (.const rFlag 0)) <|
      .seq (.op (.const rAux2 0)) <|
      .seq (.op (.bin .div rW_c rM_c rN_c)) <|
      .seq (.op (.bin .add rW_c rW_c rOne_c)) <|
      .seq (.op (.const rTmp_c 8)) <|
      .seq (.op (.bin .mul rW_c rTmp_c rW_c)) <|
      .seq (.op (.const rTmp_c k)) <|
      if φ (fun _ ↦ false) then
        .seq (.op (.bin .mul rAux1 rTmp_c rN_c)) (.op (.bin .mul rAux1 rAux1 rW_c))
      else
        .seq (.op (.const rAux1 (3 * k))) (.op (.bin .mul rAux1 rAux1 rW_c))
    let N_cap := 2 * k
    let calcAux : Code .standard R_full :=
      .seq (.op (.const rOne_c 1)) <|
      .seq (.op (.load rN_c rOne_c)) <|
      .seq (.op (.const rTmp_c 2)) <|
      .seq (.op (.load rM_c rTmp_c)) <|
      .seq (.op (.const rTmp_c N_cap)) <|
      .branch (.lt rN_c rTmp_c) ((smallNMaxCSPAuxCode (r := 0) φ' k N_cap).rename ρ) largeAux
    let postMain : Code .standard R_full := .op (.bin .sub rAns rRes rAux1)
    let fullProg : Program .standard R_full := wrapGuardAuxProg p_pipe calcAux postMain
    let C_B := 40 * (k + 4) * ((F[idx₀]).arity + F.length + 2)
    let C_small := 2 ^ N_cap * N_cap ^ 3 + 10
    let C_scale_ψ := 10 * (k + 5) * (F.length + familyMaxArity F + 4)
    let C_word := max C_B (max C_small (8 * k * (k + 4)))
    let kW_word := Nat.log 2 (C_word + 1) + 4
    let kW_sub_scaled := (max kW_s 3) * (Nat.log 2 C_scale_ψ + 2)
    let kW := max kW_word kW_sub_scaled
    let T_small_c := (2 ^ N_cap + 1) *
      ((4 * (2 ^ N_cap * N_cap ^ 3) + 30) + 4 * (N_cap * 2 ^ N_cap) + 30) + 30
    let timeFn (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (w : ℕ) : ℕ :=
      if hge : 2 * k ≤ Φ'.n then
        let Ψ := degRedInstance idx₀ S₀ σ A k Φ' hk2 hge
        30 + r_pipe + (7 * C_B * (Φ'.n + Φ'.constraints.length + 4) + r_pipe + 15 + time_s Ψ w)
      else
        T_small_c * (Φ'.constraints.length + 1) + 20
    obtain ⟨C_5γ, hC5γ⟩ := exists_nat_gt ((5 : ℝ) ^ ((k : ℝ) - ε'))
    let K_tot := T_small_c + 30 + 2 * r_pipe + 40 * C_B +
      K_s * (40 * k + 130 + max C_5γ 1) + 50
    have hΨ_bounds : ∀ (Φ' : CSPInstance [ConstraintPred.mk 3 φ']) (hge : 2 * k ≤ Φ'.n),
        let Ψ := degRedInstance idx₀ S₀ σ A k Φ' hk2 hge
        Ψ.constraints.length ≤ (8 * k + 25) * (Φ'.n + Φ'.constraints.length + 4) ∧
        Ψ.n ≤ 5 * Φ'.n ∧
        Ψ.scale ≤ C_scale_ψ * Φ'.scale := fun Φ' hge ↦ by
      intro Ψ
      let n := Φ'.n
      let m' := Φ'.constraints.length
      let W := 8 * (m' / n + 1)
      have hM_le : Ψ.constraints.length ≤ (8 * k + 25) * (n + m' + 4) := by
        have hnW : n * W ≤ 8 * (m' + n) := by
          dsimp [W]; have := Nat.mul_div_le m' n; nlinarith
        have hCo : (if φ (fun _ ↦ false) then k else 3) ≤ k + 3 := by split_ifs <;> omega
        have h1 : (if φ (fun _ ↦ false) then k else 3) * n * W ≤ 8 * (k + 3) * (m' + n) := by
          calc (if φ (fun _ ↦ false) then k else 3) * n * W
              = (if φ (fun _ ↦ false) then k else 3) * (n * W) := by ring
            _ ≤ (k + 3) * (8 * (m' + n)) := Nat.mul_le_mul hCo hnW
            _ = 8 * (k + 3) * (m' + n) := by ring
        have hlen : Ψ.constraints.length =
            m' + (if φ (fun _ ↦ false) then k else 3) * n * W := by
          dsimp only [Ψ, W, m', n, φ]
          exact length_degRedInstance_constraints idx₀ S₀ σ A k Φ' hk2 hge
        rw [hlen]; nlinarith
      have hN_le : Ψ.n ≤ 5 * n := by
        dsimp only [Ψ, n]; rw [degRedInstance_n]; split_ifs <;> omega
      have hsc_le : Ψ.scale ≤ C_scale_ψ * Φ'.scale := by
        rw [CSPInstance.scale_eq, CSPInstance.scale_eq]
        have hfa' : familyMaxArity [ConstraintPred.mk 3 φ'] = 3 := rfl
        rw [hfa']
        have hnm_le : n + m' + 4 ≤ Φ'.n + Φ'.constraints.length +
            [ConstraintPred.mk 3 φ'].length + 3 + 3 := by
          dsimp only [n, m']; simp only [List.length_cons, List.length_nil]; omega
        have hΨ_le1 : Ψ.n + Ψ.constraints.length + F.length + familyMaxArity F + 3 ≤
            5 * n + (8 * k + 25) * (n + m' + 4) + (F.length + familyMaxArity F + 3) := by omega
        have hΨ_le2 : 5 * n + (8 * k + 25) * (n + m' + 4) + (F.length + familyMaxArity F + 3) ≤
            C_scale_ψ * (n + m' + 4) := by
          have h1 : 5 * n + (F.length + familyMaxArity F + 3) ≤
              (5 + F.length + familyMaxArity F + 3) * (n + m' + 4) := by
            have hA := Nat.mul_le_mul_left 5 (show n ≤ n + m' + 4 by omega)
            have hB := Nat.le_mul_of_pos_right (F.length + familyMaxArity F + 3)
              (show 0 < n + m' + 4 by omega)
            calc 5 * n + (F.length + familyMaxArity F + 3)
                ≤ 5 * (n + m' + 4) + (F.length + familyMaxArity F + 3) * (n + m' + 4) := by omega
              _ = (5 + F.length + familyMaxArity F + 3) * (n + m' + 4) := by ring
          have h2 : (8 * k + 25) + (5 + F.length + familyMaxArity F + 3) ≤ C_scale_ψ := by
            dsimp only [C_scale_ψ]
            have hA : 8 * k + 25 ≤ 8 * (k + 5) * (F.length + familyMaxArity F + 4) :=
              (by omega : 8 * k + 25 ≤ 8 * (k + 5)).trans (Nat.le_mul_of_pos_right _ (by omega))
            have hB : 5 + F.length + familyMaxArity F + 3 ≤
                2 * (k + 5) * (F.length + familyMaxArity F + 4) := by
              have hB0 : 5 + F.length + familyMaxArity F + 3 ≤
                  2 * (F.length + familyMaxArity F + 4) := by omega
              exact hB0.trans (Nat.mul_le_mul_right _ (by omega))
            have hEq : 8 * (k + 5) * (F.length + familyMaxArity F + 4) +
                2 * (k + 5) * (F.length + familyMaxArity F + 4) =
                10 * (k + 5) * (F.length + familyMaxArity F + 4) := by ring
            omega
          calc 5 * n + (8 * k + 25) * (n + m' + 4) + (F.length + familyMaxArity F + 3)
              = (8 * k + 25) * (n + m' + 4) + (5 * n + (F.length + familyMaxArity F + 3)) := by ring
            _ ≤ (8 * k + 25) * (n + m' + 4) +
                  (5 + F.length + familyMaxArity F + 3) * (n + m' + 4) := Nat.add_le_add_left h1 _
            _ = ((8 * k + 25) + (5 + F.length + familyMaxArity F + 3)) * (n + m' + 4) := by ring
            _ ≤ C_scale_ψ * (n + m' + 4) := Nat.mul_le_mul_right _ h2
        exact (hΨ_le1.trans hΨ_le2).trans (Nat.mul_le_mul_left C_scale_ψ hnm_le)
      exact ⟨hM_le, hN_le, hsc_le⟩
    refine ⟨φ', ε', hdeg_φ', hε'_pos, le_rfl, hfam_deg, hfam_ar,
      ⟨kW, R_full, fullProg, timeFn, K_tot, by dsimp [kW, kW_word]; omega,
        by dsimp [K_tot]; positivity, ?_, ?_⟩⟩
    · -- Correctness (`ComputesInTime`):
      intro Φ' w hw _
      have hw_word : logWidth kW_word Φ'.scale ≤ w :=
        (logWidth_mono (le_max_left _ _) le_rfl).trans hw
      have hfit_cw : Fits w (C_word * Φ'.scale ^ 3) :=
        fits_const_mul_pow_of_logWidth (by have := Φ'.three_le_scale; omega) hw_word
      have hsc_ge : Φ'.n + Φ'.constraints.length + 4 ≤ Φ'.scale ^ 3 := by
        have h1 : Φ'.n + Φ'.constraints.length + 4 ≤ Φ'.scale := by
          rw [CSPInstance.scale_eq]; omega
        have h2 : Φ'.scale ≤ Φ'.scale ^ 3 := Nat.le_self_pow (by decide) Φ'.scale
        omega
      have hfit_lin : ∀ C ≤ C_word, Fits w (C * (Φ'.n + Φ'.constraints.length + 4)) :=
        fun C hC ↦ hfit_cw.of_le (Nat.mul_le_mul hC hsc_ge)
      have hCB_ge : 40 * (k + 4) ≤ C_B :=
        Nat.le_mul_of_pos_right (40 * (k + 4)) (by omega)
      have hCB_lin : C_B ≤ C_B * (Φ'.n + Φ'.constraints.length + 4) :=
        Nat.le_mul_of_pos_right C_B (by omega)
      have hf1 : Fits w 1 := (hfit_lin C_B (le_max_left _ _)).of_le
        (((by omega : 1 ≤ 40 * (k + 4)).trans hCB_ge).trans hCB_lin)
      have hf2 : Fits w 2 := (hfit_lin C_B (le_max_left _ _)).of_le
        (((by omega : 2 ≤ 40 * (k + 4)).trans hCB_ge).trans hCB_lin)
      have hf2k : Fits w N_cap := (hfit_lin C_B (le_max_left _ _)).of_le
        (((by dsimp [N_cap]; omega : N_cap ≤ 40 * (k + 4)).trans hCB_ge).trans hCB_lin)
      let inp := encodeCSPInstance Φ'
      let d0 : Data R_full := .init inp
      let d1 := d0.set rOne_c 1
      let d2 := d1.set rN_c Φ'.n
      let d3 := d2.set rTmp_c 2
      let d4 := d3.set rM_c Φ'.constraints.length
      let d5 := d4.set rTmp_c N_cap
      have e1 : ExecWithin (B := .standard) w (.op (.const rOne_c 1)) d0 d1 1 :=
        ExecWithin.const hf1
      have e2 : ExecWithin (B := .standard) w (.op (.load rN_c rOne_c)) d1 d2 1 := by
        have hld : d1.mem (d1.regs rOne_c) = Φ'.n := by
          simp only [d1, Data.set_mem, Data.set_regs, Function.update_self]
          exact init_mem_encodeCSPInstance_one Φ'
        dsimp only [d2]; rw [← hld]; exact ExecWithin.load
      have e3 : ExecWithin (B := .standard) w (.op (.const rTmp_c 2)) d2 d3 1 :=
        ExecWithin.const hf2
      have e4 : ExecWithin (B := .standard) w (.op (.load rM_c rTmp_c)) d3 d4 1 := by
        have hld : d3.mem (d3.regs rTmp_c) = Φ'.constraints.length := by
          simp only [d3, d2, d1, Data.set_mem, Data.set_regs, Function.update_self]
          exact init_mem_encodeCSPInstance_two Φ'
        dsimp only [d4]; rw [← hld]; exact ExecWithin.load
      have e5 : ExecWithin (B := .standard) w (.op (.const rTmp_c N_cap)) d4 d5 1 :=
        ExecWithin.const hf2k
      have hreg_ne (r1 r2 : Fin R_full) (h : r1.val ≠ r2.val) : r1 ≠ r2 :=
        fun e ↦ h (congrArg Fin.val e)
      have hd5_n : d5.regs rN_c = Φ'.n := by
        simp only [d5, d4, d3, d2, Data.set_regs,
          Function.update_of_ne (hreg_ne rN_c rTmp_c (by dsimp only [rN_c, rTmp_c]; omega)),
          Function.update_of_ne (hreg_ne rN_c rM_c (by dsimp only [rN_c, rM_c]; omega)),
          Function.update_self]
      have hd5_m : d5.regs rM_c = Φ'.constraints.length := by
        simp only [d5, d4, Data.set_regs,
          Function.update_of_ne (hreg_ne rM_c rTmp_c (by dsimp only [rM_c, rTmp_c]; omega)),
          Function.update_self]
      have hd5_1 : d5.regs rOne_c = 1 := by
        simp only [d5, d4, d3, d2, d1, Data.set_regs,
          Function.update_of_ne (hreg_ne rOne_c rTmp_c (by dsimp only [rOne_c, rTmp_c]; omega)),
          Function.update_of_ne (hreg_ne rOne_c rM_c (by dsimp only [rOne_c, rM_c]; omega)),
          Function.update_of_ne (hreg_ne rOne_c rN_c (by dsimp only [rOne_c, rN_c]; omega)),
          Function.update_self]
      have hd5_tmp : d5.regs rTmp_c = N_cap := by
        simp only [d5, Data.set_regs, Function.update_self]
      by_cases hge : 2 * k ≤ Φ'.n
      · -- Main path (`2 * k ≤ Φ'.n`):
        have hc_neg : ¬Cond.Holds (.lt rN_c rTmp_c) d5 := by
          rw [Cond.holds_lt, hd5_n, hd5_tmp]; dsimp only [N_cap]; omega
        let n := Φ'.n
        let m' := Φ'.constraints.length
        let W := 8 * (m' / n + 1)
        let off := degRedOffset φ k n m'
        have hoff_le : off ≤ C_word * (n + m' + 4) ^ 2 := by
          have hnW : n * W ≤ 8 * (m' + n) := by
            have hmd := Nat.mul_div_le m' n
            have heq : n * W = 8 * (n * (m' / n) + n) := by dsimp [W]; ring
            omega
          dsimp [off]; rw [degRedOffset_eq]
          split_ifs
          · have h2 : k * n * W ≤ 8 * k * (m' + n) := by
              calc k * n * W = k * (n * W) := by ring
                _ ≤ k * (8 * (m' + n)) := Nat.mul_le_mul_left k hnW
                _ = 8 * k * (m' + n) := by ring
            have h3 : 8 * k ≤ C_word :=
              (Nat.le_mul_of_pos_right (8 * k) (by omega : 0 < k + 4)).trans
                (le_trans (le_max_right _ _) (le_max_right _ _))
            calc k * n * W ≤ 8 * k * (m' + n) := h2
              _ ≤ 8 * k * (n + m' + 4) := Nat.mul_le_mul_left (8 * k) (by omega)
              _ ≤ C_word * (n + m' + 4) ^ 2 :=
                  Nat.mul_le_mul h3 (Nat.le_self_pow (by decide) _)
          · have hW1 : W ≤ 8 * (n + m' + 4) := by
              dsimp [W]; have := Nat.div_le_self m' n; omega
            have h3 : 24 * k ≤ C_word :=
              ((by omega : 24 * k ≤ 8 * k * 3).trans
                (Nat.mul_le_mul_left (8 * k) (by omega : 3 ≤ k + 4))).trans
                (le_trans (le_max_right _ _) (le_max_right _ _))
            have h3kW : 3 * k * W ≤ (24 * k) * (n + m' + 4) := by
              calc 3 * k * W ≤ 3 * k * (8 * (n + m' + 4)) := Nat.mul_le_mul_left (3 * k) hW1
                _ = (24 * k) * (n + m' + 4) := by ring
            exact h3kW.trans (Nat.mul_le_mul h3 (Nat.le_self_pow (by decide) _))
        have hfit_sq : ∀ v ≤ C_word * (n + m' + 4) ^ 2, Fits w v := fun v hv ↦ by
          refine hfit_cw.of_le (hv.trans (Nat.mul_le_mul_left C_word ?_))
          have h1 : n + m' + 4 ≤ Φ'.scale := by rw [CSPInstance.scale_eq]; omega
          calc (n + m' + 4) ^ 2 ≤ Φ'.scale ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ Φ'.scale ^ 3 :=
              Nat.pow_le_pow_right (by have := Φ'.three_le_scale; omega) (by decide)
        have hLarge : ∃ yAux : Data R_full,
            ExecWithin w largeAux d5 yAux 9 ∧
            yAux.mem = d0.mem ∧
            yAux.regs rFlag = 0 ∧ yAux.regs rAux1 = off ∧ yAux.regs rAux2 = 0 := by
          have hbA : ∀ {op : BinOp} {d a b : Fin R_full} {st : Data R_full} (v : ℕ),
              op.eval (st.regs a) (st.regs b) = v → v ≤ C_word * (n + m' + 4) ^ 2 →
              ExecWithin w (.op (.bin op d a b)) st (st.set d v) 1 := fun _ hev hv ↦ by
            rw [← hev]; exact ExecWithin.bin (hev.symm ▸ hfit_sq _ hv)
          have h8_le : 8 ≤ C_word :=
            ((by omega : 8 ≤ 40 * (k + 4)).trans hCB_ge).trans (le_max_left _ _)
          have h3k_le : 3 * k ≤ C_word :=
            ((by omega : 3 * k ≤ 40 * (k + 4)).trans hCB_ge).trans (le_max_left _ _)
          have hsq1 : 1 ≤ (n + m' + 4) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          let a1 := d5.set rFlag 0
          let a2 := a1.set rAux2 0
          let a3 := a2.set rW_c (m' / n)
          let a4 := a3.set rW_c (m' / n + 1)
          let a5 := a4.set rTmp_c 8
          let a6 := a5.set rW_c W
          let a7 := a6.set rTmp_c k
          have ea1 : ExecWithin (B := .standard) w (.op (.const rFlag 0)) d5 a1 1 :=
            ExecWithin.const (fits_zero w)
          have ea2 : ExecWithin (B := .standard) w (.op (.const rAux2 0)) a1 a2 1 :=
            ExecWithin.const (fits_zero w)
          have hnm_le_cw : n + m' + 4 ≤ C_word * (n + m' + 4) ^ 2 := by
            calc n + m' + 4 ≤ (n + m' + 4) ^ 2 := Nat.le_self_pow (by decide) _
              _ = 1 * (n + m' + 4) ^ 2 := (Nat.one_mul _).symm
              _ ≤ C_word * (n + m' + 4) ^ 2 := Nat.mul_le_mul_right _ (by omega)
          have ea3 := hbA (op := .div) (d := rW_c) (a := rM_c) (b := rN_c) (st := a2) (m' / n)
            (by
              simp only [a2, a1, Data.set_regs,
                Function.update_of_ne (hreg_ne rM_c rAux2 (by dsimp only [rM_c, rAux2]; omega)),
                Function.update_of_ne (hreg_ne rM_c rFlag (by dsimp only [rM_c, rFlag]; omega)),
                Function.update_of_ne (hreg_ne rN_c rAux2 (by dsimp only [rN_c, rAux2]; omega)),
                Function.update_of_ne (hreg_ne rN_c rFlag (by dsimp only [rN_c, rFlag]; omega)),
                hd5_m, hd5_n, BinOp.eval, m', n])
            (by have := Nat.div_le_self m' n; omega)
          have ea4 := hbA (op := .add) (d := rW_c) (a := rW_c) (b := rOne_c) (st := a3)
            (m' / n + 1)
            (by
              simp only [a3, a2, a1, Data.set_regs, Function.update_self,
                Function.update_of_ne (hreg_ne rOne_c rW_c (by dsimp only [rOne_c, rW_c]; omega)),
                Function.update_of_ne (hreg_ne rOne_c rAux2 (by dsimp only [rOne_c, rAux2]; omega)),
                Function.update_of_ne (hreg_ne rOne_c rFlag (by dsimp only [rOne_c, rFlag]; omega)),
                hd5_1, BinOp.eval])
            (by have := Nat.div_le_self m' n; omega)
          have ea5 : ExecWithin (B := .standard) w (.op (.const rTmp_c 8)) a4 a5 1 :=
            ExecWithin.const (hfit_sq 8 (le_trans h8_le (Nat.le_mul_of_pos_right _ hsq1)))
          have ea6 := hbA (op := .mul) (d := rW_c) (a := rTmp_c) (b := rW_c) (st := a5) W
            (by
              simp only [a5, a4, Data.set_regs, Function.update_self,
                Function.update_of_ne (hreg_ne rW_c rTmp_c (by dsimp only [rW_c, rTmp_c]; omega)),
                BinOp.eval, W])
            (by
              have hW1 : W ≤ 8 * (n + m' + 4) := by
                dsimp [W]; have := Nat.div_le_self m' n; omega
              exact hW1.trans (Nat.mul_le_mul h8_le (Nat.le_self_pow (by decide) _)))
          have ea7 : ExecWithin (B := .standard) w (.op (.const rTmp_c k)) a6 a7 1 :=
            ExecWithin.const (hfit_sq k (by
              have hk_cw : k ≤ C_word := by omega
              exact le_trans hk_cw (Nat.le_mul_of_pos_right _ hsq1)))
          have ha7_n : a7.regs rN_c = n := by
            simp only [a7, a6, a5, a4, a3, a2, a1, Data.set_regs,
              Function.update_of_ne (hreg_ne rN_c rTmp_c (by dsimp only [rN_c, rTmp_c]; omega)),
              Function.update_of_ne (hreg_ne rN_c rW_c (by dsimp only [rN_c, rW_c]; omega)),
              Function.update_of_ne (hreg_ne rN_c rAux2 (by dsimp only [rN_c, rAux2]; omega)),
              Function.update_of_ne (hreg_ne rN_c rFlag (by dsimp only [rN_c, rFlag]; omega)),
              hd5_n, n]
          have ha7_w : a7.regs rW_c = W := by
            simp only [a7, a6, Data.set_regs,
              Function.update_of_ne (hreg_ne rW_c rTmp_c (by dsimp only [rW_c, rTmp_c]; omega)),
              Function.update_self]
          have ha7_flag : a7.regs rFlag = 0 := by
            simp only [a7, a6, a5, a4, a3, a2, a1, Data.set_regs,
              Function.update_of_ne (hreg_ne rFlag rTmp_c (by dsimp only [rFlag, rTmp_c]; omega)),
              Function.update_of_ne (hreg_ne rFlag rW_c (by dsimp only [rFlag, rW_c]; omega)),
              Function.update_of_ne (hreg_ne rFlag rAux2 (by dsimp only [rFlag, rAux2]; omega)),
              Function.update_self]
          have ha7_aux2 : a7.regs rAux2 = 0 := by
            simp only [a7, a6, a5, a4, a3, a2, Data.set_regs,
              Function.update_of_ne (hreg_ne rAux2 rTmp_c (by dsimp only [rAux2, rTmp_c]; omega)),
              Function.update_of_ne (hreg_ne rAux2 rW_c (by dsimp only [rAux2, rW_c]; omega)),
              Function.update_self]
          dsimp only [largeAux]
          by_cases hzt : φ (fun _ ↦ false) = true
          · simp only [hzt, ↓reduceIte]
            let a8 := a7.set rAux1 (k * n)
            let a9 := a8.set rAux1 (k * n * W)
            have ea8 := hbA (op := .mul) (d := rAux1) (a := rTmp_c) (b := rN_c) (st := a7) (k * n)
              (by simp only [a7, Data.set_regs, Function.update_self, ha7_n, BinOp.eval])
              (by
                have hk_cw : k ≤ C_word := by omega
                have h1 : k * n ≤ C_word * (n + m' + 4) := Nat.mul_le_mul hk_cw (by omega)
                exact h1.trans (Nat.mul_le_mul_left C_word (Nat.le_self_pow (by decide) _)))
            have ea9 := hbA (op := .mul) (d := rAux1) (a := rAux1) (b := rW_c) (st := a8)
              (k * n * W)
              (by
                simp only [a8, Data.set_regs, Function.update_self,
                  Function.update_of_ne (hreg_ne rW_c rAux1 (by dsimp only [rW_c, rAux1]; omega)),
                  ha7_w, BinOp.eval])
              (by
                have h' := hoff_le
                dsimp only [off] at h'; rw [degRedOffset_eq] at h'
                simp only [hzt, ↓reduceIte] at h'
                exact h')
            refine ⟨a9,
              (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (ea7.seq
                (ea8.seq ea9)))))))).mono (by decide),
              rfl,
              by
                simp only [a9, a8, Data.set_regs,
                  Function.update_of_ne (hreg_ne rFlag rAux1 (by dsimp only [rFlag, rAux1]; omega)),
                  ha7_flag],
              by
                simp only [a9, Data.set_regs, Function.update_self]
                dsimp only [off]; rw [degRedOffset_eq]; simp only [hzt, ↓reduceIte]; rfl,
              by
                simp only [a9, a8, Data.set_regs,
                  Function.update_of_ne (hreg_ne rAux2 rAux1 (by dsimp only [rAux2, rAux1]; omega)),
                  ha7_aux2]⟩
          · simp only [hzt, Bool.false_eq_true, ↓reduceIte]
            let a8 := a7.set rAux1 (3 * k)
            let a9 := a8.set rAux1 (3 * k * W)
            have ea8 : ExecWithin (B := .standard) w (.op (.const rAux1 (3 * k))) a7 a8 1 :=
              ExecWithin.const (hfit_sq (3 * k)
                (le_trans h3k_le (Nat.le_mul_of_pos_right _ hsq1)))
            have ea9 := hbA (op := .mul) (d := rAux1) (a := rAux1) (b := rW_c) (st := a8)
              (3 * k * W)
              (by
                simp only [a8, Data.set_regs, Function.update_self,
                  Function.update_of_ne (hreg_ne rW_c rAux1 (by dsimp only [rW_c, rAux1]; omega)),
                  ha7_w, BinOp.eval])
              (by
                have h' := hoff_le
                dsimp only [off] at h'; rw [degRedOffset_eq] at h'
                simp only [hzt, Bool.false_eq_true, ↓reduceIte] at h'
                exact h')
            refine ⟨a9,
              (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (ea7.seq
                (ea8.seq ea9)))))))).mono (by decide),
              rfl,
              by
                simp only [a9, a8, Data.set_regs,
                  Function.update_of_ne (hreg_ne rFlag rAux1 (by dsimp only [rFlag, rAux1]; omega)),
                  ha7_flag],
              by
                simp only [a9, Data.set_regs, Function.update_self]
                dsimp only [off]; rw [degRedOffset_eq]; simp only [hzt, Bool.false_eq_true,
                  ↓reduceIte]; rfl,
              by
                simp only [a9, a8, Data.set_regs,
                  Function.update_of_ne (hreg_ne rAux2 rAux1 (by dsimp only [rAux2, rAux1]; omega)),
                  ha7_aux2]⟩
        obtain ⟨yAux, ⟨nLa, hnLa, eLa⟩, hyA_m, hyA_f, hyA_1, hyA_2⟩ := hLarge
        have eBr : ExecWithin w
            (.branch (.lt rN_c rTmp_c) ((smallNMaxCSPAuxCode (r := 0) φ' k N_cap).rename ρ)
              largeAux) d5 yAux 11 :=
          ⟨nLa + 2, by omega, .branch_neg hc_neg eLa⟩
        have eCalc : ExecWithin w calcAux d0 yAux 16 :=
          (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq eBr))))).mono (by decide)
        let Ψ := degRedInstance idx₀ S₀ σ A k Φ' hk2 hge
        have hΨ_scale : Ψ.scale ≤ C_scale_ψ * Φ'.scale := (hΨ_bounds Φ' hge).2.2
        have hw_sub : logWidth (max kW_s 3) Ψ.scale ≤ w := by
          calc logWidth (max kW_s 3) Ψ.scale
              ≤ logWidth (max kW_s 3) (C_scale_ψ * Φ'.scale) := logWidth_mono le_rfl hΨ_scale
            _ ≤ logWidth kW_sub_scaled Φ'.scale :=
                logWidth_const_mul_le (max kW_s 3) C_scale_ψ Φ'.scale
            _ ≤ logWidth kW Φ'.scale := logWidth_mono (le_max_right _ _) le_rfl
            _ ≤ w := hw
        have hw_s1 : logWidth kW_s Ψ.scale ≤ w :=
          (logWidth_mono (le_max_left _ _) le_rfl).trans hw_sub
        have hw_s3 : logWidth 3 Ψ.scale ≤ w :=
          (logWidth_mono (le_max_right _ _) le_rfl).trans hw_sub
        obtain ⟨n_sub, hexec_sub, hns_le⟩ :=
          hp_sub Ψ w hw_s1 ((inputFits_encodeCSPInstance Ψ).mono hw_s3)
        obtain ⟨yEmit, ⟨nEm, hnEm, eEm⟩, houtEm, hlenEm, hbndEm, hzeroEm⟩ :=
          exec_degRedEmitCode idx₀ S₀ σ A Φ' hk2 hge (hfit_lin C_B (le_max_left _ _))
        change nEm ≤ C_B * (Φ'.n + Φ'.constraints.length + 4) at hnEm
        change yEmit.regs 19 ≤ C_B * (Φ'.n + Φ'.constraints.length + 4) at hbndEm
        have hinj20 := Fin.castLE_injective h20_le
        let yEmR := yEmit.extend (Fin.castLE h20_le) (.init inp)
        have eEm_wide : Exec w pre_pipe (.init inp) yEmR nEm :=
          (eEm : Exec w (degRedEmitCode idx₀ S₀ σ A k)
            ((Data.init inp : Data r_pipe).comap (Fin.castLE h20_le)) yEmit nEm).rename hinj20
        have hyR_2 : yEmR.regs ⟨2, by omega⟩ = yEmit.regs 2 :=
          congrFun (congrArg Data.regs (Data.comap_extend hinj20 yEmit _)) 2
        have hyR_19 : yEmR.regs ⟨19, by omega⟩ = yEmit.regs 19 :=
          congrFun (congrArg Data.regs (Data.comap_extend hinj20 yEmit _)) 19
        obtain ⟨n_pipe, hexec_pipe, hnp_le⟩ :=
          executes_cleanReduction hr7 hrs_le pre_pipe ⟨2, by omega⟩ ⟨19, by omega⟩ p_sub
            inp (encodeCSPInstance Ψ)
            ⟨yEmR, ⟨nEm, hnEm, eEm_wide⟩, by rw [hyR_2]; exact houtEm,
             by rw [hyR_2, hyR_19]; exact hlenEm,
             by rw [hyR_19]; exact hbndEm,
             by intro a ha; rw [hyR_19] at ha; exact hzeroEm a ha⟩
            (hfit_lin C_B (le_max_left _ _)) hexec_sub
        have hval_Ψ : maxCSPVal k Ψ = maxCSPVal k Φ' + off :=
          maxCSPVal_degRedInstance idx₀ S₀ σ A hA Φ' hk2 hge
        obtain ⟨nTot, hexec_tot, hnt_le⟩ :=
          executes_wrapGuardAuxProg_sub (T_aux := 16) (aux1 := off) (aux2 := 0)
            (subVal := maxCSPVal k Ψ) (T_post := 1) (ans := maxCSPVal k Φ')
            p_pipe calcAux postMain inp hf1
            ⟨yAux, eCalc, hyA_m, hyA_f, hyA_1, hyA_2⟩
            hexec_pipe
            (fun z hz_res hz_a1 _ ↦ by
              let u := z.set rAns (maxCSPVal k Φ')
              have hev : BinOp.sub.eval (z.regs rRes) (z.regs rAux1) = maxCSPVal k Φ' := by
                rw [hz_res, hz_a1, hval_Ψ]; simp [BinOp.eval]
              have hval_le : maxCSPVal k Φ' ≤ m' :=
                Finset.sup_le fun _ _ ↦ List.length_filter_le _ _
              have hf_ans : Fits w (maxCSPVal k Φ') :=
                (hfit_lin C_B (le_max_left _ _)).of_le
                  (hval_le.trans (le_trans (by dsimp [m']; omega)
                    (Nat.le_mul_of_pos_left _ (by dsimp [C_B]; positivity))))
              have eSub : ExecWithin w postMain z u 1 := by
                dsimp only [postMain]
                simpa only [u, hev] using
                  (ExecWithin.bin (hev.symm ▸ hf_ans) :
                    ExecWithin w (.op (.bin .sub rAns rRes rAux1)) z _ 1)
              exact ⟨u, eSub, by change u.regs rAns = maxCSPVal k Φ'; simp [u]⟩)
        refine ⟨nTot, hexec_tot, ?_⟩
        dsimp only [timeFn]; rw [dite_eq_left hge]
        dsimp only [Ψ] at hns_le
        have h7 : C_B * (Φ'.n + Φ'.constraints.length + 4) +
            6 * (C_B * (Φ'.n + Φ'.constraints.length + 4)) =
            7 * C_B * (Φ'.n + Φ'.constraints.length + 4) := by ring
        omega
      · -- Small-`n` fast path (`Φ'.n < 2 * k`):
        have hlt_cap : Φ'.n < N_cap := Nat.lt_of_not_ge hge
        have hc_pos : Cond.Holds (.lt rN_c rTmp_c) d5 := by
          rw [Cond.holds_lt, hd5_n, hd5_tmp]; exact hlt_cap
        have hfit_sm : Fits w (2 ^ N_cap * N_cap ^ 3 + 4 * Φ'.constraints.length + 10) := by
          refine (hfit_lin C_small
            (le_trans (le_max_left _ _) (le_max_right _ _))).of_le ?_
          have h1 : 4 * Φ'.constraints.length ≤ C_small * Φ'.constraints.length :=
            Nat.mul_le_mul_right _ (by dsimp [C_small]; omega)
          have h2 : C_small ≤ C_small * 4 := Nat.le_mul_of_pos_right C_small (by decide)
          have h3 : 2 ^ N_cap * N_cap ^ 3 + 10 = C_small := rfl
          rw [Nat.mul_add, Nat.mul_add]
          omega
        obtain ⟨ySm, ⟨nSm, hnSm, eSm⟩, _, hySm_0, hySm_1⟩ :=
          exec_smallNMaxCSPAuxCode (r := 0) (w := w) (k := k) (N_cap := N_cap) φ'
            (by dsimp [N_cap]; omega) Φ' hlt_cap (d5.comap ρ) rfl hfit_sm
        let ySmR := ySm.extend ρ d5
        have eSmR : Exec w ((smallNMaxCSPAuxCode (r := 0) φ' k N_cap).rename ρ) d5 ySmR nSm :=
          eSm.rename hρ_inj
        have eBr : ExecWithin w
            (.branch (.lt rN_c rTmp_c) ((smallNMaxCSPAuxCode (r := 0) φ' k N_cap).rename ρ)
              largeAux) d5 ySmR (nSm + 1) :=
          ⟨nSm + 1, le_rfl, .branch_pos hc_pos eSmR⟩
        have eCalc : ExecWithin w calcAux d0 ySmR (5 + (nSm + 1)) :=
          (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq eBr))))).mono (by omega)
        have hcomap_Sm : ySmR.comap ρ = ySm := Data.comap_extend hρ_inj ySm d5
        have hyR_flag : ySmR.regs ⟨r_pipe, by omega⟩ = 1 := by
          have h0 : ρ 0 = ⟨r_pipe, by omega⟩ := rfl
          rw [← h0]; exact (congrFun (congrArg Data.regs hcomap_Sm) 0).trans hySm_0
        have hyR_ans : ySmR.regs ⟨r_pipe + 1, by omega⟩ = maxCSPVal k Φ' := by
          have h1 : ρ 1 = ⟨r_pipe + 1, by omega⟩ := rfl
          rw [← h1]; exact (congrFun (congrArg Data.regs hcomap_Sm) 1).trans hySm_1
        obtain ⟨nTot, hexec_tot, hnt_le⟩ :=
          executes_wrapGuardAuxProg_fast p_pipe calcAux postMain inp hf1
            ⟨ySmR, eCalc, hyR_flag, hyR_ans⟩
        refine ⟨nTot, hexec_tot, ?_⟩
        dsimp only [timeFn]; rw [dite_eq_right hge]
        let A_sm := 4 * (2 ^ N_cap * N_cap ^ 3) + 30
        let B_sm := 4 * (N_cap * 2 ^ N_cap) + 30
        have hB_mul : B_sm ≤ B_sm * (Φ'.constraints.length + 1) :=
          Nat.le_mul_of_pos_right B_sm (Nat.succ_pos _)
        have hinner : A_sm * (Φ'.constraints.length + 1) + B_sm ≤
            (A_sm + B_sm) * (Φ'.constraints.length + 1) :=
          calc A_sm * (Φ'.constraints.length + 1) + B_sm
              ≤ A_sm * (Φ'.constraints.length + 1) + B_sm * (Φ'.constraints.length + 1) :=
                Nat.add_le_add_left hB_mul _
            _ = (A_sm + B_sm) * (Φ'.constraints.length + 1) := (Nat.add_mul A_sm B_sm _).symm
        have hmul_sm : (2 ^ N_cap + 1) * (A_sm * (Φ'.constraints.length + 1) + B_sm) ≤
            (2 ^ N_cap + 1) * (A_sm + B_sm) * (Φ'.constraints.length + 1) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 ^ N_cap + 1) hinner
        have hT_eq : T_small_c = (2 ^ N_cap + 1) * (A_sm + B_sm) + 30 := by
          dsimp only [T_small_c, A_sm, B_sm]; ring
        have h30_le : 30 ≤ 30 * (Φ'.constraints.length + 1) :=
          Nat.le_mul_of_pos_right 30 (Nat.succ_pos _)
        have hT_rhs : (2 ^ N_cap + 1) * (A_sm + B_sm) * (Φ'.constraints.length + 1) + 30 ≤
            T_small_c * (Φ'.constraints.length + 1) :=
          calc (2 ^ N_cap + 1) * (A_sm + B_sm) * (Φ'.constraints.length + 1) + 30
              ≤ (2 ^ N_cap + 1) * (A_sm + B_sm) * (Φ'.constraints.length + 1) +
                  30 * (Φ'.constraints.length + 1) := Nat.add_le_add_left h30_le _
            _ = ((2 ^ N_cap + 1) * (A_sm + B_sm) + 30) * (Φ'.constraints.length + 1) :=
                (Nat.add_mul _ _ _).symm
            _ = T_small_c * (Φ'.constraints.length + 1) := by rw [← hT_eq]
        have hnSm' : nSm ≤ (2 ^ N_cap + 1) * (A_sm * (Φ'.constraints.length + 1) + B_sm) + 20 := by
          have heq : (4 * (2 ^ N_cap * N_cap ^ 3) + 30) * (Φ'.constraints.length + 1) +
              4 * (N_cap * 2 ^ N_cap) + 30 = A_sm * (Φ'.constraints.length + 1) + B_sm := by
            dsimp only [A_sm, B_sm]; ring
          simpa only [heq] using hnSm
        omega
    · -- Asymptotic bound (`1 ≤ Φ'.n`, `logWidth kW Φ'.scale ≤ w`):
      intro Φ' w hn1 hw
      dsimp only [timeFn]
      by_cases hge : 2 * k ≤ Φ'.n
      · rw [dite_eq_left hge]
        let Ψ := degRedInstance idx₀ S₀ σ A k Φ' hk2 hge
        obtain ⟨hM_le, hN_le, hΨ_scale⟩ := hΨ_bounds Φ' hge
        have hw_sub : logWidth (max kW_s 3) Ψ.scale ≤ w := by
          calc logWidth (max kW_s 3) Ψ.scale
              ≤ logWidth (max kW_s 3) (C_scale_ψ * Φ'.scale) := logWidth_mono le_rfl hΨ_scale
            _ ≤ logWidth kW_sub_scaled Φ'.scale :=
                logWidth_const_mul_le (max kW_s 3) C_scale_ψ Φ'.scale
            _ ≤ logWidth kW Φ'.scale := logWidth_mono (le_max_right _ _) le_rfl
            _ ≤ w := hw
        have hw_s1 : logWidth kW_s Ψ.scale ≤ w :=
          (logWidth_mono (le_max_left _ _) le_rfl).trans hw_sub
        have hΨ_n1 : 1 ≤ Ψ.n := by
          dsimp only [Ψ]; rw [degRedInstance_n]; split_ifs <;> omega
        have hb_s := hb_sub Ψ w hΨ_n1 hw_s1
        exact degRed_time_le_main hk2 hn1 hε'_le12 hM_le hN_le hC5γ hb_s
      · rw [dite_eq_right hge]
        exact degRed_time_le_small hk2 hn1 hε'_le12

/-- Family-level statement of Lemma 4.5 (`article.tex:505–514`). -/
theorem reducing_degree_family {F : ConstraintFamily} {k : ℕ} {ε : ℝ}
    (hdeg : 3 ≤ familyDegree F) (hε : 0 < ε)
    (hsolv : MaxCSPInLinearPlusRate F k ((k : ℝ) - ε)) :
    1 ≤ k ∧ ∃ (F' : ConstraintFamily) (ε' : ℝ),
      familyDegree F' = 3 ∧ familyMaxArity F' = 3 ∧ 0 < ε' ∧ ε' ≤ min ε (1 / 2) ∧
      MaxCSPInLinearPlusRate F' k ((k : ℝ) - ε') := by
  obtain ⟨hk1, φ', ε', _, hε'0, hε'le, hfd, hfa, hS⟩ := reducing_degree hdeg hε hsolv
  exact ⟨hk1, [ConstraintPred.mk 3 φ'], ε', hfd, hfa, hε'0, hε'le, hS⟩

/-- Dual `MinCSPInLinearPlusRate` formulation of Lemma 4.5 (`article.tex:505–514`). -/
theorem reducing_degree_min {F : ConstraintFamily} {k : ℕ} {ε : ℝ}
    (hdeg : 3 ≤ familyDegree F) (hε : 0 < ε)
    (hsolv : MinCSPInLinearPlusRate F k ((k : ℝ) - ε)) :
    1 ≤ k ∧ ∃ (φ' : (Fin 3 → Bool) → Bool) (ε' : ℝ),
      charDeg φ' = 3 ∧ 0 < ε' ∧ ε' ≤ min ε (1 / 2) ∧
      familyDegree [ConstraintPred.mk 3 φ'] = 3 ∧
      familyMaxArity [ConstraintPred.mk 3 φ'] = 3 ∧
      MinCSPInLinearPlusRate [ConstraintPred.mk 3 φ'] k ((k : ℝ) - ε') := by
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    obtain ⟨kW, R, p, time, K, _, _, hp, hb⟩ := hsolv
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((K + 1 : ℕ) : ℝ) ^ (1 / ε))
    let N := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hN_gt : ((K + 1 : ℕ) : ℝ) ^ (1 / ε) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    have hpow_gt : ((K + 1 : ℕ) : ℝ) < (N : ℝ) ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hN_gt hε
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    let Φ : CSPInstance F := { n := N, constraints := [] }
    let w := logWidth (max kW 3) Φ.scale
    have hw_allow : logWidth kW Φ.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
    have hw_fit3 : logWidth 3 Φ.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
    obtain ⟨nSteps, ⟨_, mSteps, _, _, rfl⟩, hn_le⟩ :=
      hp Φ w hw_allow ((inputFits_encodeCSPInstance Φ).mono hw_fit3)
    have h1 : (1 : ℝ) ≤ (time Φ w : ℝ) := by
      have : 1 ≤ time Φ w := le_trans (by omega : 1 ≤ mSteps + 1) hn_le
      exact_mod_cast this
    have hb0 := hb Φ w hN1 hw_allow
    simp only [Φ, List.length_nil, Nat.cast_zero, zero_add, zero_sub] at hb0
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNε_pos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN_pos ε
    rw [Real.rpow_neg hN_pos.le] at hb0
    have hmul := mul_le_mul_of_nonneg_right (h1.trans hb0) hNε_pos.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hNε_pos.ne', mul_one] at hmul
    have hK_lt : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  let ε₁ := min ε (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le12 : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁_leε : ε₁ ≤ ε := min_le_left _ _
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hsolv₁ : MinCSPInLinearPlusRate F k ((k : ℝ) - ε₁) := hsolv.mono (by linarith)
  have hmax_neg : MaxCSPInLinearPlusRate (negConstraintFamily F) k ((k : ℝ) - ε₁) :=
    (maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate (by linarith)).mpr hsolv₁
  have hdeg_neg : 3 ≤ familyDegree (negConstraintFamily F) := by
    rwa [familyDegree_negConstraintFamily]
  obtain ⟨_, φ', ε', hdeg_φ', hε'0, hε'le, _, _, hmax'⟩ :=
    reducing_degree hdeg_neg hε₁_pos hmax_neg
  have hε'_le12 : ε' ≤ 1 / 2 := hε'le.trans (min_le_right _ _)
  have hmin' : MinCSPInLinearPlusRate (negConstraintFamily [ConstraintPred.mk 3 φ']) k
      ((k : ℝ) - ε') :=
    (maxCSPInLinearPlusRate_iff_minCSPInLinearPlusRate_neg (by linarith)).mp hmax'
  let ψ' : (Fin 3 → Bool) → Bool := fun x ↦ !(φ' x)
  have hdeg_ψ' : charDeg ψ' = 3 := by dsimp [ψ']; rw [charDeg_not, hdeg_φ']
  refine ⟨hk1, ψ', ε', hdeg_ψ', hε'0,
    hε'le.trans (min_le_min_right (1 / 2) hε₁_leε),
    by change max (charDeg ψ') 0 = 3; rw [hdeg_ψ']; rfl, rfl, hmin'⟩

end Papers.arxiv_2505_17314

end
