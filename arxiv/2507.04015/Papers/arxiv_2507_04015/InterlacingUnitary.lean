module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.InterlacingCore
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interlacing Step Unitary Construction (`exists_moveUnitary`)

Constructs the exact step unitary `V ∈ unitaryGroup (LocalWire M) ℂ` for every valid Case 1 and
Case 2 interlacing move (`exists_moveUnitary`), preserving the EPG amplitude vector while obeying
the shifted Kitaev dual diagonal PSD inequality.

## Main results

* `exists_moveUnitary`: universal step unitary for Case 1 and Case 2 interlacing moves.
-/

namespace Papers.arxiv_2507_04015

open Matrix Polynomial
open scoped BigOperators ComplexOrder MatrixOrder

private lemma exists_moveUnitary_case1 {M m : ℕ} {T : Fin M → ℝ} (hT_pos : ∀ r, 0 < T r)
    (aIdx : Fin m → Option (Fin M)) (bIdx : Fin m → Fin M) (poly : Polynomial ℝ)
    (hmv : IsValidMove T (.case1 m aIdx bIdx poly))
    {μ_prev : Fin M → ℝ} (hprev : ∀ r, 0 ≤ μ_prev r)
    (hnext : ∀ r, 0 ≤ μ_prev r + moveDelta1D T (.case1 m aIdx bIdx poly) r)
    {s δ M_big : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hMbig : moveMReq T (.case1 m aIdx bIdx poly) s δ ≤ M_big) :
    ∃ V : Matrix (LocalWire M) (LocalWire M) ℂ,
      V ∈ unitaryGroup (LocalWire M) ℂ ∧
      V *ᵥ branchAmp (fun r => μ_prev r + moveDelta1D T (.case1 m aIdx bIdx poly) r) =
        branchAmp μ_prev ∧
      (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
        Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V).PosSemidef := by
  let μ_next : Fin M → ℝ := fun r => μ_prev r + moveDelta1D T (.case1 m aIdx bIdx poly) r
  have hrot_build := @rot_build_exists M
  have hDprev_eq : ∀ r : Fin M,
      localDiagPrev T s M_big (.inl r) = localDiagPrev T s M_big (.inr (.inl (.inl r))) :=
    fun _ => rfl
  have hDnext_eq : ∀ r : Fin M,
      localDiagNext T s δ M_big (.inl r) = localDiagNext T s δ M_big (.inr (.inl (.inl r))) :=
    fun _ => rfl
  obtain ⟨hm, hab, hba, ha_some, ha0_zero, hdeg⟩ := hmv
  let a : Fin m → ℝ := fun i => optVal T (aIdx i)
  let b : Fin m → ℝ := fun j => T (bIdx j)
  obtain ⟨ha_mono, hb_mono, hab_le, hba_lt⟩ := case1_strictMono (a := a) (b := b) hab hba
  obtain ⟨U, hUTU, hUUT, hp_nn, hq_nn, hUstate, u, hUpsd⟩ :=
    case1_orth_matrix hm (a := a) (b := b) hab hba poly hdeg
  have hM_ge_T : ∀ r : Fin M, T r + s + δ ≤ M_big := fun r => by
    have h1 : T r + s + δ ≤ ∑ r' : Fin M, (T r' + s + δ) :=
      Finset.single_le_sum (f := fun r' : Fin M => T r' + s + δ)
        (fun r' _ => by linarith [hT_pos r', hs, hδ]) (Finset.mem_univ r)
    exact le_trans h1 (le_trans (le_max_right _ _) hMbig)
  have hM_ge1 : 1 ≤ M_big := le_trans (le_max_left _ _) hMbig
  have haIdx_inj : Function.Injective aIdx := fun i₁ i₂ heq =>
    ha_mono.injective (show a i₁ = a i₂ by dsimp only [a]; rw [heq])
  have hbIdx_inj : Function.Injective bIdx := fun j₁ j₂ heq =>
    hb_mono.injective (show b j₁ = b j₂ by dsimp only [b]; rw [heq])
  have hab_disj : ∀ (i j : Fin m), optToCore (aIdx i) ≠ .inl (bIdx j) := fun i j heq => by
    cases h : aIdx i with
    | none => rw [h] at heq; cases heq
    | some r =>
      rw [h] at heq
      have hr : r = bIdx j := Sum.inl.inj heq
      have hval : a i = b j := by dsimp only [a, b]; rw [h, hr]; rfl
      by_cases hij : i.1 ≤ j.1
      · linarith [hab_le i j hij]
      · linarith [hba_lt i j (by omega)]
  have hsrc_inj : Function.Injective (fun i : Fin m => optToCore (aIdx i)) := fun i₁ i₂ h => by
    apply haIdx_inj
    cases h1 : aIdx i₁ <;> cases h2 : aIdx i₂ <;> simp_all [optToCore_none, optToCore_some]
  have hdst_inj : Function.Injective (fun j : Fin m => (Sum.inl (bIdx j) : CoreWire M)) :=
    fun j₁ j₂ h => hbIdx_inj (Sum.inl.inj h)
  -- `Dnext|_dst - U Dprev|_src Uᴴ ≥ 0` via `U (Uᵀ diag(b) U - diag(a)) Uᵀ ≥ 0`
  have hD_orth : (Matrix.diagonal (fun j : Fin m =>
        (localDiagNext T s δ M_big (.inr (.inl (.inl (bIdx j)))) : ℂ)) -
      (U.map Complex.ofReal) *
        Matrix.diagonal (fun i : Fin m =>
          (localDiagPrev T s M_big (.inr (.inl (optToCore (aIdx i)))) : ℂ)) *
        (U.map Complex.ofReal)ᴴ).PosSemidef := by
    let UC : Matrix (Fin m) (Fin m) ℂ := U.map Complex.ofReal
    have hUC_U : UC * UCᴴ = 1 := by
      ext j₁ j₂
      simp only [UC, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
      have := congr_fun (congr_fun hUUT j₁) j₂
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at this
      have hsum : (∑ k : Fin m, (U j₁ k : ℂ) * (U j₂ k : ℂ)) =
          ((∑ k : Fin m, U j₁ k * U j₂ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hsum, this]; split_ifs <;> simp
    have hinner_psd : (UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC -
        Matrix.diagonal (fun i : Fin m => (a i + s : ℂ))).PosSemidef := by
      have hH : (UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC -
          Matrix.diagonal (fun i : Fin m => (a i + s : ℂ))).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_conjTranspose]
        have h1 : (Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)))ᴴ =
            Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) := by
          ext x y; simp only [conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : x = y <;> simp [h, Ne.symm]
        have h2 : (Matrix.diagonal (fun i : Fin m => (a i + s : ℂ)))ᴴ =
            Matrix.diagonal (fun i : Fin m => (a i + s : ℂ)) := by
          ext x y; simp only [conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : x = y <;> simp [h, Ne.symm]
        rw [h1, h2, Matrix.mul_assoc]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => ?_)
      have hent : ∀ i₁ i₂ : Fin m,
          (UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC -
            Matrix.diagonal (fun i : Fin m => (a i + s : ℂ))) i₁ i₂ =
          ((u i₁ * u i₂ + if i₁ = i₂ then δ else 0 : ℝ) : ℂ) := fun i₁ i₂ => by
        simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, UC, Matrix.map_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        have hdot : ∑ j : Fin m, U j i₁ * U j i₂ = if i₁ = i₂ then 1 else 0 := by
          have := congr_fun (congr_fun hUTU i₁) i₂
          simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using this
        have hreal : (∑ j : Fin m, U j i₁ * (b j + s + δ) * U j i₂) -
            (if i₁ = i₂ then a i₁ + s else 0) = u i₁ * u i₂ + if i₁ = i₂ then δ else 0 := by
          have h1 : ∑ j : Fin m, U j i₁ * (b j + s + δ) * U j i₂ =
              (∑ j : Fin m, U j i₁ * b j * U j i₂) + (s + δ) * ∑ j : Fin m, U j i₁ * U j i₂ := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
          rw [h1, hdot]
          have := hUpsd i₁ i₂
          split_ifs at this ⊢ <;> linarith
        rw [← hreal]; push_cast
        by_cases h12 : i₁ = i₂ <;> simp [h12]
      let αv : ℂ := ∑ i : Fin m, (u i : ℂ) * v i
      have hq : star v ⬝ᵥ ((UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC -
            Matrix.diagonal (fun i : Fin m => (a i + s : ℂ))) *ᵥ v) =
          ((‖αv‖ ^ 2 + δ * ∑ i : Fin m, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm_sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := fun w => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
        simp only [dotProduct, mulVec, Pi.star_apply, hent, Complex.ofReal_add,
          Complex.ofReal_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
          hnorm_sq, αv, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_eq_single i]
          · simp only [ite_true]; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hq, Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      simp only [Complex.ofReal_re]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hconj := conj_posSemidef hinner_psd UCᴴ
    have heq : (UCᴴ)ᴴ * (UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC -
          Matrix.diagonal (fun i : Fin m => (a i + s : ℂ))) * UCᴴ =
        Matrix.diagonal (fun j : Fin m =>
          (localDiagNext T s δ M_big (.inr (.inl (.inl (bIdx j)))) : ℂ)) -
        UC * Matrix.diagonal (fun i : Fin m =>
          (localDiagPrev T s M_big (.inr (.inl (optToCore (aIdx i)))) : ℂ)) * UCᴴ := by
      rw [conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
      have hL : UC * (UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC) * UCᴴ =
          Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) := by
        calc UC * (UCᴴ * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * UC) * UCᴴ
            = (UC * UCᴴ) * Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) * (UC * UCᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j : Fin m => (b j + s + δ : ℂ)) := by
              rw [hUC_U, Matrix.one_mul, Matrix.mul_one]
      rw [hL]
      congr 1
      · ext i j; simp only [Matrix.diagonal_apply, localDiagNext_core_inl,
        b]
        by_cases h : i = j <;> simp [h]
      · congr 2
        ext i j; simp only [Matrix.diagonal_apply, a]
        by_cases h : i = j
        · subst h; simp only [ite_true]
          cases hi : aIdx i with
          | none => simp [optToCore_none, localDiagPrev, optVal_none]
          | some r => simp [optToCore_some, localDiagPrev, optVal_some]
        · simp [h]
    rwa [heq] at hconj
  -- Build 3-cycle unitary `Vcore`
  let Vcore := threeCycleUnitary (fun i => optToCore (aIdx i)) (fun j => .inl (bIdx j)) U
  obtain ⟨hVc_unit, hVc_psd, hVc_vec⟩ := threeCycleUnitary_props hsrc_inj hdst_inj hab_disj
    hUUT
    (fun w => by
      rcases w with r | (r | d) | cw
      · simp [localDiagPrev_inl, localDiagNext_inl]; linarith
      · simp [localDiagPrev_core_inl, localDiagNext_core_inl]; linarith
      · fin_cases d
        · simp [localDiagPrev_core_zero, localDiagNext_core_zero]; linarith
        · simp [localDiagPrev_core_one, localDiagNext_core_one]
      · simp [localDiagPrev_sink, localDiagNext_sink]; linarith)
    (fun i => by
      cases hi : aIdx i with
      | none => simp [optToCore_none, localDiagNext_core_zero]; linarith
      | some r => simp [optToCore_some, localDiagNext_core_inl]; linarith [hT_pos r])
    (fun _ => rfl)
    (fun j => by simp [localDiagPrev_core_inl, localDiagNext_sink]; linarith [hM_ge_T (bIdx j)])
    hD_orth
  -- Build `R_split` (splits `q` off `μ_next`) and `R_merge` (merges `p` into `μ_prev`)
  let qGrid : Fin M → ℝ := fun r =>
    ∑ j : Fin m, if bIdx j = r then case1Q T aIdx bIdx poly j else 0
  let pGrid : Fin M → ℝ := fun r =>
    ∑ i : Fin m, if aIdx i = some r then case1P T aIdx bIdx poly i else 0
  have hqGrid_nn : ∀ r, 0 ≤ qGrid r := fun r =>
    Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hq_nn j; exact le_rfl])
  have hpGrid_nn : ∀ r, 0 ≤ pGrid r := fun r =>
    Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hp_nn i; exact le_rfl])
  let base : Fin M → ℝ := fun r => μ_prev r - pGrid r
  have hbase_nn : ∀ r, 0 ≤ base r := fun r => by
    dsimp only [base]
    by_cases hq0 : qGrid r = 0
    · have h := hnext r; rw [moveDelta1D_case1] at h
      change 0 ≤ μ_prev r + (qGrid r - pGrid r) at h; linarith
    · have hex : ∃ j, bIdx j = r := by
        by_contra hno
        apply hq0
        exact Finset.sum_eq_zero (fun j _ => by
          have hne : bIdx j ≠ r := fun h => hno ⟨j, h⟩
          simp [hne])
      obtain ⟨j, rfl⟩ := hex
      have hp0 : pGrid (bIdx j) = 0 := Finset.sum_eq_zero (fun i _ => by
        have hne : aIdx i ≠ some (bIdx j) := fun h => hab_disj i j (by rw [h]; rfl)
        simp [hne])
      rw [hp0, sub_zero]; exact hprev (bIdx j)
  have hnext_eq : ∀ r, base r + qGrid r = μ_next r := fun r => by
    dsimp only [base, μ_next, moveDelta1D_case1, moveDelta1D_case2, qGrid, pGrid]; ring
  have hprev_eq : ∀ r, base r + pGrid r = μ_prev r := fun r => by
    dsimp only [base]; ring
  obtain ⟨cS, sS, hcsS, hcS_eq, hsS_eq⟩ := hrot_build base qGrid hbase_nn hqGrid_nn
  obtain ⟨cM, sM, hcsM, hcM_eq, hsM_eq⟩ := hrot_build base pGrid hbase_nn hpGrid_nn
  let Rsplit := branchRot cS sS
  let Rmerge := (branchRot cM sM)ᴴ
  let V := Rmerge * Vcore * Rsplit
  have hRsplit_u : Rsplit ∈ unitaryGroup (LocalWire M) ℂ := branchRot_mem_unitaryGroup hcsS
  have hRmerge_u : Rmerge ∈ unitaryGroup (LocalWire M) ℂ :=
    Unitary.star_mem (branchRot_mem_unitaryGroup hcsM)
  have hV_unit : V ∈ unitaryGroup (LocalWire M) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hRmerge_u hVc_unit) hRsplit_u
  have hRsplit_vec : Rsplit *ᵥ branchAmp μ_next = fun w =>
      match w with
      | .inl r => (Real.sqrt (base r) : ℂ)
      | .inr (.inl (.inl r)) => (Real.sqrt (qGrid r) : ℂ)
      | _ => 0 := by
    ext w
    simp only [mulVec, dotProduct, Rsplit]
    have hsum : ∀ f : LocalWire M → ℂ, ∑ w₂ : LocalWire M, f w₂ =
        (∑ r : Fin M, f (.inl r)) +
        ((∑ r : Fin M, f (.inr (.inl (.inl r)))) + ∑ d : Fin 2, f (.inr (.inl (.inr d)))) +
        ∑ cw : CoreWire M, f (.inr (.inr cw)) := fun f => by
      simp only [Fintype.sum_sum_type, add_assoc]
    rw [hsum]
    rcases w with r | (r | d) | cw <;>
      simp only [branchRot_apply, branchAmp_inl, branchAmp_inr, reduceCtorEq,
        ite_false, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
    · rw [Finset.sum_eq_single r]
      · simp only [ite_true]; norm_cast; rw [← hnext_eq r, hcS_eq r]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single r]
      · simp only [ite_true]; norm_cast; rw [← hnext_eq r, hsS_eq r]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hVc_mid : Vcore *ᵥ (Rsplit *ᵥ branchAmp μ_next) = fun w =>
      match w with
      | .inl r => (Real.sqrt (base r) : ℂ)
      | .inr (.inl (.inl r)) => (Real.sqrt (pGrid r) : ℂ)
      | _ => 0 := by
    have hvin_eq : Rsplit *ᵥ branchAmp μ_next = fun w =>
        match w with
        | .inl r => (Real.sqrt (base r) : ℂ)
        | .inr (.inl c) => ∑ j : Fin m, if (Sum.inl (bIdx j) : CoreWire M) = c then
            (Real.sqrt (case1Q T aIdx bIdx poly j) : ℂ) else 0
        | .inr (.inr _) => 0 := by
      rw [hRsplit_vec]; ext w
      rcases w with r | (r | d) | cw
      · rfl
      · dsimp only [qGrid]
        by_cases hex : ∃ j, bIdx j = r
        · obtain ⟨j₀, rfl⟩ := hex
          rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj
            have hne : (Sum.inl (bIdx j) : CoreWire M) ≠ .inl (bIdx j₀) :=
              fun h => hj (hbIdx_inj (Sum.inl.inj h))
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro j _ hj
            have hne : bIdx j ≠ bIdx j₀ := fun h => hj (hbIdx_inj h)
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have h1 : (∑ j : Fin m, if bIdx j = r then case1Q T aIdx bIdx poly j else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by
              have hne : bIdx j ≠ r := fun h => hex ⟨j, h⟩
              simp [hne])
          have h2 : (∑ j : Fin m, if (Sum.inl (bIdx j) : CoreWire M) = .inl r then
              (Real.sqrt (case1Q T aIdx bIdx poly j) : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by
              have hne : (Sum.inl (bIdx j) : CoreWire M) ≠ .inl r :=
                fun h => hex ⟨j, Sum.inl.inj h⟩
              simp [hne])
          rw [h1, h2, Real.sqrt_zero, Complex.ofReal_zero]
      · exact (Finset.sum_eq_zero (fun j _ => by simp)).symm
      · rfl
    rw [hvin_eq]
    have hv_eq := hVc_vec (fun j => Real.sqrt (case1Q T aIdx bIdx poly j))
      (fun r => Real.sqrt (base r))
    dsimp only at hv_eq
    refine (congrArg (Vcore *ᵥ ·) ?_).trans (hv_eq.trans ?_)
    · funext w; rcases w with r | c | cw
      · rfl
      · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      · rfl
    have hU_inv : ∀ i : Fin m, ∑ j : Fin m, U j i * Real.sqrt (case1Q T aIdx bIdx poly j) =
        Real.sqrt (case1P T aIdx bIdx poly i) := fun i => by
      have hq_eq : ∀ j : Fin m,
          Real.sqrt (case1Q T aIdx bIdx poly j) =
            ∑ i' : Fin m, U j i' * Real.sqrt (case1P T aIdx bIdx poly i') :=
        fun j => (hUstate j).symm
      simp_rw [hq_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ i' : Fin m, (∑ j : Fin m, U j i * (U j i' *
            Real.sqrt (case1P T aIdx bIdx poly i'))) =
          (if i = i' then 1 else 0) * Real.sqrt (case1P T aIdx bIdx poly i') := fun i' => by
        have h1 : ∀ j : Fin m, U j i * (U j i' * Real.sqrt (case1P T aIdx bIdx poly i')) =
            (U j i * U j i') * Real.sqrt (case1P T aIdx bIdx poly i') := fun _ => by ring
        simp_rw [h1, ← Finset.sum_mul]
        congr 1
        have := congr_fun (congr_fun hUTU i) i'
        simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using this
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    ext w
    rcases w with r | (r | d) | cw
    · rfl
    · simp_rw [hU_inv]
      dsimp only [pGrid]
      by_cases hex : ∃ i, aIdx i = some r
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
        · simp [hi₀, optToCore_some]
        · intro i _ hi
          have hne : aIdx i ≠ some r := fun h => hi (haIdx_inj (h.trans hi₀.symm))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro i _ hi
          have hne : optToCore (aIdx i) ≠ .inl r := fun h => by
            cases h' : aIdx i with
            | none => rw [h'] at h; simp [optToCore_none] at h
            | some r' =>
              rw [h'] at h; simp only [optToCore_some, Sum.inl.injEq] at h
              exact hi (haIdx_inj (by rw [h', hi₀, h]))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have h1 : (∑ i : Fin m, if aIdx i = some r then case1P T aIdx bIdx poly i else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have hne : aIdx i ≠ some r := fun h => hex ⟨i, h⟩
            simp [hne])
        have h2 : (∑ i : Fin m, if optToCore (aIdx i) = .inl r then
            (Real.sqrt (case1P T aIdx bIdx poly i) : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have hne : optToCore (aIdx i) ≠ .inl r := fun h => by
              cases h' : aIdx i with
              | none => rw [h'] at h; simp [optToCore_none] at h
              | some r' =>
                rw [h'] at h; simp only [optToCore_some, Sum.inl.injEq] at h
                exact hex ⟨i, by rw [h', h]⟩
            simp [hne])
        rw [h1, h2, Real.sqrt_zero, Complex.ofReal_zero]
    · simp_rw [hU_inv]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs with hopt
      · cases hi : aIdx i with
        | none =>
          have hi0 : i.1 = 0 := by
            by_contra hne
            have := ha_some i hne
            rw [hi] at this; simp at this
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hp0 : case1P T aIdx bIdx poly i = 0 := by
            rw [case1P_eq]
            have hev : poly.eval (-optVal T (aIdx i)) = 0 := by
              rw [hi, optVal_none, neg_zero]
              exact ha0_zero (by omega) (hi_eq ▸ hi)
            rw [hev]; simp
          rw [hp0, Real.sqrt_zero, Complex.ofReal_zero]
        | some r => rw [hi] at hopt; simp [optToCore_some] at hopt
      · rfl
    · rfl
  have hV_vec : V *ᵥ branchAmp μ_next = branchAmp μ_prev := by
    dsimp only [V]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVc_mid]
    have hM_mul : branchRot cM sM *ᵥ branchAmp μ_prev =
        Vcore *ᵥ (Rsplit *ᵥ branchAmp μ_next) := by
      rw [hVc_mid]; ext w
      simp only [mulVec, dotProduct]
      have hsum : ∀ f : LocalWire M → ℂ, ∑ w₂ : LocalWire M, f w₂ =
          (∑ r : Fin M, f (.inl r)) +
          ((∑ r : Fin M, f (.inr (.inl (.inl r)))) + ∑ d : Fin 2, f (.inr (.inl (.inr d)))) +
          ∑ cw : CoreWire M, f (.inr (.inr cw)) := fun f => by
        simp only [Fintype.sum_sum_type, add_assoc]
      rw [hsum]
      rcases w with r | (r | d) | cw <;>
        simp only [branchRot_apply, branchAmp_inl, branchAmp_inr, reduceCtorEq,
          ite_false, mul_zero,
          zero_mul, Finset.sum_const_zero, add_zero]
      · rw [Finset.sum_eq_single r]
        · simp only [ite_true]; norm_cast; rw [← hprev_eq r, hcM_eq r]
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single r]
        · simp only [ite_true]; norm_cast; rw [← hprev_eq r, hsM_eq r]
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← hVc_mid, ← hM_mul, Matrix.mulVec_mulVec]
    have hU_M : Rmerge * branchRot cM sM = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (branchRot_mem_unitaryGroup hcsM)
    rw [hU_M, Matrix.one_mulVec]
  have hV_psd : (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
      Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V).PosSemidef := by
    have hRmerge_diag : Rmergeᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) *
        Rmerge = Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) := by
      dsimp only [Rmerge]
      rw [conjTranspose_conjTranspose]
      have hU_M : branchRot cM sM * (branchRot cM sM)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (branchRot_mem_unitaryGroup hcsM)
      rw [branchRot_comm_diag cM sM _ hDprev_eq, Matrix.mul_assoc, hU_M, Matrix.mul_one]
    have hRsplit_diag : Rsplitᴴ * Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) *
        Rsplit = Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) :=
      branchRot_conj_diag hcsS _ hDnext_eq
    have hrew : Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
          Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V =
        Rsplitᴴ * (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
          Vcoreᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * Vcore) *
          Rsplit := by
      dsimp only [V]
      rw [Matrix.mul_sub, Matrix.sub_mul, hRsplit_diag]
      congr 1
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      have hmid : Rmergeᴴ * (Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) *
          (Rmerge * (Vcore * Rsplit))) =
          Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * (Vcore * Rsplit) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRmerge_diag]
      rw [hmid]
    rw [hrew]
    exact conj_posSemidef hVc_psd Rsplit
  exact ⟨V, hV_unit, hV_vec, hV_psd⟩

private lemma exists_moveUnitary_case2 {M n : ℕ} {T : Fin M → ℝ} (hT_pos : ∀ r, 0 < T r)
    (aIdx : Fin (n + 1) → Option (Fin M)) (bIdx : Fin n → Fin M) (poly : Polynomial ℝ)
    (hmv : IsValidMove T (.case2 n aIdx bIdx poly))
    {μ_prev : Fin M → ℝ} (hprev : ∀ r, 0 ≤ μ_prev r)
    (hnext : ∀ r, 0 ≤ μ_prev r + moveDelta1D T (.case2 n aIdx bIdx poly) r)
    {s δ M_big : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hMbig : moveMReq T (.case2 n aIdx bIdx poly) s δ ≤ M_big) :
    ∃ V : Matrix (LocalWire M) (LocalWire M) ℂ,
      V ∈ unitaryGroup (LocalWire M) ℂ ∧
      V *ᵥ branchAmp (fun r => μ_prev r + moveDelta1D T (.case2 n aIdx bIdx poly) r) =
        branchAmp μ_prev ∧
      (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
        Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V).PosSemidef := by
  let μ_next : Fin M → ℝ := fun r => μ_prev r + moveDelta1D T (.case2 n aIdx bIdx poly) r
  have hrot_build := @rot_build_exists M
  have hDprev_eq : ∀ r : Fin M,
      localDiagPrev T s M_big (.inl r) = localDiagPrev T s M_big (.inr (.inl (.inl r))) :=
    fun _ => rfl
  have hDnext_eq : ∀ r : Fin M,
      localDiagNext T s δ M_big (.inl r) = localDiagNext T s δ M_big (.inr (.inl (.inl r))) :=
    fun _ => rfl
  obtain ⟨hn, hab, hba, ha_some, ha0_zero, hdeg⟩ := hmv
  let a : Fin (n + 1) → ℝ := fun i => optVal T (aIdx i)
  let b : Fin n → ℝ := fun j => T (bIdx j)
  obtain ⟨ha_mono, hb_mono, hab_le, hba_lt⟩ := case2_strictMono (a := a) (b := b) hab hba
  obtain ⟨U, hUTU, hUUT, hp_nn, hq_nn, hUstate_c, hUstate_l, hUpsd⟩ :=
    case2_orth_matrix hn (a := a) (b := b) hab hba poly hdeg
  have hM_ge_T : ∀ r : Fin M, T r + s + δ ≤ M_big := fun r => by
    have h1 : T r + s + δ ≤ ∑ r' : Fin M, (T r' + s + δ) :=
      Finset.single_le_sum (f := fun r' : Fin M => T r' + s + δ)
        (fun r' _ => by linarith [hT_pos r', hs, hδ]) (Finset.mem_univ r)
    exact le_trans h1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMbig))
  have hM_ge1 : 1 ≤ M_big := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMbig)
  have hM_ge_c2 : δ + |(∑ i : Fin (n + 1), a i) - ∑ j : Fin n, b j| +
      (∑ i : Fin (n + 1), (crossA a b i / prodA a i) * (a i) ^ 2) / δ ≤ M_big - s := by
    have h2 : s + δ + |(∑ i : Fin (n + 1), a i) - ∑ j : Fin n, b j| +
        (∑ i : Fin (n + 1), (crossA a b i / prodA a i) * (a i) ^ 2) / δ ≤ M_big := by
      simpa only [a, b, Function.comp_def] using le_trans (le_max_right _ _) hMbig
    linarith
  have haIdx_inj : Function.Injective aIdx := fun i₁ i₂ heq =>
    ha_mono.injective (show a i₁ = a i₂ by dsimp only [a]; rw [heq])
  have hbIdx_inj : Function.Injective bIdx := fun j₁ j₂ heq =>
    hb_mono.injective (show b j₁ = b j₂ by dsimp only [b]; rw [heq])
  let src : Fin (n + 1) → CoreWire M := fun i => optToCore (aIdx i)
  let dst : Fin (n + 1) → CoreWire M := fun k =>
    if h : k.1 < n then .inl (bIdx ⟨k.1, h⟩) else .inr 1
  have hsrc_inj : Function.Injective src := fun i₁ i₂ h => by
    apply haIdx_inj
    cases h1 : aIdx i₁ <;> cases h2 : aIdx i₂ <;> simp_all [src, optToCore_none, optToCore_some]
  have hdst_inj : Function.Injective dst := fun k₁ k₂ h => by
    dsimp only [dst] at h
    by_cases h1 : k₁.1 < n <;> by_cases h2 : k₂.1 < n <;> simp only [h1, h2, ↓reduceDIte] at h
    · have heq : (⟨k₁.1, h1⟩ : Fin n) = ⟨k₂.1, h2⟩ := hbIdx_inj (Sum.inl.inj h)
      exact Fin.ext (Fin.mk.inj heq)
    · cases h
    · cases h
    · exact Fin.ext (by have := k₁.2; have := k₂.2; omega)
  have hdisj : ∀ (i k : Fin (n + 1)), src i ≠ dst k := fun i k heq => by
    dsimp only [src, dst] at heq
    split_ifs at heq with hk
    · cases hi : aIdx i with
      | none => rw [hi] at heq; simp [optToCore_none] at heq
      | some r =>
        rw [hi] at heq; simp only [optToCore_some, Sum.inl.injEq] at heq
        have hval : a i = b ⟨k.1, hk⟩ := by dsimp only [a, b]; rw [hi, heq]; rfl
        by_cases hik : i.1 ≤ k.1
        · linarith [hab_le i ⟨k.1, hk⟩ hik]
        · linarith [hba_lt i ⟨k.1, hk⟩ (show (⟨k.1, hk⟩ : Fin n).1 < i.1 by dsimp; omega)]
    · cases hi : aIdx i with
      | none => rw [hi] at heq; simp [optToCore_none] at heq
      | some r => rw [hi] at heq; simp [optToCore_some] at heq
  have hD_orth : (Matrix.diagonal (fun k : Fin (n + 1) =>
        (localDiagNext T s δ M_big (.inr (.inl (dst k))) : ℂ)) -
      (U.map Complex.ofReal) *
        Matrix.diagonal (fun i : Fin (n + 1) =>
          (localDiagPrev T s M_big (.inr (.inl (src i))) : ℂ)) *
        (U.map Complex.ofReal)ᴴ).PosSemidef := by
    let UC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.map Complex.ofReal
    have hUC_U : UC * UCᴴ = 1 := by
      ext j₁ j₂
      simp only [UC, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
      have := congr_fun (congr_fun hUUT j₁) j₂
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at this
      have hsum : (∑ k : Fin (n + 1), (U j₁ k : ℂ) * (U j₂ k : ℂ)) =
          ((∑ k : Fin (n + 1), U j₁ k * U j₂ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hsum, this]; split_ifs <;> simp
    have hUTU_C : UCᴴ * UC = 1 := by
      ext i₁ i₂
      simp only [UC, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
      have := congr_fun (congr_fun hUTU i₁) i₂
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at this
      have hsum : (∑ k : Fin (n + 1), (U k i₁ : ℂ) * (U k i₂ : ℂ)) =
          ((∑ k : Fin (n + 1), U k i₁ * U k i₂ : ℝ) : ℂ) := by push_cast; rfl
      rw [hsum, this]; split_ifs <;> simp
    let Db : Fin (n + 1) → ℝ := fun k =>
      if h : k.1 < n then b ⟨k.1, h⟩ + δ else M_big - s
    have hbase_psd := hUpsd hδ hM_ge_c2
    have hconj := conj_posSemidef hbase_psd UCᴴ
    have heq : (UCᴴ)ᴴ * (UCᴴ * Matrix.diagonal (fun k => (Db k : ℂ)) * UC -
          Matrix.diagonal (fun i => (a i : ℂ))) * UCᴴ =
        Matrix.diagonal (fun k => (localDiagNext T s δ M_big (.inr (.inl (dst k))) : ℂ)) -
        UC * Matrix.diagonal (fun i => (localDiagPrev T s M_big (.inr (.inl (src i))) : ℂ)) *
          UCᴴ := by
      rw [conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
      have hL : UC * (UCᴴ * Matrix.diagonal (fun k => (Db k : ℂ)) * UC) * UCᴴ =
          Matrix.diagonal (fun k => (Db k : ℂ)) := by
        calc UC * (UCᴴ * Matrix.diagonal (fun k => (Db k : ℂ)) * UC) * UCᴴ
            = (UC * UCᴴ) * Matrix.diagonal (fun k => (Db k : ℂ)) * (UC * UCᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (Db k : ℂ)) := by
              rw [hUC_U, Matrix.one_mul, Matrix.mul_one]
      rw [hL]
      have hshift_dst : Matrix.diagonal (fun k =>
            (localDiagNext T s δ M_big (.inr (.inl (dst k))) : ℂ)) =
          Matrix.diagonal (fun k => (Db k : ℂ)) +
            (s : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
        ext k₁ k₂; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases h : k₁ = k₂
        · subst h; simp only [ite_true, dst, Db, b]
          split_ifs <;> simp [localDiagNext_core_inl,
            localDiagNext_core_one]; ring
        · simp [h]
      have hshift_src : Matrix.diagonal (fun i =>
            (localDiagPrev T s M_big (.inr (.inl (src i))) : ℂ)) =
          Matrix.diagonal (fun i => (a i : ℂ)) +
            (s : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
        ext i₁ i₂; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases h : i₁ = i₂
        · subst h; simp only [ite_true, src, a]
          cases hi : aIdx i₁ with
          | none => simp [optToCore_none, localDiagPrev, optVal_none]
          | some r => simp [optToCore_some, localDiagPrev, optVal_some]
        · simp [h]
      rw [hshift_dst, hshift_src, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hUC_U]
      abel
    rwa [heq] at hconj
  let Vcore := threeCycleUnitary src dst U
  obtain ⟨hVc_unit, hVc_psd, hVc_vec⟩ := threeCycleUnitary_props hsrc_inj hdst_inj hdisj
    hUUT
    (fun w => by
      rcases w with r | (r | d) | cw
      · simp [localDiagPrev_inl, localDiagNext_inl]; linarith
      · simp [localDiagPrev_core_inl, localDiagNext_core_inl]; linarith
      · fin_cases d
        · simp [localDiagPrev_core_zero, localDiagNext_core_zero]; linarith
        · simp [localDiagPrev_core_one, localDiagNext_core_one]
      · simp [localDiagPrev_sink, localDiagNext_sink]; linarith)
    (fun i => by
      cases hi : aIdx i with
      | none => simp [src, hi, optToCore_none, localDiagNext_core_zero]; linarith [hs, hδ]
      | some r => simp [src, hi, optToCore_some, localDiagNext_core_inl]; linarith [hT_pos r, hs,
        hδ])
    (fun _ => rfl)
    (fun k => by
      dsimp only [dst]; split_ifs with hk
      · simp [localDiagPrev_core_inl, localDiagNext_sink]; linarith [hM_ge_T (bIdx ⟨k.1, hk⟩)]
      · simp [localDiagPrev_core_one, localDiagNext_sink])
    hD_orth
  let qGrid : Fin M → ℝ := fun r =>
    ∑ j : Fin n, if bIdx j = r then case2Q T aIdx bIdx poly j else 0
  let pGrid : Fin M → ℝ := fun r =>
    ∑ i : Fin (n + 1), if aIdx i = some r then case2P T aIdx bIdx poly i else 0
  have hqGrid_nn : ∀ r, 0 ≤ qGrid r := fun r =>
    Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hq_nn j; exact le_rfl])
  have hpGrid_nn : ∀ r, 0 ≤ pGrid r := fun r =>
    Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hp_nn i; exact le_rfl])
  let base : Fin M → ℝ := fun r => μ_prev r - pGrid r
  have hbase_nn : ∀ r, 0 ≤ base r := fun r => by
    dsimp only [base]
    by_cases hq0 : qGrid r = 0
    · have h := hnext r; rw [moveDelta1D_case2] at h
      change 0 ≤ μ_prev r + (qGrid r - pGrid r) at h; linarith
    · have hex : ∃ j, bIdx j = r := by
        by_contra hno
        apply hq0
        exact Finset.sum_eq_zero (fun j _ => by
          have hne : bIdx j ≠ r := fun h => hno ⟨j, h⟩
          simp [hne])
      obtain ⟨j, rfl⟩ := hex
      have hp0 : pGrid (bIdx j) = 0 := Finset.sum_eq_zero (fun i _ => by
        have hne : aIdx i ≠ some (bIdx j) := fun h => by
          have := hdisj i j.castSucc
          dsimp only [src, dst] at this
          simp only [Fin.val_castSucc, j.2, ↓reduceDIte] at this
          rw [h] at this; exact this rfl
        simp [hne])
      rw [hp0, sub_zero]; exact hprev (bIdx j)
  have hnext_eq : ∀ r, base r + qGrid r = μ_next r := fun r => by
    dsimp only [base, μ_next, moveDelta1D_case1, moveDelta1D_case2, qGrid, pGrid]; ring
  have hprev_eq : ∀ r, base r + pGrid r = μ_prev r := fun r => by
    dsimp only [base]; ring
  obtain ⟨cS, sS, hcsS, hcS_eq, hsS_eq⟩ := hrot_build base qGrid hbase_nn hqGrid_nn
  obtain ⟨cM, sM, hcsM, hcM_eq, hsM_eq⟩ := hrot_build base pGrid hbase_nn hpGrid_nn
  let Rsplit := branchRot cS sS
  let Rmerge := (branchRot cM sM)ᴴ
  let V := Rmerge * Vcore * Rsplit
  have hRsplit_u : Rsplit ∈ unitaryGroup (LocalWire M) ℂ := branchRot_mem_unitaryGroup hcsS
  have hRmerge_u : Rmerge ∈ unitaryGroup (LocalWire M) ℂ :=
    Unitary.star_mem (branchRot_mem_unitaryGroup hcsM)
  have hV_unit : V ∈ unitaryGroup (LocalWire M) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hRmerge_u hVc_unit) hRsplit_u
  have hRsplit_vec : Rsplit *ᵥ branchAmp μ_next = fun w =>
      match w with
      | .inl r => (Real.sqrt (base r) : ℂ)
      | .inr (.inl (.inl r)) => (Real.sqrt (qGrid r) : ℂ)
      | _ => 0 := by
    ext w
    simp only [mulVec, dotProduct, Rsplit]
    have hsum : ∀ f : LocalWire M → ℂ, ∑ w₂ : LocalWire M, f w₂ =
        (∑ r : Fin M, f (.inl r)) +
        ((∑ r : Fin M, f (.inr (.inl (.inl r)))) + ∑ d : Fin 2, f (.inr (.inl (.inr d)))) +
        ∑ cw : CoreWire M, f (.inr (.inr cw)) := fun f => by
      simp only [Fintype.sum_sum_type, add_assoc]
    rw [hsum]
    rcases w with r | (r | d) | cw <;>
      simp only [branchRot_apply, branchAmp_inl, branchAmp_inr, reduceCtorEq,
        ite_false, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
    · rw [Finset.sum_eq_single r]
      · simp only [ite_true]; norm_cast; rw [← hnext_eq r, hcS_eq r]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single r]
      · simp only [ite_true]; norm_cast; rw [← hnext_eq r, hsS_eq r]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  let qExt : Fin (n + 1) → ℝ := fun k =>
    if h : k.1 < n then Real.sqrt (case2Q T aIdx bIdx poly ⟨k.1, h⟩) else 0
  have hVc_mid : Vcore *ᵥ (Rsplit *ᵥ branchAmp μ_next) = fun w =>
      match w with
      | .inl r => (Real.sqrt (base r) : ℂ)
      | .inr (.inl (.inl r)) => (Real.sqrt (pGrid r) : ℂ)
      | _ => 0 := by
    have hvin_eq : Rsplit *ᵥ branchAmp μ_next = fun w =>
        match w with
        | .inl r => (Real.sqrt (base r) : ℂ)
        | .inr (.inl c) => ∑ k : Fin (n + 1), if dst k = c then (qExt k : ℂ) else 0
        | .inr (.inr _) => 0 := by
      rw [hRsplit_vec]; ext w
      rcases w with r | (r | d) | cw
      · rfl
      · dsimp only
        rw [Fin.sum_univ_castSucc]
        have hlast : (if dst (Fin.last n) = .inl r then (qExt (Fin.last n) : ℂ) else 0) = 0 := by
          simp [dst]
        rw [hlast, add_zero]
        dsimp only [qGrid]
        by_cases hex : ∃ j, bIdx j = r
        · obtain ⟨j₀, rfl⟩ := hex
          rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
          · simp [dst, qExt, Fin.val_castSucc, j₀.2]
          · intro j _ hj
            have hne : bIdx j ≠ bIdx j₀ := fun h => hj (hbIdx_inj h)
            simp [dst, Fin.val_castSucc, j.2, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro j _ hj
            have hne : bIdx j ≠ bIdx j₀ := fun h => hj (hbIdx_inj h)
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have h1 : (∑ j : Fin n, if bIdx j = r then case2Q T aIdx bIdx poly j else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by
              have hne : bIdx j ≠ r := fun h => hex ⟨j, h⟩
              simp [hne])
          have h2 : (∑ j : Fin n, if dst j.castSucc = .inl r then
              (qExt j.castSucc : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by
              have hne : bIdx j ≠ r := fun h => hex ⟨j, h⟩
              simp [dst, Fin.val_castSucc, j.2, hne])
          rw [h1, h2, Real.sqrt_zero, Complex.ofReal_zero]
      · dsimp only
        symm
        refine Finset.sum_eq_zero (fun k _ => ?_)
        dsimp only [dst, qExt]
        split_ifs <;> first | contradiction | simp
      · rfl
    rw [hvin_eq]
    have hv_eq := hVc_vec qExt (fun r => Real.sqrt (base r))
    dsimp only at hv_eq
    refine (congrArg (Vcore *ᵥ ·) ?_).trans (hv_eq.trans ?_)
    · funext w; rcases w with r | c | cw
      · rfl
      · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      · rfl
    have hU_inv : ∀ i : Fin (n + 1), ∑ k : Fin (n + 1), U k i * qExt k =
        Real.sqrt (case2P T aIdx bIdx poly i) := fun i => by
      have hq_all : ∀ k : Fin (n + 1),
          qExt k = ∑ i' : Fin (n + 1), U k i' * Real.sqrt (case2P T aIdx bIdx poly i') := by
        intro k; dsimp only [qExt]; split_ifs with hk
        · exact (hUstate_c ⟨k.1, hk⟩).symm
        · have hkl : k = Fin.last n := Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
          rw [hkl]; exact hUstate_l.symm
      simp_rw [hq_all, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ i' : Fin (n + 1),
          (∑ k : Fin (n + 1), U k i * (U k i' * Real.sqrt (case2P T aIdx bIdx poly i'))) =
          (if i = i' then 1 else 0) * Real.sqrt (case2P T aIdx bIdx poly i') := fun i' => by
        have h1 : ∀ k, U k i * (U k i' * Real.sqrt (case2P T aIdx bIdx poly i')) =
            (U k i * U k i') * Real.sqrt (case2P T aIdx bIdx poly i') := fun _ => by ring
        simp_rw [h1, ← Finset.sum_mul]
        congr 1
        have := congr_fun (congr_fun hUTU i) i'
        simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using this
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    ext w
    rcases w with r | (r | d) | cw
    · rfl
    · simp_rw [hU_inv]
      dsimp only [pGrid]
      by_cases hex : ∃ i, aIdx i = some r
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
        · simp [src, hi₀, optToCore_some]
        · intro i _ hi
          have hne : aIdx i ≠ some r := fun h => hi (haIdx_inj (h.trans hi₀.symm))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro i _ hi
          have hne : src i ≠ .inl r := fun h => by
            dsimp only [src] at h
            cases h' : aIdx i with
            | none => rw [h'] at h; simp [optToCore_none] at h
            | some r' =>
              rw [h'] at h; simp only [optToCore_some, Sum.inl.injEq] at h
              exact hi (haIdx_inj (by rw [h', hi₀, h]))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have h1 : (∑ i : Fin (n + 1),
            if aIdx i = some r then case2P T aIdx bIdx poly i else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have hne : aIdx i ≠ some r := fun h => hex ⟨i, h⟩
            simp [hne])
        have h2 : (∑ i : Fin (n + 1), if src i = .inl r then
            (Real.sqrt (case2P T aIdx bIdx poly i) : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have hne : src i ≠ .inl r := fun h => by
              dsimp only [src] at h
              cases h' : aIdx i with
              | none => rw [h'] at h; simp [optToCore_none] at h
              | some r' =>
                rw [h'] at h; simp only [optToCore_some, Sum.inl.injEq] at h
                exact hex ⟨i, by rw [h', h]⟩
            simp [hne])
        rw [h1, h2, Real.sqrt_zero, Complex.ofReal_zero]
    · simp_rw [hU_inv]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs with hopt
      · cases hi : aIdx i with
        | none =>
          have hi0 : i.1 = 0 := by
            by_contra hne
            have := ha_some i hne
            rw [hi] at this; simp at this
          have hi_eq : i = 0 := Fin.ext hi0
          have hp0 : case2P T aIdx bIdx poly i = 0 := by
            rw [case2P_eq]
            have hev : poly.eval (-optVal T (aIdx i)) = 0 := by
              rw [hi, optVal_none, neg_zero]
              exact ha0_zero (hi_eq ▸ hi)
            rw [hev]; simp
          rw [hp0, Real.sqrt_zero, Complex.ofReal_zero]
        | some r => dsimp only [src] at hopt; rw [hi] at hopt; simp [
          optToCore_some] at hopt
      · rfl
    · rfl
  have hV_vec : V *ᵥ branchAmp μ_next = branchAmp μ_prev := by
    dsimp only [V]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVc_mid]
    have hM_mul : branchRot cM sM *ᵥ branchAmp μ_prev =
        Vcore *ᵥ (Rsplit *ᵥ branchAmp μ_next) := by
      rw [hVc_mid]; ext w
      simp only [mulVec, dotProduct]
      have hsum : ∀ f : LocalWire M → ℂ, ∑ w₂ : LocalWire M, f w₂ =
          (∑ r : Fin M, f (.inl r)) +
          ((∑ r : Fin M, f (.inr (.inl (.inl r)))) + ∑ d : Fin 2, f (.inr (.inl (.inr d)))) +
          ∑ cw : CoreWire M, f (.inr (.inr cw)) := fun f => by
        simp only [Fintype.sum_sum_type, add_assoc]
      rw [hsum]
      rcases w with r | (r | d) | cw <;>
        simp only [branchRot_apply, branchAmp_inl, branchAmp_inr, reduceCtorEq,
          ite_false, mul_zero,
          zero_mul, Finset.sum_const_zero, add_zero]
      · rw [Finset.sum_eq_single r]
        · simp only [ite_true]; norm_cast; rw [← hprev_eq r, hcM_eq r]
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single r]
        · simp only [ite_true]; norm_cast; rw [← hprev_eq r, hsM_eq r]
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← hVc_mid, ← hM_mul, Matrix.mulVec_mulVec]
    have hU_M : Rmerge * branchRot cM sM = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (branchRot_mem_unitaryGroup hcsM)
    rw [hU_M, Matrix.one_mulVec]
  have hV_psd : (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
      Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V).PosSemidef := by
    have hRmerge_diag : Rmergeᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) *
        Rmerge = Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) := by
      dsimp only [Rmerge]
      rw [conjTranspose_conjTranspose]
      have hU_M : branchRot cM sM * (branchRot cM sM)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (branchRot_mem_unitaryGroup hcsM)
      rw [branchRot_comm_diag cM sM _ hDprev_eq, Matrix.mul_assoc, hU_M, Matrix.mul_one]
    have hRsplit_diag : Rsplitᴴ * Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) *
        Rsplit = Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) :=
      branchRot_conj_diag hcsS _ hDnext_eq
    have hrew : Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
          Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V =
        Rsplitᴴ * (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
          Vcoreᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * Vcore) *
          Rsplit := by
      dsimp only [V]
      rw [Matrix.mul_sub, Matrix.sub_mul, hRsplit_diag]
      congr 1
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      have hmid : Rmergeᴴ * (Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) *
          (Rmerge * (Vcore * Rsplit))) =
          Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * (Vcore * Rsplit) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRmerge_diag]
      rw [hmid]
    rw [hrew]
    exact conj_posSemidef hVc_psd Rsplit
  exact ⟨V, hV_unit, hV_vec, hV_psd⟩

public section

/-- **Exact Interlacing Step Unitary**: for any valid Case 1 or Case 2 interlacing move `mv` on a
positive grid `T`, nonnegative 1D pre-move weights `μ_prev` with nonnegative post-move weights
`μ_next := μ_prev + moveDelta1D T mv`, base shift `s ≥ 0`, tolerance `δ > 0`, and upper eigenvalue
`M_big ≥ moveMReq T mv s δ`, there exists a unitary `V ∈ unitaryGroup (LocalWire M) ℂ` mapping
`branchAmp μ_next` exactly to `branchAmp μ_prev` and satisfying
`diagonal (localDiagNext T s δ M_big) - Vᴴ * diagonal (localDiagPrev T s M_big) * V ≥ 0`. -/
theorem exists_moveUnitary {M : ℕ} {T : Fin M → ℝ} (hT_pos : ∀ r, 0 < T r)
    {mv : InterlacingMove M} (hmv : IsValidMove T mv)
    {μ_prev : Fin M → ℝ} (hprev : ∀ r, 0 ≤ μ_prev r)
    (hnext : ∀ r, 0 ≤ μ_prev r + moveDelta1D T mv r)
    {s δ M_big : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (hMbig : moveMReq T mv s δ ≤ M_big) :
    ∃ V : Matrix (LocalWire M) (LocalWire M) ℂ,
      V ∈ unitaryGroup (LocalWire M) ℂ ∧
      V *ᵥ branchAmp (fun r => μ_prev r + moveDelta1D T mv r) = branchAmp μ_prev ∧
      (Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
        Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V).PosSemidef := by
  cases mv with
  | case1 m aIdx bIdx poly =>
    exact exists_moveUnitary_case1 hT_pos aIdx bIdx poly hmv hprev hnext hs hδ hMbig
  | case2 n aIdx bIdx poly =>
    exact exists_moveUnitary_case2 hT_pos aIdx bIdx poly hmv hprev hnext hs hδ hMbig

end

end Papers.arxiv_2507_04015
