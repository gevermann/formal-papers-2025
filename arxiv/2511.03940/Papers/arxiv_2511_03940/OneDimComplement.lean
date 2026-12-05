module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.BlockKroneckerSplit
public import Papers.arxiv_2511_03940.ComponentFloquet
public import Papers.arxiv_2511_03940.CoprimeRootsFactor
public import Papers.arxiv_2511_03940.OneDimFloquetShift

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import PaperLib.RingTheory.RootsOfUnity.CoprimeDeterminant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# One-Dimensional Complement Branch for Liu's Component Floquet Theorem (`arXiv:2511.03940`)

This module completes the `d - b m = 1` (`(d - 1, 1)` two-block) branch of
`Theorem \ref{theoliucpam}` (II) (`cly-Fermi-final.tex:119-120`) and packages the full
unrestricted statement `liu_cpam_part2` under standard Lean axioms, via:

1. Block decomposition over `FundDom q ≃ FundDom qm × FundDom q1` (`BlockKroneckerSplit`), 1D
   complement Floquet isospectrality from `SubblockFloquet`, and Kronecker-sum determinant
   factoring via `Matrix.det_kroneckerSum_eq_prod_det_add`.
2. Disjoint Gershgorin localization (`PaperLib.LinearAlgebra.Matrix.GershgorinDisc`), coprime
   root-of-unity polynomial cancellation (`CoprimeRootsFactor`), and coordinate-by-coordinate
   continuation (`OneDimFloquetShift`).
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix Polynomial

variable {d : ℕ} {q : Fin d → ℕ}

private lemma oneDim_complement_subblock_isospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {bm : ℕ} {idx_m : Fin bm → Fin d} (hidx_m : Function.Injective idx_m)
    {s₀ : Fin d} (hs₀_not : s₀ ∉ Finset.univ.image idx_m) (hbm_card : bm + 1 = d)
    {V Y : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y)
    {UmV UmY : (Fin bm → ℤ) → ℂ} {WV WY : (Fin 1 → ℤ) → ℂ}
    (hV_two : ∀ n : Fin d → ℤ, V n = UmV (fun a ↦ n (idx_m a)) + WV (fun _ ↦ n s₀))
    (hY_two : ∀ n : Fin d → ℤ, Y n = UmY (fun a ↦ n (idx_m a)) + WY (fun _ ↦ n s₀))
    {lam1 lam2 : ℂ} (hfermi : IsGenFermiIsospectral hq V Y lam1 lam2) :
    let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
    IsFloquetIsospectral (fun _ : Fin 1 ↦ hq s₀)
      (fun y ↦ WV y - latticeAvg q1 WV) (fun y ↦ WY y - latticeAvg q1 WY) := by
  classical
  dsimp only
  let qm : Fin bm → ℕ := fun a ↦ q (idx_m a)
  let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
  let idx1 : Fin 1 → Fin d := fun _ ↦ s₀
  have hidx1 : Function.Injective idx1 := fun a₁ a₂ _ ↦ by
    rw [Fin.fin_one_eq_zero a₁, Fin.fin_one_eq_zero a₂]
  have hBc1 : 2 ≤ (Finset.univ \ Finset.univ.image idx1).card := by
    rw [Finset.card_sdiff]
    have him : Finset.univ.image idx1 = {s₀} := by ext j; simp [idx1]
    rw [him]; simp only [Finset.singleton_inter, Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega
  let toFun1 : (Fin 1 ⊕ (_ : Unit) × Fin bm) → Fin d :=
    fun s ↦ match s with | Sum.inl _ => s₀ | Sum.inr ⟨_, a⟩ => idx_m a
  have htoFun1_inj : Function.Injective toFun1 := by
    rintro (a₁ | ⟨⟨⟩, a₁⟩) (a₂ | ⟨⟨⟩, a₂⟩) h
    · rw [Fin.fin_one_eq_zero a₁, Fin.fin_one_eq_zero a₂]
    · dsimp only [toFun1] at h
      exact False.elim (hs₀_not (h ▸ Finset.mem_image.mpr ⟨a₂, Finset.mem_univ _, rfl⟩))
    · dsimp only [toFun1] at h
      exact False.elim (hs₀_not (h.symm ▸ Finset.mem_image.mpr ⟨a₁, Finset.mem_univ _, rfl⟩))
    · rw [hidx_m h]
  let eSplit1 : (Fin 1 ⊕ (_ : Unit) × Fin bm) ≃ Fin d :=
    Equiv.ofBijective toFun1
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoFun1_inj, by simp; omega⟩)
  obtain ⟨_, hV1_avg, hV1_dft⟩ := avgOverOther_periodic_and_dft hq idx1 eSplit1 (fun _ ↦ rfl) hV
  obtain ⟨_, hY1_avg, hY1_dft⟩ := avgOverOther_periodic_and_dft hq idx1 eSplit1 (fun _ ↦ rfl) hY
  have hiso1 := isFloquetIsospectral_subblock_of_isGenFermiIsospectral hq hq_cop hidx1 hBc1
    hfermi hV1_avg hY1_avg hV1_dft hY1_dft
  have hmatch1 : ∀ (U : (Fin d → ℤ) → ℂ) (Um : (Fin bm → ℤ) → ℂ) (W : (Fin 1 → ℤ) → ℂ),
      (∀ n : Fin d → ℤ, U n = Um (fun a ↦ n (idx_m a)) + W (fun _ ↦ n s₀)) →
      (fun y : Fin 1 → ℤ ↦ avgOverOther q eSplit1 U y -
        latticeAvg (fun a ↦ q (idx1 a)) (avgOverOther q eSplit1 U)) =
      (fun y ↦ W y - latticeAvg q1 W) := by
    intro U Um W hU_sep
    have hsum_unit : ∀ g : Unit → ℂ, (∑ j : Unit, g j) = g () := fun g ↦
      Finset.sum_eq_single () (fun b _ hb ↦ False.elim (hb (Subsingleton.elim b ())))
        (fun h ↦ False.elim (h (Finset.mem_univ ())))
    have havg_eq : ∀ y : Fin 1 → ℤ, avgOverOther q eSplit1 U y = W y + latticeAvg qm Um := by
      intro y
      rw [avgOverOther_def]
      have hsum_eq :
          (∑ α : Unit → FundDom (fun k ↦ q (eSplit1 (Sum.inr ⟨(), k⟩))),
            U (fun coord ↦ Sum.elim y (fun jk ↦ fundDomToInt (α jk.1) jk.2)
              (eSplit1.symm coord))) =
          ∑ α : Unit → FundDom (fun k ↦ q (eSplit1 (Sum.inr ⟨(), k⟩))),
            (W y + ∑ j : Unit, Um (fun a ↦ fundDomToInt (α j) a)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hU_sep, hsum_unit]
        have h1 : (fun a : Fin bm ↦ Sum.elim y (fun jk ↦ fundDomToInt (α jk.1) jk.2)
            (eSplit1.symm (idx_m a))) = fun a ↦ fundDomToInt (α ()) a := by
          ext a; have hs : eSplit1.symm (idx_m a) = Sum.inr ⟨(), a⟩ :=
            eSplit1.symm_apply_eq.mpr rfl
          rw [hs]; rfl
        have h2 : (fun _ : Fin 1 ↦ Sum.elim y (fun jk ↦ fundDomToInt (α jk.1) jk.2)
            (eSplit1.symm s₀)) = y := by
          ext i; rw [Fin.fin_one_eq_zero i]
          have hs : eSplit1.symm s₀ = Sum.inl 0 := eSplit1.symm_apply_eq.mpr rfl
          rw [hs]; rfl
        rw [h1, h2, add_comm]
      rw [hsum_eq, avg_other_decomp_cancel _ (fun _ _ ↦ hq _), hsum_unit]
      congr 1
      exact (latticeAvg_def qm Um).symm
    ext y
    have hq1_eq : (fun a ↦ q (idx1 a)) = q1 := rfl
    rw [hq1_eq, funext havg_eq, latticeAvg_add, latticeAvg_const (fun _ ↦ hq s₀)]
    ring
  rw [hmatch1 V UmV WV hV_two, hmatch1 Y UmY WY hY_two] at hiso1
  exact hiso1

private noncomputable def twoPotentialOffDiagBound {bm : ℕ} (qm : Fin bm → ℕ)
    (Vtilde Ytilde : (Fin bm → ℤ) → ℂ) : ℝ :=
  (∑ u : FundDom qm, ∑ v : FundDom qm,
    (‖dftCoeff qm Vtilde (fundDomToInt u - fundDomToInt v)‖ +
     ‖dftCoeff qm Ytilde (fundDomToInt u - fundDomToInt v)‖)) + 1

private lemma one_le_twoPotentialOffDiagBound {bm : ℕ} (qm : Fin bm → ℕ)
    (Vtilde Ytilde : (Fin bm → ℤ) → ℂ) :
    1 ≤ twoPotentialOffDiagBound qm Vtilde Ytilde := by
  have hnn : 0 ≤ ∑ u : FundDom qm, ∑ v : FundDom qm,
      (‖dftCoeff qm Vtilde (fundDomToInt u - fundDomToInt v)‖ +
       ‖dftCoeff qm Ytilde (fundDomToInt u - fundDomToInt v)‖) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (norm_nonneg _) (norm_nonneg _)
  dsimp [twoPotentialOffDiagBound]; linarith

private lemma offDiagRowSum_le_twoPotentialOffDiagBound {bm : ℕ} (qm : Fin bm → ℕ)
    (Vtilde Ytilde Um : (Fin bm → ℤ) → ℂ) (zm : Fin bm → ℂ) (u : FundDom qm)
    (hUm : Um = Vtilde ∨ Um = Ytilde) :
    (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um).offDiagRowSum u ≤
      twoPotentialOffDiagBound qm Vtilde Ytilde := by
  rw [Matrix.offDiagRowSum_def]
  calc ∑ v ∈ Finset.univ.erase u,
        ‖(diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) u v‖
      = ∑ v ∈ Finset.univ.erase u, ‖dftCoeff qm Um (fundDomToInt u - fundDomToInt v)‖ :=
        Finset.sum_congr rfl fun v hv ↦ by
          simp [diagLaplacianMatrix_apply, fourierPotentialMatrix_apply,
            (Finset.mem_erase.mp hv).1.symm]
    _ ≤ ∑ v : FundDom qm, ‖dftCoeff qm Um (fundDomToInt u - fundDomToInt v)‖ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
    _ ≤ ∑ v : FundDom qm,
          (‖dftCoeff qm Vtilde (fundDomToInt u - fundDomToInt v)‖ +
           ‖dftCoeff qm Ytilde (fundDomToInt u - fundDomToInt v)‖) :=
        Finset.sum_le_sum fun v _ ↦ by
          rcases hUm with rfl | rfl
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ ∑ w : FundDom qm, ∑ v : FundDom qm,
          (‖dftCoeff qm Vtilde (fundDomToInt w - fundDomToInt v)‖ +
           ‖dftCoeff qm Ytilde (fundDomToInt w - fundDomToInt v)‖) :=
        Finset.single_le_sum
          (f := fun w : FundDom qm ↦ ∑ v : FundDom qm,
            (‖dftCoeff qm Vtilde (fundDomToInt w - fundDomToInt v)‖ +
             ‖dftCoeff qm Ytilde (fundDomToInt w - fundDomToInt v)‖))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ u)
    _ ≤ twoPotentialOffDiagBound qm Vtilde Ytilde := by
        dsimp [twoPotentialOffDiagBound]; linarith

private noncomputable def rhoSepBound {bm : ℕ} (qm : Fin bm → ℕ) : ℝ :=
  1 + ∑ a : Fin bm, ∑ r : Fin (qm a), ∑ s ∈ Finset.univ.erase r,
    ‖rho qm a (r : ℕ) - rho qm a (s : ℕ)‖⁻¹

private lemma one_le_rhoSepBound {bm : ℕ} (qm : Fin bm → ℕ) : 1 ≤ rhoSepBound qm := by
  have hnn : 0 ≤ ∑ a : Fin bm, ∑ r : Fin (qm a), ∑ s ∈ Finset.univ.erase r,
      ‖rho qm a (r : ℕ) - rho qm a (s : ℕ)‖⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  exact le_add_of_nonneg_right hnn

private lemma rhoSepBound_spec {bm : ℕ} {qm : Fin bm → ℕ} (hqm : ∀ a, 0 < qm a)
    (a : Fin bm) (r s : Fin (qm a)) (hrs : r ≠ s) :
    1 ≤ rhoSepBound qm * ‖rho qm a (r : ℕ) - rho qm a (s : ℕ)‖ := by
  have hne : rho qm a (r : ℕ) - rho qm a (s : ℕ) ≠ 0 := by
    intro h0
    have h1 : rho qm a ((r : ℕ) - (s : ℕ) : ℤ) = 1 := by
      rw [rho_sub, sub_eq_zero.mp h0, mul_inv_cancel₀ (rho_ne_zero qm a (s : ℕ))]
    obtain ⟨t, ht⟩ := (rho_eq_one_iff (hqm a) ((r : ℕ) - (s : ℕ) : ℤ)).mp h1
    have hrt := r.isLt; have hst := s.isLt
    have ht0 : t = 0 := by
      rcases le_or_gt t (-1) with h' | h'
      · nlinarith
      · rcases le_or_gt t 0 with h'' | h''
        · omega
        · nlinarith
    subst ht0; exact hrs (Fin.ext (by omega))
  have hnorm_pos : 0 < ‖rho qm a (r : ℕ) - rho qm a (s : ℕ)‖ := norm_pos_iff.mpr hne
  have hle1 : ‖rho qm a (r : ℕ) - rho qm a (s : ℕ)‖⁻¹ ≤
      ∑ s' ∈ Finset.univ.erase r, ‖rho qm a (r : ℕ) - rho qm a (s' : ℕ)‖⁻¹ :=
    Finset.single_le_sum
      (f := fun s' : Fin (qm a) ↦ ‖rho qm a (r : ℕ) - rho qm a (s' : ℕ)‖⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
  have hle2 : (∑ s' ∈ Finset.univ.erase r, ‖rho qm a (r : ℕ) - rho qm a (s' : ℕ)‖⁻¹) ≤
      ∑ r' : Fin (qm a), ∑ s' ∈ Finset.univ.erase r', ‖rho qm a (r' : ℕ) - rho qm a (s' : ℕ)‖⁻¹ :=
    Finset.single_le_sum
      (f := fun r' : Fin (qm a) ↦ ∑ s' ∈ Finset.univ.erase r',
        ‖rho qm a (r' : ℕ) - rho qm a (s' : ℕ)‖⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (Finset.mem_univ r)
  have hle3 : (∑ r' : Fin (qm a), ∑ s' ∈ Finset.univ.erase r',
        ‖rho qm a (r' : ℕ) - rho qm a (s' : ℕ)‖⁻¹) ≤
      ∑ a' : Fin bm, ∑ r' : Fin (qm a'), ∑ s' ∈ Finset.univ.erase r',
        ‖rho qm a' (r' : ℕ) - rho qm a' (s' : ℕ)‖⁻¹ :=
    Finset.single_le_sum
      (f := fun a' : Fin bm ↦ ∑ r' : Fin (qm a'), ∑ s' ∈ Finset.univ.erase r',
        ‖rho qm a' (r' : ℕ) - rho qm a' (s' : ℕ)‖⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (Finset.mem_univ a)
  have hle : ‖rho qm a (r : ℕ) - rho qm a (s : ℕ)‖⁻¹ ≤ rhoSepBound qm :=
    (hle1.trans (hle2.trans hle3)).trans (le_add_of_nonneg_left zero_le_one)
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀' hnorm_pos).mp hle

private noncomputable def coprimeRootSepBound {bm : ℕ} (qm : Fin bm → ℕ) (a_last : Fin bm)
    (q₀ : ℕ) (hq₀ : 0 < q₀) : ℝ :=
  1 + ∑ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin q₀),
    ∑ r : Fin (qm a_last), ∑ s : Fin (qm a_last),
      ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ)‖⁻¹

private lemma one_le_coprimeRootSepBound {bm : ℕ} (qm : Fin bm → ℕ) (a_last : Fin bm)
    (q₀ : ℕ) (hq₀ : 0 < q₀) :
    1 ≤ coprimeRootSepBound qm a_last q₀ hq₀ := by
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin q₀),
      ∑ r : Fin (qm a_last), ∑ s : Fin (qm a_last),
        ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ)‖⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  exact le_add_of_nonneg_right hnn

private lemma coprimeRootSepBound_spec {bm : ℕ} {qm : Fin bm → ℕ} (a_last : Fin bm)
    {q₀ : ℕ} (hq₀ : 0 < q₀) (hcop : Nat.Coprime (qm a_last) q₀)
    {k : Fin q₀} (hk : k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin q₀)) (r s : Fin (qm a_last)) :
    1 ≤ coprimeRootSepBound qm a_last q₀ hq₀ *
      ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ)‖ := by
  have hk0 : k ≠ ⟨0, hq₀⟩ := (Finset.mem_erase.mp hk).1
  have hne : rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ) ≠ 0 := by
    intro h0
    have heq := sub_eq_zero.mp h0
    have hζ_eq :
        rootOfUnityFin q₀ k = rho qm a_last (r : ℕ) * (rho qm a_last (s : ℕ))⁻¹ := by
      rw [heq, mul_assoc, mul_inv_cancel₀ (rho_ne_zero qm a_last _), mul_one]
    have hpow_m : rootOfUnityFin q₀ k ^ qm a_last = 1 := by
      rw [hζ_eq, mul_pow, inv_pow, rho_pow_eq_one, rho_pow_eq_one, inv_one, mul_one]
    have hpow_0 : rootOfUnityFin q₀ k ^ q₀ = 1 := rootOfUnityFin_pow_eq_one hq₀ k
    have hζ1 : rootOfUnityFin q₀ k = 1 :=
      rootsOfUnity.eq_one_of_pow_eq_one_of_coprime hpow_m hpow_0 hcop
    exact hk0 (rootOfUnityFin_injective hq₀ (hζ1.trans (rootOfUnityFin_zero hq₀).symm))
  have hnorm_pos : 0 < ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ)‖ :=
    norm_pos_iff.mpr hne
  have hle1 : ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ)‖⁻¹ ≤
      ∑ s' : Fin (qm a_last),
        ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s' : ℕ)‖⁻¹ :=
    Finset.single_le_sum
      (f := fun s' : Fin (qm a_last) ↦
        ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s' : ℕ)‖⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ s)
  have hle2 : (∑ s' : Fin (qm a_last),
        ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s' : ℕ)‖⁻¹) ≤
      ∑ r' : Fin (qm a_last), ∑ s' : Fin (qm a_last),
        ‖rho qm a_last (r' : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s' : ℕ)‖⁻¹ :=
    Finset.single_le_sum
      (f := fun r' : Fin (qm a_last) ↦ ∑ s' : Fin (qm a_last),
        ‖rho qm a_last (r' : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s' : ℕ)‖⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (Finset.mem_univ r)
  have hle3 : (∑ r' : Fin (qm a_last), ∑ s' : Fin (qm a_last),
        ‖rho qm a_last (r' : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s' : ℕ)‖⁻¹) ≤
      ∑ k' ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin q₀),
        ∑ r' : Fin (qm a_last), ∑ s' : Fin (qm a_last),
          ‖rho qm a_last (r' : ℕ) - rootOfUnityFin q₀ k' * rho qm a_last (s' : ℕ)‖⁻¹ :=
    Finset.single_le_sum
      (f := fun k' : Fin q₀ ↦ ∑ r' : Fin (qm a_last), ∑ s' : Fin (qm a_last),
        ‖rho qm a_last (r' : ℕ) - rootOfUnityFin q₀ k' * rho qm a_last (s' : ℕ)‖⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) hk
  have hle : ‖rho qm a_last (r : ℕ) - rootOfUnityFin q₀ k * rho qm a_last (s : ℕ)‖⁻¹ ≤
      coprimeRootSepBound qm a_last q₀ hq₀ :=
    (hle1.trans (hle2.trans hle3)).trans (le_add_of_nonneg_left zero_le_one)
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀' hnorm_pos).mp hle

private noncomputable def seqNormSum {bm : ℕ} (j : Fin bm) (z : Fin bm → ℂ) : ℝ :=
  ∑ i : Fin bm, if (i : ℕ) < (j : ℕ) then 2 * ‖z i‖ + 2 else 0

private noncomputable def seqLowerBound {bm : ℕ} (invSep C_off invCop C_P : ℝ) (q₀ : ℕ)
    (j : Fin bm) (z : Fin bm → ℂ) : ℝ :=
  invSep * (seqNormSum j z + 2 * C_off + 3) +
    if (j : ℕ) = bm - 1 then
      4 * invCop * (seqNormSum j z + 1 + C_off) + C_P * (q₀ : ℝ) * (4 * invCop) ^ (q₀ - 1) + 1
    else 0

private lemma one_le_seqLowerBound {bm : ℕ} {invSep C_off invCop C_P : ℝ}
    (hinvSep : 1 ≤ invSep) (hC_off : 1 ≤ C_off) (hinvCop : 1 ≤ invCop) (hC_P : 0 ≤ C_P)
    (q₀ : ℕ) (j : Fin bm) (z : Fin bm → ℂ) :
    1 ≤ seqLowerBound invSep C_off invCop C_P q₀ j z := by
  have h0 : 0 ≤ seqNormSum j z := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have hextra : 0 ≤ (if (j : ℕ) = bm - 1 then
      4 * invCop * (seqNormSum j z + 1 + C_off) +
        C_P * (q₀ : ℝ) * (4 * invCop) ^ (q₀ - 1) + 1 else 0) := by
    split_ifs <;> positivity
  have hmain : 1 ≤ invSep * (seqNormSum j z + 2 * C_off + 3) := by nlinarith
  dsimp [seqLowerBound]; linarith

private lemma seqLowerBound_update_eq {bm : ℕ} (invSep C_off invCop C_P : ℝ) (q₀ : ℕ)
    (k : Fin bm) (z : Fin bm → ℂ) (w : ℂ) (j : Fin bm) (hjk : (j : ℕ) ≤ (k : ℕ)) :
    seqLowerBound invSep C_off invCop C_P q₀ j (Function.update z k w) =
      seqLowerBound invSep C_off invCop C_P q₀ j z := by
  have hsum_eq : seqNormSum j (Function.update z k w) = seqNormSum j z := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : (i : ℕ) < (j : ℕ)
    · have hik : i ≠ k := fun h ↦ by subst h; omega
      simp [hij, Function.update_of_ne hik]
    · simp [hij]
  dsimp [seqLowerBound]; rw [hsum_eq]

private lemma gershgorin_pairwise_disjoint_of_large {bm : ℕ} {qm : Fin bm → ℕ}
    (hqm : ∀ a, 0 < qm a) (Vtilde Ytilde Um : (Fin bm → ℤ) → ℂ)
    (hUm : Um = Vtilde ∨ Um = Ytilde) (hUm_avg : latticeAvg qm Um = 0)
    (invCop C_P : ℝ) (q₀ : ℕ) (hinvCop : 1 ≤ invCop) (hC_P : 0 ≤ C_P)
    (zm : Fin bm → ℂ)
    (hzm_big : ∀ j : Fin bm,
      seqLowerBound (rhoSepBound qm) (twoPotentialOffDiagBound qm Vtilde Ytilde)
        invCop C_P q₀ j zm ≤ ‖zm j‖) :
    Pairwise fun u v : FundDom qm ↦
      Disjoint ((diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um).gershgorinDisc u)
        ((diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um).gershgorinDisc v) := by
  intro u v huv
  let C_off := twoPotentialOffDiagBound qm Vtilde Ytilde
  let invSep := rhoSepBound qm
  have hC_off : 1 ≤ C_off := one_le_twoPotentialOffDiagBound qm Vtilde Ytilde
  have hzm_ge1 : ∀ j : Fin bm, 1 ≤ ‖zm j‖ := fun j ↦
    (one_le_seqLowerBound (one_le_rhoSepBound qm) hC_off hinvCop hC_P q₀ j zm).trans (hzm_big j)
  rw [Matrix.disjoint_gershgorinDisc_iff]
  let diffIdx : Finset ℕ := (Finset.range bm).filter fun k ↦
    if hk : k < bm then u ⟨k, hk⟩ ≠ v ⟨k, hk⟩ else False
  have hdiff_ne : diffIdx.Nonempty := by
    have hex : ∃ a : Fin bm, u a ≠ v a := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    obtain ⟨a, ha⟩ := hex
    exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.isLt, by simpa [a.isLt]⟩⟩
  let k₀ : ℕ := diffIdx.max' hdiff_ne
  have hk₀_mem : k₀ ∈ diffIdx := Finset.max'_mem diffIdx hdiff_ne
  have hk₀_lt : k₀ < bm := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  let j₀ : Fin bm := ⟨k₀, hk₀_lt⟩
  have hj₀_ne : u j₀ ≠ v j₀ := by
    have h := (Finset.mem_filter.mp hk₀_mem).2
    simpa [hk₀_lt, j₀] using h
  have hgt_eq : ∀ j : Fin bm, (j₀ : ℕ) < (j : ℕ) → u j = v j := by
    intro j hj; by_contra hne
    have hmem : (j : ℕ) ∈ diffIdx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.isLt, by simpa [j.isLt]⟩
    have hle := Finset.le_max' diffIdx (j : ℕ) hmem
    change (j : ℕ) ≤ k₀ at hle; change k₀ < (j : ℕ) at hj; omega
  have hdiag_diff : (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) u u -
      (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) v v =
      (rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)) * zm j₀ +
        ((rho qm j₀ (u j₀ : ℕ) * zm j₀)⁻¹ - (rho qm j₀ (v j₀ : ℕ) * zm j₀)⁻¹) +
      ∑ j : Fin bm, if (j : ℕ) < (j₀ : ℕ) then
        ((rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
         (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹)) else 0 := by
    simp only [Matrix.add_apply, diagLaplacianMatrix_apply, fourierPotentialMatrix_apply,
      ↓reduceIte, sub_self, dftCoeff_zero, hUm_avg, add_zero, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have htail : (∑ j ∈ Finset.univ.erase j₀,
        ((rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
         (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹))) =
        ∑ j : Fin bm, if (j : ℕ) < (j₀ : ℕ) then
          ((rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
           (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹)) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin bm ↦ if (j : ℕ) < (j₀ : ℕ) then _ else 0) (Finset.mem_univ j₀)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rcases lt_trichotomy (j : ℕ) (j₀ : ℕ) with hlt | heq | hgt
      · simp [hlt]
      · exact False.elim (hj_ne (Fin.ext heq))
      · simp [not_lt.mpr hgt.le, hgt_eq j hgt]
    rw [htail]; ring
  have herr_inv : ‖(rho qm j₀ (u j₀ : ℕ) * zm j₀)⁻¹ - (rho qm j₀ (v j₀ : ℕ) * zm j₀)⁻¹‖ ≤ 2 := by
    calc ‖(rho qm j₀ (u j₀ : ℕ) * zm j₀)⁻¹ - (rho qm j₀ (v j₀ : ℕ) * zm j₀)⁻¹‖
        ≤ ‖(rho qm j₀ (u j₀ : ℕ) * zm j₀)⁻¹‖ + ‖(rho qm j₀ (v j₀ : ℕ) * zm j₀)⁻¹‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by
          simp only [norm_inv, norm_mul, norm_rho, one_mul]
          exact add_le_add (inv_le_one_of_one_le₀ (hzm_ge1 j₀))
            (inv_le_one_of_one_le₀ (hzm_ge1 j₀))
      _ = 2 := by norm_num
  have herr_prev : ‖∑ j : Fin bm, if (j : ℕ) < (j₀ : ℕ) then
      ((rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
       (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹)) else 0‖ ≤
      seqNormSum j₀ zm := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs with hj
    · calc ‖(rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
            (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹)‖
          ≤ ‖rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹‖ +
            ‖rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹‖ := norm_sub_le _ _
        _ ≤ (‖zm j‖ + 1) + (‖zm j‖ + 1) := by
            have h1 : ∀ c : Fin (qm j),
                ‖rho qm j (c : ℕ) * zm j + (rho qm j (c : ℕ) * zm j)⁻¹‖ ≤ ‖zm j‖ + 1 :=
              fun c ↦ (norm_add_le _ _).trans (by
                simp only [norm_inv, norm_mul, norm_rho, one_mul]
                linarith [inv_le_one_of_one_le₀ (hzm_ge1 j)])
            exact add_le_add (h1 (u j)) (h1 (v j))
        _ = 2 * ‖zm j‖ + 2 := by ring
    · rw [norm_zero]
  have hsep_j₀ : seqNormSum j₀ zm + 2 * C_off + 3 ≤
      ‖(rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)) * zm j₀‖ := by
    rw [norm_mul]
    have hs1 := rhoSepBound_spec hqm j₀ (u j₀) (v j₀) hj₀_ne
    have h0 : 0 ≤ seqNormSum j₀ zm := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
    have hbig : invSep * (seqNormSum j₀ zm + 2 * C_off + 3) ≤ ‖zm j₀‖ := by
      have hextra : 0 ≤ (if (j₀ : ℕ) = bm - 1 then
          4 * invCop * (seqNormSum j₀ zm + 1 + C_off) +
            C_P * (q₀ : ℝ) * (4 * invCop) ^ (q₀ - 1) + 1 else 0) := by
        split_ifs <;> positivity
      have h := hzm_big j₀
      dsimp [seqLowerBound] at h
      linarith
    calc seqNormSum j₀ zm + 2 * C_off + 3
        = (seqNormSum j₀ zm + 2 * C_off + 3) * 1 := (mul_one _).symm
      _ ≤ (seqNormSum j₀ zm + 2 * C_off + 3) *
            (invSep * ‖rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)‖) :=
          mul_le_mul_of_nonneg_left hs1 (by linarith)
      _ = (invSep * (seqNormSum j₀ zm + 2 * C_off + 3)) *
            ‖rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)‖ := by ring
      _ ≤ ‖zm j₀‖ * ‖rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)‖ :=
          mul_le_mul_of_nonneg_right hbig (norm_nonneg _)
      _ = ‖rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)‖ * ‖zm j₀‖ := mul_comm _ _
  have herr_tot : ‖((rho qm j₀ (u j₀ : ℕ) * zm j₀)⁻¹ - (rho qm j₀ (v j₀ : ℕ) * zm j₀)⁻¹) +
      ∑ j : Fin bm, if (j : ℕ) < (j₀ : ℕ) then
        ((rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
         (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹)) else 0‖ ≤
      seqNormSum j₀ zm + 2 := (norm_add_le _ _).trans (by linarith)
  have hnorm_ge : 2 * C_off + 1 ≤
      ‖(diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) u u -
        (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) v v‖ := by
    rw [hdiag_diff, add_assoc]
    have htri := norm_sub_norm_le
      ((rho qm j₀ (u j₀ : ℕ) - rho qm j₀ (v j₀ : ℕ)) * zm j₀)
      (-(((rho qm j₀ (u j₀ : ℕ) * zm j₀)⁻¹ - (rho qm j₀ (v j₀ : ℕ) * zm j₀)⁻¹) +
        ∑ j : Fin bm, if (j : ℕ) < (j₀ : ℕ) then
          ((rho qm j (u j : ℕ) * zm j + (rho qm j (u j : ℕ) * zm j)⁻¹) -
           (rho qm j (v j : ℕ) * zm j + (rho qm j (v j : ℕ) * zm j)⁻¹)) else 0))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  linarith [offDiagRowSum_le_twoPotentialOffDiagBound qm Vtilde Ytilde Um zm u hUm,
    offDiagRowSum_le_twoPotentialOffDiagBound qm Vtilde Ytilde Um zm v hUm]

private lemma det_large_oneDim_complement
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {bm : ℕ} (hbm_pos : 1 ≤ bm) (hd_pos : 0 < d)
    {idx_m : Fin bm → Fin d} (hidx_m : Function.Injective idx_m)
    {s₀ : Fin d} (hs₀ : Finset.univ \ Finset.univ.image idx_m = {s₀})
    {V Y : (Fin d → ℤ) → ℂ} {lam1 lam2 : ℂ}
    (hfermi : IsGenFermiIsospectral hq V Y lam1 lam2)
    {Vtilde Ytilde : (Fin bm → ℤ) → ℂ} {Wtilde_V Wtilde_Y : (Fin 1 → ℤ) → ℂ} {c₀ : ℂ}
    (hV_decomp : ∀ n : Fin d → ℤ,
      V n - lam1 = Vtilde (fun a ↦ n (idx_m a)) + Wtilde_V (fun _ ↦ n s₀) + c₀)
    (hY_decomp : ∀ n : Fin d → ℤ,
      Y n - lam2 = Ytilde (fun a ↦ n (idx_m a)) + Wtilde_Y (fun _ ↦ n s₀) + c₀)
    (hVtilde_avg : latticeAvg (fun a ↦ q (idx_m a)) Vtilde = 0)
    (hYtilde_avg : latticeAvg (fun a ↦ q (idx_m a)) Ytilde = 0)
    (hWtilde_iso : IsFloquetIsospectral (fun _ : Fin 1 ↦ hq s₀) Wtilde_V Wtilde_Y)
    (lam : ℂ) (zm : Fin bm → ℂ)
    (hzm_big : ∀ j : Fin bm,
      seqLowerBound (rhoSepBound (fun a ↦ q (idx_m a)))
        (twoPotentialOffDiagBound (fun a ↦ q (idx_m a)) Vtilde Ytilde)
        (coprimeRootSepBound (fun a ↦ q (idx_m a)) ⟨bm - 1, by omega⟩ (q s₀) (hq s₀))
        (1 + ∑ k ∈ Finset.range (q s₀), ‖(-((floquetMatrix (fun _ : Fin 1 ↦ hq s₀) Wtilde_V ![1] +
          c₀ • (1 : Matrix (FundDom (fun _ : Fin 1 ↦ q s₀))
            (FundDom (fun _ : Fin 1 ↦ q s₀)) ℂ)))).charpoly.coeff k‖)
        (q s₀) j zm ≤ ‖zm j‖) :
    let qm : Fin bm → ℕ := fun a ↦ q (idx_m a)
    (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Vtilde -
      lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det =
    (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Ytilde -
      lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ)).det := by
  classical
  dsimp only
  let qm : Fin bm → ℕ := fun a ↦ q (idx_m a)
  let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx_m a)
  let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
  let hq1 : ∀ a, 0 < q1 a := fun _ ↦ hq s₀
  let q₀ : ℕ := q s₀
  have hq₀_pos : 0 < q₀ := hq s₀
  let a_last : Fin bm := ⟨bm - 1, by omega⟩
  have hs₀_not : s₀ ∉ Finset.univ.image idx_m := by
    have hmem : s₀ ∈ Finset.univ \ Finset.univ.image idx_m := by rw [hs₀]; simp
    exact (Finset.mem_sdiff.mp hmem).2
  have hidx_ne : idx_m a_last ≠ s₀ := fun h ↦
    hs₀_not (h ▸ Finset.mem_image.mpr ⟨a_last, Finset.mem_univ _, rfl⟩)
  let B₀ : Matrix (FundDom q1) (FundDom q1) ℂ :=
    floquetMatrix hq1 Wtilde_V ![1] + c₀ • (1 : Matrix (FundDom q1) (FundDom q1) ℂ)
  let P₀ : Polynomial ℂ := (-B₀).charpoly
  have hP₀_monic : P₀.Monic := Matrix.charpoly_monic (-B₀)
  have hP₀_deg : P₀.natDegree = q₀ := by
    rw [Matrix.charpoly_natDegree_eq_dim (-B₀), card_fundDom, totalPeriod_def, Fin.prod_univ_one]
  have hP₀_eval_V : ∀ μ : ℂ, P₀.eval μ =
      (floquetMatrix hq1 Wtilde_V ![1] + (c₀ + μ) •
        (1 : Matrix (FundDom q1) (FundDom q1) ℂ)).det := fun μ ↦ by
    rw [Matrix.eval_charpoly]
    congr 1; ext u v
    by_cases huv : u = v <;> simp [B₀, huv, add_smul]; ring
  have hP₀_eval_Y : ∀ μ : ℂ, P₀.eval μ =
      (floquetMatrix hq1 Wtilde_Y ![1] + (c₀ + μ) •
        (1 : Matrix (FundDom q1) (FundDom q1) ℂ)).det := by
    intro μ
    rw [hP₀_eval_V μ]
    rw [isFloquetIsospectral_def] at hWtilde_iso
    have hiso := hWtilde_iso 0 (-(c₀ + μ))
    rw [floquetCharPoly_def, floquetCharPoly_def, blochCharPoly_def, blochCharPoly_def] at hiso
    have hones : (fun _ : Fin 1 ↦ (1 : ℂ)) = ![1] :=
      funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; rfl
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hiso
    rw [hones] at hiso
    simp_rw [neg_smul, sub_neg_eq_add] at hiso
    exact hiso
  let C_off := twoPotentialOffDiagBound qm Vtilde Ytilde
  let invCop := coprimeRootSepBound qm a_last q₀ hq₀_pos
  let C_P : ℝ := 1 + ∑ j ∈ Finset.range q₀, ‖P₀.coeff j‖
  have hC_off : 1 ≤ C_off := one_le_twoPotentialOffDiagBound qm Vtilde Ytilde
  have hinvCop : 1 ≤ invCop := one_le_coprimeRootSepBound qm a_last q₀ hq₀_pos
  have hC_P_nn : 0 ≤ C_P :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hzm_ge1 : ∀ j : Fin bm, 1 ≤ ‖zm j‖ := fun j ↦
    (one_le_seqLowerBound (one_le_rhoSepBound qm) hC_off hinvCop hC_P_nn q₀ j zm).trans
      (hzm_big j)
  have hzm_ne : ∀ j : Fin bm, zm j ≠ 0 := fun j h ↦ by
    have h1 := hzm_ge1 j; rw [h, norm_zero] at h1; linarith
  let MV := diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Vtilde
  let MY := diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Ytilde
  have hdisj_V := gershgorin_pairwise_disjoint_of_large hqm Vtilde Ytilde Vtilde (Or.inl rfl)
    hVtilde_avg invCop C_P q₀ hinvCop hC_P_nn zm hzm_big
  have hdisj_Y := gershgorin_pairwise_disjoint_of_large hqm Vtilde Ytilde Ytilde (Or.inr rfl)
    hYtilde_avg invCop C_P q₀ hinvCop hC_P_nn zm hzm_big
  obtain ⟨α_V, hαV_inj, hαV_disc, hMV_char⟩ :=
    exists_roots_charpoly_of_pairwise_disjoint_gershgorinDisc MV hdisj_V
  obtain ⟨α_Y, hαY_inj, hαY_disc, hMY_char⟩ :=
    exists_roots_charpoly_of_pairwise_disjoint_gershgorinDisc MY hdisj_Y
  let AV := rescaledFloquetMatrix hqm Vtilde zm
  let AY := rescaledFloquetMatrix hqm Ytilde zm
  have hAV_char : (AV.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1).det =
      ∏ u : FundDom qm, (Polynomial.C (α_V u) - Polynomial.X) := by
    rw [charpoly_sim_eq (floquetTransformMatrixInv_mul_self hqm hzm_ne)
      (self_mul_floquetTransformMatrixInv hqm hzm_ne)
      (similarity_conj_rescaledFloquetMatrix hqm Vtilde hzm_ne)]
    have hmat : MV.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1 = -MV.charmatrix := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    rw [hmat, Matrix.det_neg, ← Matrix.charpoly, hMV_char]
    have hone : (-1 : ℂ[X]) ^ Fintype.card (FundDom qm) = ∏ _ : FundDom qm, (-1 : ℂ[X]) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hone, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hAY_char : (AY.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1).det =
      ∏ v : FundDom qm, (Polynomial.C (α_Y v) - Polynomial.X) := by
    rw [charpoly_sim_eq (floquetTransformMatrixInv_mul_self hqm hzm_ne)
      (self_mul_floquetTransformMatrixInv hqm hzm_ne)
      (similarity_conj_rescaledFloquetMatrix hqm Ytilde hzm_ne)]
    have hmat : MY.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1 = -MY.charmatrix := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    rw [hmat, Matrix.det_neg, ← Matrix.charpoly, hMY_char]
    have hone : (-1 : ℂ[X]) ^ Fintype.card (FundDom qm) = ∏ _ : FundDom qm, (-1 : ℂ[X]) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hone, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  let PV_shift : Polynomial ℂ := ∏ u : FundDom qm, (Polynomial.C (P₀.eval (α_V u)) + Polynomial.X)
  let PY_shift : Polynomial ℂ := ∏ v : FundDom qm, (Polynomial.C (P₀.eval (α_Y v)) + Polynomial.X)
  let yExp : ℝ → ℂ := fun r ↦ (-1 : ℂ) ^ (q₀ - 1) * (((Real.exp r + (Real.exp r)⁻¹ - 2 : ℝ) : ℂ))
  have hyExp_inj : Set.InjOn yExp (Set.Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hsign0 : ((-1 : ℂ) ^ (q₀ - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub := Complex.ofReal_injective (mul_left_cancel₀ hsign0 heq)
    exact exp_add_inv_injOn_Ioi hr₁ hr₂ (by linarith)
  have hinf_y : (yExp '' Set.Ioi (0 : ℝ)).Infinite := (Set.Ioi_infinite 0).image hyExp_inj
  have hagree_y : ∀ y ∈ yExp '' Set.Ioi (0 : ℝ), PV_shift.eval y = PY_shift.eval y := by
    rintro _ ⟨r_val, _, rfl⟩
    let t : ℂ := ((Real.exp r_val : ℝ) : ℂ)
    have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero r_val)
    let zFull : Fin d → ℂ := fun j ↦
      if hj : ∃ a : Fin bm, idx_m a = j then
        zm (Classical.choose hj) ^ qm (Classical.choose hj)
      else t
    have hzFull_idx : ∀ a : Fin bm, zFull (idx_m a) = zm a ^ qm a := fun a ↦ by
      have hex : ∃ a' : Fin bm, idx_m a' = idx_m a := ⟨a, rfl⟩
      simp [zFull, hex, hidx_m (Classical.choose_spec hex)]
    have hzFull_s₀ : zFull s₀ = t := by
      have hno : ¬ ∃ a : Fin bm, idx_m a = s₀ := fun ⟨a, ha⟩ ↦
        hs₀_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [zFull, hno]
    have hzFull_ne : ∀ j : Fin d, zFull j ≠ 0 := fun j ↦ by
      dsimp only [zFull]; split_ifs
      · exact pow_ne_zero _ (hzm_ne _)
      · exact ht
    have hdet_full := det_floquetMatrix_sub_eq_of_isGenFermiIsospectral hq hfermi hd_pos
      zFull hzFull_ne
    have hkron_V' :=
      floquetMatrix_reindex_kroneckerSum hidx_m hq V lam1 hs₀ Vtilde Wtilde_V c₀ hV_decomp zFull
    have hkron_Y' :=
      floquetMatrix_reindex_kroneckerSum hidx_m hq Y lam2 hs₀ Ytilde Wtilde_Y c₀ hY_decomp zFull
    have hzm_fun : (fun a : Fin bm ↦ zFull (idx_m a)) = fun a ↦ zm a ^ qm a :=
      funext hzFull_idx
    let eFD := splitOneDimFundDomEquiv hidx_m q hs₀
    rw [← Matrix.det_reindex_self eFD (floquetMatrix hq V zFull - lam1 • 1),
      ← Matrix.det_reindex_self eFD (floquetMatrix hq Y zFull - lam2 • 1)] at hdet_full
    rw [hkron_V', hkron_Y', hzm_fun, hzFull_s₀,
      ← rescaledFloquetMatrix_def hqm Vtilde zm, ← rescaledFloquetMatrix_def hqm Ytilde zm]
      at hdet_full
    rw [Matrix.det_kroneckerSum_eq_prod_det_add _ hAV_char,
      Matrix.det_kroneckerSum_eq_prod_det_add _ hAY_char] at hdet_full
    have hshift_V : ∀ u : FundDom qm,
        (floquetMatrix hq1 Wtilde_V ![t] + c₀ • 1 + α_V u • 1).det =
          P₀.eval (α_V u) + yExp r_val := fun u ↦ by
      rw [add_assoc, ← add_smul, det_floquetMatrix_dim_one_add_scalar_shift hq1 Wtilde_V _ t ht,
        hP₀_eval_V]
      congr 1; simp [yExp, q₀, q1, t, Complex.ofReal_inv]
    have hshift_Y : ∀ v : FundDom qm,
        (floquetMatrix hq1 Wtilde_Y ![t] + c₀ • 1 + α_Y v • 1).det =
          P₀.eval (α_Y v) + yExp r_val := fun v ↦ by
      rw [add_assoc, ← add_smul, det_floquetMatrix_dim_one_add_scalar_shift hq1 Wtilde_Y _ t ht,
        hP₀_eval_Y]
      congr 1; simp [yExp, q₀, q1, t, Complex.ofReal_inv]
    simp_rw [hshift_V, hshift_Y] at hdet_full
    simpa [PV_shift, PY_shift, eval_prod] using hdet_full
  have hpoly_shift : PV_shift = PY_shift :=
    Polynomial.eq_of_infinite_eval_eq PV_shift PY_shift (hinf_y.mono fun _ hy ↦ hagree_y _ hy)
  have hpoly_sub : (∏ u : FundDom qm, (Polynomial.X - Polynomial.C (P₀.eval (α_V u)))) =
      ∏ v : FundDom qm, (Polynomial.X - Polynomial.C (P₀.eval (α_Y v))) := by
    have hcomp := congrArg
      (fun P : Polynomial ℂ ↦ (-1 : ℂ[X]) ^ Fintype.card (FundDom qm) * P.comp (-Polynomial.X))
      hpoly_shift
    have hone : (-1 : ℂ[X]) ^ Fintype.card (FundDom qm) = ∏ _ : FundDom qm, (-1 : ℂ[X]) := by
      rw [Finset.prod_const, Finset.card_univ]
    dsimp only [PV_shift, PY_shift] at hcomp
    simp_rw [← Polynomial.coe_compRingHom_apply, map_prod] at hcomp
    rw [hone, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hcomp
    have hfac : ∀ p : FundDom qm → ℂ,
        (∏ u : FundDom qm, (-1 : ℂ[X]) *
          Polynomial.compRingHom (-Polynomial.X) (Polynomial.C (p u) + Polynomial.X)) =
        ∏ u : FundDom qm, (Polynomial.X - Polynomial.C (p u)) := fun p ↦
      Finset.prod_congr rfl fun _ _ ↦ by
        simp only [Polynomial.coe_compRingHom_apply, Polynomial.add_comp, Polynomial.C_comp,
          Polynomial.X_comp]
        ring
    rw [hfac (fun u ↦ P₀.eval (α_V u)), hfac (fun v ↦ P₀.eval (α_Y v))] at hcomp
    exact hcomp
  have hP₀_inj : ∀ u v : FundDom qm, P₀.eval (α_V u) = P₀.eval (α_Y v) → α_V u = α_Y v := by
    intro u v hev
    let M₁ : ℝ := seqNormSum a_last zm + 1 + C_off
    have h0 : 0 ≤ seqNormSum a_last zm := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
    have hM₁_nn : 0 ≤ M₁ := by linarith
    have hzm_last : rhoSepBound qm * (seqNormSum a_last zm + 2 * C_off + 3) +
        (4 * invCop * (seqNormSum a_last zm + 1 + C_off) +
          C_P * (q₀ : ℝ) * (4 * invCop) ^ (q₀ - 1) + 1) ≤ ‖zm a_last‖ := by
      have h := hzm_big a_last
      have ha_last_val : (a_last : ℕ) = bm - 1 := rfl
      dsimp [seqLowerBound] at h
      simp only [ha_last_val, ↓reduceIte] at h
      exact h
    have hinvSep_nonneg : 0 ≤ rhoSepBound qm * (seqNormSum a_last zm + 2 * C_off + 3) := by
      have := one_le_rhoSepBound qm; positivity
    have hR_M₁ : 4 * invCop * M₁ ≤ ‖zm a_last‖ := by
      have h1 : 0 ≤ C_P * (q₀ : ℝ) * (4 * invCop) ^ (q₀ - 1) + 1 := by positivity
      dsimp [M₁]; linarith
    have hR_big : C_P * (P₀.natDegree : ℝ) * (4 * invCop) ^ (P₀.natDegree - 1) < ‖zm a_last‖ := by
      rw [hP₀_deg]
      have h4M : 0 ≤ 4 * invCop * (seqNormSum a_last zm + 1 + C_off) := by positivity
      linarith
    have hw_err : ∀ (Um : (Fin bm → ℤ) → ℂ) (w : ℂ) (x : FundDom qm),
        (Um = Vtilde ∨ Um = Ytilde) → latticeAvg qm Um = 0 →
        w ∈ (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um).gershgorinDisc x →
        ‖w - rho qm a_last (x a_last : ℕ) * zm a_last‖ ≤ M₁ := by
      intro Um w x hUm hUm_avg hw_disc
      rw [Matrix.mem_gershgorinDisc_iff] at hw_disc
      have hoff : (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um).offDiagRowSum x ≤
          C_off := offDiagRowSum_le_twoPotentialOffDiagBound qm Vtilde Ytilde Um zm x hUm
      have hdiag_err : ‖(diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) x x -
          rho qm a_last (x a_last : ℕ) * zm a_last‖ ≤ seqNormSum a_last zm + 1 := by
        simp only [Matrix.add_apply, diagLaplacianMatrix_apply, fourierPotentialMatrix_apply,
          ↓reduceIte, sub_self, dftCoeff_zero, hUm_avg, add_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a_last)]
        have hsub_eq :
            ((rho qm a_last (x a_last : ℕ) * zm a_last +
                (rho qm a_last (x a_last : ℕ) * zm a_last)⁻¹) +
              ∑ j ∈ Finset.univ.erase a_last,
                (rho qm j (x j : ℕ) * zm j + (rho qm j (x j : ℕ) * zm j)⁻¹)) -
              rho qm a_last (x a_last : ℕ) * zm a_last =
            (rho qm a_last (x a_last : ℕ) * zm a_last)⁻¹ +
              ∑ j ∈ Finset.univ.erase a_last,
                (rho qm j (x j : ℕ) * zm j + (rho qm j (x j : ℕ) * zm j)⁻¹) := by ring
        rw [hsub_eq]
        have hinv1 : ‖(rho qm a_last (x a_last : ℕ) * zm a_last)⁻¹‖ ≤ 1 := by
          rw [norm_inv, norm_mul, norm_rho, one_mul]
          exact inv_le_one_of_one_le₀ (hzm_ge1 a_last)
        have hrest_le : ‖∑ j ∈ Finset.univ.erase a_last,
              (rho qm j (x j : ℕ) * zm j + (rho qm j (x j : ℕ) * zm j)⁻¹)‖ ≤
            seqNormSum a_last zm := by
          refine (norm_sum_le _ _).trans ?_
          have hite : ∀ j ∈ Finset.univ.erase a_last, (j : ℕ) < (a_last : ℕ) := fun j hj ↦ by
            have hj_lt := j.isLt
            have hj_ne : (j : ℕ) ≠ bm - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            change (j : ℕ) < bm - 1; omega
          calc ∑ j ∈ Finset.univ.erase a_last,
                ‖rho qm j (x j : ℕ) * zm j + (rho qm j (x j : ℕ) * zm j)⁻¹‖
              ≤ ∑ j ∈ Finset.univ.erase a_last, (2 * ‖zm j‖ + 2) :=
                Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans (by
                  simp only [norm_inv, norm_mul, norm_rho, one_mul]
                  linarith [inv_le_one_of_one_le₀ (hzm_ge1 j), norm_nonneg (zm j)])
            _ = ∑ j ∈ Finset.univ.erase a_last,
                  (if (j : ℕ) < (a_last : ℕ) then 2 * ‖zm j‖ + 2 else 0) :=
                Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (hite j hj)]
            _ ≤ seqNormSum a_last zm :=
                Finset.sum_le_univ_sum_of_nonneg fun j ↦ by split_ifs <;> positivity
        exact (norm_add_le _ _).trans (by linarith)
      calc ‖w - rho qm a_last (x a_last : ℕ) * zm a_last‖
          = ‖(w - (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) x x) +
              ((diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) x x -
                rho qm a_last (x a_last : ℕ) * zm a_last)‖ := by
              congr 1; ring
        _ ≤ ‖w - (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) x x‖ +
              ‖(diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um) x x -
                rho qm a_last (x a_last : ℕ) * zm a_last‖ := norm_add_le _ _
        _ ≤ (diagLaplacianMatrix qm zm + fourierPotentialMatrix qm Um).offDiagRowSum x +
              (seqNormSum a_last zm + 1) := add_le_add hw_disc hdiag_err
        _ ≤ C_off + (seqNormSum a_last zm + 1) := add_le_add hoff le_rfl
        _ = M₁ := by dsimp [M₁]; ring
    refine inj_of_monic_eval_eq_of_large hP₀_monic (by rw [hP₀_deg]; exact hq₀_pos)
      (le_of_eq (by rw [hP₀_deg])) hinvCop hM₁_nn hR_M₁ hR_big rfl
      (norm_rho qm a_last _) (norm_rho qm a_last _) ?_
      (hw_err Vtilde (α_V u) u (Or.inl rfl) hVtilde_avg (hαV_disc u))
      (hw_err Ytilde (α_Y v) v (Or.inr rfl) hYtilde_avg (hαY_disc v)) hev
    intro k hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
    have hk' : k.cast hP₀_deg ∈ Finset.univ.erase (⟨0, hq₀_pos⟩ : Fin q₀) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hk0 (by simpa using congrArg Fin.val h), Finset.mem_univ _⟩
    have hroot : ∀ {n : ℕ} (hn : n = q₀) (k : Fin n),
        rootOfUnityFin n k = rootOfUnityFin q₀ (k.cast hn) := by
      rintro n rfl k; rfl
    rw [hroot hP₀_deg k]
    exact coprimeRootSepBound_spec a_last hq₀_pos (hq_cop hidx_ne) hk' (u a_last) (v a_last)
  have hsub_img : Finset.univ.image α_V ⊆ Finset.univ.image α_Y := by
    intro μ hμ
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ
    have hev := congrArg (eval (P₀.eval (α_V u))) hpoly_sub
    simp only [eval_prod, eval_sub, eval_X, eval_C] at hev
    have hzero : (∏ v : FundDom qm, (P₀.eval (α_V u) - P₀.eval (α_Y v))) = 0 := by
      rw [← hev]
      exact Finset.prod_eq_zero (Finset.mem_univ u) (sub_self _)
    obtain ⟨v, _, hv⟩ := Finset.prod_eq_zero_iff.mp hzero
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (hP₀_inj u v (sub_eq_zero.mp hv)).symm⟩
  have himg_eq : Finset.univ.image α_V = Finset.univ.image α_Y :=
    Finset.eq_of_subset_of_card_le hsub_img (by
      rw [Finset.card_image_of_injective _ hαV_inj, Finset.card_image_of_injective _ hαY_inj])
  have hprodV : (∏ i : FundDom qm, (X - C (α_V i))) = ∏ μ ∈ Finset.univ.image α_V, (X - C μ) :=
    (Finset.prod_image (f := fun μ : ℂ ↦ X - C μ) (fun _ _ _ _ h ↦ hαV_inj h)).symm
  have hprodY : (∏ i : FundDom qm, (X - C (α_Y i))) = ∏ μ ∈ Finset.univ.image α_Y, (X - C μ) :=
    (Finset.prod_image (f := fun μ : ℂ ↦ X - C μ) (fun _ _ _ _ h ↦ hαY_inj h)).symm
  have hchar_eq : MV.charpoly = MY.charpoly := by
    rw [hMV_char, hMY_char, hprodV, hprodY, himg_eq]
  have heval := congrArg (eval lam) hchar_eq
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at heval
  have hneg_V : MV - lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ) =
      -(Matrix.scalar (FundDom qm) lam - MV) := by
    ext u v; by_cases huv : u = v <;> simp [huv]
  have hneg_Y : MY - lam • (1 : Matrix (FundDom qm) (FundDom qm) ℂ) =
      -(Matrix.scalar (FundDom qm) lam - MY) := by
    ext u v; by_cases huv : u = v <;> simp [huv]
  rw [hneg_V, hneg_Y, Matrix.det_neg, Matrix.det_neg, heval]

/-- One-dimensional complement branch (`d - b m = 1`) of Liu's component Floquet theorem:
when `V` and `Y` are `(d₁, ..., dᵣ)`-separable and generalized Fermi isospectral on `ℤ^d`
(`d ≥ 3`, `r ≥ 2`, `b j ≥ 1`), any component block `m` with `d - b m = 1` satisfies
`IsFloquetIsospectral` up to additive constants `c1, c2`. -/
theorem component_floquetIsospectral_oneDim_complement
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (hb_pos : ∀ j, 1 ≤ b j) (hr : 2 ≤ r)
    {V Y : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y)
    {Vblk Yblk : ∀ m : Fin r, (Fin (b m) → ℤ) → ℂ}
    (hV_sep : ∀ n : Fin d → ℤ, V n = ∑ m : Fin r, Vblk m (blockSlice hb m n))
    (hY_sep : ∀ n : Fin d → ℤ, Y n = ∑ m : Fin r, Yblk m (blockSlice hb m n))
    {lam1 lam2 : ℂ} (hfermi : IsGenFermiIsospectral hq V Y lam1 lam2)
    (m : Fin r) (hm : d - b m = 1) :
    let qm : Fin (b m) → ℕ := fun a ↦ q (blockIndex hb m a)
    ∃ c1 c2 : ℂ,
      IsLatticePeriodic qm (fun x ↦ Vblk m x + c1) ∧
      IsLatticePeriodic qm (fun x ↦ Yblk m x + c2) ∧
      IsFloquetIsospectral (fun a ↦ hq (blockIndex hb m a))
        (fun x ↦ Vblk m x + c1) (fun x ↦ Yblk m x + c2) := by
  classical
  dsimp only
  let bm : ℕ := b m
  have hbm_pos : 1 ≤ bm := hb_pos m
  have hbm_lt : bm < d := by omega
  let idx_m : Fin bm → Fin d := blockIndex hb m
  have hidx_m : Function.Injective idx_m := fun a₁ a₂ h ↦ by
    have hsig : (⟨m, a₁⟩ : (i : Fin r) × Fin (b i)) = ⟨m, a₂⟩ := blockIndex_injective hb h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  obtain ⟨s₀, hs₀⟩ := card_sdiff_eq_one_of_injective_sub hidx_m hm hbm_lt
  have hs₀_not : s₀ ∉ Finset.univ.image idx_m := by
    have hmem : s₀ ∈ Finset.univ \ Finset.univ.image idx_m := by rw [hs₀]; simp
    exact (Finset.mem_sdiff.mp hmem).2
  obtain ⟨j₀, hj₀m, herase, _, hj₀_idx⟩ := blockIndex_sub_one_dim_decomp hb hb_pos hr hm hs₀
  let qm : Fin bm → ℕ := fun a ↦ q (idx_m a)
  let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx_m a)
  let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
  let q₀ : ℕ := q s₀
  let W_V : (Fin 1 → ℤ) → ℂ := fun y ↦ Vblk j₀ (fun _ ↦ y 0)
  let W_Y : (Fin 1 → ℤ) → ℂ := fun y ↦ Yblk j₀ (fun _ ↦ y 0)
  have hV_two : ∀ n : Fin d → ℤ,
      V n = Vblk m (fun a ↦ n (idx_m a)) + W_V (fun _ ↦ n s₀) := by
    intro n
    rw [hV_sep n, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), herase,
      Finset.sum_singleton]
    refine congrArg₂ (· + ·)
      (congrArg (Vblk m) (funext fun a ↦ blockSlice_apply hb m n a))
      (congrArg (Vblk j₀) (funext fun i ↦ by rw [blockSlice_apply, hj₀_idx i]))
  have hY_two : ∀ n : Fin d → ℤ,
      Y n = Yblk m (fun a ↦ n (idx_m a)) + W_Y (fun _ ↦ n s₀) := by
    intro n
    rw [hY_sep n, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), herase,
      Finset.sum_singleton]
    refine congrArg₂ (· + ·)
      (congrArg (Yblk m) (funext fun a ↦ blockSlice_apply hb m n a))
      (congrArg (Yblk j₀) (funext fun i ↦ by rw [blockSlice_apply, hj₀_idx i]))
  obtain ⟨hVm_per, _⟩ := isLatticePeriodic_twoBlock_split hidx_m hs₀_not hV hV_two
  obtain ⟨hYm_per, _⟩ := isLatticePeriodic_twoBlock_split hidx_m hs₀_not hY hY_two
  let Vtilde : (Fin bm → ℤ) → ℂ := fun x ↦ Vblk m x - latticeAvg qm (Vblk m)
  let Ytilde : (Fin bm → ℤ) → ℂ := fun x ↦ Yblk m x - latticeAvg qm (Yblk m)
  let Wtilde_V : (Fin 1 → ℤ) → ℂ := fun y ↦ W_V y - latticeAvg q1 W_V
  let Wtilde_Y : (Fin 1 → ℤ) → ℂ := fun y ↦ W_Y y - latticeAvg q1 W_Y
  have hVtilde_avg : latticeAvg qm Vtilde = 0 := by
    rw [latticeAvg_sub, latticeAvg_const hqm, sub_self]
  have hYtilde_avg : latticeAvg qm Ytilde = 0 := by
    rw [latticeAvg_sub, latticeAvg_const hqm, sub_self]
  have hWtilde_V_iso := oneDim_complement_subblock_isospectral hq hq_cop hd hidx_m hs₀_not
    (by omega) hV hY hV_two hY_two hfermi
  have hmean : latticeAvg q V - lam1 = latticeAvg q Y - lam2 := by
    have hcard_univ : 2 ≤ (Finset.univ : Finset (Fin d)).card := by simp; omega
    have hsub := shifted_latticeAvg_eq_of_isGenPartialFermiIsospectral hq hq_cop hcard_univ
      (hfermi.isGenPartialFermiIsospectral ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
    linear_combination hsub
  let c₀ : ℂ := latticeAvg q V - lam1
  have hV_decomp : ∀ n : Fin d → ℤ,
      V n - lam1 = Vtilde (fun a ↦ n (idx_m a)) + Wtilde_V (fun _ ↦ n s₀) + c₀ := fun n ↦ by
    dsimp [Vtilde, Wtilde_V, c₀]
    rw [hV_two n, latticeAvg_twoBlock_split hidx_m hq hs₀ hV_two]; ring
  have hY_decomp : ∀ n : Fin d → ℤ,
      Y n - lam2 = Ytilde (fun a ↦ n (idx_m a)) + Wtilde_Y (fun _ ↦ n s₀) + c₀ := fun n ↦ by
    dsimp [Ytilde, Wtilde_Y, c₀]
    rw [hmean, hY_two n, latticeAvg_twoBlock_split hidx_m hq hs₀ hY_two]; ring
  let invSep := rhoSepBound qm
  let C_off := twoPotentialOffDiagBound qm Vtilde Ytilde
  let invCop := coprimeRootSepBound qm ⟨bm - 1, by omega⟩ q₀ (hq s₀)
  let B₀ : Matrix (FundDom q1) (FundDom q1) ℂ :=
    floquetMatrix (fun _ : Fin 1 ↦ hq s₀) Wtilde_V ![1] +
      c₀ • (1 : Matrix (FundDom q1) (FundDom q1) ℂ)
  let C_P : ℝ := 1 + ∑ j ∈ Finset.range q₀, ‖(-B₀).charpoly.coeff j‖
  have hC_P_nn : 0 ≤ C_P :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let prevBound : Fin bm → (Fin bm → ℂ) → ℝ := seqLowerBound invSep C_off invCop C_P q₀
  have hbound_one : ∀ j z, 1 ≤ prevBound j z := fun j z ↦
    one_le_seqLowerBound (one_le_rhoSepBound qm) (one_le_twoPotentialOffDiagBound qm Vtilde Ytilde)
      (one_le_coprimeRootSepBound qm ⟨bm - 1, by omega⟩ q₀ (hq s₀)) hC_P_nn q₀ j z
  have hbound_indep : ∀ (k : Fin bm) (z : Fin bm → ℂ) (w : ℂ) (j : Fin bm),
      (j : ℕ) ≤ (k : ℕ) → prevBound j (Function.update z k w) = prevBound j z :=
    seqLowerBound_update_eq invSep C_off invCop C_P q₀
  have hdet_large := fun (lam : ℂ) (zm : Fin bm → ℂ) hzm_big ↦
    det_large_oneDim_complement hq hq_cop hbm_pos (by omega) hidx_m hs₀ hfermi hV_decomp
      hY_decomp hVtilde_avg hYtilde_avg hWtilde_V_iso lam zm hzm_big
  refine ⟨-latticeAvg qm (Vblk m), -latticeAvg qm (Yblk m), ?_, ?_, ?_⟩
  · rw [show (fun x ↦ Vblk m x + -latticeAvg qm (Vblk m)) = Vtilde from
      funext fun x ↦ (sub_eq_add_neg _ _).symm]
    exact hVm_per.sub_const _
  · rw [show (fun x ↦ Yblk m x + -latticeAvg qm (Yblk m)) = Ytilde from
      funext fun x ↦ (sub_eq_add_neg _ _).symm]
    exact hYm_per.sub_const _
  · rw [isFloquetIsospectral_def]
    intro km lam
    let zm : Fin bm → ℂ := fun a ↦
      Complex.exp (2 * Real.pi * Complex.I * (km a : ℂ) / (qm a : ℂ))
    have hzm_ne : ∀ a : Fin bm, zm a ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
    have hz_pow : (fun a : Fin bm ↦ Complex.exp (2 * Real.pi * Complex.I * (km a : ℂ))) =
        fun a : Fin bm ↦ zm a ^ qm a := by
      ext a
      have hq0 : (qm a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hqm a).ne'
      rw [← Complex.exp_nat_mul]; congr 1; field_simp [hq0]
    simp only [← sub_eq_add_neg]
    change floquetCharPoly hqm Vtilde (fun a ↦ (km a : ℂ)) lam =
      floquetCharPoly hqm Ytilde (fun a ↦ (km a : ℂ)) lam
    rw [floquetCharPoly_def, floquetCharPoly_def, hz_pow,
      ← rescaledBlochCharPoly_eq_blochCharPoly, ← rescaledBlochCharPoly_eq_blochCharPoly,
      rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hqm Vtilde hzm_ne,
      rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hqm Ytilde hzm_ne]
    exact det_diagLaplacian_add_fourierPotential_eq_forall_ne_zero_of_lowerBound Vtilde Ytilde lam
      prevBound hbound_one hbound_indep (hdet_large lam) zm hzm_ne

/-- Full Liu component Floquet isospectrality theorem for complex `Γ`-periodic
`(d₁, ..., dᵣ)`-separable Fermi isospectral potentials on `ℤ^d` (`d ≥ 3`, `r ≥ 2`, `b j ≥ 1`):
for every block `m : Fin r` there exist constants `c1, c2 : ℂ` such that `V_m + c1` and
`Y_m + c2` are `Γ_m`-periodic and Floquet isospectral on `ℤ^{d_m}`. -/
theorem liu_cpam_part2
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (hd : 3 ≤ d) {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (hb_pos : ∀ j, 1 ≤ b j) (hr : 2 ≤ r)
    {V Y : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y)
    {Vblk Yblk : ∀ m : Fin r, (Fin (b m) → ℤ) → ℂ}
    (hV_sep : ∀ n : Fin d → ℤ, V n = ∑ m : Fin r, Vblk m (blockSlice hb m n))
    (hY_sep : ∀ n : Fin d → ℤ, Y n = ∑ m : Fin r, Yblk m (blockSlice hb m n))
    (hfermi : ∃ lam : ℂ, IsFermiIsospectral hq V Y lam)
    (m : Fin r) :
    let qm : Fin (b m) → ℕ := fun a ↦ q (blockIndex hb m a)
    ∃ c1 c2 : ℂ,
      IsLatticePeriodic qm (fun x ↦ Vblk m x + c1) ∧
      IsLatticePeriodic qm (fun x ↦ Yblk m x + c2) ∧
      IsFloquetIsospectral (fun a ↦ hq (blockIndex hb m a))
        (fun x ↦ Vblk m x + c1) (fun x ↦ Yblk m x + c2) := by
  have hge1 : 1 ≤ d - b m := by
    let j₀ : Fin r := if (m : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjm : j₀ ≠ m := by
      intro h; have hv := congrArg Fin.val h
      by_cases hm0 : (m : ℕ) = 0
      · simp [j₀, hm0] at hv
      · simp [j₀, hm0] at hv; exact hm0 hv.symm
    have hle : b m + b j₀ ≤ d := by
      rw [← hb, ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ m),
        ← Finset.add_sum_erase (Finset.univ.erase m) b
          (Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩)]
      omega
    have := hb_pos j₀; omega
  rcases eq_or_lt_of_le hge1 with h1 | h2
  · obtain ⟨lam, hlam⟩ := hfermi
    exact component_floquetIsospectral_oneDim_complement hq hq_cop hd hb hb_pos hr hV hY
      hV_sep hY_sep hlam.isGenFermiIsospectral m h1.symm
  · exact liu_cpam_part2_of_maintheorem325fer hq hq_cop hb hr hV hY hV_sep hY_sep hfermi m h2

end Papers.arxiv_2511_03940
