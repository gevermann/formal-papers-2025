module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy dissipation law and maximum bound principle-preserving linear BDF2
   schemes with variable steps for the Allen-Cahn equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.ErrREstimate

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete $L^\infty$-Norm Error Estimate for the Phase Field (Theorem `thm:ErrPhi`)

This module formalizes Theorem `thm:ErrPhi` (\eqref{thmErrPhi:1}, Section 4) for the
variable-step BDF2-sESAV-I scheme on the maximum stepsize $\tau = \max_{1 \le k \le N} \tau_k$
for `arXiv:2502.04616`.

## Main declarations

- `thm_ErrPhi`: second-order $L^\infty$-norm convergence
  $\|e_\phi^n\|_\infty \le C (\tau^2 + h^2)$ via kernel recombination, Lemma `lem:MBP_left`,
  Lemma `lem:boundQ`, Lemma `lem:estig`, Lemma `lem:estihat`, Theorem `thm:ErrR`, and the
  DCC Grönwall lemma `lem:Gron`.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:842-915`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

private theorem sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma linftyNorm_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] {α : Type*}
    (s : Finset α) (g : α → ι → ℝ) :
    linftyNorm (∑ k ∈ s, g k) ≤ ∑ k ∈ s, linftyNorm (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (linftyNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma f_grid_diff_linfty_le_err {M : ℕ} [NeZero M] {β Kbar : ℝ}
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-β) β))
    (hf_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt f (f' z) z)
    (hf_bound : ∀ z ∈ Set.Icc (-β) β, |f' z| ≤ Kbar)
    {u v : GridFunc M} (hu : linftyNorm u ≤ β) (hv : linftyNorm v ≤ β) :
    linftyNorm (f ∘ u - f ∘ v) ≤ Kbar * linftyNorm (u - v) := by
  refine linftyNorm_le_iff.mpr fun p ↦ ?_
  have hpu := abs_le.mp ((abs_apply_le_linftyNorm u p).trans hu)
  have hpv := abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv)
  have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
      |f b - f a| ≤ Kbar * |b - a| := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hf_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
        fun z hz ↦ hf_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
      have hfc := hf_bound c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hfc
      rwa [abs_of_pos (sub_pos.mpr hlt)]
  have hle : |f (u p) - f (v p)| ≤ Kbar * |u p - v p| := by
    rcases le_total (v p) (u p) with h | h
    · exact hmvt _ _ hpv hpu h
    · rw [abs_sub_comm (f (u p)), abs_sub_comm (u p) (v p)]; exact hmvt _ _ hpu hpv h
  calc |(f ∘ u - f ∘ v) p| = |f (u p) - f (v p)| := rfl
    _ ≤ Kbar * |u p - v p| := hle
    _ ≤ Kbar * linftyNorm (u - v) :=
        mul_le_mul_of_nonneg_left (abs_apply_le_linftyNorm (u - v) p)
          ((abs_nonneg _).trans (hf_bound (u p) hpu))

private lemma sum_geom_Icc_le {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k) ≤ 1 / (1 - lam) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hident : (1 - lam) * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k) = 1 - lam ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
      have hcongr : ∑ k ∈ Finset.Icc 1 m, lam ^ (m + 1 - k) =
          lam * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
      rw [hcongr, mul_add, mul_one]
      have h1 : (1 - lam) * (lam * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k)) =
          lam * ((1 - lam) * ∑ k ∈ Finset.Icc 1 m, lam ^ (m - k)) := by ring
      rw [h1, ih]; ring
  have hle1 : 1 - lam ^ m ≤ 1 := by linarith only [pow_nonneg hlam0 m]
  rw [le_div_iff₀ h1lam, mul_comm]
  linarith only [hident, hle1]

private lemma recombinedKernel_sum_nablaTau_eq (P : TemporalPartition) (η : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (w : ℕ → ℝ) (hw0 : w 0 = 0) :
    ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * nablaTau w k =
      P.recombinedKernel η n 0 * w n -
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) * w k := by
  have hsub :
      ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * nablaTau w k =
        (∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * w k) -
          ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * w (k - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nablaTau_apply, mul_sub]
  have h1 :
      ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * w k =
        P.recombinedKernel η n 0 * w n +
          ∑ k ∈ Finset.Icc 1 (n - 1), P.recombinedKernel η n (n - k) * w k := by
    have hA : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hA, Finset.sum_insert (by simp; omega), Nat.sub_self]
  have h2 :
      ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * w (k - 1) =
        ∑ k ∈ Finset.Icc 1 (n - 1), P.recombinedKernel η n (n - k - 1) * w k := by
    have hA : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hA, Finset.sum_insert (by simp), Nat.sub_self, hw0, mul_zero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show n - k = n - (k - 1) - 1 by omega]
  have h3 :
      (∑ k ∈ Finset.Icc 1 (n - 1), P.recombinedKernel η n (n - k) * w k) -
          ∑ k ∈ Finset.Icc 1 (n - 1), P.recombinedKernel η n (n - k - 1) * w k =
        -(∑ k ∈ Finset.Icc 1 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) * w k) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, eq_comm]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, h1, h2]
  linarith only [h3]

private lemma ePhi_recombined_step_eq (P : TemporalPartition) {η ε h κ : ℝ}
    {M : ℕ} [NeZero M] (F f V : ℝ → ℝ) (ϕExact : ℝ → ℝ × ℝ → ℝ)
    (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hstep : IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R)
    (hinit0 : ePhi P h ϕExact ϕ 0 = 0) :
    let e := ePhi P h ϕExact ϕ
    let e_ψ := recombinedSeq η e
    let v := V (gDiscrete h F (ϕHat n) (R (n - 1)))
    let reac := (f ∘ gridSample h ϕExact (P.time n) - v • (f ∘ ϕHat n)) +
      κ • ePhiHat P h ϕExact ϕHat n + κ • ((1 - v) • ϕHat n) + truncErr2 P ε h f ϕExact n
    bdf2sESAV1Op P ε h κ M n *ᵥ e_ψ n =
      (∑ k ∈ Finset.Icc 1 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k) + reac := by
  intro e e_ψ v reac
  have heq := ePhi_step_eq P F f V ϕExact ϕ ϕHat R n hstep
  have hphi_split : ϕ n - v • ϕHat n =
      ePhiHat P h ϕExact ϕHat n - e n + (1 - v) • ϕHat n := by
    ext p
    simp only [e, ePhi_def, ePhiHat_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbdf2 : bdf2Diff P e n = ε ^ 2 • (discreteLaplacian2D M h *ᵥ e n) + reac - κ • e n := by
    rw [heq, hphi_split]
    ext p
    simp only [reac, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrec := bdf2Diff_eq_recombined_state P η e hn
  rw [hrec, recombinedSeq_pos η e hn] at hbdf2
  have hphi_eq :
      bdf2sESAV1Op P ε h κ M n *ᵥ e n =
        (η * P.recombinedKernel η n 0) • e (n - 1) +
          (∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) • e_ψ k) +
          reac := by
    rw [bdf2sESAV1Op_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← P.recombinedKernel_zero η n]
    ext p
    have hp := congrFun hbdf2 p
    simp only [e_ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply] at hp ⊢
    linarith only [hp]
  have hprev : e (n - 1) = ∑ k ∈ Finset.Icc 0 (n - 1), η ^ (n - 1 - k) • e_ψ k :=
    eq_sum_recombinedSeq η e (n - 1)
  have hGprev :
      bdf2sESAV1Op P ε h κ M n *ᵥ e (n - 1) =
        ∑ k ∈ Finset.Icc 0 (n - 1), η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ e_ψ k) := by
    rw [hprev, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul _ _ _
  have hpsi : bdf2sESAV1Op P ε h κ M n *ᵥ e_ψ n =
      bdf2sESAV1Op P ε h κ M n *ᵥ e n - η • (bdf2sESAV1Op P ε h κ M n *ᵥ e (n - 1)) := by
    rw [show e_ψ n = e n - η • e (n - 1) from recombinedSeq_pos η e hn,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hdiff_sum :
      ((η * P.recombinedKernel η n 0) • e (n - 1) +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) • e_ψ k) -
        ∑ k ∈ Finset.Icc 0 (n - 1), η • (η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ e_ψ k)) =
      ∑ k ∈ Finset.Icc 0 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k := by
    rw [hprev, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hpow : η * η ^ (n - 1 - k) = η ^ (n - k) := by
      rw [← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [recombinedOpQ_def, bdf2sESAV1Op_eq_recombined P ε h κ η M n, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, mul_one]
    ext p
    have hpow' : η ^ (n - k) = η * η ^ (n - 1 - k) := hpow.symm
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hpow']
    ring
  have h0_drop :
      ∑ k ∈ Finset.Icc 0 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k =
        ∑ k ∈ Finset.Icc 1 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k := by
    have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have he0 : e_ψ 0 = 0 := by dsimp [e_ψ, e]; rw [recombinedSeq_zero]; exact hinit0
    rw [he0, Matrix.mulVec_zero, zero_add]
  calc bdf2sESAV1Op P ε h κ M n *ᵥ e_ψ n
      = bdf2sESAV1Op P ε h κ M n *ᵥ e n - η • (bdf2sESAV1Op P ε h κ M n *ᵥ e (n - 1)) := hpsi
    _ = (((η * P.recombinedKernel η n 0) • e (n - 1) +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) • e_ψ k) -
          ∑ k ∈ Finset.Icc 0 (n - 1),
            η • (η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ e_ψ k))) + reac := by
        rw [hphi_eq, hGprev, Finset.smul_sum]; abel
    _ = (∑ k ∈ Finset.Icc 0 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k) + reac := by
        rw [hdiff_sum]
    _ = (∑ k ∈ Finset.Icc 1 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k) + reac := by
        rw [h0_drop]

private theorem thm_ErrPhi_sum_v {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (P : TemporalPartition) {h tau C_ext : ℝ} {M N : ℕ} [NeZero M]
    (h1N : 0 < N) (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    (hC_ext_nn : 0 ≤ C_ext) (htau_pos : 0 < tau)
    (hτ_max : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ tau)
    (hτ_le1 : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ 1)
    {v : ℕ → ℝ}
    (hv_def : ∀ k, 1 ≤ k → k ≤ N →
      v k = linftyNorm (truncErr2 (M := M) P ε h f D.ϕ k) + C_ext * (tau ^ 2 + h ^ 2))
    (hv_nn : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ v k) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    let C_T2_h := ε ^ 2 * D.M_x4 / 6
    let C_sum := (D.M_t2 / 2 + C_T2_h) + (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * T
    ∑ k ∈ Finset.Icc 1 m, v k / P.bdf2Kernel k 0 ≤ C_sum * (tau ^ 2 + h ^ 2) := by
  intro C_T2_h C_sum
  have hterm : ∀ k ∈ Finset.Icc 1 m, v k / P.bdf2Kernel k 0 ≤ P.τ k * v k := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [div_eq_mul_inv, mul_comm (v k)]
    exact mul_le_mul_of_nonneg_right (P.inv_bdf2Kernel_zero_le_τ hk1)
      (hv_nn k hk1 ((Finset.mem_Icc.mp hk).2.trans hmN))
  have hIcc_split : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_term : P.τ 1 * v 1 ≤ (D.M_t2 / 2 + C_T2_h + P.τ 1 * C_ext) * (tau ^ 2 + h ^ 2) := by
    have ht1 := (truncErr2_linfty_le D P hh hLM hTN le_rfl h1N).1 rfl
    have hτ1_pos := (P.τ_pos 1 le_rfl).le
    have hτ1_tau : P.τ 1 ≤ tau := hτ_max 1 le_rfl h1N
    have hτ1_le1 : P.τ 1 ≤ 1 := hτ_le1 1 le_rfl h1N
    have hp1 : P.τ 1 * ((D.M_t2 / 2) * P.τ 1) ≤ (D.M_t2 / 2) * tau ^ 2 := by
      have hsq : P.τ 1 * P.τ 1 ≤ tau ^ 2 :=
        (mul_le_mul hτ1_tau hτ1_tau hτ1_pos htau_pos.le).trans_eq (sq tau).symm
      exact (mul_le_mul_of_nonneg_left hsq (div_nonneg D.M_t2_nonneg (by norm_num))).trans_eq'
        (by ring)
    have hp2 : P.τ 1 * (C_T2_h * h ^ 2) ≤ C_T2_h * h ^ 2 := by
      have hm : P.τ 1 * (C_T2_h * h ^ 2) ≤ 1 * (C_T2_h * h ^ 2) :=
        mul_le_mul_of_nonneg_right hτ1_le1
          (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
            (sq_nonneg h))
      exact hm.trans_eq (one_mul _)
    have ht1' := mul_le_mul_of_nonneg_left ht1 hτ1_pos
    have hp12 : P.τ 1 * ((D.M_t2 / 2) * P.τ 1 + C_T2_h * h ^ 2) ≤
        (D.M_t2 / 2 + C_T2_h) * (tau ^ 2 + h ^ 2) := by
      have h_m1 : 0 ≤ (D.M_t2 / 2) * h ^ 2 :=
        mul_nonneg (div_nonneg D.M_t2_nonneg (by norm_num)) (sq_nonneg h)
      have h_m2 : 0 ≤ C_T2_h * tau ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
          (sq_nonneg tau)
      dsimp [C_T2_h] at hp1 hp2 h_m2 ⊢
      linarith only [hp1, hp2, h_m1, h_m2]
    rw [hv_def 1 le_rfl h1N]
    dsimp [C_T2_h] at ht1' hp12 ⊢
    linarith only [ht1', hp12]
  have htail : ∑ k ∈ Finset.Icc 2 m, P.τ k * v k ≤
      (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (∑ k ∈ Finset.Icc 2 m, P.τ k) *
        (tau ^ 2 + h ^ 2) := by
    have hstep_k : ∀ k ∈ Finset.Icc 2 m,
        P.τ k * v k ≤ P.τ k * ((4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (tau ^ 2 + h ^ 2)) := by
      intro k hk
      have hk2 := (Finset.mem_Icc.mp hk).1
      have hkm := (Finset.mem_Icc.mp hk).2
      have hk1 : 1 ≤ k := by omega
      have htk := (truncErr2_linfty_le D P hh hLM hTN hk1 (hkm.trans hmN)).2 hk2
      have h1 : P.τ (k - 1) ≤ tau := hτ_max (k - 1) (by omega) (by omega)
      have h2 : P.τ k ≤ tau := hτ_max k hk1 (hkm.trans hmN)
      have hp1 := (P.τ_pos (k - 1) (by omega)).le
      have hp2 := (P.τ_pos k hk1).le
      have hsum_sq : (P.τ (k - 1) + P.τ k) ^ 2 ≤ 4 * tau ^ 2 := by
        have hsq1 : P.τ (k - 1) ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hp1 h1 2
        have hsq2 : P.τ k ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hp2 h2 2
        exact (sq_add_two_le (P.τ (k - 1)) (P.τ k)).trans (by linarith only [hsq1, hsq2])
      have h_m3 : (D.M_t3 / 6) * (P.τ (k - 1) + P.τ k) ^ 2 ≤ 4 * (D.M_t3 / 6) * tau ^ 2 :=
        (mul_le_mul_of_nonneg_left hsum_sq
          (div_nonneg D.M_t3_nonneg (by norm_num))).trans_eq (by ring)
      have h_in : v k ≤ (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (tau ^ 2 + h ^ 2) := by
        have h_p1 : 0 ≤ 4 * (D.M_t3 / 6) * h ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (div_nonneg D.M_t3_nonneg (by norm_num)))
            (sq_nonneg h)
        have h_p2 : 0 ≤ C_T2_h * tau ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
            (sq_nonneg tau)
        rw [hv_def k hk1 (hkm.trans hmN)]
        dsimp [C_T2_h] at htk h_p2 ⊢
        linarith only [htk, h_m3, h_p1, h_p2]
      exact mul_le_mul_of_nonneg_left h_in hp2
    refine (Finset.sum_le_sum hstep_k).trans_eq ?_
    rw [← Finset.sum_mul]
    ring
  have htau_sub : P.τ 1 + ∑ k ∈ Finset.Icc 2 m, P.τ k ≤ T := by
    have hIcc1 : P.τ 1 + ∑ k ∈ Finset.Icc 2 m, P.τ k = ∑ k ∈ Finset.Icc 1 m, P.τ k := by
      rw [hIcc_split, Finset.sum_insert (by simp)]
    rw [hIcc1]
    refine le_trans ?_ hTN
    rw [TemporalPartition.time_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN) fun k hk _ ↦
      (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
  have htau2_leT : ∑ k ∈ Finset.Icc 2 m, P.τ k ≤ T :=
    (le_add_of_nonneg_left (P.τ_pos 1 le_rfl).le).trans htau_sub
  have hsum1 : ∑ k ∈ Finset.Icc 1 m, v k / P.bdf2Kernel k 0 ≤
      P.τ 1 * v 1 + ∑ k ∈ Finset.Icc 2 m, P.τ k * v k :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [hIcc_split, Finset.sum_insert (by simp)])
  have hA : C_ext * (P.τ 1 + ∑ k ∈ Finset.Icc 2 m, P.τ k) ≤ C_ext * T :=
    mul_le_mul_of_nonneg_left htau_sub hC_ext_nn
  have hB : (4 * (D.M_t3 / 6) + C_T2_h) * (∑ k ∈ Finset.Icc 2 m, P.τ k) ≤
      (4 * (D.M_t3 / 6) + C_T2_h) * T :=
    mul_le_mul_of_nonneg_left htau2_leT (by
      have := D.M_t3_nonneg; have := D.M_x4_nonneg; dsimp [C_T2_h]; positivity)
  have hcoeff :
      (D.M_t2 / 2 + C_T2_h + P.τ 1 * C_ext) +
          (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (∑ k ∈ Finset.Icc 2 m, P.τ k) ≤
        C_sum := by
    have h_lhs :
        (D.M_t2 / 2 + C_T2_h + P.τ 1 * C_ext) +
            (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (∑ k ∈ Finset.Icc 2 m, P.τ k) =
          (D.M_t2 / 2 + C_T2_h) +
            (4 * (D.M_t3 / 6) + C_T2_h) * (∑ k ∈ Finset.Icc 2 m, P.τ k) +
            C_ext * (P.τ 1 + ∑ k ∈ Finset.Icc 2 m, P.τ k) := by ring
    have h_rhs :
        C_sum = (D.M_t2 / 2 + C_T2_h) + (4 * (D.M_t3 / 6) + C_T2_h) * T +
          C_ext * T := by
      dsimp [C_sum]; ring
    linarith only [hA, hB, h_lhs, h_rhs]
  have hcomb_mul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ tau ^ 2 + h ^ 2)
  have h_eq :
      (D.M_t2 / 2 + C_T2_h + P.τ 1 * C_ext) * (tau ^ 2 + h ^ 2) +
          (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (∑ k ∈ Finset.Icc 2 m, P.τ k) *
            (tau ^ 2 + h ^ 2) =
        ((D.M_t2 / 2 + C_T2_h + P.τ 1 * C_ext) +
          (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * (∑ k ∈ Finset.Icc 2 m, P.τ k)) *
          (tau ^ 2 + h ^ 2) := by ring
  linarith only [hsum1, h1_term, htail, h_eq, hcomb_mul]

/-- **Theorem `thm:ErrPhi` (\eqref{thmErrPhi:1}, Section 4)**:
Under the conditions of Theorem `thm:ErrR`, the variable-step BDF2-sESAV-I scheme with
$\phi^0 = \phi_{\mathrm{init}}$ admits a constant $C > 0$ independent of
$(P, M, N, h, \phi, \hat{\phi}, R)$ (depending only on continuous/domain/scheme parameters
and $T$) achieving optimal second-order accuracy in the discrete $L^\infty$-norm:
$\|e_\phi^n\|_\infty \le C (\tau^2 + h^2)$ for all $0 \le n \le N$, where
$\tau = \max_{1 \le k \le N} \tau_k$. -/
theorem thm_ErrPhi {L T δ η ε κ β Kbar : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864)
    (hη0 : 0 < η) (hη1 : η < 1)
    {F f f' V : ℝ → ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (hMBP : HasSignMBP f β) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ)
    (hκ : 0 < κ) (hV1 : AuxCutoffA1 V) (hV2 : AuxCutoffA2 V) :
    ∃ C > 0, ∀ (P : TemporalPartition) {M N : ℕ} [NeZero M] {h : ℝ},
      0 < h → L = (M : ℝ) * h → P.time N ≤ T →
      (∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ) →
      (∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η) →
      (∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
        (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
          ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2))) →
      P.τ 1 ^ 3 ≤ P.maxTau N ^ 4 →
      (∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ thm_ErrR_threshold L β κ Kbar D.M_t1 δ) →
      ∀ {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ},
      IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R →
      ϕ 0 = gridSample h D.ϕ 0 →
      ∀ n, n ≤ N →
        linftyNorm (ePhi P h D.ϕ ϕ n) ≤ C * (P.maxTau N ^ 2 + h ^ 2) := by
  have hL_pos := D.hL
  have hT_nn := D.hT
  have hε_pos := D.hε
  have hKbar_nn := D.hKbar
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans (D.mbp_bound 0 ⟨le_rfl, hT_nn⟩ 0 0)
  let M_R : ℝ := ε ^ 2 * L ^ 2 * (L ^ 3 * D.M_x4) ^ 2 + L ^ 2 * Kbar
  obtain ⟨C_V, hC_V_pos, hV_raw⟩ := estig_bound (M_R := M_R) D.toEstigData hV1
  obtain ⟨C₁, hC₁_pos, _, _, hErrR⟩ := thm_ErrR hδ0 hδ1 hη0 hη1 D hMBP hbound hκ hV1 hV2
  let C_T1 : ℝ := max (D.M_t2 / 2 + (Kbar + κ) * D.M_t1) (ε ^ 2 * D.M_x4 / 6)
  let C_hat1 : ℝ := 1 + (κ + Kbar) * thm_ErrR_threshold L β κ Kbar D.M_t1 δ
  have hC_T1_nn : 0 ≤ C_T1 :=
    le_max_of_le_right (div_nonneg (mul_nonneg (sq_nonneg ε) D.M_x4_nonneg) (by norm_num))
  have hC_hat1_ge1 : 1 ≤ C_hat1 := by
    have hthr := thm_ErrR_threshold_pos (L := L) (β := β) (Kbar := Kbar) (M_t1 := D.M_t1)
      (δ := δ) hκ.le hδ0
    dsimp [C_hat1]
    linarith only [mul_nonneg (add_nonneg hκ.le hKbar_nn) hthr.le]
  let C_eH_lin : ℝ := C_hat1 ^ 2 * 2 * (4 / κ) * C₁ + 2 * L ^ 2 * C_T1 ^ 2 * 2
  have hC_eH_nn : 0 ≤ C_eH_lin := by dsimp [C_eH_lin]; positivity
  let C_Vlin : ℝ :=
    C_V * 4 * (C_eH_lin + max C₁ ((L ^ 2 * D.M_F2 / 6) ^ 2) + 1 + 1) * (1 + L ^ 2)
  let C_ext : ℝ := (Kbar + κ) * C_T1 + (Kbar + κ * β) * C_Vlin
  let ζ : ℝ := (Kbar + κ) * C_hat1
  have hζ_pos : 0 < ζ :=
    mul_pos (add_pos_of_nonneg_of_pos hKbar_nn hκ) (by linarith only [hC_hat1_ge1])
  have hC_Vlin_nn : 0 ≤ C_Vlin := by dsimp [C_Vlin, C_eH_lin]; positivity
  have hC_ext_nn : 0 ≤ C_ext := by dsimp [C_ext]; positivity
  let C_T2_h : ℝ := ε ^ 2 * D.M_x4 / 6
  let C_sum : ℝ := (D.M_t2 / 2 + C_T2_h) + (4 * (D.M_t3 / 6) + C_T2_h + C_ext) * T
  let C_ψ : ℝ := Real.exp (ζ * T / (1 - η)) * C_sum
  let C : ℝ := C_ψ / (1 - η) + 1
  have hC_sum_nn : 0 ≤ C_sum := by
    have := D.M_t2_nonneg; have := D.M_t3_nonneg; have := D.M_x4_nonneg
    dsimp [C_sum, C_T2_h]; positivity
  have hC_ψ_nn : 0 ≤ C_ψ := mul_nonneg (Real.exp_pos _).le hC_sum_nn
  have hC_pos : 0 < C := by
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro P M N _ h hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat ϕ ϕHat R hsol hinit
  let e := ePhi P h D.ϕ ϕ
  have he0 : e 0 = 0 := by simp only [e, ePhi_def, P.time_zero, hinit, sub_self]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le N) with rfl | h1N
  · intro n hn
    obtain rfl : n = 0 := by omega
    rw [show ePhi P h D.ϕ ϕ 0 = e 0 from rfl, he0, linftyNorm_zero]
    positivity
  let tau : ℝ := P.maxTau N
  have htau_pos : 0 < tau := P.maxTau_pos h1N
  have htau_le1 : tau ≤ 1 := (P.maxTau_le h1N hτ_hat).trans (thm_ErrR_threshold_le_one hκ.le)
  have hτ_le1 : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ 1 :=
    fun n hn1 hnN ↦ (P.le_maxTau hn1 hnN).trans htau_le1
  have hh_le_L : h ≤ L := calc
    h ≤ (M : ℝ) * h := le_mul_of_one_le_left hh.le (by exact_mod_cast NeZero.pos M)
    _ = L := hLM.symm
  have hrmax_nn : 0 ≤ 4.864 - δ := by linarith only [hδ1]
  have hinit_mbp : linftyNorm (ϕ 0) ≤ β := by
    rw [hinit, ← P.time_zero]
    exact D.gridSample_mbp h (time_mem_Icc_T P (Nat.zero_le N) hTN)
  have hmbp := bdf2_sESAV1_mbp P hη0 hη1 hMBP D.f_cont
    (fun x hx ↦ D.f_deriv x (Set.Ioo_subset_Icc_self hx)) hκ hbound hV2 hε_pos hh hη_lb
    hτ_mbp hsol hinit_mbp
  have hphi_mbp : ∀ k, k ≤ N → linftyNorm (ϕ k) ≤ β := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hinit_mbp
    · exact (hmbp k hk1 hk).1
  have hhat_mbp : ∀ k, 1 ≤ k → k ≤ N → linftyNorm (ϕHat k) ≤ β := fun k hk1 hkN ↦ by
    have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 k hk1 hkN
    rw [isBDF2sESAV1AtStep_def] at hstep
    exact bdf1_predictor_mbp hMBP D.f_cont
      (fun x hx ↦ D.f_deriv x (Set.Ioo_subset_Icc_self hx)) hκ hbound (P.τ_pos k hk1)
      hstep.1 (hphi_mbp (k - 1) (by omega))
  have hed := bdf2_sESAV1_R_and_grad_bounded P hδ0 hδ1 hκ.le F f V hr_ed hsol
  have hE0_le : discreteOrigEnergy M ε h F (ϕ 0) ≤ M_R := by
    rw [hinit]
    exact D.discreteOrigEnergy_gridSample_zero_le hh hLM
  have hErrR_P := hErrR P h1N hh hLM hTN hr_ed hη_lb hτ_mbp hτ_1 hτ_hat hsol hinit
  have he_l2_sq : ∀ k, k ≤ N → discreteL2Norm h (e k) ^ 2 ≤ (4 / κ) * C₁ * (tau ^ 2 + h ^ 4) := by
    intro k hkN
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [he0, discreteL2Norm_zero, sq, mul_zero]; positivity
    · have hW := (hErrR_P k hk1 hkN).1
      have ha := bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau e) hk1
      have hc : 0 ≤ (ε ^ 2 / 2) *
          discreteVecInner h (discreteGrad2D M h (e k)) (discreteGrad2D M h (e k)) :=
        mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
      have hd : 0 ≤ |eR P D.RExact R k| ^ 2 := sq_nonneg _
      have h_eq : discreteL2Norm h (e k) ^ 2 =
          (4 / κ) * ((κ / 4) * discreteL2Norm h (e k) ^ 2) := by
        field_simp [hκ.ne']
      have h_in : (κ / 4) * discreteL2Norm h (e k) ^ 2 ≤ C₁ * (tau ^ 2 + h ^ 4) := by
        dsimp [e] at ha hc; dsimp [tau]; linarith only [hW, ha, hc, hd]
      rw [h_eq]
      exact (mul_le_mul_of_nonneg_left h_in (by positivity)).trans_eq (by ring)
  have heR_sq : ∀ k, k ≤ N →
      |eR P D.RExact R k| ^ 2 ≤ max C₁ ((L ^ 2 * D.M_F2 / 6) ^ 2) * (tau ^ 2 + h ^ 4) := by
    intro k hkN
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have heR0 : |eR P D.RExact R 0| ≤ (L ^ 2 * D.M_F2 / 6) * h ^ 2 := by
        rw [eR_def, P.time_zero, (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.1,
          hinit, abs_sub_comm]
        exact D.quad_potential_error_le hh hLM (time_mem_Icc_T P (Nat.zero_le N) hTN)
      have hsq : |eR P D.RExact R 0| ^ 2 ≤ (L ^ 2 * D.M_F2 / 6) ^ 2 * h ^ 4 :=
        (pow_le_pow_left₀ (abs_nonneg _) heR0 2).trans_eq (by ring)
      have h0 : 0 ≤ (L ^ 2 * D.M_F2 / 6) ^ 2 * tau ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_right (le_max_right C₁ ((L ^ 2 * D.M_F2 / 6) ^ 2))
        (by positivity : 0 ≤ tau ^ 2 + h ^ 4)
      linarith only [hsq, h0, hm]
    · have hW := (hErrR_P k hk1 hkN).1
      have ha := bdf2GridEnergyAux_nonneg P hrmax_nn h (nablaTau e) hk1
      have hb : 0 ≤ (κ / 4) * discreteL2Norm h (e k) ^ 2 := by positivity
      have hc : 0 ≤ (ε ^ 2 / 2) *
          discreteVecInner h (discreteGrad2D M h (e k)) (discreteGrad2D M h (e k)) :=
        mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
      have h_le : |eR P D.RExact R k| ^ 2 ≤ C₁ * (tau ^ 2 + h ^ 4) := by
        dsimp [e] at ha hb hc; dsimp [tau]; linarith only [hW, ha, hb, hc]
      exact h_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hV_linfty : ∀ n, 1 ≤ n → n ≤ N →
      |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1| ≤
        C_V * 4 * (C_eH_lin + max C₁ ((L ^ 2 * D.M_F2 / 6) ^ 2) + 1 + 1) *
          (1 + L ^ 2) * (tau ^ 2 + h ^ 2) := by
    intro n hn1 hnN
    have hτn := P.τ_pos n hn1
    have hτn_tau : P.τ n ≤ tau := P.le_maxTau hn1 hnN
    have hτn_le1 : P.τ n ≤ 1 := hτ_le1 n hn1 hnN
    have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 n hn1 hnN
    rw [isBDF2sESAV1AtStep_def] at hstep
    have hl2 := estihat_l2_bound D.toPredData P hh hLM hTN hκ.le ϕ ϕHat hn1 hnN hstep.1
      (hphi_mbp (n - 1) (by omega))
    dsimp only at hl2
    have h1κ : 1 ≤ 1 + κ * P.τ n := by linarith only [mul_nonneg hκ.le hτn.le]
    have hfrac : (1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n) ≤ C_hat1 := by
      refine (div_le_self (by positivity) h1κ).trans ?_
      dsimp [C_hat1]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hτ_hat n hn1 hnN)
        (add_nonneg hκ.le hKbar_nn))
    have hnorm : discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) ≤
        C_hat1 * discreteL2Norm h (e (n - 1)) + L * C_T1 * P.τ n * (P.τ n + h ^ 2) :=
      hl2.trans (add_le_add (mul_le_mul_of_nonneg_right hfrac (discreteL2Norm_nonneg _ _)) le_rfl)
    have heH_sq : discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) ^ 2 ≤
        C_eH_lin * (tau ^ 2 + h ^ 4) := by
      have hsq := pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hnorm 2
      have h2 : (C_hat1 * discreteL2Norm h (e (n - 1)) +
            L * C_T1 * P.τ n * (P.τ n + h ^ 2)) ^ 2 ≤
          2 * C_hat1 ^ 2 * discreteL2Norm h (e (n - 1)) ^ 2 +
            2 * L ^ 2 * C_T1 ^ 2 * (P.τ n ^ 2 * (P.τ n + h ^ 2) ^ 2) :=
        (sq_add_two_le _ _).trans_eq (by ring)
      have h_prev := he_l2_sq (n - 1) (by omega)
      have h_t : P.τ n ^ 2 * (P.τ n + h ^ 2) ^ 2 ≤ 2 * (tau ^ 2 + h ^ 4) := by
        have h2' : (P.τ n + h ^ 2) ^ 2 ≤ 2 * (P.τ n ^ 2 + h ^ 4) :=
          (sq_add_two_le (P.τ n) (h ^ 2)).trans_eq (by ring)
        have hsq1 : P.τ n ^ 2 ≤ 1 := (pow_le_pow_left₀ hτn.le hτn_le1 2).trans_eq (one_pow 2)
        have htau2 : P.τ n ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hτn.le hτn_tau 2
        have hm := mul_le_mul_of_nonneg_left h2' (sq_nonneg (P.τ n))
        have h_1 : P.τ n ^ 2 * P.τ n ^ 2 ≤ 1 * tau ^ 2 :=
          mul_le_mul hsq1 htau2 (sq_nonneg _) zero_le_one
        have h_2 : P.τ n ^ 2 * h ^ 4 ≤ 1 * h ^ 4 :=
          mul_le_mul_of_nonneg_right hsq1 (pow_nonneg hh.le 4)
        linarith only [hm, h_1, h_2]
      have hm1 := mul_le_mul_of_nonneg_left h_prev (by positivity : 0 ≤ 2 * C_hat1 ^ 2)
      have hm2 := mul_le_mul_of_nonneg_left h_t (by positivity : 0 ≤ 2 * L ^ 2 * C_T1 ^ 2)
      refine (hsq.trans h2).trans ?_
      dsimp [C_eH_lin]; linarith only [hm1, hm2]
    have hς_sq : estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2 ≤
        4 * (C_eH_lin + max C₁ ((L ^ 2 * D.M_F2 / 6) ^ 2) + 1 + 1) * (tau ^ 2 + h ^ 4) := by
      rw [estigVarsigma_def]
      set a := discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n)
      set b := |eR P D.RExact R (n - 1)|
      set c := P.τ n
      set d := h ^ 2
      have h4 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :=
        sq_add_four_le a b c d
      have hc2 : c ^ 2 ≤ tau ^ 2 + h ^ 4 := by
        have hsq : c ^ 2 ≤ tau ^ 2 := pow_le_pow_left₀ hτn.le hτn_tau 2
        have hp : 0 ≤ h ^ 4 := pow_nonneg hh.le 4
        linarith only [hsq, hp]
      have hd2 : d ^ 2 ≤ tau ^ 2 + h ^ 4 := by
        have hp := sq_nonneg tau
        have heq : d ^ 2 = h ^ 4 := by dsimp [d]; ring
        linarith only [hp, heq]
      have hR_prev := heR_sq (n - 1) (by omega)
      have hm := mul_le_mul_of_nonneg_left
        (by linarith only [heH_sq, hR_prev, hc2, hd2] :
          a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤
            (C_eH_lin + max C₁ ((L ^ 2 * D.M_F2 / 6) ^ 2) + 1 + 1) * (tau ^ 2 + h ^ 4))
        (by norm_num : (0 : ℝ) ≤ 4)
      exact h4.trans (hm.trans_eq (by ring))
    have hV_raw_n := hV_raw P hh hLM hTN ϕHat R hn1 hnN
      ((hed (n - 1) (by omega)).2.trans hE0_le) (hhat_mbp n hn1 hnN)
    have hV2' := hV_raw_n.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_V_pos.le)
    have hh4_le : h ^ 4 ≤ L ^ 2 * h ^ 2 := by
      have h2' : h ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hh.le hh_le_L 2
      exact (mul_le_mul_of_nonneg_right h2' (sq_nonneg h)).trans_eq' (by ring)
    have hth : tau ^ 2 + h ^ 4 ≤ (1 + L ^ 2) * (tau ^ 2 + h ^ 2) := by
      have hp1 : 0 ≤ L ^ 2 * tau ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hp2 : 0 ≤ h ^ 2 := sq_nonneg h
      linarith only [hh4_le, hp1, hp2,
        show (1 + L ^ 2) * (tau ^ 2 + h ^ 2) =
          tau ^ 2 + L ^ 2 * tau ^ 2 + h ^ 2 + L ^ 2 * h ^ 2 by ring]
    have hm_fin := mul_le_mul_of_nonneg_left (hς_sq.trans
      (mul_le_mul_of_nonneg_left hth (by positivity))) hC_V_pos.le
    exact (hV2'.trans hm_fin).trans_eq (by ring)
  let e_ψ : ℕ → GridFunc M := recombinedSeq η e
  let w : ℕ → ℝ := fun k ↦ linftyNorm (e_ψ k)
  have he_ψ0 : e_ψ 0 = 0 := by dsimp [e_ψ]; rw [recombinedSeq_zero]; exact he0
  have hw0 : w 0 = 0 := by dsimp [w]; rw [he_ψ0, linftyNorm_zero]
  have hw_nn : ∀ k, k ≤ N → 0 ≤ w k := fun k _ ↦ linftyNorm_nonneg _
  let v : ℕ → ℝ := fun n ↦ linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) + C_ext * (tau ^ 2 + h ^ 2)
  have hv_nn : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ v k := fun k _ _ ↦
    add_nonneg (linftyNorm_nonneg _) (mul_nonneg hC_ext_nn (by positivity))
  have hineq : ∀ n, 1 ≤ n → n ≤ N →
      ∑ k ∈ Finset.Icc 1 n, P.recombinedKernel η n (n - k) * nablaTau w k ≤
        ζ * (∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k - 1) * w k) + v n := by
    intro n hn1 hnN
    have hτn := P.τ_pos n hn1
    have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 n hn1 hnN
    have hrec_eq := ePhi_recombined_step_eq (η := η) P F f V D.ϕ ϕ ϕHat R hn1 hstep he0
    dsimp only at hrec_eq
    have ha_pos : 0 < P.recombinedKernel η n 0 + κ :=
      add_pos_of_nonneg_of_pos
        (by rw [P.recombinedKernel_zero]; exact (P.bdf2Kernel_zero_pos hn1).le) hκ
    have hlow := linfty_sub_laplacian_lower M ha_pos ε h (e_ψ n)
    rw [← bdf2sESAV1Op_eq_recombined P ε h κ η M n, hrec_eq] at hlow
    have hdrop : P.recombinedKernel η n 0 * w n ≤ (P.recombinedKernel η n 0 + κ) * w n := by
      have hm := mul_le_mul_of_nonneg_right hκ.le (hw_nn n hnN)
      linarith only [hm, show (P.recombinedKernel η n 0 + κ) * w n =
        P.recombinedKernel η n 0 * w n + κ * w n by ring]
    have hQ_sum :
        linftyNorm (∑ k ∈ Finset.Icc 1 (n - 1),
            recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k) ≤
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) * w k := by
      refine (linftyNorm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
      have hq := recombinedOpQ_one_linfty_le P hη0 hη1 hκ.le hε_pos hh M hn1
        (by omega : 1 ≤ n - k) (hτ_mbp n hn1 hnN)
      have hmv := linftyNorm_mulVec_le (recombinedOpQ P η ε h κ 1 M n (n - k)) (e_ψ k)
      have hdropQ : P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) -
            κ * η ^ (n - k) ≤
          P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) := by
        linarith only [mul_nonneg hκ.le (pow_nonneg hη0.le (n - k))]
      exact hmv.trans (mul_le_mul_of_nonneg_right (hq.trans hdropQ) (hw_nn k (by omega)))
    have hreac_le :
        linftyNorm ((f ∘ gridSample (M := M) h D.ϕ (P.time n) -
              V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n)) +
            κ • ePhiHat P h D.ϕ ϕHat n +
            κ • ((1 - V (gDiscrete h F (ϕHat n) (R (n - 1)))) • ϕHat n) +
            truncErr2 (M := M) P ε h f D.ϕ n) ≤
          ζ * (∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k - 1) * w k) + v n := by
      set s := V (gDiscrete h F (ϕHat n) (R (n - 1)))
      have ht1 := linftyNorm_add_le
        ((f ∘ gridSample (M := M) h D.ϕ (P.time n) - s • (f ∘ ϕHat n)) +
          κ • ePhiHat P h D.ϕ ϕHat n + κ • ((1 - s) • ϕHat n))
        (truncErr2 (M := M) P ε h f D.ϕ n)
      have ht2 := linftyNorm_add_le
        ((f ∘ gridSample (M := M) h D.ϕ (P.time n) - s • (f ∘ ϕHat n)) +
          κ • ePhiHat P h D.ϕ ϕHat n)
        (κ • ((1 - s) • ϕHat n))
      have ht3 := linftyNorm_add_le
        (f ∘ gridSample (M := M) h D.ϕ (P.time n) - s • (f ∘ ϕHat n))
        (κ • ePhiHat P h D.ϕ ϕHat n)
      have hf_diff :
          linftyNorm (f ∘ gridSample (M := M) h D.ϕ (P.time n) - s • (f ∘ ϕHat n)) ≤
            Kbar * linftyNorm (ePhiHat P h D.ϕ ϕHat n) + Kbar * |s - 1| := by
        let phiN := gridSample (M := M) h D.ϕ (P.time n)
        have hsp :
            f ∘ phiN - s • (f ∘ ϕHat n) = (f ∘ phiN - f ∘ ϕHat n) + (1 - s) • (f ∘ ϕHat n) := by
          ext p
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
          ring
        rw [hsp]
        have ha := linftyNorm_add_le (f ∘ phiN - f ∘ ϕHat n) ((1 - s) • (f ∘ ϕHat n))
        have hb : linftyNorm (f ∘ phiN - f ∘ ϕHat n) ≤
            Kbar * linftyNorm (ePhiHat P h D.ϕ ϕHat n) := by
          rw [ePhiHat_def]
          exact f_grid_diff_linfty_le_err D.f_cont D.f_deriv (fun z hz ↦ (D.f_bounds z hz).2.2)
            (D.gridSample_mbp h (time_mem_Icc_T P hnN hTN)) (hhat_mbp n hn1 hnN)
        have hf_hat : linftyNorm (f ∘ ϕHat n) ≤ Kbar := linftyNorm_le_iff.mpr fun p ↦ by
          have hp := abs_le.mp ((abs_apply_le_linftyNorm (ϕHat n) p).trans (hhat_mbp n hn1 hnN))
          exact (D.f_bounds _ hp).2.1
        have hc : linftyNorm ((1 - s) • (f ∘ ϕHat n)) ≤ Kbar * |s - 1| := by
          rw [linftyNorm_smul, abs_sub_comm 1 s]
          exact (mul_le_mul_of_nonneg_left hf_hat (abs_nonneg _)).trans_eq (by ring)
        exact ha.trans (add_le_add hb hc)
      have hκ_eH : linftyNorm (κ • ePhiHat P h D.ϕ ϕHat n) =
          κ * linftyNorm (ePhiHat P h D.ϕ ϕHat n) := by
        rw [linftyNorm_smul, abs_of_pos hκ]
      have hκ_dV : linftyNorm (κ • ((1 - s) • ϕHat n)) ≤ κ * β * |s - 1| := by
        rw [linftyNorm_smul, linftyNorm_smul, abs_of_pos hκ, abs_sub_comm 1 s]
        have hm : κ * (|s - 1| * linftyNorm (ϕHat n)) ≤ κ * (|s - 1| * β) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hhat_mbp n hn1 hnN) (abs_nonneg _)) hκ.le
        exact hm.trans_eq (by rw [← mul_assoc, mul_right_comm κ |s - 1| β])
      have heH_inf : linftyNorm (ePhiHat P h D.ϕ ϕHat n) ≤
          C_hat1 * (∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - 1 - k) * w k) +
            C_T1 * (tau ^ 2 + h ^ 2) := by
        have hhat := estihat_linfty_bound D.toPredData P hh hLM hTN hκ.le ϕ ϕHat hn1 hnN
          ((isBDF2sESAV1AtStep_def P ε h κ F f V n ϕ ϕHat R).mp hstep).1
          (hphi_mbp (n - 1) (by omega))
        dsimp only at hhat
        have h1κ : 1 ≤ 1 + κ * P.τ n := by linarith only [mul_nonneg hκ.le hτn.le]
        have hfrac : (1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n) ≤ C_hat1 := by
          refine (div_le_self (by positivity) h1κ).trans ?_
          dsimp [C_hat1]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hτ_hat n hn1 hnN)
            (add_nonneg hκ.le hKbar_nn))
        have he_prev_le : linftyNorm (e (n - 1)) ≤
            ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - 1 - k) * w k := by
          rw [eq_sum_recombinedSeq η e (n - 1)]
          have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), show recombinedSeq η e 0 = e_ψ 0 from rfl,
            he_ψ0, smul_zero, zero_add]
          refine (linftyNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [linftyNorm_smul, abs_of_nonneg (pow_nonneg hη0.le _)]
        have hτn_tau : P.τ n ≤ tau := P.le_maxTau hn1 hnN
        have hτn_le1 : P.τ n ≤ 1 := hτ_le1 n hn1 hnN
        have hτ_prod : P.τ n * (P.τ n + h ^ 2) ≤ tau ^ 2 + h ^ 2 := by
          have h1 : P.τ n * P.τ n ≤ tau ^ 2 := by
            nlinarith only [hτn.le, hτn_tau]
          have h2 : P.τ n * h ^ 2 ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hτn_le1 (sq_nonneg h)
          linarith only [h1, h2,
            show P.τ n * (P.τ n + h ^ 2) = P.τ n * P.τ n + P.τ n * h ^ 2 by ring]
        have hm1 : ((1 + (κ + Kbar) * P.τ n) / (1 + κ * P.τ n)) * linftyNorm (e (n - 1)) ≤
            C_hat1 * ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - 1 - k) * w k :=
          mul_le_mul hfrac he_prev_le (linftyNorm_nonneg _) (by positivity)
        have hm2 : C_T1 * P.τ n * (P.τ n + h ^ 2) ≤ C_T1 * (tau ^ 2 + h ^ 2) :=
          (mul_le_mul_of_nonneg_left hτ_prod hC_T1_nn).trans_eq' (by ring)
        exact hhat.trans (add_le_add hm1 hm2)
      have hs_v := hV_linfty n hn1 hnN
      have hcongr_sum :
          ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - 1 - k) * w k =
            ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k - 1) * w k := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [show n - 1 - k = n - k - 1 by omega]
      rw [hcongr_sum] at heH_inf
      have hcomb_1 :
          (Kbar + κ) * linftyNorm (ePhiHat P h D.ϕ ϕHat n) + (Kbar + κ * β) * |s - 1| ≤
            ζ * (∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k - 1) * w k) +
              C_ext * (tau ^ 2 + h ^ 2) := by
        have hm1 := mul_le_mul_of_nonneg_left heH_inf (add_nonneg hKbar_nn hκ.le)
        have hm2 := mul_le_mul_of_nonneg_left hs_v (add_nonneg hKbar_nn (mul_nonneg hκ.le hβ_nn))
        dsimp [ζ, C_ext, C_Vlin] at hm1 hm2 ⊢
        linarith only [hm1, hm2]
      calc linftyNorm ((f ∘ gridSample (M := M) h D.ϕ (P.time n) -
                s • (f ∘ ϕHat n)) +
              κ • ePhiHat P h D.ϕ ϕHat n + κ • ((1 - s) • ϕHat n) +
              truncErr2 (M := M) P ε h f D.ϕ n)
          ≤ linftyNorm ((f ∘ gridSample (M := M) h D.ϕ (P.time n) -
                s • (f ∘ ϕHat n)) +
              κ • ePhiHat P h D.ϕ ϕHat n + κ • ((1 - s) • ϕHat n)) +
              linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) := ht1
        _ ≤ (linftyNorm (f ∘ gridSample (M := M) h D.ϕ (P.time n) -
                s • (f ∘ ϕHat n)) + linftyNorm (κ • ePhiHat P h D.ϕ ϕHat n)) +
              linftyNorm (κ • ((1 - s) • ϕHat n)) +
              linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) :=
            add_le_add (ht2.trans (add_le_add ht3 le_rfl)) le_rfl
        _ ≤ (Kbar * linftyNorm (ePhiHat P h D.ϕ ϕHat n) + Kbar * |s - 1| +
              κ * linftyNorm (ePhiHat P h D.ϕ ϕHat n)) + κ * β * |s - 1| +
              linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) := by
            rw [hκ_eH]; linarith only [hf_diff, hκ_dV]
        _ = ((Kbar + κ) * linftyNorm (ePhiHat P h D.ϕ ϕHat n) + (Kbar + κ * β) * |s - 1|) +
              linftyNorm (truncErr2 (M := M) P ε h f D.ϕ n) := by ring
        _ ≤ ζ * (∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k - 1) * w k) + v n := by
            dsimp [v]; linarith only [hcomb_1]
    have hsum_lin := linftyNorm_add_le
      (∑ k ∈ Finset.Icc 1 (n - 1), recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ e_ψ k)
      ((f ∘ gridSample (M := M) h D.ϕ (P.time n) -
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n)) +
        κ • ePhiHat P h D.ϕ ϕHat n +
        κ • ((1 - V (gDiscrete h F (ϕHat n) (R (n - 1)))) • ϕHat n) +
        truncErr2 (M := M) P ε h f D.ϕ n)
    have htele := recombinedKernel_sum_nablaTau_eq P η hn1 w hw0
    have hstep_le : P.recombinedKernel η n 0 * w n ≤
        (∑ k ∈ Finset.Icc 1 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) * w k) +
          (ζ * (∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k - 1) * w k) + v n) :=
      hdrop.trans (hlow.trans (hsum_lin.trans (add_le_add hQ_sum hreac_le)))
    rw [htele]
    exact (sub_le_sub_right hstep_le _).trans_eq (add_sub_cancel_left _ _)
  have hgron := recombined_discrete_gronwall P hη0.le hη1 hζ_pos hη0.le hη1 hη_lb
    hv_nn hw_nn hineq
  have hw_le : ∀ m, 1 ≤ m → m ≤ N → w m ≤ C_ψ * (tau ^ 2 + h ^ 2) := by
    intro m hm1 hmN
    have hg := hgron m hm1 hmN
    rw [hw0, zero_add] at hg
    have hexp : Real.exp (ζ * P.time m / (1 - η)) ≤ Real.exp (ζ * T / (1 - η)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hζ_pos.le) (sub_pos.mpr hη1).le)
      refine le_trans ?_ hTN
      rw [TemporalPartition.time_def, TemporalPartition.time_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmN) fun k hk _ ↦
        (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
    have hsum_v : ∑ k ∈ Finset.Icc 1 m, v k / P.bdf2Kernel k 0 ≤ C_sum * (tau ^ 2 + h ^ 2) := by
      have hs := thm_ErrPhi_sum_v D P h1N hh hLM hTN hC_ext_nn htau_pos
        (fun n hn1 hnN ↦ P.le_maxTau hn1 hnN) hτ_le1 (fun k _ _ ↦ rfl) hv_nn hm1 hmN
      dsimp only at hs
      exact hs
    exact hg.trans ((mul_le_mul hexp hsum_v (Finset.sum_nonneg fun k hk ↦ div_nonneg
      (hv_nn k (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hmN))
      (P.bdf2Kernel_zero_pos (Finset.mem_Icc.mp hk).1).le) (Real.exp_pos _).le).trans_eq
      (by dsimp [C_ψ]; ring))
  intro n hnN
  rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · rw [show ePhi P h D.ϕ ϕ 0 = e 0 from rfl, he0, linftyNorm_zero]; positivity
  rw [show ePhi P h D.ϕ ϕ n = e n from rfl, eq_sum_recombinedSeq η e n]
  have hIcc : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hzero_term : η ^ (n - 0) • recombinedSeq η e 0 = 0 := by
    change η ^ (n - 0) • e_ψ 0 = 0
    rw [he_ψ0, smul_zero]
  rw [hzero_term, zero_add]
  have hsum_tri :
      linftyNorm (∑ k ∈ Finset.Icc 1 n, η ^ (n - k) • recombinedSeq η e k) ≤
        ∑ k ∈ Finset.Icc 1 n, η ^ (n - k) * w k := by
    refine (linftyNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [linftyNorm_smul, abs_of_nonneg (pow_nonneg hη0.le _)]
  have hsum_bound :
      ∑ k ∈ Finset.Icc 1 n, η ^ (n - k) * w k ≤
        (∑ k ∈ Finset.Icc 1 n, η ^ (n - k)) * (C_ψ * (tau ^ 2 + h ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    exact mul_le_mul_of_nonneg_left (hw_le k hk1 (hkn.trans hnN)) (pow_nonneg hη0.le _)
  have hgeom := sum_geom_Icc_le hη0.le hη1 n
  have hmul_geom := mul_le_mul_of_nonneg_right hgeom
    (mul_nonneg hC_ψ_nn (by positivity : 0 ≤ tau ^ 2 + h ^ 2))
  have hC_le : (1 / (1 - η)) * (C_ψ * (tau ^ 2 + h ^ 2)) ≤ C * (tau ^ 2 + h ^ 2) := by
    have h1 : 1 / (1 - η) * C_ψ ≤ C := by
      dsimp [C]
      have heq : 1 / (1 - η) * C_ψ = C_ψ / (1 - η) := by rw [one_div, mul_comm, div_eq_mul_inv]
      linarith only [heq]
    calc (1 / (1 - η)) * (C_ψ * (tau ^ 2 + h ^ 2))
        = (1 / (1 - η) * C_ψ) * (tau ^ 2 + h ^ 2) := (mul_assoc _ _ _).symm
      _ ≤ C * (tau ^ 2 + h ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ tau ^ 2 + h ^ 2)
  exact hsum_tri.trans (hsum_bound.trans (hmul_geom.trans hC_le))

end Papers.arxiv_2502_04616
