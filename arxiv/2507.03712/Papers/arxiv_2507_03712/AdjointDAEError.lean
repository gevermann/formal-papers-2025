module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.Calculus
public import Papers.arxiv_2507_03712.AdjointDAE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adjoint DAE Error Representations for Index-1 and Hessenberg Index-2 Systems
Adjoint-based a posteriori error representations for cumulative interval and terminal-time
quantities of interest (QoIs) of semi-explicit index-1 and Hessenberg pure index-2
differential-algebraic equations (DAEs), including BDF-1 piecewise-linear specializations, the
Hessenberg oblique projector and its three pairing identities, and a concrete counterexample
resolving the omitted leading inner-product term in the printed statement of Lemma 3.1(1).
## Main declarations
- `Papers.arxiv_2507_03712`:
  - `adjoint_dae_qoiInterval_error_lemma`, `adjoint_dae_qoiInterval_error_bdf1`.
  - `adjoint_dae_index1_qoiInterval_error`, `adjoint_dae_index1_qoiTerminal_error`,
    `adjoint_dae_index1_qoiTerminal_error_bdf1`, `adjoint_dae_index1_qoiTerminal_diff_only`.
  - `adjoint_dae_index2_qoiInterval_error`, `hessenbergProjector`, `hessenbergProjector_def`,
    `hessenbergProjector_apply`, `hessenberg_tech_result_one`, `hessenberg_tech_result_two`,
    `hessenberg_tech_result_three`, `exists_hessenberg_tech_result_one_printed_discrepancy`,
    `not_forall_hessenberg_tech_result_one_printed`.
  - `adjoint_dae_index2_qoiTerminal_error`, `adjoint_dae_index2_qoiTerminal_error_bdf1`,
    `adjoint_dae_index2_qoiTerminal_diff_only`.
## Source correspondence
- `paper_BIT.tex` (`arXiv:2507.03712`):
  - `\label{lem:adj_error}`, `\label{eq:error_dae1_differential}`
    (proof in `\label{sec:app_proofs}`):
    `adjoint_dae_qoiInterval_error_lemma`, `adjoint_dae_qoiInterval_error_bdf1`.
  - `\label{thm:adj_1_qoi_diff_vari_all_time}`, `\label{eq:error_dae1_both_diff_alg}`:
    `adjoint_dae_index1_qoiInterval_error`.
  - `\label{thm:adj1_qoi_terminal_time_diff_algeb_vari}`, and Remark at `paper_BIT.tex:572`:
    `adjoint_dae_index1_qoiTerminal_error`, `adjoint_dae_index1_qoiTerminal_error_bdf1`,
    `adjoint_dae_index1_qoiTerminal_diff_only`.
  - `\label{thm:error_dae_index2_updated}`,
    `\label{eq:error_dae_index2_differential_updated}`: `adjoint_dae_index2_qoiInterval_error`.
  - `\label{eq:def_P}`, `\label{lem:tech_results}` (proof in `\label{sec:app_proofs}`):
    `hessenbergProjector`, `hessenbergProjector_def`, `hessenbergProjector_apply`,
    `hessenberg_tech_result_one`, `hessenberg_tech_result_two`, `hessenberg_tech_result_three`,
    `exists_hessenberg_tech_result_one_printed_discrepancy`,
    `not_forall_hessenberg_tech_result_one_printed`.
  - `\label{thm:adj2_qoi_terminal_time_both_diff_alg_vari}`, and Remark at `paper_BIT.tex:765`:
    `adjoint_dae_index2_qoiTerminal_error`, `adjoint_dae_index2_qoiTerminal_error_bdf1`,
    `adjoint_dae_index2_qoiTerminal_diff_only`.
## Source Notes
- In `\label{lem:tech_results}` item (1) (`paper_BIT.tex:662`), the printed right-hand side omits
  the leading term `(\zeta^y, e^{(y)})` that is derived in Appendix A (`paper_BIT.tex:1781`) and
  used in `\label{thm:adj2_qoi_terminal_time_both_diff_alg_vari}` (`paper_BIT.tex:745`). The
  repaired identity is proved in `hessenberg_tech_result_one`,
  `exists_hessenberg_tech_result_one_printed_discrepancy` exhibits a concrete Hessenberg index-2
  witness on which the omitted term is nonzero, and
  `not_forall_hessenberg_tech_result_one_printed` proves the universal negation of the printed
  formula.
-/

public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology Uniformity

section AdjointDAEError

/-! ### 1. Partition Integrability & Fundamental Adjoint DAE Error Identity -/

private theorem intervalIntegrable_over_nodes {N : ℕ} (nodes : Fin (N + 1) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) :
    IntervalIntegrable g volume (nodes 0) (nodes (Fin.last N)) := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    refine (ih (nodes ∘ Fin.castSucc) fun j ↦ ?_).trans (hg (Fin.last m))
    dsimp only [Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hg j.castSucc

private theorem integral_over_nodes_eq_of_congr_Ioo {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) {g₁ g₂ : ℝ → ℝ}
    (hint₁ : ∀ k : Fin N, IntervalIntegrable g₁ volume (nodes k.castSucc) (nodes k.succ))
    (hint₂ : ∀ k : Fin N, IntervalIntegrable g₂ volume (nodes k.castSucc) (nodes k.succ))
    (hcongr : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), g₁ t = g₂ t) :
    (∫ t in (nodes 0)..(nodes (Fin.last N)), g₁ t) =
      ∫ t in (nodes 0)..(nodes (Fin.last N)), g₂ t := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    let nodes' : Fin (m + 1) → ℝ := nodes ∘ Fin.castSucc
    have hnodes' : ∀ j : Fin m, nodes' j.castSucc ≤ nodes' j.succ := fun j ↦ by
      dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hnodes j.castSucc
    have hint₁' : ∀ j : Fin m, IntervalIntegrable g₁ volume (nodes' j.castSucc) (nodes' j.succ) :=
      fun j ↦ by
        dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hint₁ j.castSucc
    have hint₂' : ∀ j : Fin m, IntervalIntegrable g₂ volume (nodes' j.castSucc) (nodes' j.succ) :=
      fun j ↦ by
        dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hint₂ j.castSucc
    have hcongr' : ∀ j : Fin m, ∀ t ∈ Set.Ioo (nodes' j.castSucc) (nodes' j.succ), g₁ t = g₂ t :=
      fun j t ht ↦ by
        dsimp only [nodes', Function.comp_apply] at ht
        rw [← Fin.succ_castSucc] at ht
        exact hcongr j.castSucc t ht
    have hsp₁ : (∫ t in (nodes 0)..(nodes (Fin.last (m + 1))), g₁ t) =
        (∫ t in (nodes' 0)..(nodes' (Fin.last m)), g₁ t) +
          ∫ t in (nodes (Fin.last m).castSucc)..(nodes (Fin.last (m + 1))), g₁ t := by
      simp only [nodes', Function.comp_apply, Fin.castSucc_zero, ← Fin.succ_last m]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_over_nodes nodes' hint₁') (hint₁ (Fin.last m))).symm
    have hsp₂ : (∫ t in (nodes 0)..(nodes (Fin.last (m + 1))), g₂ t) =
        (∫ t in (nodes' 0)..(nodes' (Fin.last m)), g₂ t) +
          ∫ t in (nodes (Fin.last m).castSucc)..(nodes (Fin.last (m + 1))), g₂ t := by
      simp only [nodes', Function.comp_apply, Fin.castSucc_zero, ← Fin.succ_last m]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_over_nodes nodes' hint₂') (hint₂ (Fin.last m))).symm
    rw [hsp₁, hsp₂, ih hnodes' hint₁' hint₂' hcongr', ← Fin.succ_last m,
      intervalIntegral.integral_congr_Ioo_of_le (hnodes (Fin.last m)) (hcongr (Fin.last m))]

private theorem contDiff_uncurry_at_time {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    (t : ℝ) : ContDiff ℝ 1 (Function.uncurry (fun u v ↦ F u v t)) :=
  hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

private theorem continuous_eval_dae {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ F (y t) (z t) t) (Set.Icc 0 T) :=
  (hF.continuous).comp_continuousOn (hy.prodMk (hz.prodMk continuousOn_id))

private theorem subset_Icc_of_nodes {N : ℕ} {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T) (k : Fin N) :
    Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T := by
  have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
  intro t ht
  exact ⟨(h0 ▸ hmono (Fin.zero_le k.castSucc)).trans ht.1,
    ht.2.trans (hlast ▸ hmono (Fin.le_last k.succ))⟩

private theorem eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_err {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : ℝ → E} {φ' : E} (hzero : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s = 0) (hd : HasDerivAt φ φ' t) :
    φ' = 0 := by
  have hu := uniqueDiffOn_Icc hT t ht
  rw [← hd.hasDerivWithinAt.derivWithin hu, ((hasDerivWithinAt_const t (Set.Icc 0 T) (0 : E)).congr
    (fun s hs ↦ hzero s hs) (hzero t ht)).derivWithin hu]

/-- Fundamental adjoint DAE error representation: for any continuous semi-explicit DAE
trajectory `(y, z)`,
continuous piecewise-differentiable approximation `(Y, Z)`, and continuous piecewise adjoint
solution `(φy, φz)` across `0 = nodes 0 ≤ … ≤ nodes N = T`, the cumulative QoI error decomposes
into initial and terminal boundary pairings plus `φy`- and `φz`-weighted primal residuals. -/
theorem adjoint_dae_qoiInterval_error_lemma {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hψy_int : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy t)) volume 0 T)
    (hψz_int : IntervalIntegrable (fun t ↦ inner ℝ (z t - Z t) (ψz t)) volume 0 T)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) - inner ℝ (φy T) (y T - Y T) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  obtain ⟨hnodes, h0, hlast, hadj_eq⟩ := hadj
  have hsub_Icc : ∀ k : Fin N, Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T :=
    subset_Icc_of_nodes hnodes h0 hlast
  have hf_y_cont : ContinuousOn (fun t ↦ f (y t) (z t) t) (Set.Icc 0 T) :=
    continuous_eval_dae hf hy_cont hz_cont
  have hf_Y_cont : ContinuousOn (fun t ↦ f (Y t) (Z t) t) (Set.Icc 0 T) :=
    continuous_eval_dae hf hY_cont hZ_cont
  have hg_Y_cont : ContinuousOn (fun t ↦ g (Y t) (Z t) t) (Set.Icc 0 T) :=
    continuous_eval_dae hg hY_cont hZ_cont
  have hφy_fy_int : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) volume 0 T :=
    (hφy_cont.inner hf_y_cont).intervalIntegrable_of_Icc hT.le
  have hφy_fY_int : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (Y t) (Z t) t)) volume 0 T :=
    (hφy_cont.inner hf_Y_cont).intervalIntegrable_of_Icc hT.le
  have hφz_gY_int : IntervalIntegrable (fun t ↦ inner ℝ (φz t) (g (Y t) (Z t) t)) volume 0 T :=
    (hφz_cont.inner hg_Y_cont).intervalIntegrable_of_Icc hT.le
  have he_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ (fun s ↦ y s - Y s) t := fun k t ht ↦ by
    have ht0T : t ∈ Set.Ioo (0 : ℝ) T := by
      have hmono := Fin.monotone_iff_le_succ.mpr hnodes
      exact ⟨lt_of_le_of_lt (h0 ▸ hmono (Fin.zero_le k.castSucc)) ht.1,
        lt_of_lt_of_le ht.2 (hlast ▸ hmono (Fin.le_last k.succ))⟩
    exact (hy_diff t ht0T).sub (hY_diff k t ht)
  have hderiv_e : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      deriv (fun s ↦ y s - Y s) t = f (y t) (z t) t - deriv Y t := fun k t ht ↦ by
    have hcc := hsub_Icc k ⟨ht.1.le, ht.2.le⟩
    have hmono := Fin.monotone_iff_le_succ.mpr hnodes
    have ht0T : t ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_le_of_lt (h0 ▸ hmono (Fin.zero_le k.castSucc)) ht.1,
        lt_of_lt_of_le ht.2 (hlast ▸ hmono (Fin.le_last k.succ))⟩
    exact (((hy_diff t ht0T).hasDerivAt.sub (hY_diff k t ht).hasDerivAt).deriv).trans
      (by rw [(hsol t hcc).1])
  have he_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv (fun s ↦ y s - Y s) t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦ by
    have hpiece : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ) := by
      have h1 : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        ((hφy_cont.inner hf_y_cont).mono (hsub_Icc k)).intervalIntegrable_of_Icc (hnodes k)
      simpa only [inner_sub_right] using h1.sub (hY_int k)
    refine hpiece.congr_uIoo ?_
    rw [Set.uIoo_of_le (hnodes k)]
    intro t ht; dsimp only; rw [hderiv_e k t ht]
  have hibp := l2TimeInner_neg_deriv_left_piecewise hnodes
    (by rwa [h0, hlast]) (by rw [h0, hlast]; exact hy_cont.sub hY_cont)
    hφy_diff he_diff hφy_int he_int
  rw [h0, hlast] at hibp
  have hY_int_0T : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume 0 T := by
    rw [← h0, ← hlast]; exact intervalIntegrable_over_nodes nodes hY_int
  have hderiv_e_0T : l2TimeInner 0 T φy (deriv (fun s ↦ y s - Y s)) =
      l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - deriv Y t) := by
    simp_rw [l2TimeInner_def, ← h0, ← hlast]
    refine integral_over_nodes_eq_of_congr_Ioo hnodes he_int (fun k ↦ ?_) fun k t ht ↦ ?_
    · have h1 : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        ((hφy_cont.inner hf_y_cont).mono (hsub_Icc k)).intervalIntegrable_of_Icc (hnodes k)
      simpa only [inner_sub_right] using h1.sub (hY_int k)
    · rw [hderiv_e k t ht]
  have hqoi_split : qoiIntervalError T ψy ψz y Y z Z =
      l2TimeInner 0 T (fun t ↦ -deriv φy t) (fun t ↦ y t - Y t) -
        l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - f (Y t) (Z t) t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
    rw [qoiIntervalError_def, l2TimeInner_def, l2TimeInner_def,
      ← intervalIntegral.integral_add hψy_int hψz_int, ← h0, ← hlast]
    have hsum_int : ∀ k : Fin N,
        IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy t) + inner ℝ (z t - Z t) (ψz t)) volume
          (nodes k.castSucc) (nodes k.succ) := fun k ↦ by
      have hsub_u : Set.uIcc (nodes k.castSucc) (nodes k.succ) ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le (hnodes k)]; exact hsub_Icc k
      exact (hψy_int.mono_set hsub_u).add (hψz_int.mono_set hsub_u)
    have hrhs_int : ∀ k : Fin N,
        IntervalIntegrable
          (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t) -
            inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t) +
            inner ℝ (φz t) (g (Y t) (Z t) t)) volume (nodes k.castSucc) (nodes k.succ) := fun k ↦ by
      have hsub := hsub_Icc k
      have h1 : IntervalIntegrable
          (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        ((hφy_cont.inner (hf_y_cont.sub hf_Y_cont)).mono hsub).intervalIntegrable_of_Icc (hnodes k)
      have h2 : IntervalIntegrable (fun t ↦ inner ℝ (φz t) (g (Y t) (Z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        ((hφz_cont.inner hg_Y_cont).mono hsub).intervalIntegrable_of_Icc (hnodes k)
      exact ((hφy_int k).sub h1).add h2
    rw [integral_over_nodes_eq_of_congr_Ioo hnodes hsum_int hrhs_int (fun k t ht ↦ ?_)]
    · have hφy_all : IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume 0 T := by
        rw [← h0, ← hlast]; exact intervalIntegrable_over_nodes nodes hφy_int
      have hsec_all : IntervalIntegrable
          (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t)) volume 0 T :=
        (hφy_cont.inner (hf_y_cont.sub hf_Y_cont)).intervalIntegrable_of_Icc hT.le
      rw [h0, hlast, intervalIntegral.integral_add (hφy_all.sub hsec_all) hφz_gY_int,
        intervalIntegral.integral_sub hφy_all hsec_all]
      rfl
    · obtain ⟨hode, halg⟩ := hadj_eq k t ht
      have hψy_t : ψy t = -deriv φy t - (secantBarFst f y Y z Z t).adjoint (φy t) -
          (secantBarFst g y Y z Z t).adjoint (φz t) := by
        rw [hode]; abel
      have hψz_t : ψz t = -(secantBarSnd f y Y z Z t).adjoint (φy t) -
          (secantBarSnd g y Y z Z t).adjoint (φz t) :=
        eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left
          (by simpa [add_assoc, add_comm, add_left_comm] using halg))
      have hsec_f := secantBarFst_add_secantBarSnd_apply_sub_of_contDiff
        (contDiff_uncurry_at_time hf t) y Y z Z
      have hsec_g := secantBarFst_add_secantBarSnd_apply_sub_of_contDiff
        (contDiff_uncurry_at_time hg t) y Y z Z
      rw [(hsol t (hsub_Icc k ⟨ht.1.le, ht.2.le⟩)).2, zero_sub] at hsec_g
      rw [real_inner_comm (ψy t) (y t - Y t), real_inner_comm (ψz t) (z t - Z t),
        hψy_t, hψz_t]
      simp only [inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      have hlin_f : inner ℝ (φy t) (secantBarFst f y Y z Z t (y t - Y t)) +
          inner ℝ (φy t) (secantBarSnd f y Y z Z t (z t - Z t)) =
          inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t) := by
        rw [← inner_add_right, hsec_f]
      have hlin_g : inner ℝ (φz t) (secantBarFst g y Y z Z t (y t - Y t)) +
          inner ℝ (φz t) (secantBarSnd g y Y z Z t (z t - Z t)) =
          -inner ℝ (φz t) (g (Y t) (Z t) t) := by
        rw [← inner_add_right, hsec_g, inner_neg_right]
      linarith
  have hcombine : l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - deriv Y t) -
      l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - f (Y t) (Z t) t) =
      l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) := by
    have h1 : IntervalIntegrable
        (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - deriv Y t)) volume 0 T := by
      simpa only [inner_sub_right] using hφy_fy_int.sub hY_int_0T
    have h2 : IntervalIntegrable
        (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t)) volume 0 T := by
      simpa only [inner_sub_right] using hφy_fy_int.sub hφy_fY_int
    rw [← l2TimeInner_sub_right h1 h2]
    congr 1; ext t; abel
  rw [hqoi_split, hibp, hderiv_e_0T]; linarith

/-- BDF-1 specialization of `adjoint_dae_qoiInterval_error_lemma` for piecewise-linear
interpolants `Y = bdf1Interp T YNodes` and `Z = bdf1Interp T ZNodes` (`0 < T`, `0 < N`):
continuous differentiability of `φy` and `y` discharges all auxiliary interval-integrability
obligations automatically. -/
theorem adjoint_dae_qoiInterval_error_bdf1 {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContDiff ℝ 1 y) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hψy_int : IntervalIntegrable
      (fun t ↦ inner ℝ (y t - bdf1Interp T YNodes t) (ψy t)) volume 0 T)
    (hψz_int : IntervalIntegrable
      (fun t ↦ inner ℝ (z t - bdf1Interp T ZNodes t) (ψz t)) volume 0 T)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T (fun k : Fin (N + 1) ↦ uniformNode 0 T N k)
      y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) ψy ψz φy φz) :
    qoiIntervalError T ψy ψz y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) =
      inner ℝ (φy 0) (y 0 - bdf1Interp T YNodes 0) -
        inner ℝ (φy T) (y T - bdf1Interp T YNodes T) +
        l2TimeInner 0 T φy (fun t ↦ f (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t -
          deriv (bdf1Interp T YNodes) t) +
        l2TimeInner 0 T φz (fun t ↦ g (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t) := by
  let nodes : Fin (N + 1) → ℝ := fun k ↦ uniformNode 0 T N k
  have hmono : StrictMono nodes := strictMono_uniformNode hT hN
  have hY_cont : Continuous (bdf1Interp T YNodes) := continuous_bdf1Interp hT hN YNodes
  have hZ_cont : Continuous (bdf1Interp T ZNodes) := continuous_bdf1Interp hT hN ZNodes
  refine adjoint_dae_qoiInterval_error_lemma hT nodes hf hg
    hy.continuous.continuousOn hz_cont hY_cont.continuousOn hZ_cont.continuousOn
    hφy.continuous.continuousOn hφz_cont
    (fun t _ ↦ hy.differentiable one_ne_zero t)
    (fun k t ht ↦ (hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).differentiableAt)
    (fun _ t _ ↦ hφy.differentiable one_ne_zero t)
    hψy_int hψz_int
    (fun k ↦ ((hφy.continuous_deriv_one.neg).inner (hy.continuous.sub hY_cont)).intervalIntegrable
      (nodes k.castSucc) (nodes k.succ))
    (fun k ↦ ?_) hsol hadj
  let slope : EuclideanSpace ℝ (Fin n) :=
    (T / (N : ℝ))⁻¹ • (YNodes k.succ - YNodes k.castSucc)
  refine ((hφy.continuous.inner (continuous_const (y := slope))).intervalIntegrable
      (nodes k.castSucc) (nodes k.succ)).congr_uIoo ?_
  rw [Set.uIoo_of_le (hmono k.castSucc_lt_succ).le]
  intro t ht; dsimp only [slope]
  rw [(hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).deriv]

/-! ### 2. Error Representations for Semi-Explicit Index-1 DAEs -/

/-- Interval-QoI error representation for semi-explicit index-1 DAEs: setting
`\phi^{(y)}(T) = 0` eliminates the terminal state error term `(y(T) - Y(T))`. -/
theorem adjoint_dae_index1_qoiInterval_error {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hψy_int : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy t)) volume 0 T)
    (hψz_int : IntervalIntegrable (fun t ↦ inner ℝ (z t - Z t) (ψz t)) volume 0 T)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz)
    (hφyT : φy T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  rw [adjoint_dae_qoiInterval_error_lemma hT nodes hf hg hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont hy_diff hY_diff hφy_diff hψy_int hψz_int hφy_int hY_int hsol hadj,
    hφyT, inner_zero_left, sub_zero]

/-- Terminal-time QoI error representation for semi-explicit index-1 DAEs: with zero interval
forcing `\psi^y = 0`,
`\psi^z = 0`, invertible `\bar{g}_z(T)`, `g(Y(T), Z(T), T) = 0`, and
`\phi^{(y)}(T) = \zeta^y - \bar{g}_y(T)^T (\bar{g}_z(T)^T)^{-1} \zeta^z`, the terminal pairing
`(\phi^{(y)}(T), e^{(y)}(T))` equals `qoiTerminalError T ζy ζz y Y z Z`. -/
theorem adjoint_dae_index1_qoiTerminal_error {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit (secantBarSnd g y Y z Z T)) (hgYT : g (Y T) (Z T) T = 0)
    (hφyT : φy T = ζy -
      (secantBarFst g y Y z Z T).adjoint (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz)) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  have hlem := adjoint_dae_qoiInterval_error_lemma hT nodes hf hg hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont hy_diff hY_diff hφy_diff
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hφy_int hY_int hsol hadj
  have hqoi0 : qoiIntervalError T (fun _ ↦ 0) (fun _ ↦ 0) y Y z Z = 0 := by simp
  have hsec := secantBarFst_add_secantBarSnd_apply_sub_of_contDiff
    (contDiff_uncurry_at_time hg T) y Y z Z
  rw [(hsol T ⟨hT.le, le_rfl⟩).2, hgYT, sub_self] at hsec
  have hgy_e : secantBarFst g y Y z Z T (y T - Y T) = -secantBarSnd g y Y z Z T (z T - Z T) :=
    eq_neg_of_add_eq_zero_left hsec
  have hu_adj : IsUnit ((secantBarSnd g y Y z Z T).adjoint) := (isUnit_adjoint_iff _).mpr hunitT
  have hcancel : (secantBarSnd g y Y z Z T).adjoint
      (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz) = ζz :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu_adj) ζz
  have hterm : inner ℝ (φy T) (y T - Y T) = qoiTerminalError T ζy ζz y Y z Z := by
    rw [hφyT, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hgy_e, inner_neg_right,
      sub_neg_eq_add, ← ContinuousLinearMap.adjoint_inner_left, hcancel,
      ← real_inner_comm ζy (y T - Y T), ← real_inner_comm ζz (z T - Z T), ← qoiTerminalError_def]
  rw [hqoi0, hterm] at hlem
  linarith

/-- BDF-1 specialization of `adjoint_dae_index1_qoiTerminal_error`: `IsBDF1Chain` automatically
supplies the terminal constraint `g(Y(T), Z(T), T) = 0`. -/
theorem adjoint_dae_index1_qoiTerminal_error_bdf1 {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy : ContDiff ℝ 1 y) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hchain : IsBDF1Chain f g T YNodes ZNodes)
    (hadj : IsPiecewiseAdjointDAESol f g T (fun k : Fin (N + 1) ↦ uniformNode 0 T N k)
      y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit (secantBarSnd g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T))
    (hφyT : φy T = ζy -
      (secantBarFst g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint
        (Ring.inverse
          ((secantBarSnd g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint) ζz)) :
    qoiTerminalError T ζy ζz y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) =
      inner ℝ (φy 0) (y 0 - bdf1Interp T YNodes 0) +
        l2TimeInner 0 T φy (fun t ↦ f (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t -
          deriv (bdf1Interp T YNodes) t) +
        l2TimeInner 0 T φz (fun t ↦ g (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t) := by
  have hlem := adjoint_dae_qoiInterval_error_bdf1 hT hN hf hg YNodes ZNodes hy hz_cont hφy hφz_cont
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hsol hadj
  have hqoi0 : qoiIntervalError T (fun _ ↦ 0) (fun _ ↦ 0) y (bdf1Interp T YNodes) z
      (bdf1Interp T ZNodes) = 0 := by simp
  have hsec := secantBarFst_add_secantBarSnd_apply_sub_of_contDiff
    (contDiff_uncurry_at_time hg T) y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes)
  rw [(hsol T ⟨hT.le, le_rfl⟩).2, hchain.terminal_constraint_eq_zero hT hN, sub_self] at hsec
  have hgy_e : secantBarFst g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T
      (y T - bdf1Interp T YNodes T) =
      -secantBarSnd g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T
        (z T - bdf1Interp T ZNodes T) :=
    eq_neg_of_add_eq_zero_left hsec
  have hu_adj : IsUnit
      ((secantBarSnd g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint) :=
    (isUnit_adjoint_iff _).mpr hunitT
  have hcancel : (secantBarSnd g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint
      (Ring.inverse
        ((secantBarSnd g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint) ζz) = ζz :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu_adj) ζz
  have hterm : inner ℝ (φy T) (y T - bdf1Interp T YNodes T) =
      qoiTerminalError T ζy ζz y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) := by
    rw [hφyT, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hgy_e, inner_neg_right,
      sub_neg_eq_add, ← ContinuousLinearMap.adjoint_inner_left, hcancel,
      ← real_inner_comm ζy (y T - bdf1Interp T YNodes T),
      ← real_inner_comm ζz (z T - bdf1Interp T ZNodes T), ← qoiTerminalError_def]
  rw [hqoi0, hterm] at hlem
  linarith

/-- Differential-only terminal-time QoI specialization for semi-explicit index-1 DAEs
(Remark at `paper_BIT.tex:572`): when `\zeta^z = 0` and `\phi^{(y)}(T) = \zeta^y`, the terminal
error `(y(T) - Y(T), \zeta^y)` satisfies the same representation without requiring
`g(Y(T), Z(T), T) = 0`. -/
theorem adjoint_dae_index1_qoiTerminal_diff_only {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hφyT : φy T = ζy) :
    qoiTerminalError T ζy 0 y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  have hlem := adjoint_dae_qoiInterval_error_lemma hT nodes hf hg hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont hy_diff hY_diff hφy_diff
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hφy_int hY_int hsol hadj
  have hqoi0 : qoiIntervalError T (fun _ ↦ 0) (fun _ ↦ 0) y Y z Z = 0 := by simp
  rw [hqoi0, hφyT, ← real_inner_comm ζy (y T - Y T),
    ← qoiTerminalError_zero_ζz T ζy y Y z Z] at hlem
  linarith

/-! ### 3. Hessenberg Index-2 Interval Error, Oblique Projector & Technical Lemmas -/

/-- Interval-QoI error representation for Hessenberg pure index-2 DAEs: when `g(Y(T), T) = 0` and
`\phi^{(y)}(T) = -\bar{g}_y(T)^T (\bar{f}_z(T)^T \bar{g}_y(T)^T)^{-1} \psi^z(T)`, the boundary
pairing `(\phi^{(y)}(T), y(T) - Y(T))` vanishes identically. -/
theorem adjoint_dae_index2_qoiInterval_error {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hψy_int : IntervalIntegrable (fun t ↦ inner ℝ (y t - Y t) (ψy t)) volume 0 T)
    (hψz_int : IntervalIntegrable (fun t ↦ inner ℝ (z t - Z t) (ψz t)) volume 0 T)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z ψy ψz φy φz)
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = -(secantBarHessenberg g y Y T).adjoint
      (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
        ((secantBarHessenberg g y Y T).adjoint)) (ψz T))) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) t) := by
  have hg_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hlem := adjoint_dae_qoiInterval_error_lemma hT nodes hf hg_cd hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont hy_diff hY_diff hφy_diff hψy_int hψz_int hφy_int hY_int
    ((isHessenbergDAESol_iff_isSemiExplicitDAESol f g T y z).mp hsol) hadj
  have hgT : ContDiff ℝ 1 (fun u ↦ g u T) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hsec := secantBarHessenberg_apply_sub_of_contDiff hgT y Y
  rw [(hsol T ⟨hT.le, le_rfl⟩).2, hgYT, sub_self] at hsec
  have hterm : inner ℝ (φy T) (y T - Y T) = 0 := by
    rw [hφyT, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hsec, inner_zero_right,
      neg_zero]
  rw [hterm, sub_zero] at hlem
  exact hlem

section HessenbergProjectorDef
variable {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
  (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)

/-- Hessenberg oblique projector
`P(t) = I - \bar{f}_z(t) (\bar{g}_y(t) \bar{f}_z(t))^{-1} \bar{g}_y(t)`
projecting onto `\ker \bar{g}_y(t)` along `\mathrm{ran}\, \bar{f}_z(t)`. -/
@[expose] noncomputable def hessenbergProjector :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  obliqueProjector (secantBarHessenberg g y Y t) (secantBarSnd f y Y z Z t)

/-- Definitional formula for `hessenbergProjector`. -/
theorem hessenbergProjector_def :
    hessenbergProjector f g y Y z Z t =
      obliqueProjector (secantBarHessenberg g y Y t) (secantBarSnd f y Y z Z t) := rfl

@[simp, grind =] theorem hessenbergProjector_apply (v : EuclideanSpace ℝ (Fin n)) :
    hessenbergProjector f g y Y z Z t v =
      v - secantBarSnd f y Y z Z t
        (Ring.inverse ((secantBarHessenberg g y Y t).comp (secantBarSnd f y Y z Z t))
          (secantBarHessenberg g y Y t v)) := rfl

end HessenbergProjectorDef

/-- Technical identity (1) of `\label{lem:tech_results}` (`paper_BIT.tex:662`, Appendix A
`paper_BIT.tex:1781`): `(P^T \zeta^y, e^{(y)}) =`
`(\zeta^y, e^{(y)}) + ((\bar{f}_z^T \bar{g}_y^T)^{-1} \bar{f}_z^T \zeta^y, g(Y))`. -/
theorem hessenberg_tech_result_one {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHessenbergDAESol f g T y z) (ζy : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((hessenbergProjector f g y Y z Z t).adjoint ζy) (y t - Y t) =
      inner ℝ ζy (y t - Y t) +
        inner ℝ (Ring.inverse (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint))
          ((secantBarSnd f y Y z Z t).adjoint ζy)) (g (Y t) t) := by
  have hgt : ContDiff ℝ 1 (fun u ↦ g u t) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hsec := secantBarHessenberg_apply_sub_of_contDiff hgt y Y
  rw [(hsol t ht).2, zero_sub] at hsec
  rw [hessenbergProjector_def, inner_adjoint_obliqueProjector_apply, hsec, inner_neg_right,
    sub_neg_eq_add]

/-- Concrete Hessenberg index-2 witness on `n = 2, m = 1, T = 1` with `f(y, z, t) = (z_0, 0)` and
`g(y, t) = y_0` demonstrating that the printed statement of `\label{lem:tech_results}` item (1)
(`paper_BIT.tex:662`) omits the nonzero term `(\zeta^y, e^{(y)}) = 1`. -/
theorem exists_hessenberg_tech_result_one_printed_discrepancy :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y Y : ℝ → EuclideanSpace ℝ (Fin 2)) (z Z : ℝ → EuclideanSpace ℝ (Fin 1))
      (ζy : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (Function.uncurry g) ∧
      IsHessenbergDAESol f g 1 y z ∧
      IsUnit ((hessenbergFDerivY g (y 1) 1).comp (daeFDerivZ f (y 1) (z 1) 1)) ∧
      inner ℝ ((hessenbergProjector f g y Y z Z 1).adjoint ζy) (y 1 - Y 1) ≠
        inner ℝ (Ring.inverse (((secantBarSnd f y Y z Z 1).adjoint).comp
          ((secantBarHessenberg g y Y 1).adjoint))
          ((secantBarSnd f y Y z Z 1).adjoint ζy)) (g (Y 1) 1) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ z _ ↦ (z 0) • e0
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun y _ ↦ (y 0) • u0
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e1
  let Y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ζy : EuclideanSpace ℝ (Fin 2) := e1
  let π0_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π0_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      f p.1 p.2.1 p.2.2) :=
    (π0_1.contDiff.comp (contDiff_fst.comp contDiff_snd)).smul contDiff_const
  have hg_cd : ContDiff ℝ 2 (Function.uncurry g) :=
    (π0_2.contDiff.comp contDiff_fst).smul contDiff_const
  have hsol : IsHessenbergDAESol f g 1 y z := fun t _ ↦ by
    constructor
    · simp [y, z, f, deriv_const']
    · ext i; fin_cases i; simp [g, y, e1]
  have hfz : ∀ t : ℝ, daeFDerivZ f (y t) (z t) t = π0_1.smulRight e0 := fun t ↦ by
    rw [daeFDerivZ_def]; exact (π0_1.smulRight e0).hasFDerivAt.fderiv
  have hgy : ∀ t : ℝ, hessenbergFDerivY g (y t) t = π0_2.smulRight u0 := fun t ↦ by
    rw [hessenbergFDerivY_def]; exact (π0_2.smulRight u0).hasFDerivAt.fderiv
  have hcomp : (hessenbergFDerivY g (y 1) 1).comp (daeFDerivZ f (y 1) (z 1) 1) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [hgy 1, hfz 1]; ext w i; fin_cases i; simp [π0_1, π0_2, e0, u0]
  have hunit : IsUnit ((hessenbergFDerivY g (y 1) 1).comp (daeFDerivZ f (y 1) (z 1) 1)) :=
    hcomp ▸ isUnit_one
  refine ⟨f, g, y, Y, z, Z, ζy, hf_cd, hg_cd, hsol, hunit, ?_⟩
  rw [hessenberg_tech_result_one ⟨zero_le_one, le_rfl⟩ (hg_cd.of_le (by norm_num)) hsol ζy]
  have hgY : g (Y 1) 1 = 0 := by ext i; fin_cases i; simp [g, Y]
  have hinner : inner ℝ ζy (y 1 - Y 1) = 1 := by simp [ζy, y, Y, e1]
  rw [hgY, inner_zero_right, hinner, add_zero]
  exact one_ne_zero

/-- Universal negation of the printed statement of `\label{lem:tech_results}` item (1)
(`paper_BIT.tex:662`), which omits `(\zeta^y, e^{(y)})`. -/
theorem not_forall_hessenberg_tech_result_one_printed :
    ¬ (∀ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
        (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1))
        (y Y : ℝ → EuclideanSpace ℝ (Fin 2)) (z Z : ℝ → EuclideanSpace ℝ (Fin 1))
        (ζy : EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          f p.1 p.2.1 p.2.2) →
        ContDiff ℝ 2 (Function.uncurry g) →
        IsHessenbergDAESol f g 1 y z →
        IsUnit ((hessenbergFDerivY g (y 1) 1).comp (daeFDerivZ f (y 1) (z 1) 1)) →
        inner ℝ ((hessenbergProjector f g y Y z Z 1).adjoint ζy) (y 1 - Y 1) =
          inner ℝ (Ring.inverse (((secantBarSnd f y Y z Z 1).adjoint).comp
            ((secantBarHessenberg g y Y 1).adjoint))
            ((secantBarSnd f y Y z Z 1).adjoint ζy)) (g (Y 1) 1)) := by
  intro hforall
  obtain ⟨f, g, y, Y, z, Z, ζy, hf, hg, hsol, hunit, hne⟩ :=
    exists_hessenberg_tech_result_one_printed_discrepancy
  exact hne (hforall f g y Y z Z ζy hf hg hsol hunit)

/-- Technical identity (2) of `\label{lem:tech_results}` (`paper_BIT.tex:663–665`, Appendix A
`paper_BIT.tex:1784–1797`): pairing
`-P^T \bar{f}_y^T \bar{g}_y^T (\bar{f}_z^T \bar{g}_y^T)^{-1} \zeta^z` against `e^{(y)}(t)`
when `\bar{g}_y(t) \bar{f}_z(t)` is invertible. -/
theorem hessenberg_tech_result_two {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : IsUnit ((secantBarHessenberg g y Y t).comp (secantBarSnd f y Y z Z t)))
    (ζz : EuclideanSpace ℝ (Fin m)) :
    let M := ((secantBarSnd f y Y z Z t).adjoint).comp ((secantBarHessenberg g y Y t).adjoint)
    let v := (secantBarHessenberg g y Y t).adjoint (Ring.inverse M ζz)
    inner ℝ (-(hessenbergProjector f g y Y z Z t).adjoint
      ((secantBarFst f y Y z Z t).adjoint v)) (y t - Y t) =
      -inner ℝ v (f (y t) (z t) t) + inner ℝ v (f (Y t) (Z t) t) +
        inner ℝ ζz (z t - Z t) -
        inner ℝ (Ring.inverse M ((secantBarSnd f y Y z Z t).adjoint
          ((secantBarFst f y Y z Z t).adjoint v))) (g (Y t) t) := by
  intro M v
  have hgt : ContDiff ℝ 1 (fun u ↦ g u t) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hsec_g := secantBarHessenberg_apply_sub_of_contDiff hgt y Y
  rw [(hsol t ht).2, zero_sub] at hsec_g
  have hsec_f := secantBarFst_add_secantBarSnd_apply_sub_of_contDiff
    (contDiff_uncurry_at_time hf t) y Y z Z
  have hfy_e : secantBarFst f y Y z Z t (y t - Y t) =
      f (y t) (z t) t - f (Y t) (Z t) t - secantBarSnd f y Y z Z t (z t - Z t) :=
    eq_sub_of_add_eq hsec_f
  have hu_adj : IsUnit M := by
    dsimp only [M]; rw [← ContinuousLinearMap.adjoint_comp, isUnit_adjoint_iff]; exact hunit
  have hcancel : (secantBarSnd f y Y z Z t).adjoint v = ζz := by
    change M (Ring.inverse M ζz) = ζz
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel M hu_adj) ζz
  rw [inner_neg_left, hessenbergProjector_def, inner_adjoint_obliqueProjector_apply,
    ContinuousLinearMap.adjoint_inner_left, hfy_e, inner_sub_right, inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_left, hcancel, hsec_g, inner_neg_right, sub_neg_eq_add]
  ring

/-- Technical identity (3) of `\label{lem:tech_results}` (`paper_BIT.tex:666–669`, Appendix A
`paper_BIT.tex:1799–1807`): differentiating `\bar{g}_y(t) e^{(y)}(t) = -g(Y(t), t)` on `[0, T]`
rewrites `((\mathrm{d}\bar{g}_y^T/\mathrm{d}t)(\bar{f}_z^T\bar{g}_y^T)^{-1}\zeta^z, e^{(y)})`. -/
theorem hessenberg_tech_result_three {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : DifferentiableAt ℝ y t) (hY_diff : DifferentiableAt ℝ Y t)
    (hgy_diff : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y Y s) t)
    (hsol : IsHessenbergDAESol f g T y z) (ζz : EuclideanSpace ℝ (Fin m)) :
    let M := ((secantBarSnd f y Y z Z t).adjoint).comp ((secantBarHessenberg g y Y t).adjoint)
    inner ℝ (deriv (fun s ↦ (secantBarHessenberg g y Y s).adjoint) t (Ring.inverse M ζz))
      (y t - Y t) =
      -inner ℝ (Ring.inverse M ζz) (deriv (fun s ↦ g (Y s) s) t) -
        inner ℝ ((secantBarHessenberg g y Y t).adjoint (Ring.inverse M ζz)) (f (y t) (z t) t) +
        inner ℝ ((secantBarHessenberg g y Y t).adjoint (Ring.inverse M ζz)) (deriv Y t) := by
  intro M
  let adjCLM := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin m))).toContinuousLinearEquiv.toContinuousLinearMap
  have hadj_deriv : deriv (fun s ↦ (secantBarHessenberg g y Y s).adjoint) t =
      (deriv (fun s ↦ secantBarHessenberg g y Y s) t).adjoint :=
    (adjCLM.hasFDerivAt.comp_hasDerivAt t hgy_diff.hasDerivAt).deriv
  have hprod : HasDerivAt (fun s ↦ secantBarHessenberg g y Y s (y s - Y s))
      (deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) +
        secantBarHessenberg g y Y t (deriv y t - deriv Y t)) t := by
    simpa [add_comm] using
      (hgy_diff.hasFDerivAt.clm_apply (hy_diff.hasFDerivAt.sub hY_diff.hasFDerivAt)).hasDerivAt
  have hgY_deriv : HasDerivAt (fun s ↦ g (Y s) s)
      (hessenbergFDerivY g (Y t) t (deriv Y t) + hessenbergFDerivT g (Y t) t) t :=
    hasDerivAt_comp_hessenberg hg hY_diff.hasDerivAt
  have heq_Icc : ∀ s ∈ Set.Icc (0 : ℝ) T,
      g (Y s) s + secantBarHessenberg g y Y s (y s - Y s) = 0 := fun s hs ↦ by
    have hgs : ContDiff ℝ 1 (fun u ↦ g u s) := hg.comp (contDiff_id.prodMk contDiff_const)
    have hsec := secantBarHessenberg_apply_sub_of_contDiff hgs y Y
    rw [(hsol s hs).2, zero_sub] at hsec
    rw [hsec]; abel
  have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_err hT ht heq_Icc (hgY_deriv.add hprod)
  rw [← hgY_deriv.deriv, (hsol t ht).1] at hzero
  have hdgy_e : deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) =
      -deriv (fun s ↦ g (Y s) s) t - secantBarHessenberg g y Y t (f (y t) (z t) t) +
        secantBarHessenberg g y Y t (deriv Y t) := by
    have hlin : secantBarHessenberg g y Y t (f (y t) (z t) t - deriv Y t) =
        secantBarHessenberg g y Y t (f (y t) (z t) t) -
          secantBarHessenberg g y Y t (deriv Y t) :=
      map_sub _ _ _
    rw [hlin] at hzero
    calc deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t)
        = (deriv (fun s ↦ g (Y s) s) t +
            (deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) +
              (secantBarHessenberg g y Y t (f (y t) (z t) t) -
                secantBarHessenberg g y Y t (deriv Y t)))) -
            deriv (fun s ↦ g (Y s) s) t -
            secantBarHessenberg g y Y t (f (y t) (z t) t) +
            secantBarHessenberg g y Y t (deriv Y t) := by abel
      _ = _ := by rw [hzero]; abel
  rw [hadj_deriv, ContinuousLinearMap.adjoint_inner_left, hdgy_e, inner_add_right,
    inner_sub_right, inner_neg_right,
    ← ContinuousLinearMap.adjoint_inner_left (secantBarHessenberg g y Y t),
    ← ContinuousLinearMap.adjoint_inner_left (secantBarHessenberg g y Y t)]

/-! ### 4. Terminal-Time Error Representations for Hessenberg Index-2 DAEs -/

/-- Terminal-time QoI error representation for Hessenberg pure index-2 DAEs: combines the
Hessenberg oblique projector
`P(T)^T` and the three pairing identities of `lem:tech_results` at `t = T`. -/
theorem adjoint_dae_index2_qoiTerminal_error {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hY_diffT : DifferentiableAt ℝ Y T)
    (hgy_diffT : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y Y s) T)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit ((secantBarHessenberg g y Y T).comp (secantBarSnd f y Y z Z T)))
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = (hessenbergProjector f g y Y z Z T).adjoint
      (ζy -
        (secantBarFst f y Y z Z T).adjoint ((secantBarHessenberg g y Y T).adjoint
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz)) -
        deriv (fun t ↦ (secantBarHessenberg g y Y t).adjoint) T
          (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
            ((secantBarHessenberg g y Y T).adjoint)) ζz))) :
    let M := ((secantBarSnd f y Y z Z T).adjoint).comp ((secantBarHessenberg g y Y T).adjoint)
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) t) -
        inner ℝ ((secantBarHessenberg g y Y T).adjoint (Ring.inverse M ζz))
          (f (Y T) (Z T) T - deriv Y T) -
        inner ℝ (Ring.inverse M ζz) (deriv (fun s ↦ g (Y s) s) T) := by
  intro M
  have hg_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hlem := adjoint_dae_qoiInterval_error_lemma hT nodes hf hg_cd hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont (fun t ht ↦ hy_diff t ⟨ht.1.le, ht.2.le⟩) hY_diff hφy_diff
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hφy_int hY_int ((isHessenbergDAESol_iff_isSemiExplicitDAESol f g T y z).mp hsol) hadj
  have hqoi0 : qoiIntervalError T (fun _ ↦ 0) (fun _ ↦ 0) y Y z Z = 0 := by simp
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have h1 := hessenberg_tech_result_one (Y := Y) (Z := Z) hT_mem hg hsol ζy
  rw [hgYT, inner_zero_right, add_zero] at h1
  have h2 := hessenberg_tech_result_two hT_mem hf hg hsol hunitT ζz
  dsimp only at h2
  rw [hgYT, inner_zero_right, sub_zero] at h2
  have h3 := hessenberg_tech_result_three (Z := Z) hT hT_mem hg
    (hy_diff T hT_mem) hY_diffT hgy_diffT hsol ζz
  dsimp only at h3
  have hgT : ContDiff ℝ 1 (fun u ↦ g u T) := hg.comp (contDiff_id.prodMk contDiff_const)
  have hsec := secantBarHessenberg_apply_sub_of_contDiff hgT y Y
  rw [(hsol T hT_mem).2, hgYT, sub_self] at hsec
  let w3 := deriv (fun t ↦ (secantBarHessenberg g y Y t).adjoint) T (Ring.inverse M ζz)
  have hP_w3 : inner ℝ ((hessenbergProjector f g y Y z Z T).adjoint w3) (y T - Y T) =
      inner ℝ w3 (y T - Y T) := by
    rw [hessenbergProjector_def, inner_adjoint_obliqueProjector_apply, hsec, inner_zero_right,
      sub_zero]
  let v := (secantBarHessenberg g y Y T).adjoint (Ring.inverse M ζz)
  have hdecomp : inner ℝ (φy T) (y T - Y T) =
      inner ℝ ((hessenbergProjector f g y Y z Z T).adjoint ζy) (y T - Y T) +
        inner ℝ (-(hessenbergProjector f g y Y z Z T).adjoint
          ((secantBarFst f y Y z Z T).adjoint v)) (y T - Y T) -
        inner ℝ ((hessenbergProjector f g y Y z Z T).adjoint w3) (y T - Y T) := by
    rw [hφyT, map_sub, map_sub, inner_sub_left, inner_sub_left, inner_neg_left]
    ring
  rw [hdecomp, h1, h2, hP_w3, h3, ← real_inner_comm ζy (y T - Y T),
    ← real_inner_comm ζz (z T - Z T), hqoi0] at hlem
  have hsub_f : inner ℝ v (f (Y T) (Z T) T - deriv Y T) =
      inner ℝ v (f (Y T) (Z T) T) - inner ℝ v (deriv Y T) :=
    inner_sub_right _ _ _
  change _ = _ + _ + _ - inner ℝ v (f (Y T) (Z T) T - deriv Y T) -
    inner ℝ (Ring.inverse M ζz) (deriv (fun s ↦ g (Y s) s) T)
  rw [qoiTerminalError_def, hsub_f]
  linarith

/-- BDF-1 specialization of `adjoint_dae_index2_qoiTerminal_error`: `IsBDF1HessenbergChain`
discharges `g(Y(T), T) = 0` and `differentiableAt_bdf1Interp_terminal` supplies differentiability
of `bdf1Interp T YNodes` at `t = T` (`0 < T`, `0 < N`). -/
theorem adjoint_dae_index2_qoiTerminal_error_bdf1 {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy : ContDiff ℝ 1 y) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hgy_diffT : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y (bdf1Interp T YNodes) s) T)
    (hsol : IsHessenbergDAESol f g T y z)
    (hchain : IsBDF1HessenbergChain f g T YNodes ZNodes)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T
      (fun k : Fin (N + 1) ↦ uniformNode 0 T N k)
      y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit ((secantBarHessenberg g y (bdf1Interp T YNodes) T).comp
      (secantBarSnd f y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T)))
    (hφyT : φy T =
      (hessenbergProjector f g y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint
        (ζy -
          (secantBarFst f y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint
            ((secantBarHessenberg g y (bdf1Interp T YNodes) T).adjoint
              (Ring.inverse
                (((secantBarSnd f y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint).comp
                  ((secantBarHessenberg g y (bdf1Interp T YNodes) T).adjoint)) ζz)) -
          deriv (fun t ↦ (secantBarHessenberg g y (bdf1Interp T YNodes) t).adjoint) T
            (Ring.inverse
              (((secantBarSnd f y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint).comp
                ((secantBarHessenberg g y (bdf1Interp T YNodes) T).adjoint)) ζz))) :
    let M := ((secantBarSnd f y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) T).adjoint).comp
      ((secantBarHessenberg g y (bdf1Interp T YNodes) T).adjoint)
    qoiTerminalError T ζy ζz y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) =
      inner ℝ (φy 0) (y 0 - bdf1Interp T YNodes 0) +
        l2TimeInner 0 T φy (fun t ↦ f (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t -
          deriv (bdf1Interp T YNodes) t) +
        l2TimeInner 0 T φz (fun t ↦ g (bdf1Interp T YNodes t) t) -
        inner ℝ ((secantBarHessenberg g y (bdf1Interp T YNodes) T).adjoint (Ring.inverse M ζz))
          (f (bdf1Interp T YNodes T) (bdf1Interp T ZNodes T) T -
            deriv (bdf1Interp T YNodes) T) -
        inner ℝ (Ring.inverse M ζz) (deriv (fun s ↦ g (bdf1Interp T YNodes s) s) T) := by
  let nodes : Fin (N + 1) → ℝ := fun k ↦ uniformNode 0 T N k
  have hmono : StrictMono nodes := strictMono_uniformNode hT hN
  have hY_cont : Continuous (bdf1Interp T YNodes) := continuous_bdf1Interp hT hN YNodes
  have hZ_cont : Continuous (bdf1Interp T ZNodes) := continuous_bdf1Interp hT hN ZNodes
  refine adjoint_dae_index2_qoiTerminal_error hT nodes hf hg ζy ζz hy.continuous.continuousOn
    hz_cont hY_cont.continuousOn hZ_cont.continuousOn hφy.continuous.continuousOn hφz_cont
    (fun t _ ↦ hy.differentiable one_ne_zero t)
    (fun k t ht ↦ (hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).differentiableAt)
    (differentiableAt_bdf1Interp_terminal hT hN YNodes) hgy_diffT
    (fun _ t _ ↦ hφy.differentiable one_ne_zero t)
    (fun k ↦ ((hφy.continuous_deriv_one.neg).inner (hy.continuous.sub hY_cont)).intervalIntegrable
      (nodes k.castSucc) (nodes k.succ))
    (fun k ↦ ?_) hsol hadj hunitT (hchain.terminal_constraint_eq_zero hT hN) hφyT
  let slope : EuclideanSpace ℝ (Fin n) :=
    (T / (N : ℝ))⁻¹ • (YNodes k.succ - YNodes k.castSucc)
  refine ((hφy.continuous.inner (continuous_const (y := slope))).intervalIntegrable
      (nodes k.castSucc) (nodes k.succ)).congr_uIoo ?_
  rw [Set.uIoo_of_le (hmono k.castSucc_lt_succ).le]
  intro t ht; dsimp only [slope]
  rw [(hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).deriv]

/-- Differential-only terminal-time QoI specialization for Hessenberg pure index-2 DAEs
(Remark at `paper_BIT.tex:765`): when `\zeta^z = 0`, `g(Y(T), T) = 0`, and
`\phi^{(y)}(T) = P(T)^T \zeta^y`, the boundary residual terms vanish and
`(y(T) - Y(T), \zeta^y)` satisfies the unadjusted error representation. -/
theorem adjoint_dae_index2_qoiTerminal_diff_only {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n))
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hY_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t)
    (hφy_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume
        (nodes k.castSucc) (nodes k.succ))
    (hsol : IsHessenbergDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hgYT : g (Y T) T = 0)
    (hφyT : φy T = (hessenbergProjector f g y Y z Z T).adjoint ζy) :
    qoiTerminalError T ζy 0 y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) t) := by
  have hg_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hlem := adjoint_dae_qoiInterval_error_lemma hT nodes hf hg_cd hy_cont hz_cont hY_cont hZ_cont
    hφy_cont hφz_cont hy_diff hY_diff hφy_diff
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hφy_int hY_int ((isHessenbergDAESol_iff_isSemiExplicitDAESol f g T y z).mp hsol) hadj
  have hqoi0 : qoiIntervalError T (fun _ ↦ 0) (fun _ ↦ 0) y Y z Z = 0 := by simp
  have h1 := hessenberg_tech_result_one (Y := Y) (Z := Z) ⟨hT.le, le_rfl⟩ hg hsol ζy
  rw [hgYT, inner_zero_right, add_zero] at h1
  rw [hqoi0, hφyT, h1, ← real_inner_comm ζy (y T - Y T),
    ← qoiTerminalError_zero_ζz T ζy y Y z Z] at hlem
  linarith

end AdjointDAEError

end Papers.arxiv_2507_03712
