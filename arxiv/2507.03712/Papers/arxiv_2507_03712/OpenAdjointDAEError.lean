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
public import Papers.arxiv_2507_03712.AdjointDAEError

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Open-Domain Adjoint DAE Error Representations and Extension

Open-domain (`IsOpen U`, `ContDiffOn ℝ 1 ... U` with secant segment membership) adjoint DAE error
representations for cumulative interval and terminal-time quantities of interest (QoIs), together
with BDF-1 piecewise-linear specializations, Hessenberg oblique projector pairing identities on
open domains, and `[0, T)`-to-`[0, T]` continuity extension for `IsAdjointDAESol`.

## Main declarations

- `Papers.arxiv_2507_03712`: `isAdjointDAESol_of_Ico_on`,
  `adjoint_dae_qoiInterval_error_lemma_on`, `adjoint_dae_qoiInterval_error_bdf1_on`,
  `adjoint_dae_index1_qoiInterval_error_on`, `adjoint_dae_index1_qoiTerminal_error_on`,
  `adjoint_dae_index1_qoiTerminal_error_bdf1_on`, `adjoint_dae_index1_qoiTerminal_diff_only_on`,
  `adjoint_dae_index2_qoiInterval_error_on`, `hessenberg_tech_result_one_on`,
  `hessenberg_tech_result_two_on`, `hessenberg_tech_result_three_on`,
  `adjoint_dae_index2_qoiTerminal_error_on`, `adjoint_dae_index2_qoiTerminal_error_bdf1_on`,
  `adjoint_dae_index2_qoiTerminal_diff_only_on`.

## Source correspondence

- `paper_BIT.tex` (`arXiv:2507.03712`):
  `\label{eq:adj_all_time}`, Remark (`paper_BIT.tex:572`), Remark (`paper_BIT.tex:765`).

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology Uniformity

section OpenAdjointDAEError

/-! ### 1. Open-Domain Helpers, Adjoint Extension & Fundamental DAE Lemma -/

private theorem intervalIntegrable_over_nodes_open {N : ℕ} (nodes : Fin (N + 1) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) :
    IntervalIntegrable g volume (nodes 0) (nodes (Fin.last N)) :=
  @Nat.rec (fun n ↦ ∀ nd : Fin (n + 1) → ℝ,
    (∀ k : Fin n, IntervalIntegrable g volume (nd k.castSucc) (nd k.succ)) →
    IntervalIntegrable g volume (nd 0) (nd (Fin.last n)))
    (fun _ _ ↦ IntervalIntegrable.refl) (fun m ih nd hnd ↦
      (ih (nd ∘ Fin.castSucc) fun j ↦ by
        simpa only [Function.comp_apply, Fin.succ_castSucc] using hnd j.castSucc).trans
        (hnd (Fin.last m))) N nodes hg

private theorem integral_over_nodes_eq_of_congr_Ioo_open {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) {g₁ g₂ : ℝ → ℝ}
    (hint₁ : ∀ k : Fin N, IntervalIntegrable g₁ volume (nodes k.castSucc) (nodes k.succ))
    (hint₂ : ∀ k : Fin N, IntervalIntegrable g₂ volume (nodes k.castSucc) (nodes k.succ))
    (hcongr : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), g₁ t = g₂ t) :
    (∫ t in (nodes 0)..(nodes (Fin.last N)), g₁ t) =
      ∫ t in (nodes 0)..(nodes (Fin.last N)), g₂ t := by
  let a : ℕ → ℝ := fun i ↦ if hi : i ≤ N then nodes ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  have ha : ∀ i (hi : i ≤ N), a i = nodes ⟨i, Nat.lt_succ_of_le hi⟩ := fun i hi ↦ dite_eq_left hi
  have ha0 : a 0 = nodes 0 := ha 0 (Nat.zero_le N)
  have haN : a N = nodes (Fin.last N) := ha N le_rfl
  have hsum : ∀ g : ℝ → ℝ, (∀ k : Fin N, IntervalIntegrable g volume (nodes k.castSucc)
      (nodes k.succ)) → ∑ k ∈ Finset.range N, (∫ t in a k..a (k + 1), g t) =
        ∫ t in (nodes 0)..(nodes (Fin.last N)), g t := fun g hg ↦ by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a) fun k hk ↦ by
      rw [ha k hk.le, ha (k + 1) hk]; exact hg ⟨k, hk⟩
    rwa [ha0, haN] at hs
  rw [← hsum g₁ hint₁, ← hsum g₂ hint₂]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [ha k hkN.le, ha (k + 1) hkN]
  exact intervalIntegral.integral_congr_Ioo_of_le (hnodes ⟨k, hkN⟩) (hcongr ⟨k, hkN⟩)

private theorem subset_Icc_of_nodes_open {N : ℕ} {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T) (k : Fin N) :
    Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T :=
  fun _ ht ↦ ⟨(h0 ▸ Fin.monotone_iff_le_succ.mpr hnodes (Fin.zero_le k.castSucc)).trans ht.1,
    ht.2.trans (hlast ▸ Fin.monotone_iff_le_succ.mpr hnodes (Fin.le_last k.succ))⟩

private theorem continuousOn_eval_dae_on {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U) :
    ContinuousOn (fun t ↦ F (y t) (z t) t) (Set.Icc 0 T) :=
  (hF.continuousOn).comp (hy.prodMk (hz.prodMk continuousOn_id)) hmem

private theorem eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_open_err {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : ℝ → E} {φ' : E} (hzero : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s = 0) (hd : HasDerivAt φ φ' t) :
    φ' = 0 := by
  have hu := uniqueDiffOn_Icc hT t ht
  rw [← hd.hasDerivWithinAt.derivWithin hu, ((hasDerivWithinAt_const t (Set.Icc 0 T) (0 : E)).congr
    (fun s hs ↦ hzero s hs) (hzero t ht)).derivWithin hu]

private theorem mem_left_of_seg {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : (y t, z t, t) ∈ U :=
  secantPoint_one (y t) (Y t) ▸ secantPoint_one (z t) (Z t) ▸ hseg t ht 1 ⟨zero_le_one, le_rfl⟩

private theorem mem_right_of_seg {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : (Y t, Z t, t) ∈ U :=
  secantPoint_zero (y t) (Y t) ▸ secantPoint_zero (z t) (Z t) ▸ hseg t ht 0 ⟨le_rfl, zero_le_one⟩

private theorem lift_hessenberg_open {n m : ℕ}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUg : IsOpen Ug)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug) :
    let π : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ →
        EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦ (p.1, p.2.2)
    IsOpen (π ⁻¹' Ug) ∧ ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.2)
      (π ⁻¹' Ug) :=
  have hπ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      (p.1, p.2.2)) := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  ⟨hUg.preimage hπ.continuous, hg.comp hπ.contDiffOn (fun _ hp ↦ hp)⟩

private theorem continuousOn_adjoint_apply_open {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {s : Set ℝ} {A : ℝ → H₁ →L[ℝ] H₂}
    {v : ℝ → H₂} (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ (A t).adjoint (v t)) s :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁)
    (F := H₂)).toContinuousLinearEquiv.continuous.comp_continuousOn hA).clm_apply hv

/-- Extending an open-domain adjoint DAE solution from `[0, T)` to
`[0, T]` (`0 < T`) by continuity when `f, g` are `C^1` on open domains containing the joint
secant segments, `y, Y, z, Z, \psi^y, \psi^z, \phi^{(z)}` are continuous on `[0, T]`, and
`\phi^{(y)}` is `C^1`. -/
theorem isAdjointDAESol_of_Ico_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hico : ∀ t ∈ Set.Ico (0 : ℝ) T,
      -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
        (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
      (secantBarSnd f y Y z Z t).adjoint (φy t) +
        (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0) :
    IsAdjointDAESol f g T y Y z Z ψy ψz φy φz := by
  have hφy_cont : ContinuousOn φy (Set.Icc 0 T) := hφy.continuous.continuousOn
  have hR₁ : ContinuousOn (fun t ↦ (secantBarFst f y Y z Z t).adjoint (φy t) +
      (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply_open
      (continuousOn_secantBarFst_on hUf hf hy_cont hY_cont hz_cont hZ_cont hsegF) hφy_cont).add
      (continuousOn_adjoint_apply_open
        (continuousOn_secantBarFst_on hUg hg hy_cont hY_cont hz_cont hZ_cont hsegG) hφz_cont)).add
      hψy_cont
  have hL₂ : ContinuousOn (fun t ↦ (secantBarSnd f y Y z Z t).adjoint (φy t) +
      (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply_open
      (continuousOn_secantBarSnd_on hUf hf hy_cont hY_cont hz_cont hZ_cont hsegF) hφy_cont).add
      (continuousOn_adjoint_apply_open
        (continuousOn_secantBarSnd_on hUg hg hy_cont hY_cont hz_cont hZ_cont hsegG) hφz_cont)).add
      hψz_cont
  have hsub : Set.Icc (0 : ℝ) T ⊆ closure (Set.Ico (0 : ℝ) T) := (closure_Ico hT.ne).symm.subset
  exact fun t ht ↦
    ⟨Set.EqOn.of_subset_closure (fun s hs ↦ (hico s hs).1)
        (hφy.continuous_deriv le_rfl).neg.continuousOn hR₁ Set.Ico_subset_Icc_self hsub ht,
      Set.EqOn.of_subset_closure (fun s hs ↦ (hico s hs).2)
        hL₂ continuousOn_const Set.Ico_subset_Icc_self hsub ht⟩

/-- Open-domain fundamental adjoint DAE error representation: when `f` and `g` are `C^1` on open
domains `Uf` and `Ug`
containing the joint secant segments `(secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)`
for all `t ∈ [0, T]` and `s ∈ [0, 1]`, the cumulative QoI error decomposes into initial and
terminal boundary pairings plus `φy`- and `φz`-weighted primal residuals. -/
theorem adjoint_dae_qoiInterval_error_lemma_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) - inner ℝ (φy T) (y T - Y T) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  obtain ⟨hnodes, h0, hlast, hadj_eq⟩ := hadj
  have hsub_Icc := subset_Icc_of_nodes_open hnodes h0 hlast
  have hf_y_cont := continuousOn_eval_dae_on hf hy_cont hz_cont
    (fun _ ht ↦ mem_left_of_seg hsegF ht)
  have hf_Y_cont := continuousOn_eval_dae_on hf hY_cont hZ_cont
    (fun _ ht ↦ mem_right_of_seg hsegF ht)
  have hg_Y_cont := continuousOn_eval_dae_on hg hY_cont hZ_cont
    (fun _ ht ↦ mem_right_of_seg hsegG ht)
  have hφy_fy_cont : ContinuousOn (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) (Set.Icc 0 T) :=
    hφy_cont.inner hf_y_cont
  have hφy_sub_cont : ContinuousOn
      (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t)) (Set.Icc 0 T) :=
    hφy_cont.inner (hf_y_cont.sub hf_Y_cont)
  have hφy_fy_int : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) volume 0 T :=
    hφy_fy_cont.intervalIntegrable_of_Icc hT.le
  have hφy_fY_int : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (Y t) (Z t) t)) volume 0 T :=
    (hφy_cont.inner hf_Y_cont).intervalIntegrable_of_Icc hT.le
  have hφz_gY_int : IntervalIntegrable (fun t ↦ inner ℝ (φz t) (g (Y t) (Z t) t)) volume 0 T :=
    (hφz_cont.inner hg_Y_cont).intervalIntegrable_of_Icc hT.le
  have hIoo : ∀ {k : Fin N} {t : ℝ}, t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ) →
      t ∈ Set.Ioo (0 : ℝ) T := fun {k t} ht ↦
    ⟨lt_of_le_of_lt (h0 ▸ Fin.monotone_iff_le_succ.mpr hnodes (Fin.zero_le k.castSucc)) ht.1,
      lt_of_lt_of_le ht.2 (hlast ▸ Fin.monotone_iff_le_succ.mpr hnodes (Fin.le_last k.succ))⟩
  have he_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ (fun s ↦ y s - Y s) t :=
    fun k t ht ↦ (hy_diff t (hIoo ht)).sub (hY_diff k t ht)
  have hderiv_e : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      deriv (fun s ↦ y s - Y s) t = f (y t) (z t) t - deriv Y t := fun k t ht ↦
    (((hy_diff t (hIoo ht)).hasDerivAt.sub (hY_diff k t ht).hasDerivAt).deriv).trans
      (by rw [(hsol t (hsub_Icc k ⟨ht.1.le, ht.2.le⟩)).1])
  have he_int : ∀ k : Fin N,
      IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv (fun s ↦ y s - Y s) t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦ by
    have h1 : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) volume
        (nodes k.castSucc) (nodes k.succ) :=
      (hφy_fy_cont.mono (hsub_Icc k)).intervalIntegrable_of_Icc (hnodes k)
    refine (by simpa only [inner_sub_right] using h1.sub (hY_int k) : IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - deriv Y t)) volume
      (nodes k.castSucc) (nodes k.succ)).congr_uIoo ?_
    rw [Set.uIoo_of_le (hnodes k)]; intro t ht; dsimp only; rw [hderiv_e k t ht]
  have hibp := l2TimeInner_neg_deriv_left_piecewise hnodes
    (by rwa [h0, hlast]) (by rw [h0, hlast]; exact hy_cont.sub hY_cont)
    hφy_diff he_diff hφy_int he_int
  rw [h0, hlast] at hibp
  have hY_int_0T : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume 0 T := by
    rw [← h0, ← hlast]; exact intervalIntegrable_over_nodes_open nodes hY_int
  have hderiv_e_0T : l2TimeInner 0 T φy (deriv (fun s ↦ y s - Y s)) =
      l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - deriv Y t) := by
    simp_rw [l2TimeInner_def, ← h0, ← hlast]
    refine integral_over_nodes_eq_of_congr_Ioo_open hnodes he_int (fun k ↦ ?_) fun k t ht ↦ ?_
    · have h1 : IntervalIntegrable (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        (hφy_fy_cont.mono (hsub_Icc k)).intervalIntegrable_of_Icc (hnodes k)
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
      have h1 : IntervalIntegrable
          (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        (hφy_sub_cont.mono (hsub_Icc k)).intervalIntegrable_of_Icc (hnodes k)
      have h2 : IntervalIntegrable (fun t ↦ inner ℝ (φz t) (g (Y t) (Z t) t)) volume
          (nodes k.castSucc) (nodes k.succ) :=
        ((hφz_cont.inner hg_Y_cont).mono (hsub_Icc k)).intervalIntegrable_of_Icc (hnodes k)
      exact ((hφy_int k).sub h1).add h2
    rw [integral_over_nodes_eq_of_congr_Ioo_open hnodes hsum_int hrhs_int (fun k t ht ↦ ?_)]
    · have hφy_all : IntervalIntegrable (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume 0 T := by
        rw [← h0, ← hlast]; exact intervalIntegrable_over_nodes_open nodes hφy_int
      have hsec_all : IntervalIntegrable
          (fun t ↦ inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t)) volume 0 T :=
        hφy_sub_cont.intervalIntegrable_of_Icc hT.le
      rw [h0, hlast, intervalIntegral.integral_add (hφy_all.sub hsec_all) hφz_gY_int,
        intervalIntegral.integral_sub hφy_all hsec_all]; rfl
    · obtain ⟨hode, halg⟩ := hadj_eq k t ht
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) T := hsub_Icc k ⟨ht.1.le, ht.2.le⟩
      have hψy_t : ψy t = -deriv φy t - (secantBarFst f y Y z Z t).adjoint (φy t) -
          (secantBarFst g y Y z Z t).adjoint (φz t) := by rw [hode]; abel
      have hψz_t : ψz t = -(secantBarSnd f y Y z Z t).adjoint (φy t) -
          (secantBarSnd g y Y z Z t).adjoint (φz t) :=
        eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left
          (by simpa [add_assoc, add_comm, add_left_comm] using halg))
      have hsec_f := secantBarFst_add_secantBarSnd_apply_sub_on hUf hf (hsegF t ht_Icc)
      have hsec_g := secantBarFst_add_secantBarSnd_apply_sub_on hUg hg (hsegG t ht_Icc)
      rw [(hsol t ht_Icc).2, zero_sub] at hsec_g
      rw [real_inner_comm (ψy t) (y t - Y t), real_inner_comm (ψz t) (z t - Z t), hψy_t, hψz_t]
      simp only [inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      have hlin_f : inner ℝ (φy t) (secantBarFst f y Y z Z t (y t - Y t)) +
          inner ℝ (φy t) (secantBarSnd f y Y z Z t (z t - Z t)) =
          inner ℝ (φy t) (f (y t) (z t) t - f (Y t) (Z t) t) := by rw [← inner_add_right, hsec_f]
      have hlin_g : inner ℝ (φz t) (secantBarFst g y Y z Z t (y t - Y t)) +
          inner ℝ (φz t) (secantBarSnd g y Y z Z t (z t - Z t)) =
          -inner ℝ (φz t) (g (Y t) (Z t) t) := by rw [← inner_add_right, hsec_g, inner_neg_right]
      linarith
  have hcombine : l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - deriv Y t) -
      l2TimeInner 0 T φy (fun t ↦ f (y t) (z t) t - f (Y t) (Z t) t) =
      l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) := by
    rw [← l2TimeInner_sub_right
      (by simpa only [inner_sub_right] using hφy_fy_int.sub hY_int_0T)
      (by simpa only [inner_sub_right] using hφy_fy_int.sub hφy_fY_int)]; congr 1; ext t; abel_nf
  rw [hqoi_split, hibp, hderiv_e_0T]; linarith

private theorem intervalIntegrable_inner_deriv_bdf1Interp {n N : ℕ}
    {T : ℝ} (hT : 0 < T) (hN : 0 < N) (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} (hφy : ContDiff ℝ 1 φy) (k : Fin N) :
    IntervalIntegrable (fun t ↦ inner ℝ (φy t) (deriv (bdf1Interp T YNodes) t)) volume
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ) := by
  let slope : EuclideanSpace ℝ (Fin n) := (T / (N : ℝ))⁻¹ • (YNodes k.succ - YNodes k.castSucc)
  refine ((hφy.continuous.inner (continuous_const (y := slope))).intervalIntegrable
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ)).congr_uIoo ?_
  rw [Set.uIoo_of_le ((strictMono_uniformNode hT hN) k.castSucc_lt_succ).le]
  intro t ht; dsimp only [slope]; rw [(hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).deriv]

/-- Open-domain BDF-1 specialization of `adjoint_dae_qoiInterval_error_lemma_on` for
piecewise-linear interpolants `Y = bdf1Interp T YNodes` and `Z = bdf1Interp T ZNodes`. -/
theorem adjoint_dae_qoiInterval_error_bdf1_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContDiff ℝ 1 y) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hψy_int : IntervalIntegrable (fun t ↦ inner ℝ (y t - bdf1Interp T YNodes t) (ψy t)) volume 0 T)
    (hψz_int : IntervalIntegrable (fun t ↦ inner ℝ (z t - bdf1Interp T ZNodes t) (ψz t)) volume 0 T)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (bdf1Interp T YNodes t) s,
        secantPoint (z t) (bdf1Interp T ZNodes t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (bdf1Interp T YNodes t) s,
        secantPoint (z t) (bdf1Interp T ZNodes t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z) (hadj : IsPiecewiseAdjointDAESol f g T
      (fun k : Fin (N + 1) ↦ uniformNode 0 T N k)
      y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) ψy ψz φy φz) :
    qoiIntervalError T ψy ψz y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) =
      inner ℝ (φy 0) (y 0 - bdf1Interp T YNodes 0) -
        inner ℝ (φy T) (y T - bdf1Interp T YNodes T) +
        l2TimeInner 0 T φy (fun t ↦ f (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t -
          deriv (bdf1Interp T YNodes) t) +
        l2TimeInner 0 T φz (fun t ↦ g (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t) := by
  let nodes : Fin (N + 1) → ℝ := fun k ↦ uniformNode 0 T N k
  have hY_cont := continuous_bdf1Interp hT hN YNodes
  have hZ_cont := continuous_bdf1Interp hT hN ZNodes
  exact adjoint_dae_qoiInterval_error_lemma_on hUf hUg hT nodes hf hg
    hy.continuous.continuousOn hz_cont hY_cont.continuousOn hZ_cont.continuousOn
    hφy.continuous.continuousOn hφz_cont (fun t _ ↦ hy.differentiable one_ne_zero t)
    (fun k t ht ↦ (hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).differentiableAt)
    (fun _ t _ ↦ hφy.differentiable one_ne_zero t) hψy_int hψz_int
    (fun k ↦ ((hφy.continuous_deriv_one.neg).inner (hy.continuous.sub hY_cont)).intervalIntegrable
      (nodes k.castSucc) (nodes k.succ))
    (fun k ↦ intervalIntegrable_inner_deriv_bdf1Interp hT hN YNodes hφy k) hsegF hsegG hsol hadj

/-! ### 2. Open-Domain Error Representations for Semi-Explicit Index-1 DAEs -/

/-- Open-domain interval-QoI error representation for semi-explicit index-1 DAEs. -/
theorem adjoint_dae_index1_qoiInterval_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz) (hφyT : φy T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  rw [adjoint_dae_qoiInterval_error_lemma_on hUf hUg hT nodes hf hg hy_cont hz_cont hY_cont
    hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff hψy_int hψz_int hφy_int hY_int
    hsegF hsegG hsol hadj, hφyT, inner_zero_left, sub_zero]

private theorem index1_terminal_pairing_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hUg : IsOpen Ug)
    {T : ℝ} (hT : 0 < T)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (φyT ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hsegG : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y T) (Y T) s, secantPoint (z T) (Z T) s, T) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z) (hunitT : IsUnit (secantBarSnd g y Y z Z T))
    (hgYT : g (Y T) (Z T) T = 0) (hφyT : φyT = ζy - (secantBarFst g y Y z Z T).adjoint
      (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz)) :
    inner ℝ φyT (y T - Y T) = qoiTerminalError T ζy ζz y Y z Z := by
  have hsec := secantBarFst_add_secantBarSnd_apply_sub_on hUg hg hsegG
  rw [(hsol T ⟨hT.le, le_rfl⟩).2, hgYT, sub_self] at hsec
  have hgy_e : secantBarFst g y Y z Z T (y T - Y T) = -secantBarSnd g y Y z Z T (z T - Z T) :=
    eq_neg_of_add_eq_zero_left hsec
  have hcancel : (secantBarSnd g y Y z Z T).adjoint
      (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz) = ζz :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ ((isUnit_adjoint_iff _).mpr hunitT)) ζz
  rw [hφyT, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hgy_e, inner_neg_right,
    sub_neg_eq_add, ← ContinuousLinearMap.adjoint_inner_left, hcancel,
    ← real_inner_comm ζy (y T - Y T), ← real_inner_comm ζz (z T - Z T), ← qoiTerminalError_def]

private theorem adjoint_dae_qoiInterval_zero_psi_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hy_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ y t) (hY_diff : ∀ k : Fin N,
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), DifferentiableAt ℝ Y t)
    (hφy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φy t) (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z) (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz) :
    0 = inner ℝ (φy 0) (y 0 - Y 0) - inner ℝ (φy T) (y T - Y T) +
      l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
      l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  have hlem := adjoint_dae_qoiInterval_error_lemma_on hUf hUg hT nodes hf hg hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hφy_int hY_int hsegF hsegG hsol hadj
  simpa only [qoiIntervalError_zero_ψy, l2TimeInner_zero_right] using hlem

/-- Open-domain terminal-time QoI error representation for semi-explicit index-1 DAEs. -/
theorem adjoint_dae_index1_qoiTerminal_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hunitT : IsUnit (secantBarSnd g y Y z Z T)) (hgYT : g (Y T) (Z T) T = 0)
    (hφyT : φy T = ζy -
      (secantBarFst g y Y z Z T).adjoint (Ring.inverse ((secantBarSnd g y Y z Z T).adjoint) ζz)) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  have hlem := adjoint_dae_qoiInterval_zero_psi_on hUf hUg hT nodes hf hg hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff hφy_int hY_int hsegF hsegG hsol hadj
  have hterm := index1_terminal_pairing_on hUg hT hg (φy T) ζy ζz
    (hsegG T ⟨hT.le, le_rfl⟩) hsol hunitT hgYT hφyT
  rw [hterm] at hlem; linarith

/-- Open-domain BDF-1 specialization of `adjoint_dae_index1_qoiTerminal_error_on`. -/
theorem adjoint_dae_index1_qoiTerminal_error_bdf1_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy : ContDiff ℝ 1 y) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (bdf1Interp T YNodes t) s,
        secantPoint (z t) (bdf1Interp T ZNodes t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (bdf1Interp T YNodes t) s,
        secantPoint (z t) (bdf1Interp T ZNodes t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z) (hchain : IsBDF1Chain f g T YNodes ZNodes)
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
  have hlem := adjoint_dae_qoiInterval_error_bdf1_on hUf hUg hT hN hf hg YNodes ZNodes
    hy hz_cont hφy hφz_cont
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    (by simp only [inner_zero_right]; exact intervalIntegrable_const)
    hsegF hsegG hsol hadj
  have hterm := index1_terminal_pairing_on hUg hT hg (φy T) ζy ζz
    (hsegG T ⟨hT.le, le_rfl⟩) hsol hunitT (hchain.terminal_constraint_eq_zero hT hN) hφyT
  rw [qoiIntervalError_zero_ψy, l2TimeInner_zero_right] at hlem
  have h1 : inner ℝ (φy 0) (y 0 - bdf1Interp T YNodes 0) -
      inner ℝ (φy T) (y T - bdf1Interp T YNodes T) +
      l2TimeInner 0 T φy (fun t ↦ f (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t -
        deriv (bdf1Interp T YNodes) t) +
      l2TimeInner 0 T φz (fun t ↦ g (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t) =
      inner ℝ (φy 0) (y 0 - bdf1Interp T YNodes 0) +
      l2TimeInner 0 T φy (fun t ↦ f (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t -
        deriv (bdf1Interp T YNodes) t) +
      l2TimeInner 0 T φz (fun t ↦ g (bdf1Interp T YNodes t) (bdf1Interp T ZNodes t) t) -
      qoiTerminalError T ζy ζz y (bdf1Interp T YNodes) z (bdf1Interp T ZNodes) := by
    rw [hterm]; ring
  exact (sub_eq_zero.mp (h1 ▸ hlem.symm)).symm

/-- Open-domain differential-only terminal-time QoI specialization for semi-explicit index-1
DAEs (Remark at `paper_BIT.tex:572`). -/
theorem adjoint_dae_index1_qoiTerminal_diff_only_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsol : IsSemiExplicitDAESol f g T y z) (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) φy φz) (hφyT : φy T = ζy) :
    qoiTerminalError T ζy 0 y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) (Z t) t) := by
  have hlem := adjoint_dae_qoiInterval_zero_psi_on hUf hUg hT nodes hf hg hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff hφy_int hY_int hsegF hsegG hsol hadj
  rw [hφyT, ← real_inner_comm ζy (y T - Y T), ← qoiTerminalError_zero_ζz T ζy y Y z Z] at hlem
  linarith

/-! ### 3. Open-Domain Hessenberg Index-2 Error & Technical Lemmas -/

/-- Open-domain interval-QoI error representation for Hessenberg pure index-2 DAEs. -/
theorem adjoint_dae_index2_qoiInterval_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ Ug)
    (hsol : IsHessenbergDAESol f g T y z) (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t)
      T nodes y Y z Z ψy ψz φy φz) (hgYT : g (Y T) T = 0)
    (hφyT : φy T = -(secantBarHessenberg g y Y T).adjoint
      (Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp
        ((secantBarHessenberg g y Y T).adjoint)) (ψz T))) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) t) := by
  obtain ⟨hUg', hg_cd⟩ := lift_hessenberg_open (m := m) hUg hg
  have hlem := adjoint_dae_qoiInterval_error_lemma_on hUf hUg' hT nodes hf hg_cd hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff hψy_int hψz_int hφy_int hY_int
    hsegF (fun t ht s hs ↦ hsegG t ht s hs) ((isHessenbergDAESol_iff_isSemiExplicitDAESol f g T y
    z).mp hsol) hadj
  have hsec := secantBarHessenberg_apply_sub_on hUg hg (hsegG T ⟨hT.le, le_rfl⟩)
  rw [(hsol T ⟨hT.le, le_rfl⟩).2, hgYT, sub_self] at hsec
  have hterm : inner ℝ (φy T) (y T - Y T) = 0 := by
    rw [hφyT, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hsec, inner_zero_right,
      neg_zero]
  rw [hterm, sub_zero] at hlem; exact hlem

/-- Open-domain technical identity (1) of `\label{lem:tech_results}` (`paper_BIT.tex:662`,
Appendix A `paper_BIT.tex:1781`). -/
theorem hessenberg_tech_result_one_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUg : IsOpen Ug)
    {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsegG : ∀ s ∈ Set.Icc (0 : ℝ) 1, (secantPoint (y t) (Y t) s, t) ∈ Ug)
    (hsol : IsHessenbergDAESol f g T y z) (ζy : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((hessenbergProjector f g y Y z Z t).adjoint ζy) (y t - Y t) =
      inner ℝ ζy (y t - Y t) +
        inner ℝ (Ring.inverse (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint))
          ((secantBarSnd f y Y z Z t).adjoint ζy)) (g (Y t) t) := by
  have hsec := secantBarHessenberg_apply_sub_on hUg hg hsegG
  rw [(hsol t ht).2, zero_sub] at hsec
  rw [hessenbergProjector_def, inner_adjoint_obliqueProjector_apply, hsec, inner_neg_right,
    sub_neg_eq_add]

/-- Open-domain technical identity (2) of `\label{lem:tech_results}` (`paper_BIT.tex:663–665`,
Appendix A `paper_BIT.tex:1784–1797`). -/
theorem hessenberg_tech_result_two_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsegF : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ s ∈ Set.Icc (0 : ℝ) 1, (secantPoint (y t) (Y t) s, t) ∈ Ug)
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
  have hsec_g := secantBarHessenberg_apply_sub_on hUg hg hsegG
  rw [(hsol t ht).2, zero_sub] at hsec_g
  have hfy_e : secantBarFst f y Y z Z t (y t - Y t) =
      f (y t) (z t) t - f (Y t) (Z t) t - secantBarSnd f y Y z Z t (z t - Z t) :=
    eq_sub_of_add_eq (secantBarFst_add_secantBarSnd_apply_sub_on hUf hf hsegF)
  have hu_adj : IsUnit M := by
    dsimp only [M]; rw [← ContinuousLinearMap.adjoint_comp, isUnit_adjoint_iff]; exact hunit
  have hcancel : (secantBarSnd f y Y z Z t).adjoint v = ζz :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel M hu_adj) ζz
  rw [inner_neg_left, hessenbergProjector_def, inner_adjoint_obliqueProjector_apply,
    ContinuousLinearMap.adjoint_inner_left, hfy_e, inner_sub_right, inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_left, hcancel, hsec_g, inner_neg_right, sub_neg_eq_add]
  ring

/-- Open-domain technical identity (3) of `\label{lem:tech_results}` (`paper_BIT.tex:666–669`,
Appendix A `paper_BIT.tex:1799–1807`). -/
theorem hessenberg_tech_result_three_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUg : IsOpen Ug)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : DifferentiableAt ℝ y t) (hY_diff : DifferentiableAt ℝ Y t)
    (hgy_diff : DifferentiableAt ℝ (fun s ↦ secantBarHessenberg g y Y s) t)
    (hsegG : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y r) (Y r) s, r) ∈ Ug)
    (hsol : IsHessenbergDAESol f g T y z) (ζz : EuclideanSpace ℝ (Fin m)) :
    let M := ((secantBarSnd f y Y z Z t).adjoint).comp ((secantBarHessenberg g y Y t).adjoint)
    inner ℝ (deriv (fun s ↦ (secantBarHessenberg g y Y s).adjoint) t (Ring.inverse M ζz))
      (y t - Y t) =
      -inner ℝ (Ring.inverse M ζz) (deriv (fun s ↦ g (Y s) s) t) -
        inner ℝ ((secantBarHessenberg g y Y t).adjoint (Ring.inverse M ζz)) (f (y t) (z t) t) +
        inner ℝ ((secantBarHessenberg g y Y t).adjoint (Ring.inverse M ζz)) (deriv Y t) := by
  intro M
  obtain ⟨hUg', hg_cd⟩ := lift_hessenberg_open (m := m) hUg hg
  let adjCLM := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin m))).toContinuousLinearEquiv.toContinuousLinearMap
  have hadj_deriv : deriv (fun s ↦ (secantBarHessenberg g y Y s).adjoint) t =
      (deriv (fun s ↦ secantBarHessenberg g y Y s) t).adjoint :=
    (adjCLM.hasFDerivAt.comp_hasDerivAt t hgy_diff.hasDerivAt).deriv
  have hprod : HasDerivAt (fun s ↦ secantBarHessenberg g y Y s (y s - Y s))
      (deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) +
        secantBarHessenberg g y Y t (deriv y t - deriv Y t)) t := by
    simpa [add_comm] using
      (hgy_diff.hasFDerivAt.clm_apply (hy_diff.hasFDerivAt.sub hY_diff.hasDerivAt)).hasDerivAt
  have htUg' : (Y t, z t, t) ∈
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ (p.1, p.2.2)) ⁻¹' Ug := by
    simpa only [Set.mem_preimage, secantPoint_zero] using hsegG t ht 0 ⟨le_rfl, zero_le_one⟩
  have hgY_deriv : HasDerivAt (fun s ↦ g (Y s) s)
      (hessenbergFDerivY g (Y t) t (deriv Y t) + hessenbergFDerivT g (Y t) t) t :=
    hasDerivAt_comp_hessenberg_on hUg' hg_cd htUg' hY_diff.hasDerivAt
  have heq_Icc : ∀ s ∈ Set.Icc (0 : ℝ) T,
      g (Y s) s + secantBarHessenberg g y Y s (y s - Y s) = 0 := fun s hs ↦ by
    have hsec := secantBarHessenberg_apply_sub_on hUg hg (hsegG s hs)
    rw [(hsol s hs).2, zero_sub] at hsec; rw [hsec]; abel
  have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_open_err hT ht heq_Icc (hgY_deriv.add hprod)
  rw [← hgY_deriv.deriv, (hsol t ht).1] at hzero
  have hdgy_e : deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) =
      -deriv (fun s ↦ g (Y s) s) t - secantBarHessenberg g y Y t (f (y t) (z t) t) +
        secantBarHessenberg g y Y t (deriv Y t) := by
    have hlin : secantBarHessenberg g y Y t (f (y t) (z t) t - deriv Y t) =
        secantBarHessenberg g y Y t (f (y t) (z t) t) -
          secantBarHessenberg g y Y t (deriv Y t) :=
      map_sub _ _ _
    have h0' : deriv (fun s ↦ g (Y s) s) t +
        (deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) +
          (secantBarHessenberg g y Y t (f (y t) (z t) t) -
            secantBarHessenberg g y Y t (deriv Y t))) = 0 := by
      simpa only [hlin] using hzero
    have h1 : deriv (fun s ↦ g (Y s) s) t +
        (deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) +
          (secantBarHessenberg g y Y t (f (y t) (z t) t) -
            secantBarHessenberg g y Y t (deriv Y t))) =
        deriv (fun s ↦ secantBarHessenberg g y Y s) t (y t - Y t) +
          (deriv (fun s ↦ g (Y s) s) t + secantBarHessenberg g y Y t (f (y t) (z t) t) -
            secantBarHessenberg g y Y t (deriv Y t)) := by
      abel_nf
    rw [h1] at h0'
    rw [eq_neg_of_add_eq_zero_left h0']
    abel_nf
  rw [hadj_deriv, ContinuousLinearMap.adjoint_inner_left, hdgy_e, inner_add_right,
    inner_sub_right, inner_neg_right,
    ← ContinuousLinearMap.adjoint_inner_left (secantBarHessenberg g y Y t),
    ← ContinuousLinearMap.adjoint_inner_left (secantBarHessenberg g y Y t)]

/-! ### 4. Open-Domain Terminal-Time Error Representations for Hessenberg Index-2 DAEs -/

/-- Open-domain terminal-time QoI error representation for Hessenberg pure index-2 DAEs. -/
theorem adjoint_dae_index2_qoiTerminal_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ Ug)
    (hsol : IsHessenbergDAESol f g T y z) (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t)
      T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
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
  obtain ⟨hUg', hg_cd⟩ := lift_hessenberg_open (m := m) hUg hg
  have hlem := adjoint_dae_qoiInterval_zero_psi_on hUf hUg' hT nodes hf hg_cd hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont (fun t ht ↦ hy_diff t ⟨ht.1.le, ht.2.le⟩) hY_diff hφy_diff
    hφy_int hY_int hsegF (fun t ht s hs ↦ hsegG t ht s hs)
    ((isHessenbergDAESol_iff_isSemiExplicitDAESol f g T y z).mp hsol) hadj
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have h1 := hessenberg_tech_result_one_on (Z := Z) hUg hT_mem hg (hsegG T hT_mem) hsol ζy
  have h2 := hessenberg_tech_result_two_on hUf hUg hT_mem hf hg
    (hsegF T hT_mem) (hsegG T hT_mem) hsol hunitT ζz
  have h3 := hessenberg_tech_result_three_on (Z := Z) hUg hT hT_mem hg
    (hy_diff T hT_mem) hY_diffT hgy_diffT hsegG hsol ζz
  dsimp only at h2 h3
  rw [hgYT, inner_zero_right, add_zero] at h1
  rw [hgYT, inner_zero_right, sub_zero] at h2
  have hsec := secantBarHessenberg_apply_sub_on hUg hg (hsegG T hT_mem)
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
    rw [hφyT, map_sub, map_sub, inner_sub_left, inner_sub_left, inner_neg_left]; ring
  rw [hdecomp, h1, h2, hP_w3, h3, ← real_inner_comm ζy (y T - Y T),
    ← real_inner_comm ζz (z T - Z T)] at hlem
  have hsub_f : inner ℝ v (f (Y T) (Z T) T - deriv Y T) =
      inner ℝ v (f (Y T) (Z T) T) - inner ℝ v (deriv Y T) := inner_sub_right _ _ _
  change _ = _ + _ + _ - inner ℝ v (f (Y T) (Z T) T - deriv Y T) -
    inner ℝ (Ring.inverse M ζz) (deriv (fun s ↦ g (Y s) s) T)
  rw [qoiTerminalError_def, hsub_f]; linarith

/-- Open-domain BDF-1 specialization of `adjoint_dae_index2_qoiTerminal_error_on`, discharging
terminal differentiability of `secantBarHessenberg g y (bdf1Interp T YNodes)` from `C^2`
regularity of `g` on `Ug`. -/
theorem adjoint_dae_index2_qoiTerminal_error_bdf1_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    {T : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (YNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (ZNodes : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (ζy : EuclideanSpace ℝ (Fin n)) (ζz : EuclideanSpace ℝ (Fin m))
    (hy : ContDiff ℝ 1 y) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (bdf1Interp T YNodes t) s,
        secantPoint (z t) (bdf1Interp T ZNodes t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (bdf1Interp T YNodes t) s, t) ∈ Ug)
    (hsol : IsHessenbergDAESol f g T y z) (hchain : IsBDF1HessenbergChain f g T YNodes ZNodes)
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
  have hY_cont := continuous_bdf1Interp hT hN YNodes
  have hZ_cont := continuous_bdf1Interp hT hN ZNodes
  have hgy_diffT := differentiableAt_secantBarHessenberg_bdf1_on hUg hT hN hg hy YNodes
    (hsegG T ⟨hT.le, le_rfl⟩)
  exact adjoint_dae_index2_qoiTerminal_error_on hUf hUg hT nodes hf (hg.of_le (by norm_num))
    ζy ζz hy.continuous.continuousOn hz_cont hY_cont.continuousOn hZ_cont.continuousOn
    hφy.continuous.continuousOn hφz_cont (fun t _ ↦ hy.differentiable one_ne_zero t)
    (fun k t ht ↦ (hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k ht).differentiableAt)
    (differentiableAt_bdf1Interp_terminal hT hN YNodes) hgy_diffT
    (fun _ t _ ↦ hφy.differentiable one_ne_zero t)
    (fun k ↦ ((hφy.continuous_deriv_one.neg).inner (hy.continuous.sub hY_cont)).intervalIntegrable
      (nodes k.castSucc) (nodes k.succ))
    (fun k ↦ intervalIntegrable_inner_deriv_bdf1Interp hT hN YNodes hφy k)
    hsegF hsegG hsol hadj hunitT (hchain.terminal_constraint_eq_zero hT hN) hφyT

/-- Open-domain differential-only terminal-time QoI specialization for Hessenberg pure index-2
DAEs (Remark at `paper_BIT.tex:765`). -/
theorem adjoint_dae_index2_qoiTerminal_diff_only_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    {T : ℝ} (hT : 0 < T) (nodes : Fin (N + 1) → ℝ)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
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
    (hφy_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv φy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hY_int : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (φy t) (deriv Y t)) volume (nodes k.castSucc) (nodes k.succ))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ Ug)
    (hsol : IsHessenbergDAESol f g T y z) (hadj : IsPiecewiseAdjointDAESol f (fun u _ t ↦ g u t)
      T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) φy φz)
    (hgYT : g (Y T) T = 0) (hφyT : φy T = (hessenbergProjector f g y Y z Z T).adjoint ζy) :
    qoiTerminalError T ζy 0 y Y z Z =
      inner ℝ (φy 0) (y 0 - Y 0) +
        l2TimeInner 0 T φy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T φz (fun t ↦ g (Y t) t) := by
  obtain ⟨hUg', hg_cd⟩ := lift_hessenberg_open (m := m) hUg hg
  have hlem := adjoint_dae_qoiInterval_zero_psi_on hUf hUg' hT nodes hf hg_cd hy_cont hz_cont
    hY_cont hZ_cont hφy_cont hφz_cont hy_diff hY_diff hφy_diff hφy_int hY_int hsegF
    (fun t ht s hs ↦ hsegG t ht s hs) ((isHessenbergDAESol_iff_isSemiExplicitDAESol f g T y z).mp
    hsol) hadj
  have h1 := hessenberg_tech_result_one_on (Z := Z) hUg ⟨hT.le, le_rfl⟩ hg
    (hsegG T ⟨hT.le, le_rfl⟩) hsol ζy
  rw [hgYT, inner_zero_right, add_zero] at h1
  rw [hφyT, h1, ← real_inner_comm ζy (y T - Y T), ← qoiTerminalError_zero_ζz T ζy y Y z Z] at hlem
  linarith

end OpenAdjointDAEError

end Papers.arxiv_2507_03712
