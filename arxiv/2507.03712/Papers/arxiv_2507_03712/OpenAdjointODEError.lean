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
public import Papers.arxiv_2507_03712.AdjointODEError

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Open-Domain Index-Reduced Adjoint ODE Extension and Error Representations

Open-domain (`IsOpen U`, `ContDiffOn ℝ 1 ... U` with secant segment membership) `[0, T)`-to-`[0, T]`
continuity extension (`isAdjointODESol_of_Ico_on`) and cumulative interval and terminal-time QoI
error representations via the index-reduced adjoint ODE system, including specializations to
semi-explicit index-1 and Hessenberg index-2 DAEs.

## Main declarations

- `Papers.arxiv_2507_03712`:
  - `isAdjointODESol_of_Ico_on`.
  - `adjoint_ode_combined_qoi_error_on`, `adjoint_ode_qoiInterval_error_on`,
    `adjoint_ode_qoiTerminal_error_on`, `adjoint_ode_index1_qoiInterval_error_on`,
    `adjoint_ode_index1_qoiTerminal_error_on`, `adjoint_ode_index2_qoiInterval_error_on`,
    `adjoint_ode_index2_qoiTerminal_error_on`.

## Source correspondence

- `paper_BIT.tex` (`arXiv:2507.03712`):
  - `\label{eq:adjoint_ode}`, `\label{thm:terminal_error_index1_from_ode_adj}`:
    `isAdjointODESol_of_Ico_on`, `adjoint_ode_combined_qoi_error_on`,
    `adjoint_ode_qoiInterval_error_on`, `adjoint_ode_qoiTerminal_error_on`,
    `adjoint_ode_index1_qoiInterval_error_on`, `adjoint_ode_index1_qoiTerminal_error_on`,
    `adjoint_ode_index2_qoiInterval_error_on`, `adjoint_ode_index2_qoiTerminal_error_on`.

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology Uniformity

section OpenAdjointODEError

/-! ### 1. Open-Domain Partition & Adjoint ODE Continuity Helpers -/

private theorem intervalIntegrable_nodes_ode_open {N : ℕ} (nodes : Fin (N + 1) → ℝ)
    {g : ℝ → ℝ}
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) :
    IntervalIntegrable g volume (nodes 0) (nodes (Fin.last N)) := by
  let a : ℕ → ℝ := fun i ↦ if hi : i ≤ N then nodes ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  have ha : ∀ i (hi : i ≤ N), a i = nodes ⟨i, Nat.lt_succ_of_le hi⟩ :=
    fun i hi ↦ dite_eq_left hi
  have ha0 : a 0 = nodes 0 := ha 0 (Nat.zero_le N)
  have haN : a N = nodes (Fin.last N) := ha N le_rfl
  simpa only [ha0, haN] using IntervalIntegrable.trans_iterate_Ico (a := a) (Nat.zero_le N)
    fun k hk ↦ by rw [ha k hk.2.le, ha (k + 1) hk.2]; exact hg ⟨k, hk.2⟩

private theorem intervalIntegral_eq_on_Ioo_nodes_ode_open {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ k : Fin N, IntervalIntegrable g₁ volume (nodes k.castSucc) (nodes k.succ))
    (hg₂ : ∀ k : Fin N, IntervalIntegrable g₂ volume (nodes k.castSucc) (nodes k.succ))
    (heq : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), g₁ t = g₂ t) :
    (∫ t in (nodes 0)..(nodes (Fin.last N)), g₁ t) =
      ∫ t in (nodes 0)..(nodes (Fin.last N)), g₂ t := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    let nd : Fin (m + 1) → ℝ := nodes ∘ Fin.castSucc
    have hsp : ∀ g : ℝ → ℝ,
        (∀ k : Fin (m + 1), IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) →
        (∫ t in (nodes 0)..(nodes (Fin.last (m + 1))), g t) =
          (∫ t in (nd 0)..(nd (Fin.last m)), g t) +
            ∫ t in (nodes (Fin.last m).castSucc)..(nodes (Fin.last (m + 1))), g t := fun g hg ↦ by
      simpa only [nd, Function.comp_apply, Fin.castSucc_zero, ← Fin.succ_last m] using
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_nodes_ode_open nd fun j ↦ by
            simpa only [nd, Function.comp_apply, Fin.succ_castSucc] using hg j.castSucc)
          (hg (Fin.last m))).symm
    rw [hsp g₁ hg₁, hsp g₂ hg₂, ih (fun j ↦ by
        simpa only [nd, Function.comp_apply, Fin.succ_castSucc] using hnodes j.castSucc)
      (fun j ↦ by simpa only [nd, Function.comp_apply, Fin.succ_castSucc] using hg₁ j.castSucc)
      (fun j ↦ by simpa only [nd, Function.comp_apply, Fin.succ_castSucc] using hg₂ j.castSucc)
      (fun j t ht ↦ by
        simpa only [nd, Function.comp_apply, Fin.succ_castSucc] using heq j.castSucc t ht),
      ← Fin.succ_last m,
      intervalIntegral.integral_congr_Ioo_of_le (hnodes (Fin.last m)) (heq (Fin.last m))]

private theorem intervalIntegrable_Icc_Ioo_ode_open {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b :=
  (hg.intervalIntegrable_of_Icc hab).congr_uIoo
    (fun t ht ↦ (heq t (Set.uIoo_of_le hab ▸ ht)).symm)

private theorem nodes_Icc_subset_Icc_ode_open {N : ℕ} {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T) (k : Fin N) :
    Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T := by
  have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
  exact fun _ ht ↦ ⟨(h0 ▸ hmono (Fin.zero_le k.castSucc)).trans ht.1,
    ht.2.trans (hlast ▸ hmono (Fin.le_last k.succ))⟩

private theorem continuousOn_eval_ode_open {n m k : ℕ} {T : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U) :
    ContinuousOn (fun t ↦ F (y t) (z t) t) (Set.Icc 0 T) :=
  hF.continuousOn.comp (hy.prodMk (hz.prodMk continuousOn_id)) hmem

private theorem seg_endpoint_mem_ode_open {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (y t, z t, t) ∈ U ∧ (Y t, Z t, t) ∈ U :=
  ⟨by simpa only [secantPoint_one] using hseg t ht 1 ⟨zero_le_one, le_rfl⟩,
    by simpa only [secantPoint_zero] using hseg t ht 0 ⟨le_rfl, zero_le_one⟩⟩

private theorem continuousOn_adjoint_apply_ode_open {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {s : Set ℝ} {A : ℝ → H₁ →L[ℝ] H₂}
    {v : ℝ → H₂} (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ (A t).adjoint (v t)) s := by
  let adj : (H₁ →L[ℝ] H₂) →L[ℝ] (H₂ →L[ℝ] H₁) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁)
      (F := H₂)).toContinuousLinearEquiv.toContinuousLinearMap
  exact (adj.continuous.comp_continuousOn hA).clm_apply hv

/-! ### 2. Open-Domain Adjoint ODE Continuity Extension & Error Representations -/

/-- Extending an open-domain index-reduced adjoint ODE solution from `[0, T)` to `[0, T]` (`0 <
T`) by continuity when `f, h` are `C^1` on open
domains containing the joint secant segments, `y, Y, z, Z, \psi^y, \psi^z` are continuous on
`[0, T]`, and `\nu^{(y)}, \nu^{(z)}` are `C^1`. -/
theorem isAdjointODESol_of_Ico_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUh : IsOpen Uh) {T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy : ContDiff ℝ 1 νy) (hνz : ContDiff ℝ 1 νz)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hico : ∀ t ∈ Set.Ico (0 : ℝ) T,
      -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
        (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
      -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
        (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t) :
    IsAdjointODESol f h T y Y z Z ψy ψz νy νz := by
  have hνy_cont : ContinuousOn νy (Set.Icc 0 T) := hνy.continuous.continuousOn
  have hνz_cont : ContinuousOn νz (Set.Icc 0 T) := hνz.continuous.continuousOn
  have hR₁ : ContinuousOn (fun t ↦ (secantBarFst f y Y z Z t).adjoint (νy t) +
      (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply_ode_open
      (continuousOn_secantBarFst_on hUf hf hy_cont hY_cont hz_cont hZ_cont hsegF) hνy_cont).add
      (continuousOn_adjoint_apply_ode_open
        (continuousOn_secantBarFst_on hUh hh hy_cont hY_cont hz_cont hZ_cont hsegH) hνz_cont)).add
      hψy_cont
  have hR₂ : ContinuousOn (fun t ↦ (secantBarSnd f y Y z Z t).adjoint (νy t) +
      (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply_ode_open
      (continuousOn_secantBarSnd_on hUf hf hy_cont hY_cont hz_cont hZ_cont hsegF) hνy_cont).add
      (continuousOn_adjoint_apply_ode_open
        (continuousOn_secantBarSnd_on hUh hh hy_cont hY_cont hz_cont hZ_cont hsegH) hνz_cont)).add
      hψz_cont
  have hsub : Set.Icc (0 : ℝ) T ⊆ closure (Set.Ico (0 : ℝ) T) := (closure_Ico hT.ne).symm.subset
  exact fun t ht ↦ ⟨Set.EqOn.of_subset_closure (fun s hs ↦ (hico s hs).1)
      (hνy.continuous_deriv le_rfl).neg.continuousOn hR₁ Set.Ico_subset_Icc_self hsub ht,
    Set.EqOn.of_subset_closure (fun s hs ↦ (hico s hs).2)
      (hνz.continuous_deriv le_rfl).neg.continuousOn hR₂ Set.Ico_subset_Icc_self hsub ht⟩

private theorem l2TimeInner_secantBar_adjoint_add_on {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    {T : ℝ} (hT : 0 ≤ T) {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin k)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) :
    l2TimeInner 0 T (fun t ↦ (secantBarFst F y Y z Z t).adjoint (φ t)) (fun t ↦ y t - Y t) +
      l2TimeInner 0 T (fun t ↦ (secantBarSnd F y Y z Z t).adjoint (φ t)) (fun t ↦ z t - Z t) =
      l2TimeInner 0 T φ (fun t ↦ F (y t) (z t) t - F (Y t) (Z t) t) := by
  rw [l2TimeInner_adjoint_apply, l2TimeInner_adjoint_apply, l2TimeInner_def, l2TimeInner_def,
    l2TimeInner_def]
  have hi1 : IntervalIntegrable
      (fun t ↦ inner ℝ (φ t) (secantBarFst F y Y z Z t (y t - Y t))) volume 0 T :=
    (hφ.inner ((continuousOn_secantBarFst_on hU hF hy hY hz hZ hseg).clm_apply
      (hy.sub hY))).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable
      (fun t ↦ inner ℝ (φ t) (secantBarSnd F y Y z Z t (z t - Z t))) volume 0 T :=
    (hφ.inner ((continuousOn_secantBarSnd_on hU hF hy hY hz hZ hseg).clm_apply
      (hz.sub hZ))).intervalIntegrable_of_Icc hT
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  rw [← inner_add_right, secantBarFst_add_secantBarSnd_apply_sub_on hU hF (hseg t ht)]

private theorem ode_adjoint_forcing_split_on {n N : ℕ} {T : ℝ}
    {nodes : Fin (N + 1) → ℝ} (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T)
    (hsub_Icc : ∀ k : Fin N, Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T)
    (hT_nonneg : 0 ≤ T) {ψ u₁ u₂ ν₁ e : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₁_cont : ContinuousOn u₁ (Set.Icc 0 T)) (hu₂_cont : ContinuousOn u₂ (Set.Icc 0 T))
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 T)) (he_cont : ContinuousOn e (Set.Icc 0 T))
    (hint_dν : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv ν₁ t) (e t)) volume (nodes k.castSucc) (nodes k.succ))
    (heq : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      -deriv ν₁ t = u₁ t + u₂ t + ψ t) :
    l2TimeInner 0 T ψ e =
      l2TimeInner 0 T (fun t ↦ -deriv ν₁ t) e -
        l2TimeInner 0 T u₁ e - l2TimeInner 0 T u₂ e := by
  have hpiece : ∀ {u : ℝ → EuclideanSpace ℝ (Fin n)}, ContinuousOn u (Set.Icc 0 T) →
      ∀ k : Fin N, IntervalIntegrable (fun t ↦ inner ℝ (u t) (e t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun hu k ↦
    ((hu.mono (hsub_Icc k)).inner (he_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc (hnodes k)
  have hf₁ : IntervalIntegrable (fun t ↦ inner ℝ (u₁ t) (e t)) volume 0 T :=
    (hu₁_cont.inner he_cont).intervalIntegrable_of_Icc hT_nonneg
  have hf₂ : IntervalIntegrable (fun t ↦ inner ℝ (u₂ t) (e t)) volume 0 T :=
    (hu₂_cont.inner he_cont).intervalIntegrable_of_Icc hT_nonneg
  have hfψ : IntervalIntegrable (fun t ↦ inner ℝ (ψ t) (e t)) volume 0 T :=
    (hψ_cont.inner he_cont).intervalIntegrable_of_Icc hT_nonneg
  have heq_nodes := intervalIntegral_eq_on_Ioo_nodes_ode_open hnodes hint_dν
    (fun k ↦ ((hpiece hu₁_cont k).add (hpiece hu₂_cont k)).add (hpiece hψ_cont k))
    (fun k t ht ↦ by rw [heq k t ht]; simp only [inner_add_left])
  rw [h0, hlast, intervalIntegral.integral_add (hf₁.add hf₂) hfψ,
    intervalIntegral.integral_add hf₁ hf₂] at heq_nodes
  simp only [l2TimeInner_def]; linarith

private theorem ode_component_residual_on {n N : ℕ}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T)
    (hsub_Icc : ∀ k : Fin N, Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T)
    (hT_nonneg : 0 ≤ T) {y Y Fy FY ν : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hode_y : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = Fy t)
    (hFy_cont : ContinuousOn Fy (Set.Icc 0 T)) (hFY_cont : ContinuousOn FY (Set.Icc 0 T))
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hint_dey : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (ν t) (deriv (fun s ↦ y s - Y s) t)) volume
      (nodes k.castSucc) (nodes k.succ)) :
    l2TimeInner 0 T ν (deriv (fun s ↦ y s - Y s)) -
      l2TimeInner 0 T ν (fun t ↦ Fy t - FY t) =
      l2TimeInner 0 T ν (fun t ↦ FY t - deriv Y t) := by
  have hi_err : IntervalIntegrable (fun t ↦ inner ℝ (ν t) (Fy t - FY t)) volume 0 T :=
    (hν_cont.inner (hFy_cont.sub hFY_cont)).intervalIntegrable_of_Icc hT_nonneg
  have hfull_dey : IntervalIntegrable
      (fun t ↦ inner ℝ (ν t) (deriv (fun s ↦ y s - Y s) t)) volume 0 T :=
    h0 ▸ hlast ▸ intervalIntegrable_nodes_ode_open nodes hint_dey
  have heq_sub := intervalIntegral_eq_on_Ioo_nodes_ode_open
    (g₂ := fun t ↦ inner ℝ (ν t) (FY t - deriv Y t)) hnodes
    (fun k ↦ (hint_dey k).sub (hi_err.mono_set
      (by rw [Set.uIcc_of_le (hnodes k), Set.uIcc_of_le hT_nonneg]; exact hsub_Icc k)))
    (fun k ↦ by
      obtain ⟨dY, hdY_cont, hdY_eq⟩ := hY_c1 k
      refine intervalIntegrable_Icc_Ioo_ode_open (hnodes k)
        ((hν_cont.mono (hsub_Icc k)).inner ((hFY_cont.mono (hsub_Icc k)).sub hdY_cont))
        (fun t ht ↦ ?_)
      simp only [Pi.sub_apply]; rw [(hdY_eq t ht).deriv])
    (fun k t ht ↦ by
      obtain ⟨dY, _, hdY_eq⟩ := hY_c1 k
      have ht_Icc := hsub_Icc k (Set.Ioo_subset_Icc_self ht)
      have hsub_d : HasDerivAt (fun s ↦ y s - Y s) (deriv y t - dY t) t :=
        (hy_diff t ht_Icc).hasDerivAt.sub (hdY_eq t ht)
      rw [hsub_d.deriv, (hdY_eq t ht).deriv, hode_y t ht_Icc, ← inner_sub_right]
      congr 1; abel)
  rw [h0, hlast, intervalIntegral.integral_sub hfull_dey hi_err] at heq_sub
  rw [l2TimeInner_def, l2TimeInner_def, l2TimeInner_def]; exact heq_sub

private theorem hint_deriv_err_piecewise {n N : ℕ} {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (hsub_Icc : ∀ k : Fin N, Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc (0 : ℝ) T)
    {y Y Fy ν : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = Fy t)
    (hFy_cont : ContinuousOn Fy (Set.Icc 0 T))
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t) (k : Fin N) :
    IntervalIntegrable (fun t ↦ inner ℝ (ν t) (deriv (fun s ↦ y s - Y s) t)) volume
      (nodes k.castSucc) (nodes k.succ) := by
  obtain ⟨dY, hdY_cont, hdY_eq⟩ := hY_c1 k
  refine intervalIntegrable_Icc_Ioo_ode_open (hnodes k)
    ((hν_cont.mono (hsub_Icc k)).inner
      (((hFy_cont.congr (fun t ht ↦ hode t ht)).mono (hsub_Icc k)).sub hdY_cont))
    (fun t ht ↦ ?_)
  have hsub_d : HasDerivAt (fun s ↦ y s - Y s) (deriv y t - dY t) t :=
    (hy_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).hasDerivAt.sub (hdY_eq t ht)
  simp only [Pi.sub_apply]; rw [hsub_d.deriv]

/-- Open-domain unified index-reduced adjoint ODE error representation. -/
theorem adjoint_ode_combined_qoi_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiIntervalError T ψy ψz y Y z Z + qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
  obtain ⟨hnodes, h0, hlast, hadj_eq⟩ := hadj
  have hT_nonneg : 0 ≤ T := by
    linarith [h0 ▸ hlast ▸ (Fin.monotone_iff_le_succ.mpr hnodes) (Fin.zero_le (Fin.last N))]
  have hsub_Icc := nodes_Icc_subset_Icc_ode_open hnodes h0 hlast
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun t ht ↦ (DifferentiableAt.continuousAt (hy_diff t ht)).continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    fun t ht ↦ (DifferentiableAt.continuousAt (hz_diff t ht)).continuousWithinAt
  have hey_cont : ContinuousOn (fun t ↦ y t - Y t) (Set.Icc 0 T) := hy_cont.sub hY_cont
  have hez_cont : ContinuousOn (fun t ↦ z t - Z t) (Set.Icc 0 T) := hz_cont.sub hZ_cont
  have hfy_cont := continuousOn_adjoint_apply_ode_open
    (continuousOn_secantBarFst_on hUf hf hy_cont hY_cont hz_cont hZ_cont hsegF) hνy_cont
  have hhy_cont := continuousOn_adjoint_apply_ode_open
    (continuousOn_secantBarFst_on hUh hh hy_cont hY_cont hz_cont hZ_cont hsegH) hνz_cont
  have hfz_cont := continuousOn_adjoint_apply_ode_open
    (continuousOn_secantBarSnd_on hUf hf hy_cont hY_cont hz_cont hZ_cont hsegF) hνy_cont
  have hhz_cont := continuousOn_adjoint_apply_ode_open
    (continuousOn_secantBarSnd_on hUh hh hy_cont hY_cont hz_cont hZ_cont hsegH) hνz_cont
  have hFy_cont := continuousOn_eval_ode_open hf hy_cont hz_cont
    (fun t ht ↦ (seg_endpoint_mem_ode_open hsegF ht).1)
  have hFY_cont := continuousOn_eval_ode_open hf hY_cont hZ_cont
    (fun t ht ↦ (seg_endpoint_mem_ode_open hsegF ht).2)
  have hHy_cont := continuousOn_eval_ode_open hh hy_cont hz_cont
    (fun t ht ↦ (seg_endpoint_mem_ode_open hsegH ht).1)
  have hHY_cont := continuousOn_eval_ode_open hh hY_cont hZ_cont
    (fun t ht ↦ (seg_endpoint_mem_ode_open hsegH ht).2)
  have hint_dνy : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv νy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ) :=
    fun k ↦ intervalIntegrable_Icc_Ioo_ode_open (hnodes k)
      ((((hfy_cont.add hhy_cont).add hψy_cont).mono (hsub_Icc k)).inner
        (hey_cont.mono (hsub_Icc k)))
      (fun t ht ↦ by simp only [Pi.add_apply]; rw [(hadj_eq k t ht).1])
  have hint_dνz : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv νz t) (z t - Z t)) volume (nodes k.castSucc) (nodes k.succ) :=
    fun k ↦ intervalIntegrable_Icc_Ioo_ode_open (hnodes k)
      ((((hfz_cont.add hhz_cont).add hψz_cont).mono (hsub_Icc k)).inner
        (hez_cont.mono (hsub_Icc k)))
      (fun t ht ↦ by simp only [Pi.add_apply]; rw [(hadj_eq k t ht).2])
  have hint_dey := hint_deriv_err_piecewise hnodes hsub_Icc hy_diff (fun t ht ↦ (hode t ht).1)
    hFy_cont hνy_cont hY_c1
  have hint_dez := hint_deriv_err_piecewise hnodes hsub_Icc hz_diff (fun t ht ↦ (hode t ht).2)
    hHy_cont hνz_cont hZ_c1
  have hψy_split := ode_adjoint_forcing_split_on hnodes h0 hlast hsub_Icc hT_nonneg
    hfy_cont hhy_cont hψy_cont hey_cont hint_dνy (fun k t ht ↦ (hadj_eq k t ht).1)
  have hψz_split := ode_adjoint_forcing_split_on hnodes h0 hlast hsub_Icc hT_nonneg
    hfz_cont hhz_cont hψz_cont hez_cont hint_dνz (fun k t ht ↦ (hadj_eq k t ht).2)
  have hibp_y := l2TimeInner_neg_deriv_left_piecewise (e := fun t ↦ y t - Y t)
    hnodes (h0 ▸ hlast ▸ hνy_cont) (h0 ▸ hlast ▸ hey_cont) hνy_diff
    (fun k t ht ↦ (hy_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).sub
      (let ⟨_, _, hdY_eq⟩ := hY_c1 k; (hdY_eq t ht).differentiableAt))
    hint_dνy hint_dey
  rw [h0, hlast] at hibp_y
  have hibp_z := l2TimeInner_neg_deriv_left_piecewise (e := fun t ↦ z t - Z t)
    hnodes (h0 ▸ hlast ▸ hνz_cont) (h0 ▸ hlast ▸ hez_cont) hνz_diff
    (fun k t ht ↦ (hz_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).sub
      (let ⟨_, _, hdZ_eq⟩ := hZ_c1 k; (hdZ_eq t ht).differentiableAt))
    hint_dνz hint_dez
  rw [h0, hlast] at hibp_z
  have hres_y := ode_component_residual_on hnodes h0 hlast hsub_Icc hT_nonneg
    hy_diff (fun t ht ↦ (hode t ht).1) hFy_cont hFY_cont hνy_cont hY_c1 hint_dey
  have hres_z := ode_component_residual_on hnodes h0 hlast hsub_Icc hT_nonneg
    hz_diff (fun t ht ↦ (hode t ht).2) hHy_cont hHY_cont hνz_cont hZ_c1 hint_dez
  have hsec_f := l2TimeInner_secantBar_adjoint_add_on
    hUf hf hT_nonneg hy_cont hY_cont hz_cont hZ_cont hνy_cont hsegF
  have hsec_h := l2TimeInner_secantBar_adjoint_add_on
    hUh hh hT_nonneg hy_cont hY_cont hz_cont hZ_cont hνz_cont hsegH
  rw [qoiIntervalError_def, qoiTerminalError_def,
    l2TimeInner_comm 0 T (fun t ↦ y t - Y t) ψy, l2TimeInner_comm 0 T (fun t ↦ z t - Z t) ψz,
    hψy_split, hψz_split, hibp_y, hibp_z, ← hνyT, ← hνzT, real_inner_comm (y T - Y T) (νy T),
    real_inner_comm (z T - Z T) (νz T)]
  linarith

/-- Open-domain cumulative interval QoI error representation via the index-reduced adjoint ODE. -/
theorem adjoint_ode_qoiInterval_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
  have hcomb := adjoint_ode_combined_qoi_error_on hUf hUh hf hh hy_diff hz_diff hode
    hY_cont hZ_cont hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff
    hsegF hsegH hadj hνyT hνzT
  simpa only [qoiTerminalError_zero_ζy, inner_zero_right, add_zero] using hcomb

/-- Open-domain terminal QoI error representation via the index-reduced adjoint ODE. -/
theorem adjoint_ode_qoiTerminal_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
  have hcomb := adjoint_ode_combined_qoi_error_on hUf hUh hf hh hy_diff hz_diff hode
    hY_cont hZ_cont hY_c1 hZ_c1 continuousOn_const continuousOn_const hνy_cont hνz_cont
    hνy_diff hνz_diff hsegF hsegH hadj hνyT hνzT
  simpa only [qoiIntervalError_zero_ψy, l2TimeInner_zero_right, zero_add] using hcomb

/-- Open-domain specialization of `adjoint_ode_qoiInterval_error_on` to a semi-explicit index-1
DAE via `h = index1ZDot f g`. -/
theorem adjoint_ode_index1_qoiInterval_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index1ZDot f g p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f (index1ZDot f g) T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index1ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiInterval_error_on hUf hUh hf hh hy_diff hz_diff
    ((isSemiExplicitDAESol_iff_reducedODE_on hUg hT hg
      (fun _ ht ↦ (seg_endpoint_mem_ode_open hsegG ht).1) hy_diff hz_diff hunit).mp hsol).2
    hY_cont hZ_cont hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff
    hsegF hsegH hadj hνyT hνzT

/-- Open-domain specialization of `adjoint_ode_qoiTerminal_error_on` to a semi-explicit index-1
DAE via `h = index1ZDot f g`. -/
theorem adjoint_ode_index1_qoiTerminal_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf Ug Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) Ug)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index1ZDot f g p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Ug)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f (index1ZDot f g) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index1ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiTerminal_error_on hUf hUh hf hh hy_diff hz_diff
    ((isSemiExplicitDAESol_iff_reducedODE_on hUg hT hg
      (fun _ ht ↦ (seg_endpoint_mem_ode_open hsegG ht).1) hy_diff hz_diff hunit).mp hsol).2
    hY_cont hZ_cont hY_c1 hZ_c1 hνy_cont hνz_cont hνy_diff hνz_diff
    hsegF hsegH hadj hνyT hνzT

private theorem hessenberg_reduced_ode_on {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug) {T : ℝ}
    (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)))
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ Ug) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = index2ZDot f g (y t) (z t) t := by
  let π : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦ (p.1, p.2.2)
  have hπ_cd : ContDiff ℝ 2 π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ Uf ∩ π ⁻¹' Ug := fun t ht ↦
    ⟨(seg_endpoint_mem_ode_open hsegF ht).1, by
      simpa only [Set.mem_preimage, π, secantPoint_one] using hsegG t ht 1 ⟨zero_le_one, le_rfl⟩⟩
  exact ((isHessenbergDAESol_iff_reducedODE_on (hUf.inter (hUg.preimage hπ_cd.continuous)) hT
    (hf.mono Set.inter_subset_left)
    ((hg.comp hπ_cd.contDiffOn (fun _ hp ↦ hp)).mono Set.inter_subset_right)
    hmem hy_diff hz_diff hunit).mp hsol).2

/-- Open-domain specialization of `adjoint_ode_qoiInterval_error_on` to a Hessenberg index-2 DAE
via `h = index2ZDot f g`. -/
theorem adjoint_ode_index2_qoiInterval_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index2ZDot f g p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ Ug)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f (index2ZDot f g) T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index2ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiInterval_error_on hUf hUh hf hh hy_diff hz_diff
    (hessenberg_reduced_ode_on hUf hUg hT hf hg hy_diff hz_diff hsol hunit hsegF hsegG)
    hY_cont hZ_cont hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff
    hsegF hsegH hadj hνyT hνzT

/-- Open-domain specialization of `adjoint_ode_qoiTerminal_error_on` to a Hessenberg index-2 DAE
via `h = index2ZDot f g`. -/
theorem adjoint_ode_index2_qoiTerminal_error_on {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {Uh : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    (hUf : IsOpen Uf) (hUg : IsOpen Ug) (hUh : IsOpen Uh) {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hT : 0 < T)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    (hh : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index2ZDot f g p.1 p.2.1 p.2.2) Uh)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hsegF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf)
    (hsegG : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, t) ∈ Ug)
    (hsegH : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uh)
    (hadj : IsPiecewiseAdjointODESol f (index2ZDot f g) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index2ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiTerminal_error_on hUf hUh hf hh hy_diff hz_diff
    (hessenberg_reduced_ode_on hUf hUg hT hf hg hy_diff hz_diff hsol hunit hsegF hsegG)
    hY_cont hZ_cont hY_c1 hZ_c1 hνy_cont hνz_cont hνy_diff hνz_diff
    hsegF hsegH hadj hνyT hνzT

end OpenAdjointODEError

end Papers.arxiv_2507_03712
