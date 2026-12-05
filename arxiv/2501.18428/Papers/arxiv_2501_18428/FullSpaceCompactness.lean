module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.PeriodicLimitPassage

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.AELeOfIntegral

/-!
# Full-Space Diagonal Compactness, Positivity, and Kernel Tail Passage (`P_k → ∞`)

This module formalizes the full-space compactness and nonlocal-velocity limit tools for the second
limit stage (`k → ∞`, `P_k → ∞`) of Proposition 1 (`\label{prop.PMinfty}`, Appendix B of
`arXiv:2501.18428`) under standard Lean axioms:

1. `exists_subseq_tendstoUniformlyOn_compact_Icc`: Cantor diagonal Arzelà–Ascoli extraction on all
   compact space-time boxes `[-R, R] × [0, T]`, producing a globally continuous time-clamped limit
   `v : ℝ × ℝ → ℝ`.
2. `integrableOn_univ_Ioo_of_slicewise_l1_bound` and
   `ae_nonneg_of_forall_integral_mul_nonneg_univ_Ioo`: global `L¹` integrability and weak a.e.
   nonnegativity on `ℝ × (0, T)`.
3. `tendstoUniformlyOn_periodicConv_sub_tail_nonlocalConv`: sharp compact-box uniform convergence
   of `(K^{P_k} ∗ u_k) - 4 * kernelTailMass K P_k * u_k` to `nonlocalConv K (fun z ↦ v (z, t)) x`
   from `K ∈ L¹(ℝ)`, `P_k → ∞`, and local uniform convergence `u_k → v`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Appendix B (`\label{app.proofPMinfty}`), Step 2 (`main.tex` lines 1457–1515):
  `exists_subseq_tendstoUniformlyOn_compact_Icc`,
  `tendstoUniformlyOn_periodicConv_sub_tail_nonlocalConv`.

## Formalization notes

* Rather than deducing global `L^∞(ℝ × (0, T))` convergence (`main.tex` line 1505) from local
  uniform convergence, `tendstoUniformlyOn_periodicConv_sub_tail_nonlocalConv` obtains uniform
  convergence on every compact cylinder `[-R₀, R₀] × [0, T]` by splitting `K ∈ L¹(ℝ)` into a
  compact core `[-M, M]` and an `L¹` tail `(Ioc (-M) M)ᶜ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### 1. Cantor Diagonal Arzelà–Ascoli Extraction on Compact Boxes `[-R, R] × [0, T]` -/

private structure DiagBoxState (T C_mod : ℝ) (F : ℕ → ℝ × ℝ → ℝ) (n : ℕ) where
  σ : ℕ → ℕ
  g : ℝ × ℝ → ℝ
  strictMono : StrictMono σ
  contOn : ContinuousOn g (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Icc 0 T)
  unifOn : TendstoUniformlyOn (fun k p ↦ F (σ k) p) g atTop
    (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Icc 0 T)

private noncomputable def buildDiagBox {T α C_mod : ℝ} (hC : 0 ≤ C_mod)
    {F : ℕ → ℝ × ℝ → ℝ} (hF_cont : ∀ m, Continuous (F m))
    (hF_linf : ∀ m x t, |F m (x, t)| ≤ α)
    (hF_mod : ∀ m {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |F m (x₂, t₂) - F m (x₁, t₁)| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) :
    (n : ℕ) → DiagBoxState T C_mod F n
  | 0 =>
    let hex := exists_subseq_tendstoUniformly_Icc_box (R := ((0 : ℕ) : ℝ) + 1) (T := T) (α := α) hC
      hF_cont (fun m p _ ↦ hF_linf m p.1 p.2)
      (fun m _ _ hp₁ hp₂ ↦ hF_mod m hp₁.2 hp₂.2)
    ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
      (Classical.choose_spec (Classical.choose_spec hex)).1,
      (Classical.choose_spec (Classical.choose_spec hex)).2.1,
      (Classical.choose_spec (Classical.choose_spec hex)).2.2⟩
  | n + 1 =>
    let prev := buildDiagBox hC hF_cont hF_linf hF_mod n
    let hex := exists_subseq_tendstoUniformly_Icc_box (R := ((n + 1 : ℕ) : ℝ) + 1) (T := T)
      (α := α) hC (fun k ↦ hF_cont (prev.σ k)) (fun k p _ ↦ hF_linf (prev.σ k) p.1 p.2)
      (fun k _ _ hp₁ hp₂ ↦ hF_mod (prev.σ k) hp₁.2 hp₂.2)
    let ψ := Classical.choose hex
    let g := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    ⟨prev.σ ∘ ψ, g, prev.strictMono.comp hspec.1, hspec.2.1, hspec.2.2⟩

private lemma diagBox_step_subseq {T α C_mod : ℝ} (hC : 0 ≤ C_mod)
    {F : ℕ → ℝ × ℝ → ℝ} (hF_cont : ∀ m, Continuous (F m))
    (hF_linf : ∀ m x t, |F m (x, t)| ≤ α)
    (hF_mod : ∀ m {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |F m (x₂, t₂) - F m (x₁, t₁)| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) (n : ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (buildDiagBox hC hF_cont hF_linf hF_mod (n + 1)).σ =
        (buildDiagBox hC hF_cont hF_linf hF_mod n).σ ∘ ψ := by
  let prev := buildDiagBox hC hF_cont hF_linf hF_mod n
  let hex := exists_subseq_tendstoUniformly_Icc_box (R := ((n + 1 : ℕ) : ℝ) + 1) (T := T)
    (α := α) hC (fun k ↦ hF_cont (prev.σ k)) (fun k p _ ↦ hF_linf (prev.σ k) p.1 p.2)
    (fun k p₁ p₂ hp₁ hp₂ ↦ hF_mod (prev.σ k) hp₁.2 hp₂.2)
  exact ⟨Classical.choose hex, (Classical.choose_spec (Classical.choose_spec hex)).1, rfl⟩

private lemma diagBox_le_subseq {T α C_mod : ℝ} (hC : 0 ≤ C_mod)
    {F : ℕ → ℝ × ℝ → ℝ} (hF_cont : ∀ m, Continuous (F m))
    (hF_linf : ∀ m x t, |F m (x, t)| ≤ α)
    (hF_mod : ∀ m {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |F m (x₂, t₂) - F m (x₁, t₁)| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|))
    {n m : ℕ} (hnm : n ≤ m) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (buildDiagBox hC hF_cont hF_linf hF_mod m).σ =
        (buildDiagBox hC hF_cont hF_linf hF_mod n).σ ∘ ρ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => exact ⟨id, strictMono_id, rfl⟩
  | succ d ih =>
    obtain ⟨ρ₁, hρ₁, hσ₁⟩ := ih (Nat.le_add_right n d)
    obtain ⟨ψ, hψ, hσ₂⟩ := diagBox_step_subseq hC hF_cont hF_linf hF_mod (n + d)
    refine ⟨ρ₁ ∘ ψ, hρ₁.comp hψ, ?_⟩
    rw [← Nat.add_assoc, hσ₂, hσ₁, Function.comp_assoc]

/-- Cantor diagonal Arzelà–Ascoli compactness on all compact boxes `[-R, R] × [0, T]`:
extracts a strictly increasing subsequence `φ` and a globally continuous, time-clamped function `v`
such that `F (φ k) → v` uniformly on `Icc (-R) R ×ˢ Icc 0 T` for every `R : ℝ`. -/
theorem exists_subseq_tendstoUniformlyOn_compact_Icc
    {T α C_mod : ℝ} (hT : 0 < T) (hC : 0 ≤ C_mod)
    {F : ℕ → ℝ × ℝ → ℝ} (hF_cont : ∀ m, Continuous (F m))
    (hF_linf : ∀ m x t, |F m (x, t)| ≤ α)
    (hF_mod : ∀ m {x₁ x₂ t₁ t₂}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |F m (x₂, t₂) - F m (x₁, t₁)| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      Continuous v ∧
      (∀ x t, v (x, t) = v (x, min (max t 0) T)) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun k p ↦ F (φ k) p) v atTop
        (Icc (-R) R ×ˢ Icc 0 T)) := by
  let st := buildDiagBox hC hF_cont hF_linf hF_mod
  let φ : ℕ → ℕ := fun k ↦ (st k).σ k
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨ψ, hψ, hσ⟩ := diagBox_step_subseq hC hF_cont hF_linf hF_mod k
    change (st k).σ k < (st (k + 1)).σ (k + 1)
    rw [hσ, Function.comp_apply]
    exact (st k).strictMono (lt_of_lt_of_le (Nat.lt_succ_self k) (hψ.id_le (k + 1)))
  let box : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Icc 0 T
  have hbox_mono : ∀ {n m : ℕ}, n ≤ m → box n ⊆ box m := fun {n m} hnm ↦
    prod_mono (Icc_subset_Icc (by gcongr) (by gcongr)) Subset.rfl
  have hcompat : ∀ {n m : ℕ} {p : ℝ × ℝ}, n ≤ m → p ∈ box n → (st n).g p = (st m).g p := by
    intro n m p hnm hp
    obtain ⟨ρ, hρ, hσm⟩ := diagBox_le_subseq hC hF_cont hF_linf hF_mod hnm
    have ht1 : Tendsto (fun k ↦ F ((st m).σ k) p) atTop (𝓝 ((st n).g p)) := by
      have h1 := ((st n).unifOn.tendsto_at hp).comp hρ.tendsto_atTop
      exact h1.congr fun k ↦ by dsimp only [Function.comp_def]; rw [hσm, Function.comp_apply]
    have ht2 : Tendsto (fun k ↦ F ((st m).σ k) p) atTop (𝓝 ((st m).g p)) :=
      (st m).unifOn.tendsto_at (hbox_mono hnm hp)
    exact tendsto_nhds_unique ht1 ht2
  let clampT : ℝ → ℝ := fun t ↦ min (max t 0) T
  let v : ℝ × ℝ → ℝ := fun p ↦ (st (Nat.ceil |p.1|)).g (p.1, clampT p.2)
  have hv_eq_on : ∀ (m : ℕ) (p : ℝ × ℝ), p ∈ box m → v p = (st m).g p := by
    intro m p hp
    have hceil : |p.1| ≤ (Nat.ceil |p.1| : ℝ) + 1 :=
      (Nat.le_ceil |p.1|).trans (by linarith)
    have hclamp_eq : clampT p.2 = p.2 := by
      dsimp only [clampT]
      rw [max_eq_left hp.2.1, min_eq_left hp.2.2]
    have hp_eq : (p.1, clampT p.2) = p := Prod.ext rfl hclamp_eq
    dsimp only [v]
    rw [hp_eq]
    rcases le_total (Nat.ceil |p.1|) m with hle | hge
    · exact hcompat hle ⟨abs_le.1 hceil, hp.2⟩
    · exact (hcompat hge hp).symm
  have hv_clamp : ∀ x t, v (x, t) = v (x, min (max t 0) T) := fun x t ↦ by
    dsimp only [v, clampT]
    rw [max_eq_left (le_min (le_max_right t 0) hT.le), min_eq_left (min_le_right _ _)]
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro p₀
    set m : ℕ := Nat.ceil (|p₀.1| + 1)
    have hm_ge : |p₀.1| + 1 ≤ (m : ℝ) := Nat.le_ceil _
    let U : Set (ℝ × ℝ) := Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) ×ˢ univ
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have hp₀_U : p₀ ∈ U := by
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · linarith [neg_abs_le p₀.1]
      · linarith [le_abs_self p₀.1]
    have hproj_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1, clampT p.2)) :=
      continuous_fst.prodMk
        ((continuous_snd.max continuous_const).min continuous_const)
    have hproj_mem : ∀ p ∈ U, (p.1, clampT p.2) ∈ box m := fun p hp ↦
      ⟨Ioo_subset_Icc_self hp.1, ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩⟩
    have hcont_m : ContinuousOn (fun p : ℝ × ℝ ↦ (st m).g (p.1, clampT p.2)) U :=
      (st m).contOn.comp hproj_cont.continuousOn hproj_mem
    have heq_U : EqOn v (fun p : ℝ × ℝ ↦ (st m).g (p.1, clampT p.2)) U := fun p hp ↦ by
      rw [hv_clamp p.1 p.2]
      exact hv_eq_on m (p.1, clampT p.2) (hproj_mem p hp)
    exact (hcont_m.congr heq_U).continuousAt (hU_open.mem_nhds hp₀_U)
  have hunif : ∀ R : ℝ, TendstoUniformlyOn (fun k p ↦ F (φ k) p) v atTop
      (Icc (-R) R ×ˢ Icc 0 T) := by
    intro R
    set m : ℕ := Nat.ceil (max R 0)
    have hm_ge : R ≤ (m : ℝ) + 1 := (le_max_left R 0).trans ((Nat.le_ceil _).trans (by linarith))
    have hsub : Icc (-R) R ×ˢ Icc 0 T ⊆ box m :=
      prod_mono (Icc_subset_Icc (by linarith) hm_ge) Subset.rfl
    have hunif_m : TendstoUniformlyOn (fun k p ↦ F (φ k) p) (st m).g atTop (box m) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 (st m).unifOn) ε hε)
      refine eventually_atTop.2 ⟨max m K₀, fun k hk p hp ↦ ?_⟩
      obtain ⟨ρ, hρ, hσk⟩ := diagBox_le_subseq hC hF_cont hF_linf hF_mod
        ((le_max_left m K₀).trans hk)
      have hφk : φ k = (st m).σ (ρ k) := by
        dsimp only [φ]; rw [hσk, Function.comp_apply]
      rw [hφk]
      exact hK₀ (ρ k) (((le_max_right m K₀).trans hk).trans (hρ.id_le k)) p hp
    have heq : EqOn (st m).g v (Icc (-R) R ×ˢ Icc 0 T) := fun p hp ↦
      (hv_eq_on m p (hsub hp)).symm
    exact (hunif_m.mono hsub).congr_right heq
  exact ⟨φ, v, hφ, hv_cont, hv_clamp, hunif⟩

/-! ### 2. Global `L¹` Slice Integrability and Weak Nonnegativity on `ℝ × (0, T)` -/

/-- Global slicewise `L¹` bound over `ℝ` implies `IntegrableOn f (univ ×ˢ Ioo 0 T) volume`. -/
theorem integrableOn_univ_Ioo_of_slicewise_l1_bound {T A : ℝ}
    {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hf_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ f (x, t)) univ volume ∧
      (∫ x in (univ : Set ℝ), |f (x, t)|) ≤ A) :
    IntegrableOn f (univ ×ˢ Ioo 0 T) volume := by
  let μI : Measure ℝ := volume.restrict univ
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μΩ : Measure (ℝ × ℝ) := volume.restrict (univ ×ˢ Ioo 0 T)
  have hμΩ : μΩ = μI.prod μT := (Measure.prod_restrict univ (Ioo 0 T)).symm
  have hmeas_prod : AEMeasurable (fun p ↦ ‖f p‖ₑ) (μI.prod μT) := by
    rw [← hμΩ]; exact hf_meas.eNorm
  have hlint_le : ∫⁻ p, ‖f p‖ₑ ∂μΩ ≤ ENNReal.ofReal T * ENNReal.ofReal A := by
    rw [hμΩ, lintegral_prod_symm _ hmeas_prod]
    have hslice_enorm : ∀ᵐ t ∂μT, ∫⁻ x, ‖f (x, t)‖ₑ ∂μI ≤ ENNReal.ofReal A := by
      filter_upwards [hf_slice] with t ⟨hint, hle⟩
      have h1 : ∫⁻ x, ‖f (x, t)‖ₑ ∂μI = ENNReal.ofReal (∫ x, |f (x, t)| ∂μI) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun x ↦ by simp [Real.eNorm_eq_ofReal_abs]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal hle
    calc ∫⁻ t, ∫⁻ x, ‖f (x, t)‖ₑ ∂μI ∂μT
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal A ∂μT := lintegral_mono_ae hslice_enorm
      _ = ENNReal.ofReal T * ENNReal.ofReal A := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
  exact ⟨hf_meas, hlint_le.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

/-- If `f ∈ L¹(ℝ × (0, T))` satisfies `0 ≤ ∫ f * ψ` for all nonnegative continuous compactly
supported `ψ`, then `0 ≤ f` a.e. on `ℝ × (0, T)`. -/
theorem ae_nonneg_of_forall_integral_mul_nonneg_univ_Ioo {f : ℝ × ℝ → ℝ} {T : ℝ}
    (hf_int : IntegrableOn f (univ ×ˢ Ioo 0 T) volume)
    (hf_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      (∀ p, 0 ≤ ψ p) → 0 ≤ ∫ p in univ ×ˢ Ioo 0 T, f p * ψ p) :
    ∀ᵐ p ∂(volume.restrict (univ ×ˢ Ioo 0 T)), 0 ≤ f p := by
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 T
  let g : ℝ × ℝ → ℝ := Ω.indicator f
  have hg_int : Integrable g volume :=
    hf_int.integrable_indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  let U : TopologicalSpace.Opens (ℝ × ℝ) := ⊤
  let ρ : Measure U := (volume : Measure (ℝ × ℝ)).comap Subtype.val
  have hgU_loc : LocallyIntegrable (fun x : U ↦ g x.1) ρ :=
    (locallyIntegrable_comap MeasurableSet.univ).mpr hg_int.integrableOn.locallyIntegrableOn
  have hgU_nn : ∀ᵐ x : U ∂ρ, 0 ≤ g x.1 := by
    refine TauCeti.ae_nonneg_of_forall_integral_mul_nonneg hgU_loc fun ψ hψ_nn ↦ ?_
    let φ : ℝ × ℝ → ℝ := ψ
    have heq_sub : ∫ x : U, ψ x * g x.1 ∂ρ =
        ∫ p in (Set.univ : Set (ℝ × ℝ)), φ p * g p := by
      have h1 := integral_subtype_comap (μ := (volume : Measure (ℝ × ℝ)))
        U.isOpen.measurableSet (fun p ↦ φ p * g p)
      change ∫ x : U, ψ x * g x.1 ∂ρ = _
      rwa [show (U : Set (ℝ × ℝ)) = Set.univ from TopologicalSpace.Opens.coe_top] at h1
    have heq_g : ∫ p : ℝ × ℝ, φ p * g p = ∫ p in Ω, f p * φ p := by
      dsimp only [g]
      rw [show (fun p : ℝ × ℝ ↦ φ p * Ω.indicator f p) = Ω.indicator (fun p ↦ f p * φ p) from by
        ext p; by_cases hp : p ∈ Ω <;> simp [hp, mul_comm]]
      exact integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)
    rw [heq_sub, setIntegral_univ, heq_g]
    exact hf_test φ ψ.continuous ψ.hasCompactSupport hψ_nn
  have hg_nn : ∀ᵐ p ∂volume, 0 ≤ g p := by
    rwa [← Measure.restrict_univ (μ := volume), ae_restrict_iff_subtype MeasurableSet.univ]
  have hg_res : ∀ᵐ p ∂(volume.restrict Ω), 0 ≤ g p := ae_restrict_of_ae hg_nn
  filter_upwards [hg_res, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with
    p hp1 hp2
  dsimp only [g] at hp1
  rwa [indicator_of_mem hp2] at hp1

/-! ### 3. Infinite-Period Convergence of the Nonlocal Velocity on Compact Cylinders -/

/-- On every compact space-time box `[-R₀, R₀] × [0, T]`, the periodic velocity
`(K^{P_k} ∗ u_k) - 4 * kernelTailMass K P_k * u_k` converges uniformly to
`nonlocalConv K (fun z ↦ v (z, t)) x` as `k → ∞` whenever `K ∈ L¹(ℝ)`, `P_k → ∞`,
`u_k` is uniformly bounded and `2 * P_k`-periodic, and `u_k → v` uniformly on compact boxes. -/
theorem tendstoUniformlyOn_periodicConv_sub_tail_nonlocalConv
    {T α : ℝ} {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℕ → ℝ} (hP_pos : ∀ k, 0 < P k) (hP_tend : Tendsto P atTop atTop)
    {u : ℕ → ℝ × ℝ → ℝ} (hu_cont : ∀ k, Continuous (u k))
    (hu_per : ∀ k x t, u k (x + 2 * P k, t) = u k (x, t))
    (hu_linf : ∀ k x t, |u k (x, t)| ≤ α)
    {v : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_linf : ∀ x t, |v (x, t)| ≤ α)
    (hunif : ∀ R : ℝ, TendstoUniformlyOn (u ·) v atTop (Icc (-R) R ×ˢ Icc 0 T))
    (R₀ : ℝ) :
    TendstoUniformlyOn
      (fun k (p : ℝ × ℝ) ↦
        periodicConv (P k) (fun z ↦ (periodicKernel K (P k) (z : AddCircle (2 * P k))).re)
          (fun y ↦ u k (y, p.2)) p.1 - 4 * kernelTailMass K (P k) * u k p)
      (fun p : ℝ × ℝ ↦ nonlocalConv K (fun z ↦ v (z, p.2)) p.1)
      atTop (Icc (-R₀) R₀ ×ˢ Icc 0 T) := by
  have hα_nn : 0 ≤ α := (abs_nonneg (v (0, 0))).trans (hv_linf 0 0)
  have hconv_tail : Tendsto (fun M : ℕ ↦ ∫ z in (Ioc (-(M : ℝ)) (M : ℝ))ᶜ, |K z|)
      atTop (𝓝 0) := by
    have ht := intervalIntegral_tendsto_integral hK.abs
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun M : ℕ ↦ (∫ z : ℝ, |K z|) - ∫ z in -(M : ℝ)..(M : ℝ), |K z|)
        atTop (𝓝 ((∫ z : ℝ, |K z|) - ∫ z : ℝ, |K z|)) :=
      tendsto_const_nhds.sub ht
    rw [sub_self] at hsub
    refine hsub.congr' (Eventually.of_forall fun M ↦ ?_)
    have hadd := integral_add_compl (s := Ioc (-(M : ℝ)) (M : ℝ)) measurableSet_Ioc hK.abs
    rw [← intervalIntegral.integral_of_le (by linarith : -(M : ℝ) ≤ (M : ℝ))] at hadd
    linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η : ℝ := ε / (16 * (α + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hconv_tail) η hη
  have hM_tail : ∫ z in (Ioc (-(M : ℝ)) (M : ℝ))ᶜ, |K z| < η := by
    have h := hM M le_rfl
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc.compl
      fun _ _ ↦ abs_nonneg _)] at h
  let δ : ℝ := ε / (4 * (l1NormReal K + 1))
  have hδ : 0 < δ := div_pos hε (by linarith [l1NormReal_nonneg K])
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 (hunif (|R₀| + (M : ℝ)))) δ hδ)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hP_tend.eventually (eventually_ge_atTop ((M : ℝ) + 1)))
  refine eventually_atTop.2 ⟨max K₁ K₂, fun k hk p hp ↦ ?_⟩
  have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : K₂ ≤ k := (le_max_right _ _).trans hk
  have hPM_lt : (M : ℝ) < P k := lt_of_lt_of_le (by linarith) (hK₂ k hk₂)
  have hPM : (M : ℝ) ≤ P k := hPM_lt.le
  have hP0 : 0 < P k := hP_pos k
  let _ : Fact (0 < 2 * P k) := ⟨by linarith⟩
  have hper_eq :
      periodicConv (P k) (fun z ↦ (periodicKernel K (P k) (z : AddCircle (2 * P k))).re)
        (fun y ↦ u k (y, p.2)) p.1 =
      ∫ z in Ioc (-P k) (P k), K z * u k (p.1 - z, p.2) :=
    periodicConv_periodicKernel_eq_Ioc hP0 hK
      ((hu_cont k).comp (continuous_id.prodMk continuous_const)) (fun y ↦ hu_per k y p.2) p.1
  have hnonloc_eq : nonlocalConv K (fun z ↦ v (z, p.2)) p.1 =
      ∫ z : ℝ, K z * v (p.1 - z, p.2) := by
    rw [nonlocalConv_def, ← integral_sub_left_eq_self (fun z ↦ K (p.1 - z) * v (z, p.2)) volume p.1]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ring_nf
  have hu_all_int : Integrable (fun z : ℝ ↦ K z * u k (p.1 - z, p.2)) volume := by
    refine (hK.norm.mul_const α).mono'
      (hK.aestronglyMeasurable.mul
        (((hu_cont k).comp ((continuous_const.sub continuous_id).prodMk
          continuous_const)).aestronglyMeasurable))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu_linf k _ _) (abs_nonneg _)
  have hv_all_int : Integrable (fun z : ℝ ↦ K z * v (p.1 - z, p.2)) volume := by
    refine (hK.norm.mul_const α).mono'
      (hK.aestronglyMeasurable.mul
        ((hv_cont.comp ((continuous_const.sub continuous_id).prodMk
          continuous_const)).aestronglyMeasurable))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv_linf _ _) (abs_nonneg _)
  let SM : Set ℝ := Ioc (-(M : ℝ)) (M : ℝ)
  let SP : Set ℝ := Ioc (-P k) (P k)
  have hSM_sub : SM ⊆ SP := Ioc_subset_Ioc (by linarith) hPM
  have hsplit_u : (∫ z in SP, K z * u k (p.1 - z, p.2)) =
      (∫ z in SM, K z * u k (p.1 - z, p.2)) +
        (∫ z in SP \ SM, K z * u k (p.1 - z, p.2)) := by
    have hu_SP := hu_all_int.integrableOn (s := SP)
    have h1 := (integral_add_compl (μ := volume.restrict SP)
      (s := SM) measurableSet_Ioc hu_SP).symm
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hSM_sub,
      Measure.restrict_restrict measurableSet_Ioc.compl,
      show SMᶜ ∩ SP = SP \ SM from by rw [sdiff_eq, inter_comm]] at h1
    exact h1
  have hsplit_v : (∫ z : ℝ, K z * v (p.1 - z, p.2)) =
      (∫ z in SM, K z * v (p.1 - z, p.2)) +
        (∫ z in SMᶜ, K z * v (p.1 - z, p.2)) :=
    (integral_add_compl measurableSet_Ioc hv_all_int).symm
  have hcore : |(∫ z in SM, K z * u k (p.1 - z, p.2)) - (∫ z in SM, K z * v (p.1 - z, p.2))| ≤
      l1NormReal K * δ := by
    rw [← integral_sub (hu_all_int.integrableOn (s := SM)) (hv_all_int.integrableOn (s := SM))]
    have hnorm := norm_integral_le_integral_norm
      (fun z ↦ K z * u k (p.1 - z, p.2) - K z * v (p.1 - z, p.2)) (μ := volume.restrict SM)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hmono := setIntegral_mono_on
      ((hu_all_int.integrableOn (s := SM)).sub (hv_all_int.integrableOn (s := SM))).norm
      ((hK.integrableOn (s := SM)).abs.mul_const δ) measurableSet_Ioc fun z hz ↦ ?_
    · rw [integral_mul_const] at hmono
      refine hmono.trans ?_
      have hk_le : ∫ z in SM, |K z| ≤ l1NormReal K := by
        rw [l1NormReal_def]
        exact setIntegral_le_integral hK.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hk_le hδ.le
    · rw [Real.norm_eq_abs, show ((fun z ↦ K z * u k (p.1 - z, p.2)) -
          fun z ↦ K z * v (p.1 - z, p.2)) z =
          K z * (u k (p.1 - z, p.2) - v (p.1 - z, p.2)) by dsimp; ring, abs_mul]
      have hx_mem : p.1 - z ∈ Icc (-(|R₀| + (M : ℝ))) (|R₀| + (M : ℝ)) := by
        have hx1 : -|R₀| ≤ p.1 := (neg_le_neg (le_abs_self R₀)).trans hp.1.1
        have hx2 : p.1 ≤ |R₀| := hp.1.2.trans (le_abs_self R₀)
        exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hdu := (hK₁ k hk₁ (p.1 - z, p.2) ⟨hx_mem, hp.2⟩).le
      rw [dist_comm, Real.dist_eq] at hdu
      exact mul_le_mul_of_nonneg_left hdu (abs_nonneg _)
  have htail_u : |∫ z in SP \ SM, K z * u k (p.1 - z, p.2)| ≤
      α * (∫ z in SMᶜ, |K z|) := by
    have hnorm := norm_integral_le_integral_norm
      (fun z ↦ K z * u k (p.1 - z, p.2)) (μ := volume.restrict (SP \ SM))
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have h1 := setIntegral_mono_on (hu_all_int.integrableOn (s := SP \ SM)).norm
      ((hK.integrableOn (s := SP \ SM)).abs.mul_const α)
      (measurableSet_Ioc.diff measurableSet_Ioc) fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hu_linf k _ _) (abs_nonneg _)
    rw [integral_mul_const, mul_comm _ α] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hα_nn)
    exact setIntegral_mono_set (hK.integrableOn (s := SMᶜ)).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hz ↦ hz.2)
  have htail_v : |∫ z in SMᶜ, K z * v (p.1 - z, p.2)| ≤ α * (∫ z in SMᶜ, |K z|) := by
    have hnorm := norm_integral_le_integral_norm
      (fun z ↦ K z * v (p.1 - z, p.2)) (μ := volume.restrict SMᶜ)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have h1 := setIntegral_mono_on (hv_all_int.integrableOn (s := SMᶜ)).norm
      ((hK.integrableOn (s := SMᶜ)).abs.mul_const α) measurableSet_Ioc.compl
      fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hv_linf _ _) (abs_nonneg _)
    rw [integral_mul_const, mul_comm _ α] at h1
    exact h1
  have htail_mass : kernelTailMass K (P k) ≤ ∫ z in SMᶜ, |K z| := by
    rw [kernelTailMass_def]
    refine setIntegral_mono_set (hK.integrableOn (s := SMᶜ)).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun z hz ↦ ?_)
    intro hzSM
    have hz_le : |z| ≤ M := by
      rw [abs_le]
      exact ⟨hzSM.1.le, hzSM.2⟩
    have : P k ≤ |z| := hz
    linarith [hPM_lt]
  have htail_term : |4 * kernelTailMass K (P k) * u k p| ≤ 4 * α * (∫ z in SMᶜ, |K z|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (kernelTailMass_nonneg K (P k))]
    calc 4 * kernelTailMass K (P k) * |u k p|
        ≤ 4 * (∫ z in SMᶜ, |K z|) * α :=
          mul_le_mul (mul_le_mul_of_nonneg_left htail_mass (by norm_num))
            (hu_linf k p.1 p.2) (abs_nonneg _) (by positivity)
      _ = 4 * α * (∫ z in SMᶜ, |K z|) := by ring
  have hcore_lt : l1NormReal K * δ < ε / 4 := by
    calc l1NormReal K * δ
        < (l1NormReal K + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε / 4 := by
          dsimp only [δ]
          field_simp [(by linarith [l1NormReal_nonneg K] : l1NormReal K + 1 ≠ 0)]
  have htail_lt : 6 * α * (∫ z in SMᶜ, |K z|) < 3 * ε / 8 := by
    calc 6 * α * (∫ z in SMᶜ, |K z|)
        ≤ 6 * (α + 1) * (∫ z in SMᶜ, |K z|) := by
          gcongr; linarith
      _ < 6 * (α + 1) * η := mul_lt_mul_of_pos_left hM_tail (by positivity)
      _ = 3 * ε / 8 := by
          dsimp only [η]
          field_simp [(by positivity : α + 1 ≠ 0)]; ring
  let IuM := ∫ z in SM, K z * u k (p.1 - z, p.2)
  let IuT := ∫ z in SP \ SM, K z * u k (p.1 - z, p.2)
  let IvM := ∫ z in SM, K z * v (p.1 - z, p.2)
  let IvT := ∫ z in SMᶜ, K z * v (p.1 - z, p.2)
  let tm := 4 * kernelTailMass K (P k) * u k p
  rw [dist_comm, Real.dist_eq, hper_eq, hnonloc_eq]
  have hsplit_u' : ∫ z in SP, K z * u k (p.1 - z, p.2) = IuM + IuT := hsplit_u
  have hsplit_v' : ∫ z : ℝ, K z * v (p.1 - z, p.2) = IvM + IvT := hsplit_v
  have h_eq : (∫ z in SP, K z * u k (p.1 - z, p.2)) - tm -
      (∫ z : ℝ, K z * v (p.1 - z, p.2)) = (IuM - IvM) + IuT - IvT - tm := by
    rw [hsplit_u', hsplit_v']; ring
  calc |(∫ z in SP, K z * u k (p.1 - z, p.2)) - tm - (∫ z : ℝ, K z * v (p.1 - z, p.2))|
      = |((IuM - IvM) + IuT - IvT) - tm| := by rw [h_eq]
    _ ≤ |(IuM - IvM) + IuT - IvT| + |tm| := abs_sub _ _
    _ ≤ |(IuM - IvM) + IuT| + |IvT| + |tm| := by linarith [abs_sub ((IuM - IvM) + IuT) IvT]
    _ ≤ |IuM - IvM| + |IuT| + |IvT| + |tm| := by linarith [abs_add_le (IuM - IvM) IuT]
    _ ≤ l1NormReal K * δ + (α * (∫ z in SMᶜ, |K z|) + α * (∫ z in SMᶜ, |K z|) +
          4 * α * (∫ z in SMᶜ, |K z|)) := by linarith [hcore, htail_u, htail_v, htail_term]
    _ = l1NormReal K * δ + 6 * α * (∫ z in SMᶜ, |K z|) := by ring
    _ < ε / 4 + 3 * ε / 8 := add_lt_add hcore_lt htail_lt
    _ < ε := by linarith

end Papers.arxiv_2501_18428
