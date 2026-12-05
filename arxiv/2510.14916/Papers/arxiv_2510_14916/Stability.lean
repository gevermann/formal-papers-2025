module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_14916.ScspPhase2Bounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total-Variation Stability of SCSP and GSCSP Pruning (`thm:muM-perturbation`)

This module completes Section 4 and Appendix A of `arXiv:2510.14916` under standard Lean axioms,
proving local Lipschitz total-variation stability (`scsp_tv_stability` and `gscsp_tv_stability`)
for both `SCSP` and `GSCSP` under `SCSPAssumptions` and admissible perturbations
$P_\tau(\mu_M, \Sigma)$, together with an explicit non-vacuity witness on $[0, 2]$ with linear
polynomials $\{1, t\}$.

## Main declarations

* `scsp_tv_stability_with_const`, `scsp_tv_stability`, `gscsp_tv_stability`,
  `scsp_and_gscsp_tv_stability_perm`: Theorem `\label{thm:muM-perturbation}` for both
  `scspMeasure` and `gscspMeasure` (including explicit ordering permutation $\widetilde{\Sigma}$ on
  $\widetilde{\mu}$).
* `scspAssumptions_witness`, `scsp_stability_joint_witness`: concrete joint non-vacuity witness on
  Lebesgue measure over $[0, 2]$ with basis $\{1, t\}$ and an enlarged 4-node perturbation.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`, lines 379–388):
  `scsp_tv_stability`, `gscsp_tv_stability`, `scsp_and_gscsp_tv_stability_perm`.
* `appendix.tex` (`arXiv:2510.14916`, lines 153–162):
  `scsp_tv_stability_with_const`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. Local Lipschitz TV Stability for SCSP and GSCSP (`thm:muM-perturbation`) -/

section StabilityProof

private lemma list_get_map_cast {α β : Type*} (f : α → β) {l₁ : List α} {l₂ : List β}
    (hl : l₂ = l₁.map f) {n : ℕ} (h₁ : l₁.length = n) (h₂ : l₂.length = n) (i : Fin n) :
    l₂.get (i.cast h₂.symm) = f (l₁.get (i.cast h₁.symm)) := by subst hl; simp

private lemma scspMeasure_comp_perm_of_refl_unique {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (y : Fin M → X) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ}
    (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let V' := vandermondeMatrix v (y ∘ perm)
      let st := scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V'.submatrix idx id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V'.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    scspMeasure v y perm w = scspMeasure v (y ∘ perm) (Equiv.refl (Fin M)) (w ∘ perm) ∧
      gscspMeasure v y perm w = scspMeasure v y perm w := by
  let V := vandermondeMatrix v y
  let V' := vandermondeMatrix v (y ∘ perm)
  have hw' : ∀ m, 0 < (w ∘ perm) m := fun m ↦ hw (perm m)
  have h_unfold : ∀ j ≤ M - N,
      let st₁ := scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) j
      let st₂ := scspStateAt V minNormSigSelect 1 perm w j
      st₂.active = st₁.active.map perm ∧ (∀ m : Fin M, st₁.wCurr m = st₂.wCurr (perm m)) ∧
        st₂.stream = st₁.stream.map perm ∧
      (j < M - N → ∀ hlen₂ : st₂.active.length = N + 1,
        let idx₂ : Fin (N + 1) → Fin M := st₂.active.get ∘ Fin.cast hlen₂.symm
        (V.submatrix idx₂ id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx₂ id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st₂.wCurr (idx₂ m₀) / |n₀ m₀| < st₂.wCurr (idx₂ i) / |n₀ i|) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simp [scspStateAt_zero, scspInit_active, List.map_take],
        fun m ↦ by simp [scspStateAt_zero, scspInit_wCurr],
        by simp [scspStateAt_zero, scspInit_stream, List.map_drop], fun h0 hlen₂ ↦ ?_⟩
      let st₁ := scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) 0
      let st₂ := scspStateAt V minNormSigSelect 1 perm w 0
      have hact0 : st₂.active = st₁.active.map perm := by
        simp [st₁, st₂, scspStateAt_zero, scspInit_active, List.map_take]
      have hlen₁ : st₁.active.length = N + 1 := by rw [← List.length_map perm, ← hact0, hlen₂]
      obtain ⟨hrk, n₀, m₀, hn₀_ne, hn₀_ker, hm₀_ne, hlt⟩ := hunique 0 h0 hlen₁
      have hidx : ∀ i, (st₂.active.get ∘ Fin.cast hlen₂.symm) i =
          perm ((st₁.active.get ∘ Fin.cast hlen₁.symm) i) :=
        list_get_map_cast perm hact0 hlen₁ hlen₂
      have hsub : V'.submatrix (st₁.active.get ∘ Fin.cast hlen₁.symm) id =
          V.submatrix (st₂.active.get ∘ Fin.cast hlen₂.symm) id := by
        ext a b
        have ha := hidx a
        simp only [V', V, Matrix.submatrix_apply, id_eq, vandermondeMatrix_apply]
        change v b (y (perm ((st₁.active.get ∘ Fin.cast hlen₁.symm) a))) =
          v b (y ((st₂.active.get ∘ Fin.cast hlen₂.symm) a))
        rw [ha]
      refine ⟨hsub ▸ hrk, n₀, m₀, hn₀_ne, hsub ▸ hn₀_ker, hm₀_ne, fun i hi hni ↦ ?_⟩
      simpa [st₁, st₂, scspStateAt_zero, scspInit_wCurr, hidx] using hlt i hi hni
    | succ j ih =>
      have hj_lt : j < M - N := by omega
      obtain ⟨hact_j, hw_j, hstr_j, _⟩ := ih hj_lt.le
      let st₁ := scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) j
      let st₂ := scspStateAt V minNormSigSelect 1 perm w j
      have hex₁ := scspAlgorithm_exact_steps_of_unique V' (Equiv.refl (Fin M)) hw' hunique
      obtain ⟨hlen₁, _⟩ := hex₁.2.2.1 j hj_lt
      have hlen₂ : st₂.active.length = N + 1 := by rw [hact_j, List.length_map, hlen₁]
      obtain ⟨hrk₁, n₀, m₀, hn₀_ne, hn₀_ker, hm₀_ne, hlt₁⟩ := hunique j hj_lt hlen₁
      let idx₁ : Fin (N + 1) → Fin M := st₁.active.get ∘ Fin.cast hlen₁.symm
      let idx₂ : Fin (N + 1) → Fin M := st₂.active.get ∘ Fin.cast hlen₂.symm
      have hidx : ∀ i, idx₂ i = perm (idx₁ i) := list_get_map_cast perm hact_j hlen₁ hlen₂
      have hsub : V'.submatrix idx₁ id = V.submatrix idx₂ id := by
        ext a b; simp [V', V, hidx a]
      have hlt₂ : ∀ i, i ≠ m₀ → n₀ i ≠ 0 →
          st₂.wCurr (idx₂ m₀) / |n₀ m₀| < st₂.wCurr (idx₂ i) / |n₀ i| := fun i hi hni ↦ by
        rw [hidx m₀, hidx i, ← hw_j, ← hw_j]; exact hlt₁ i hi hni
      have hinv₁ := scspInvariant_iff.mp (scspLoop_invariant V' minNormSigSelect (le_refl 1)
        (Equiv.refl (Fin M)) hw' j)
      have hinv₂ := scspInvariant_iff.mp (scspLoop_invariant V minNormSigSelect (le_refl 1)
        perm hw j)
      have hs₁ := scspStep_eq_of_unique V' hinv₁.1 hlen₁ hrk₁
        (fun i ↦ hinv₁.2.2.2.2.1 _ (List.get_mem _ _)) hn₀_ne hn₀_ker hm₀_ne hlt₁
      have hs₂ := scspStep_eq_of_unique V hinv₂.1 hlen₂ (hsub ▸ hrk₁)
        (fun i ↦ hinv₂.2.2.2.2.1 _ (List.get_mem _ _)) hn₀_ne (hsub ▸ hn₀_ker) hm₀_ne hlt₂
      have h1 : scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) (j + 1) =
          scspStep V' minNormSigSelect st₁ :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (hlen₁ ▸ Nat.lt_succ_self N))
      have h2 : scspStateAt V minNormSigSelect 1 perm w (j + 1) =
          scspStep V minNormSigSelect st₂ :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (hlen₂ ▸ Nat.lt_succ_self N))
      have hact' : (scspStateAt V minNormSigSelect 1 perm w (j + 1)).active =
          (scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) (j + 1)).active.map
            perm := by
        rw [h2, h1, hs₂.2.2.1, hs₁.2.2.1, hact_j, hstr_j, List.length_map, List.eraseIdx_map,
          List.map_append, List.map_take]
      have hw_succ : ∀ m : Fin M, (scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M))
          (w ∘ perm) (j + 1)).wCurr m =
          (scspStateAt V minNormSigSelect 1 perm w (j + 1)).wCurr (perm m) := fun m ↦ by
        have hzero : zeroExtendSubvec idx₂ n₀ (perm m) = zeroExtendSubvec idx₁ n₀ m := by
          simp only [zeroExtendSubvec_apply]
          exact Finset.sum_congr rfl fun s _ ↦ by simp only [hidx s, perm.injective.eq_iff]
        rw [h1, h2, hs₁.1, hs₂.1]; dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hw_j m, hzero, hw_j (idx₁ m₀), ← hidx m₀]
      have hstr' : (scspStateAt V minNormSigSelect 1 perm w (j + 1)).stream =
          (scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M)) (w ∘ perm) (j + 1)).stream.map
            perm := by
        rw [h2, h1, hs₂.2.2.2.1, hs₁.2.2.2.1, hstr_j, List.length_map, List.map_drop]
      refine ⟨hact', hw_succ, hstr', fun hj1 hlen₂' ↦ ?_⟩
      have hlen₁' : (scspStateAt V' minNormSigSelect 1 (Equiv.refl (Fin M))
          (w ∘ perm) (j + 1)).active.length = N + 1 := by
        rw [← List.length_map perm, ← hact', hlen₂']
      obtain ⟨hrk', n', m', hn'ne, hn'ker, hm'ne, hlt'⟩ := hunique (j + 1) hj1 hlen₁'
      have hidx' : ∀ i, ((scspStateAt V minNormSigSelect 1 perm w (j + 1)).active.get ∘
          Fin.cast hlen₂'.symm) i = perm (((scspStateAt V' minNormSigSelect 1
            (Equiv.refl (Fin M)) (w ∘ perm) (j + 1)).active.get ∘ Fin.cast hlen₁'.symm) i) :=
        list_get_map_cast perm hact' hlen₁' hlen₂'
      let idx₁' : Fin (N + 1) → Fin M := (scspStateAt V' minNormSigSelect 1
        (Equiv.refl (Fin M)) (w ∘ perm) (j + 1)).active.get ∘ Fin.cast hlen₁'.symm
      let idx₂' : Fin (N + 1) → Fin M := (scspStateAt V minNormSigSelect 1 perm w
        (j + 1)).active.get ∘ Fin.cast hlen₂'.symm
      have hsub' : V'.submatrix idx₁' id = V.submatrix idx₂' id := by
        ext a b
        dsimp only [Matrix.submatrix_apply, id_eq, idx₁', idx₂']; rw [hidx' a]; simp [V', V]
      refine ⟨hsub' ▸ hrk', n', m', hn'ne, hsub' ▸ hn'ker, hm'ne, fun i hi hni ↦ ?_⟩
      rw [hidx' m', hidx' i, ← hw_succ, ← hw_succ]; exact hlt' i hi hni
  have hunique₂ : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i| :=
    fun j hj ↦ (h_unfold j hj.le).2.2.2 hj
  exact ⟨(scspMeasure_comp_perm_of_unique v y perm hw hunique₂).symm,
    gscspMeasure_eq_scspMeasure_of_unique v y perm hw hunique₂⟩

private lemma scsp_perturbed_unique_of_phase1_phase2 {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μX : Measure X} {M N Mtilde : ℕ} {v : Fin N → X → ℝ}
    {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {μtilde : Measure X} [IsFiniteMeasure μtilde] {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let Vtilde := vandermondeMatrix v seqTilde
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    ∀ j : ℕ, j < Mtilde - N →
      let st := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin Mtilde := st.active.get ∘ Fin.cast hlen.symm
        (Vtilde.submatrix idx id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (Vtilde.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i| := by
  obtain ⟨hp1_j, _, _, _⟩ := phase1_trace_and_bound hA hAdm hdlt
  obtain ⟨hp2_t, _, _, _⟩ := scsp_stability_phase2 hA hτ hAdm hdlt
  intro Vtilde wTilde j hj st hlen idx
  by_cases hj1 : j < M - N
  · exact (hp1_j j hj1).2.2.1 hlen
  · have ht_lt : j - (M - N) < Mtilde - M := by have := hA.dim_le; omega
    have hstep_at : ∀ k (hk : k = j),
        (let stK := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde k
         ∀ hlenK : stK.active.length = N + 1,
           let idxK : Fin (N + 1) → Fin Mtilde := stK.active.get ∘ Fin.cast hlenK.symm
           (Vtilde.submatrix idxK id).rank = N ∧
           ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
             (Vtilde.submatrix idxK id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
             ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
               stK.wCurr (idxK m₀) / |n₀ m₀| < stK.wCurr (idxK i) / |n₀ i|) →
        (Vtilde.submatrix idx id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (Vtilde.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i| := by
      intro k hk h; subst hk; exact h hlen
    exact hstep_at (M - N + (j - (M - N))) (by omega)
      fun hlen' ↦ (hp2_t (j - (M - N)) ht_lt).2 hlen'

private lemma dTV_congr {X : Type*} [MeasurableSpace X] {α₁ α₂ β₁ β₂ : Measure X}
    [IsFiniteMeasure α₁] [IsFiniteMeasure α₂] [IsFiniteMeasure β₁] [IsFiniteMeasure β₂]
    (hα : α₁ = α₂) (hβ : β₁ = β₂) : dTV α₁ β₁ = dTV α₂ β₂ := by
  subst hα hβ; rfl

private lemma tvDiffNorm_congr {X : Type*} [MeasurableSpace X] {α₁ α₂ β₁ β₂ : Measure X}
    [IsFiniteMeasure α₁] [IsFiniteMeasure α₂] [IsFiniteMeasure β₁] [IsFiniteMeasure β₂]
    (hα : α₁ = α₂) (hβ : β₁ = β₂) : tvDiffNorm α₁ β₁ = tvDiffNorm α₂ β₂ := by
  subst hα hβ; rfl

/-- Quantitative total-variation stability theorem for `scspMeasure` with explicit constants
`scspStabilityRadius` and `scspStabilityLipConst` (`\label{thm:muM-perturbation}`,
`contents.tex:381-388`, `appendix.tex:153-162`). -/
theorem scsp_tv_stability_with_const {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μX : Measure X} {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)}
    {w : Fin M → ℝ} (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {Mtilde : ℕ} (μtilde : Measure X) [IsFiniteMeasure μtilde] (seqTilde : Fin Mtilde → X)
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    dTV (scspMeasure v x perm w) (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) ≤
      scspStabilityLipConst hA τ * dTV (discreteMeasure x w) μtilde := by
  intro wTilde
  have hAdm' := hAdm
  have hex := (isAdmissibleScspPerturbation_iff.mp hAdm').2.2.2
  have hMM := hex.choose
  have hfirst := hex.choose_spec.1
  let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
  let V := vandermondeMatrix v x
  let Vtilde := vandermondeMatrix v seqTilde
  let δ := dTV (discreteMeasure x w) μtilde
  have hι_inj : Function.Injective ι := (Fin.castLE_injective hMM).comp perm.symm.injective
  have hseq_ι : ∀ m : Fin M, seqTilde (ι m) = x m := fun m ↦ by
    dsimp only [ι]; rw [hfirst (perm.symm m), perm.apply_symm_apply]
  have hd1 : δ < 1 / 3 := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd (min_le_left _ _)
  have hw_pos : ∀ m : Fin Mtilde, 0 < wTilde m :=
    (admissible_perturbation_weights_bound hA.nodes_injective
      (fun m ↦ (hA.weights_pos m).le) hAdm' hd1).1
  obtain ⟨_, _, _, hp1_sum⟩ := phase1_trace_and_bound hA hAdm' hdlt
  obtain ⟨_, hact_end, _, hp2_sum⟩ := scsp_stability_phase2 hA hτ hAdm' hdlt
  let stEnd := scspStateAt V minNormSigSelect 1 perm w (M - N)
  let stTildeEnd := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde))
    wTilde (Mtilde - N)
  let stTilde0 := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N)
  have hunique_T := scsp_perturbed_unique_of_phase1_phase2 hA hτ hAdm' hdlt
  obtain ⟨_, halg_T, _, _, _⟩ :=
    scspAlgorithm_exact_steps_of_unique Vtilde (Equiv.refl (Fin Mtilde)) hw_pos hunique_T
  have hS₀_len : stEnd.active.length = N := hA.exact_steps.2.2.2.2
  let S₀ := scspTerminalIdx hA
  let z : Fin N → X := x ∘ S₀
  have hz_inj : Function.Injective z := hA.nodes_injective.comp (scspTerminalIdx_injective hA)
  let u : Fin N → ℝ := fun l ↦ stEnd.wCurr (S₀ l)
  let uTilde : Fin N → ℝ := fun l ↦ stTildeEnd.wCurr (ι (S₀ l))
  have hinv_s := scspInvariant_iff.mp (scspLoop_invariant V minNormSigSelect (le_refl 1) perm
    hA.weights_pos (M - N))
  have hinv_T := scspInvariant_iff.mp (scspLoop_invariant Vtilde minNormSigSelect (le_refl 1)
    (Equiv.refl (Fin Mtilde)) hw_pos (Mtilde - N))
  have hu_pos : ∀ l : Fin N, 0 < u l := fun l ↦ by
    dsimp only [u, S₀]; rw [scspTerminalIdx_def]
    exact hinv_s.2.2.2.2.1 _ (List.get_mem _ _)
  have huT_pos : ∀ l : Fin N, 0 < uTilde l := fun l ↦ by
    apply hinv_T.2.2.2.2.1
    rw [hact_end, List.mem_map_of_injective hι_inj]
    dsimp only [S₀]; rw [scspTerminalIdx_def]
    exact List.get_mem _ _
  have hν_eq : scspMeasure v x perm w = discreteMeasure z u := by
    rw [scspMeasure_def, hA.exact_steps.2.1]; dsimp only
    rw [discreteMeasure_def, discreteMeasure_def]
    have hsum_s : (∑ m : Fin M, ENNReal.ofReal (if m ∈ stEnd.active then stEnd.wCurr m else 0) •
        Measure.dirac (x m)) = ∑ m ∈ stEnd.active.toFinset,
          ENNReal.ofReal (stEnd.wCurr m) • Measure.dirac (x m) := by
      have hite : ∀ m : Fin M,
          ENNReal.ofReal (if m ∈ stEnd.active then stEnd.wCurr m else 0) • Measure.dirac (x m) =
            if m ∈ stEnd.active then ENNReal.ofReal (stEnd.wCurr m) • Measure.dirac (x m) else 0 :=
        fun m ↦ by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl
    rw [hsum_s]; symm
    refine Finset.sum_bij (fun l _ ↦ S₀ l)
      (fun l _ ↦ List.mem_toFinset.mpr
        (by dsimp only [S₀]; rw [scspTerminalIdx_def]; exact List.get_mem _ _))
      (fun _ _ _ _ h ↦ scspTerminalIdx_injective hA h)
      (fun m hm ↦ ?_) (fun l _ ↦ rfl)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hm)
    exact ⟨i.cast hS₀_len, Finset.mem_univ _, by dsimp only [S₀]; rw [scspTerminalIdx_def]; rfl⟩
  have hνT_eq :
      scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde = discreteMeasure z uTilde := by
    rw [scspMeasure_def, halg_T]; dsimp only
    rw [discreteMeasure_def, discreteMeasure_def]
    have hsum_t : (∑ m : Fin Mtilde,
        ENNReal.ofReal (if m ∈ stTildeEnd.active then stTildeEnd.wCurr m else 0) •
          Measure.dirac (seqTilde m)) =
        ∑ m ∈ stTildeEnd.active.toFinset,
          ENNReal.ofReal (stTildeEnd.wCurr m) • Measure.dirac (seqTilde m) := by
      have hite : ∀ m : Fin Mtilde,
          ENNReal.ofReal (if m ∈ stTildeEnd.active then stTildeEnd.wCurr m else 0) •
            Measure.dirac (seqTilde m) =
            if m ∈ stTildeEnd.active then
              ENNReal.ofReal (stTildeEnd.wCurr m) • Measure.dirac (seqTilde m) else 0 :=
        fun m ↦ by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl
    rw [hsum_t]; symm
    refine Finset.sum_bij (fun l _ ↦ ι (S₀ l))
      (fun l _ ↦ List.mem_toFinset.mpr (by
        dsimp only [S₀]; rw [hact_end, scspTerminalIdx_def]
        exact List.mem_map_of_mem (List.get_mem _ _)))
      (fun _ _ _ _ h ↦ scspTerminalIdx_injective hA (hι_inj h))
      (fun m hm ↦ ?_) (fun l _ ↦ by dsimp only [uTilde, z, Function.comp_apply]; rw [hseq_ι])
    have hm' : m ∈ stEnd.active.map ι := by rw [← hact_end]; exact List.mem_toFinset.mp hm
    rcases List.mem_map.mp hm' with ⟨m₀, hm₀, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm₀
    exact ⟨i.cast hS₀_len, Finset.mem_univ _, by dsimp only [S₀]; rw [scspTerminalIdx_def]; rfl⟩
  have hl1_comb : (∑ l : Fin N, |u l - uTilde l|) ≤
      3 * tvNorm (discreteMeasure x w) * δ *
        (scspGeomConst hA (M - N) +
          (N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v z / τ) := by
    have hp1_N : (∑ l : Fin N, |u l - stTilde0.wCurr (ι (S₀ l))|) ≤
        3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA (M - N) := by
      have hequiv : ∑ l : Fin N, |u l - stTilde0.wCurr (ι (S₀ l))| =
          ∑ l : Fin stEnd.active.length,
            |stEnd.wCurr (stEnd.active.get l) - stTilde0.wCurr (ι (stEnd.active.get l))| :=
        Fintype.sum_equiv (finCongr hS₀_len.symm) _ _ fun l ↦ by
          dsimp only [u, S₀]; rw [scspTerminalIdx_def]; rfl
      exact hequiv ▸ hp1_sum
    have htri : (∑ l : Fin N, |u l - uTilde l|) ≤
        (∑ l : Fin N, |u l - stTilde0.wCurr (ι (S₀ l))|) +
          (∑ l : Fin N, |uTilde l - stTilde0.wCurr (ι (S₀ l))|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [abs_sub_comm (uTilde l) (stTilde0.wCurr (ι (S₀ l)))]
      exact abs_sub_le _ _ _
    linarith [hp2_sum]
  have htv_nu : tvNorm (scspMeasure v x perm w) = ∑ l : Fin N, u l := by
    rw [hν_eq, tvNorm_discreteMeasure z fun l ↦ (hu_pos l).le]
  have htv_nuT : tvNorm (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) =
      ∑ l : Fin N, uTilde l := by
    rw [hνT_eq, tvNorm_discreteMeasure z fun l ↦ (huT_pos l).le]
  have hdiff_nu : tvDiffNorm (scspMeasure v x perm w)
      (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) =
      ∑ l : Fin N, |u l - uTilde l| :=
    (tvDiffNorm_congr hν_eq hνT_eq).trans
      (tvDiffNorm_discreteMeasure_of_injective hz_inj (fun l ↦ (hu_pos l).le)
        (fun l ↦ (huT_pos l).le))
  have hnu_pos := hA.tvNorm_scspMeasure_pos
  have hmu_pos := hA.tvNorm_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hA.dim_pos
  have hinv_pos := invNormalizedNorm_scspTerminalIdx_pos hA
  have hC_pos : 0 < scspGeomConst hA (M - N) :=
    lt_of_lt_of_le zero_lt_one (one_le_scspGeomConst hA _)
  have hdelta5 : δ < tvNorm (scspMeasure v x perm w) /
      (6 * tvNorm (discreteMeasure x w) * (scspGeomConst hA (M - N) +
        (N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v z / τ)) := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hnu_half : tvNorm (scspMeasure v x perm w) / 2 ≤
      tvNorm (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) := by
    have hden5 : 0 < 6 * tvNorm (discreteMeasure x w) * (scspGeomConst hA (M - N) +
        (N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v z / τ) := by positivity
    have hbound_half : 3 * tvNorm (discreteMeasure x w) * δ * (scspGeomConst hA (M - N) +
        (N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v z / τ) <
        tvNorm (scspMeasure v x perm w) / 2 := by
      nlinarith [(lt_div_iff₀ hden5).mp hdelta5]
    have hsum_diff : tvNorm (scspMeasure v x perm w) -
        tvNorm (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) ≤
        ∑ l : Fin N, |u l - uTilde l| := by
      rw [htv_nu, htv_nuT, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun l _ ↦ le_abs_self _
    linarith
  have hden_ge : 3 / 2 * tvNorm (scspMeasure v x perm w) ≤
      tvNorm (scspMeasure v x perm w) +
        tvNorm (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) := by linarith
  have hden_pos : 0 < tvNorm (scspMeasure v x perm w) +
      tvNorm (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde) := by linarith
  rw [dTV_eq_div hden_pos, hdiff_nu]
  calc (∑ l : Fin N, |u l - uTilde l|) /
        (tvNorm (scspMeasure v x perm w) +
          tvNorm (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) wTilde))
      ≤ (∑ l : Fin N, |u l - uTilde l|) / (3 / 2 * tvNorm (scspMeasure v x perm w)) :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (by positivity) hden_ge
    _ ≤ (3 * tvNorm (discreteMeasure x w) * δ *
          (scspGeomConst hA (M - N) + (N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v z / τ)) /
          (3 / 2 * tvNorm (scspMeasure v x perm w)) :=
        div_le_div_of_nonneg_right hl1_comb (by positivity)
    _ = scspStabilityLipConst hA τ * δ := by
        rw [scspStabilityLipConst_def]; dsimp only [z, S₀]; ring

/-- **SCSP local Lipschitz total-variation stability** (`\label{thm:muM-perturbation}`,
`contents.tex:381-388`): under `SCSPAssumptions` on $(\mu_M, V, \Sigma)$ and any $\tau > 0$,
there exist $\delta_0 > 0$ and $C > 0$ such that every admissible perturbation
$(\widetilde{\mu}_M, \widetilde{\Sigma}) \in P_\tau(\mu_M, \Sigma)$ with
$d_{\mathrm{TV}}(\mu_M, \widetilde{\mu}_M) < \delta_0$ satisfies
$d_{\mathrm{TV}}(\mathrm{SCSP}(\mu_M, V, \Sigma), \mathrm{SCSP}(\widetilde{\mu}_M, V,
\widetilde{\Sigma})) \leq C \, d_{\mathrm{TV}}(\mu_M, \widetilde{\mu}_M)$. -/
theorem scsp_tv_stability {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μX : Measure X} {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)}
    {w : Fin M → ℝ} (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ {Mtilde : ℕ} (μtilde : Measure X) [IsFiniteMeasure μtilde]
      (seqTilde : Fin Mtilde → X),
      IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde →
      dTV (discreteMeasure x w) μtilde < δ₀ →
      dTV (scspMeasure v x perm w)
          (scspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) fun m ↦ μtilde.real {seqTilde m}) ≤
        C * dTV (discreteMeasure x w) μtilde :=
  ⟨scspStabilityRadius hA τ, scspStabilityRadius_pos hA hτ,
    scspStabilityLipConst hA τ, scspStabilityLipConst_pos hA hτ,
    fun μtilde _ seqTilde hAdm hdlt ↦ scsp_tv_stability_with_const hA hτ μtilde seqTilde hAdm hdlt⟩

/-- **GSCSP local Lipschitz total-variation stability** (`\label{thm:muM-perturbation}`,
`contents.tex:381-388`): the Givens-QR accelerated algorithm `gscspMeasure` enjoys the exact same
stability radius $\delta_0 > 0$ and Lipschitz constant $C > 0$ as `scspMeasure` over all admissible
perturbations $(\widetilde{\mu}_M, \widetilde{\Sigma}) \in P_\tau(\mu_M, \Sigma)$. -/
theorem gscsp_tv_stability {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μX : Measure X} {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)}
    {w : Fin M → ℝ} (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ {Mtilde : ℕ} (μtilde : Measure X) [IsFiniteMeasure μtilde]
      (seqTilde : Fin Mtilde → X),
      IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde →
      dTV (discreteMeasure x w) μtilde < δ₀ →
      dTV (gscspMeasure v x perm w)
          (gscspMeasure v seqTilde (Equiv.refl (Fin Mtilde)) fun m ↦ μtilde.real {seqTilde m}) ≤
        C * dTV (discreteMeasure x w) μtilde := by
  refine ⟨scspStabilityRadius hA τ, scspStabilityRadius_pos hA hτ,
    scspStabilityLipConst hA τ, scspStabilityLipConst_pos hA hτ,
    fun {Mtilde} μtilde _ seqTilde hAdm hdlt ↦ ?_⟩
  have hAdm' := hAdm
  have hd1 : dTV (discreteMeasure x w) μtilde < 1 / 3 := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd (min_le_left _ _)
  let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
  have hw_pos : ∀ m : Fin Mtilde, 0 < wTilde m :=
    (admissible_perturbation_weights_bound hA.nodes_injective
      (fun m ↦ (hA.weights_pos m).le) hAdm' hd1).1
  have hunique_T := scsp_perturbed_unique_of_phase1_phase2 hA hτ hAdm' hdlt
  rw [dTV_congr (gscspMeasure_eq_scspMeasure hA)
    (gscspMeasure_eq_scspMeasure_of_unique v seqTilde (Equiv.refl (Fin Mtilde)) hw_pos hunique_T)]
  exact scsp_tv_stability_with_const hA hτ μtilde seqTilde hAdm' hdlt

/-- Permutation-explicit `SCSP` and `GSCSP` stability corollary when $\widetilde{\mu}_M$ is
indexed by nodes `yTilde : Fin Mtilde → X` and ordering permutation `permTilde` such that
`yTilde ∘ permTilde` satisfies `IsAdmissibleScspPerturbation`. -/
theorem scsp_and_gscsp_tv_stability_perm {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μX : Measure X} {M N : ℕ} {v : Fin N → X → ℝ}
    {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {Mtilde : ℕ} (μtilde : Measure X) [IsFiniteMeasure μtilde]
    (yTilde : Fin Mtilde → X) (permTilde : Equiv.Perm (Fin Mtilde))
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde (yTilde ∘ permTilde))
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {yTilde m}
    dTV (scspMeasure v x perm w) (scspMeasure v yTilde permTilde wTilde) ≤
      scspStabilityLipConst hA τ * dTV (discreteMeasure x w) μtilde ∧
    dTV (gscspMeasure v x perm w) (gscspMeasure v yTilde permTilde wTilde) ≤
      scspStabilityLipConst hA τ * dTV (discreteMeasure x w) μtilde := by
  intro wTilde
  have hAdm' := hAdm
  have hd1 : dTV (discreteMeasure x w) μtilde < 1 / 3 := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd (min_le_left _ _)
  have hw_pos : ∀ m : Fin Mtilde, 0 < wTilde m := fun m ↦
    ((admissible_perturbation_weights_bound hA.nodes_injective
      (fun m ↦ (hA.weights_pos m).le) hAdm' hd1).1 (permTilde.symm m)).trans_eq (by simp [wTilde])
  have hunique_seq := scsp_perturbed_unique_of_phase1_phase2 hA hτ hAdm' hdlt
  obtain ⟨hmeas_s, hmeas_g⟩ :=
    scspMeasure_comp_perm_of_refl_unique v yTilde permTilde hw_pos hunique_seq
  have hstab := scsp_tv_stability_with_const hA hτ μtilde (yTilde ∘ permTilde) hAdm' hdlt
  have hscsp_eq : scspMeasure v yTilde permTilde wTilde =
      scspMeasure v (yTilde ∘ permTilde) (Equiv.refl (Fin Mtilde)) (wTilde ∘ permTilde) :=
    hmeas_s
  have hgscsp_eq : gscspMeasure v yTilde permTilde wTilde =
      scspMeasure v (yTilde ∘ permTilde) (Equiv.refl (Fin Mtilde)) (wTilde ∘ permTilde) := by
    rw [hmeas_g, hmeas_s]
  refine ⟨?_, ?_⟩
  · rw [dTV_congr rfl hscsp_eq]; exact hstab
  · rw [dTV_congr (gscspMeasure_eq_scspMeasure hA) hgscsp_eq]; exact hstab

end StabilityProof

/-! ### 2. Concrete Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

private lemma interval_abs_linear_lower_bound (c₀ c₁ : ℝ) :
    |c₁| ≤ ∫ t in Set.Icc (0 : ℝ) 2, |c₀ + c₁ * t| ∧
    |c₀| ≤ (3 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 2, |c₀ + c₁ * t| := by
  let f : ℝ → ℝ := fun t ↦ c₀ + c₁ * t
  have hcont : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hint_eq (a b : ℝ) : ∫ t in a..b, f t = c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) := by
    dsimp only [f]
    rw [intervalIntegral.integral_add (f := fun _ ↦ c₀) (g := fun t ↦ c₁ * t)
      (continuous_const.intervalIntegrable a b)
      ((continuous_const.mul continuous_id).intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) c₀,
      intervalIntegral.integral_const_mul, integral_id]
  have hint01 : ∫ t in (0 : ℝ)..1, f t = c₀ + c₁ / 2 := by rw [hint_eq]; ring
  have hint12 : ∫ t in (1 : ℝ)..2, f t = c₀ + 3 * c₁ / 2 := by rw [hint_eq]; ring
  have hsplit : ∫ t in Set.Icc (0 : ℝ) 2, |f t| =
      (∫ t in (0 : ℝ)..1, |f t|) + (∫ t in (1 : ℝ)..2, |f t|) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.abs.intervalIntegrable 0 1) (hcont.abs.intervalIntegrable 1 2)).symm
  have h01 : |c₀ + c₁ / 2| ≤ ∫ t in (0 : ℝ)..1, |f t| := by
    rw [← hint01]; exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have h12 : |c₀ + 3 * c₁ / 2| ≤ ∫ t in (1 : ℝ)..2, |f t| := by
    rw [← hint12]; exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have hc1_le : |c₁| ≤ ∫ t in Set.Icc (0 : ℝ) 2, |f t| := by
    have htri : |c₁| = |(c₀ + 3 * c₁ / 2) - (c₀ + c₁ / 2)| := by ring_nf
    rw [htri, hsplit]; exact (abs_sub _ _).trans (add_le_add h12 h01 |>.trans_eq (add_comm _ _))
  have hc0_le : |c₀| ≤ (3 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 2, |f t| := by
    have htri : |c₀| = |(c₀ + c₁ / 2) - c₁ / 2| := by ring_nf
    rw [htri]
    calc |(c₀ + c₁ / 2) - c₁ / 2| ≤ |c₀ + c₁ / 2| + |c₁| / 2 := by
          simpa [abs_div] using abs_sub (c₀ + c₁ / 2) (c₁ / 2)
      _ ≤ (∫ t in (0 : ℝ)..1, |f t|) + (∫ t in Set.Icc (0 : ℝ) 2, |f t|) / 2 :=
          add_le_add h01 (div_le_div_of_nonneg_right hc1_le (by norm_num))
      _ ≤ (∫ t in Set.Icc (0 : ℝ) 2, |f t|) + (∫ t in Set.Icc (0 : ℝ) 2, |f t|) / 2 := by
          have h01_le : ∫ t in (0 : ℝ)..1, |f t| ≤ ∫ t in Set.Icc (0 : ℝ) 2, |f t| := by
            have h12_nn : 0 ≤ ∫ t in (1 : ℝ)..2, |f t| :=
              intervalIntegral.integral_nonneg (by norm_num : (1 : ℝ) ≤ 2)
                fun t _ ↦ abs_nonneg (f t)
            rw [hsplit]; linarith
          exact add_le_add h01_le le_rfl
      _ = (3 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 2, |f t| := by ring
  exact ⟨hc1_le, hc0_le⟩

/-- Concrete $M = 3$, $N = 2$ intended-domain witness satisfying `SCSPAssumptions` for the
linear polynomial basis $\{1, t\}$ over $X = \mathbb{R}$ with $\mu_X = \mathrm{vol}|_{[0, 2]}$,
nodes $(0, 1, 2)$, and weights $(2, 1, 2)$. -/
theorem scspAssumptions_witness :
    SCSPAssumptions ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2))
      (![(fun _ : ℝ ↦ (1 : ℝ)), (fun t : ℝ ↦ t)] : Fin 2 → ℝ → ℝ)
      (![(0 : ℝ), 1, 2] : Fin 3 → ℝ) (Equiv.refl (Fin 3)) (![(2 : ℝ), 1, 2] : Fin 3 → ℝ) := by
  let v : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t]
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let w : Fin 3 → ℝ := ![2, 1, 2]
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [x] at hab)
  have hw_pos : ∀ m : Fin 3, 0 < w m := fun m ↦ by fin_cases m <;> norm_num [w]
  have hcheb : IsChebyshevSystem (vandermondeMatrix v x) := by
    rw [isChebyshevSystem_iff]; intro S hS
    have hV_eq : vandermondeMatrix v x =
        vandermondeMatrix (fun (n : Fin 2) (z : ℝ) ↦ z ^ (n : ℕ)) x := by
      ext m n; fin_cases n <;> simp [v, vandermondeMatrix_apply]
    rw [hV_eq]
    have hmat : ((vandermondeMatrix (fun (n : Fin 2) (z : ℝ) ↦ z ^ (n : ℕ)) x).submatrix
        (S.orderEmbOfFin hS) id) =
        Matrix.vandermonde (fun i : Fin 2 ↦ x (S.orderEmbOfFin hS i)) := by
      ext i n; simp [Matrix.vandermonde_apply, vandermondeMatrix_apply]
    rw [hmat, Matrix.det_vandermonde_ne_zero_iff]
    exact hx_inj.comp (S.orderEmbOfFin hS).injective
  have hl1 : ∀ n : Fin 2, 0 < ∫ z, |v n z| ∂((volume : Measure ℝ).restrict (Set.Icc 0 2)) := by
    intro n; fin_cases n
    · change 0 < ∫ z, |v 0 z| ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2))
      have heq : (fun z : ℝ ↦ |v 0 z|) = fun _ ↦ (1 : ℝ) := funext fun z ↦ by simp [v]
      rw [heq, MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Icc]
      norm_num
    · change 0 < ∫ z, |v 1 z| ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2))
      have h1 := (interval_abs_linear_lower_bound 0 1).1
      have heq : (fun z : ℝ ↦ |0 + 1 * z|) = fun z ↦ |v 1 z| := funext fun z ↦ by simp [v]
      rw [← heq]
      exact lt_of_lt_of_le (by norm_num) h1
  refine ⟨by decide, by decide, hx_inj, hw_pos, hcheb, hl1, fun j hj hlen ↦ ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 (Equiv.refl (Fin 3)) w 0
  let idx : Fin 3 → Fin 3 := st.active.get ∘ Fin.cast hlen.symm
  have hidx_eq : ∀ i : Fin 3, idx i = i := fun i ↦ by
    fin_cases i <;>
      simp [idx, Function.comp_apply, List.get_eq_getElem, st, scspStateAt_zero, scspInit_active]
  let n₀ : Fin 3 → ℝ := ![1, -2, 1]
  refine ⟨n₀, 1, fun h ↦ by have h0 := congrFun h 0; norm_num [n₀] at h0, ?_,
    by norm_num [n₀], fun i hi _ ↦ ?_⟩
  · ext q; fin_cases q
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, n₀]; norm_num
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, n₀]
  · fin_cases i
    · simp [n₀]; norm_num
    · exact False.elim (hi rfl)
    · simp [n₀]; norm_num

/-- Joint non-vacuity witness for `scsp_tv_stability` and `gscsp_tv_stability` on the $[0, 2]$
linear-basis instance above, exhibiting an enlarged $M' = 4$ admissible perturbation
$\widetilde{\mu} \in P_{1/4}(\mu_M, \Sigma)$ (`seqTilde = ![0, 1, 2, 3/2]`) strictly inside the
stability neighborhood ($0 < d_{\mathrm{TV}}(\mu_M, \widetilde{\mu}) < \delta_0$) and satisfying
the local Lipschitz TV bound for both `SCSP` and `GSCSP`. -/
theorem scsp_stability_joint_witness :
    let μX := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 2)
    let v : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t]
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let w : Fin 3 → ℝ := ![2, 1, 2]
    let perm : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
    let hA := scspAssumptions_witness
    let δ₀ := scspStabilityRadius hA (1 / 4)
    let C := scspStabilityLipConst hA (1 / 4)
    let seqTilde : Fin 4 → ℝ := ![0, 1, 2, 3 / 2]
    let wTilde : Fin 4 → ℝ := ![2, 1, 2, δ₀]
    let μtilde := discreteMeasure seqTilde wTilde
    0 < δ₀ ∧ 0 < C ∧
    IsAdmissibleScspPerturbation μX v x perm (1 / 4) μtilde seqTilde ∧
    0 < dTV (discreteMeasure x w) μtilde ∧
    dTV (discreteMeasure x w) μtilde < δ₀ ∧
    dTV (scspMeasure v x perm w)
        (scspMeasure v seqTilde (Equiv.refl (Fin 4)) fun m ↦ μtilde.real {seqTilde m}) ≤
      C * dTV (discreteMeasure x w) μtilde ∧
    dTV (gscspMeasure v x perm w)
        (gscspMeasure v seqTilde (Equiv.refl (Fin 4)) fun m ↦ μtilde.real {seqTilde m}) ≤
      C * dTV (discreteMeasure x w) μtilde := by
  intro μX v x w perm hA δ₀ C seqTilde wTilde μtilde
  have hτ : (0 : ℝ) < 1 / 4 := by norm_num
  have hδ₀_pos : 0 < δ₀ := scspStabilityRadius_pos hA hτ
  have hC_pos : 0 < C := scspStabilityLipConst_pos hA hτ
  have hseq_inj : Function.Injective seqTilde := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [seqTilde] at hab)
  have hwT_pos : ∀ m : Fin 4, 0 < wTilde m := fun m ↦ by
    fin_cases m <;> [norm_num [wTilde]; norm_num [wTilde]; norm_num [wTilde]; exact hδ₀_pos]
  have hfs : IsFinitelySupportedMeasure μtilde :=
    isFinitelySupportedMeasure_discreteMeasure seqTilde fun m ↦ (hwT_pos m).le
  have hrange : Set.range seqTilde = ↑(discreteSupport μtilde) := by
    ext z
    rw [Finset.mem_coe, show μtilde = discreteMeasure seqTilde wTilde from rfl,
      mem_discreteSupport_discreteMeasure_iff seqTilde hwT_pos, Set.mem_range]
  have hx_new : (3 / 2 : ℝ) ∈ xTau μX v (1 / 4) := by
    rw [mem_xTau_iff]; intro f hf hf_pos
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf with ⟨c, rfl⟩
    obtain ⟨hc1, hc0⟩ := interval_abs_linear_lower_bound (c 0) (c 1)
    have hpt : ∀ z : ℝ, (∑ j : Fin 2, c j • v j) z = c 0 + c 1 * z := fun z ↦ by
      simp [Fin.sum_univ_two, v]
    simp_rw [hpt] at hf_pos ⊢
    have hval : |c 0 + c 1 * (3 / 2)| ≤ 4 * ∫ z in Set.Icc (0 : ℝ) 2, |c 0 + c 1 * z| := by
      have hI_nn : 0 ≤ ∫ z in Set.Icc (0 : ℝ) 2, |c 0 + c 1 * z| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      have h1 : |c 0 + c 1 * (3 / 2)| ≤ |c 0| + (3 / 2) * |c 1| := by
        calc |c 0 + c 1 * (3 / 2)| ≤ |c 0| + |c 1 * (3 / 2)| := abs_add_le _ _
          _ = |c 0| + (3 / 2) * |c 1| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; ring
      linarith
    rw [div_le_iff₀ hf_pos]; exact hval.trans_eq (by dsimp only [μX]; ring)
  have hAdm : IsAdmissibleScspPerturbation μX v x perm (1 / 4) μtilde seqTilde := by
    rw [isAdmissibleScspPerturbation_iff]
    refine ⟨hfs, hseq_inj, hrange, by decide, fun i ↦ by fin_cases i <;> rfl, fun z hz hzx ↦ ?_⟩
    rw [← Finset.mem_coe, ← hrange, Set.mem_range] at hz
    rcases hz with ⟨m, rfl⟩
    fin_cases m
    · exact absurd ⟨0, rfl⟩ hzx
    · exact absurd ⟨1, rfl⟩ hzx
    · exact absurd ⟨2, rfl⟩ hzx
    · exact hx_new
  have hμ_pad : discreteMeasure x w = discreteMeasure seqTilde ![2, 1, 2, 0] := by
    rw [discreteMeasure_def, discreteMeasure_def, Fin.sum_univ_three, Fin.sum_univ_four]
    simp [x, w, seqTilde]
  have hdiff : tvDiffNorm (discreteMeasure x w) μtilde = δ₀ := by
    rw [tvDiffNorm_congr hμ_pad rfl, tvDiffNorm_discreteMeasure_of_injective hseq_inj
      (fun m ↦ by fin_cases m <;> norm_num) (fun m ↦ (hwT_pos m).le), Fin.sum_univ_four]
    simp [wTilde, abs_of_pos hδ₀_pos]
  have htv1 : tvNorm (discreteMeasure x w) = 5 := by
    rw [tvNorm_discreteMeasure x (fun m ↦ (hA.weights_pos m).le), Fin.sum_univ_three]
    norm_num [w]
  have htv2 : tvNorm μtilde = 5 + δ₀ := by
    rw [tvNorm_discreteMeasure seqTilde (fun m ↦ (hwT_pos m).le), Fin.sum_univ_four]
    simp [wTilde]; ring
  have hdTV_eq : dTV (discreteMeasure x w) μtilde = δ₀ / (10 + δ₀) := by
    rw [dTV_eq_div (by rw [htv1, htv2]; linarith), hdiff, htv1, htv2]; ring_nf
  have hdTV_pos : 0 < dTV (discreteMeasure x w) μtilde := by
    rw [hdTV_eq]; exact div_pos hδ₀_pos (by linarith)
  have hdTV_lt : dTV (discreteMeasure x w) μtilde < δ₀ := by
    rw [hdTV_eq, div_lt_iff₀ (by linarith)]; nlinarith
  have hstab_s := scsp_tv_stability_with_const hA hτ μtilde seqTilde hAdm hdTV_lt
  have hAdm_refl :
      IsAdmissibleScspPerturbation μX v x perm (1 / 4) μtilde (seqTilde ∘ Equiv.refl (Fin 4)) := by
    simpa only [Equiv.coe_refl, Function.comp_id] using hAdm
  have hstab_g := (scsp_and_gscsp_tv_stability_perm hA hτ μtilde seqTilde (Equiv.refl (Fin 4))
    hAdm_refl hdTV_lt).2
  exact ⟨hδ₀_pos, hC_pos, hAdm, hdTV_pos, hdTV_lt, hstab_s, hstab_g⟩

end NonVacuityWitness

end Papers.arxiv_2510_14916
