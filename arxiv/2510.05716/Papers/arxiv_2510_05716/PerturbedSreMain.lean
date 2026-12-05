module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Krabbe, "A Note on
   "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A
   Stochastic Recurrence Equations Approach"", arXiv:2510.05716,
   https://arxiv.org/abs/2510.05716. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05716.BackwardContraction
public import Papers.arxiv_2510_05716.Basic
public import Papers.arxiv_2510_05716.ExistenceUniqueness
public import Papers.arxiv_2510_05716.Lemmata
public import Papers.arxiv_2510_05716.LipschitzIterates
public import Papers.arxiv_2510_05716.PerturbedSre

/-!
# Proposition 3: Exponential Convergence of Perturbed Stochastic Recurrence Equations

This module proves Proposition 3 from Section `\ref{sec:results}` (and Section `\ref{sec:proofs}`)
of Frederik Krabbe's note (`arXiv:2510.05716`, `note_3.tex`,
generalizing Theorem 2.10 of Straumann & Mikosch 2006 to complete subsets `Y` of a separable
Banach space `B`):

1. **`proposition_3_of_iterBackward_lip_tendsto`**:
   Under the assumptions of Proposition 1, `𝔼[log⁺ ‖Y_0‖] < ∞`, `‖Φhat_t(y) - Φ_t(y)‖ → 0` e.a.s.,
   and `Λ(Φhat_t - Φ_t) → 0` e.a.s., if the `r`-step shift `θ^r` is ergodic and
   `Λ(Φhat_t^{(r)} - Φ_t^{(r)}) → 0` e.a.s. as `t → ∞`, then any perturbed solution
   `Yhat_t = Φhat_t(Yhat_{t-1})` in `Y` satisfies `‖Yhat_t - Y_t‖ → 0` e.a.s. as `t → ∞`.
2. **`proposition_3_of_r_eq_one`**:
   Specializes to `r = 1` for arbitrary nonlinear Lipschitz maps on `Y ⊆ B` without any extra
   hypotheses beyond Proposition 3's stated assumptions.
3. **`proposition_3_of_affine`**:
   Specializes to arbitrary `r ≥ 1` when `Φhat_t` satisfies the affine difference-of-differences
   bound on `Y`.

## Main declarations

- `Papers.«arxiv-2510.05716».proposition_3_of_iterBackward_lip_tendsto`
- `Papers.«arxiv-2510.05716».proposition_3_of_r_eq_one`
- `Papers.«arxiv-2510.05716».proposition_3_of_affine`

## Source correspondence

- `note_3.tex`, Section `\ref{sec:results}`,
  Proposition `\ref{prop:3}` (lines 158–169) and Section `\ref{sec:proofs}`,
  Subsection `Proof of Proposition \ref{prop:3}` (lines 187–311,
  Equations `\eqref{eq:WTS}`, `\eqref{eq:wts1}`, `\eqref{eq:wts2}`,
  `\eqref{eq:proof1}`, `\eqref{eq:proof2}`).

## Formalization notes

See `README.md#formalization-notes` regarding Eq. (13) (lines 198–200 and 215)
and block-subsequence ergodicity at line 251 of `note_3.tex` when `r ≥ 2`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_05716

section Proposition3

/-- **Proposition 3 (Core block-ergodic version, Krabbe 2025, Section `\ref{sec:results}`)**:
Under the assumptions of Proposition 1, `𝔼[log⁺ ‖Y_0‖] < ∞`, `‖Φhat_t(y) - Φ_t(y)‖ → 0` e.a.s.,
and `Λ(Φhat_t - Φ_t) → 0` e.a.s., if the `r`-step shift `θ^r` is ergodic and
`Λ(Φhat_t^{(r)} - Φ_t^{(r)}) → 0` e.a.s. as `t → ∞`, then any forward solution
`Yhat_t = Φhat_t(Yhat_{t-1})` in `Y` satisfies `‖Yhat_t - Y_t‖ → 0` e.a.s. as `t → ∞`. -/
theorem proposition_3_of_iterBackward_lip_tendsto
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B} {Φhat : ℤ → Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    (hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y)
    (hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    {r : ℕ} (hr : 1 ≤ r)
    (hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r 0)))
    (herg_r : Ergodic (zpowEquiv θ (r : ℤ)) μ)
    (hlog_Y₀ : Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y 0 ω‖) μ)
    (hpert_pt : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω y - shiftMap Φ₀ θ (t : ℤ) ω y‖))
    (hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)))
    (hpert_lip_r : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) r (t : ℤ) x -
            iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r (t : ℤ) x)))
    {Yhat : ℕ → Ω → B}
    (hYhat_mem : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat t ω ∈ Y)
    (hYhat_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω)) :
    TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Yhat t ω - sreLimit Φ₀ θ Y y (t : ℤ) ω‖) := by
  classical
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  have hΦ_maps : ∀ u ω, MapsTo (Φ u ω) Y Y := fun u ω ↦ hΦ₀_maps (zpowEquiv θ u ω)
  have hΦ_meas : ∀ u : ℤ, ∀ x ∈ Y, Measurable (fun ω ↦ Φ u ω x) := fun u x hx ↦
    (hΦ₀_meas x hx).comp (zpowEquiv θ u).measurable
  have hΦ_lip : ∀ u ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ u ω) Y := fun u ω ↦
    hΦ₀_lip (zpowEquiv θ u ω)
  obtain ⟨_, hsol, _⟩ := exists_stationary_ergodic_sre_solution herg hY_complete
    hΦ₀_maps hΦ₀_meas hΦ₀_lip hy hlog_diff hlog_lip₀ hr hneg
  have hlog_Y₀_sub : Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y 0 ω - y‖) μ := by
    have hdom : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ ‖sreLimit Φ₀ θ Y y 0 ω‖ + log⁺ ‖y‖) μ :=
      ((integrable_const _).add hlog_Y₀).add (integrable_const _)
    refine Integrable.mono' hdom
      (Real.continuous_posLog.comp_aestronglyMeasurable
        ((measurable_sreLimit hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy 0).sub
          measurable_const).norm.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg posLog_nonneg]
    have hnn : -1 ≤ ‖sreLimit Φ₀ θ Y y 0 ω - y‖ :=
      by linarith [norm_nonneg (sreLimit Φ₀ θ Y y 0 ω - y)]
    exact (Real.posLog_le_posLog hnn (norm_sub_le _ _)).trans
      (posLog_add_le_two_mul_log_two (norm_nonneg _) (norm_nonneg _))
  have hlog_Y_sub : ∀ s : ℤ, Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y s ω - y‖) μ := by
    intro s
    have hmp := zpowEquiv_measurePreserving herg.toMeasurePreserving s
    have heq : (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y s ω - y‖) =
        (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y 0 ω - y‖) ∘ zpowEquiv θ s := by
      ext ω
      dsimp [Function.comp_apply]
      rw [sreLimit_eq_zero_shift]
    rw [heq]
    exact (hmp.integrable_comp_emb (zpowEquiv θ s).measurableEmbedding).mpr hlog_Y₀_sub
  let X₀ : Ω → ℝ := fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) r 0)
  have hX₀_nn : ∀ ω, 0 ≤ X₀ ω := fun ω ↦ lipConstOn_nonneg Y _
  have hX₀_meas : Measurable X₀ :=
    measurable_lipConstOn
      (fun x hx ↦ measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip r 0 hx)
      (fun ω ↦ iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
        (fun u ↦ hΦ_lip u ω) r 0)
  let L0 : ℕ → Ω → ℝ := fun k ω ↦
    lipConstOn Y (iterBackward (fun u ↦ Φ u ω) r (((k + 1) * r : ℕ) : ℤ))
  let Lhat : ℕ → Ω → ℝ := fun k ω ↦
    lipConstOn Y (iterBackward (fun u ↦ Φhat u ω) r (((k + 1) * r : ℕ) : ℤ))
  let D_lip : ℕ → Ω → ℝ := fun k ω ↦
    lipConstOn Y (fun x ↦
      iterBackward (fun u ↦ Φhat u ω) r (((k + 1) * r : ℕ) : ℤ) x -
        iterBackward (fun u ↦ Φ u ω) r (((k + 1) * r : ℕ) : ℤ) x)
  let D_pt : ℕ → Ω → ℝ := fun k ω ↦
    ‖iterBackward (fun u ↦ Φhat u ω) r (((k + 1) * r : ℕ) : ℤ) y -
      iterBackward (fun u ↦ Φ u ω) r (((k + 1) * r : ℕ) : ℤ) y‖
  have hL0_eq_shift : ∀ k ω, L0 k ω = X₀ (((zpowEquiv θ (r : ℤ))^[k + 1]) ω) := by
    intro k ω
    change lipConstOn Y (iterBackward (fun u ↦ Φ u ω) r (((k + 1) * r : ℕ) : ℤ)) =
      lipConstOn Y (iterBackward (fun u ↦ Φ u (((zpowEquiv θ (r : ℤ))^[k + 1]) ω)) r 0)
    have hzpow : ((zpowEquiv θ (r : ℤ))^[k + 1]) ω =
        zpowEquiv θ (((k + 1) * r : ℕ) : ℤ) ω := by
      induction k with
      | zero =>
        simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, ← zpowEquiv_apply_add]
        congr 1
        push_cast
        ring_nf
    rw [hzpow]
    congr 1
    exact funext fun x ↦ congr_fun (iterBackward_shift Φ₀ θ r (((k + 1) * r : ℕ) : ℤ) ω) x
  have hD_lip_eas : TendstoExpAE μ D_lip := by
    have hsub : TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) r ((t : ℤ) * (r : ℤ) + 0) x -
            iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r ((t : ℤ) * (r : ℤ) + 0) x)) := by
      simpa [Nat.cast_mul] using hpert_lip_r.subseq_mul hr 0
    have hshift := hsub.shift_int
      (X := fun (s : ℤ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) r (s * (r : ℤ) + 0) x -
            iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r (s * (r : ℤ) + 0) x)) 1
    refine hshift.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun k ↦ ?_)
    refine ⟨lipConstOn_nonneg Y _, ?_⟩
    dsimp [D_lip]
    simp only [add_zero]
    exact le_rfl
  have hD_pt_eas : TendstoExpAE μ D_pt := by
    have hc2 := tendstoExpAE_iterBackward_apply_sub herg hΦ₀_maps hΦ₀_meas hΦ₀_lip
      hΦhat_maps hΦhat_lip hy hlog_diff hlog_lip₀ hpert_pt hpert_lip r
    have hsub : TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
        ‖iterBackward (fun u ↦ Φhat u ω) r ((t : ℤ) * (r : ℤ) + 0) y -
          iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r ((t : ℤ) * (r : ℤ) + 0) y‖) := by
      simpa [Nat.cast_mul] using hc2.subseq_mul hr 0
    have hshift := hsub.shift_int
      (X := fun (s : ℤ) (ω : Ω) ↦
        ‖iterBackward (fun u ↦ Φhat u ω) r (s * (r : ℤ) + 0) y -
          iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r (s * (r : ℤ) + 0) y‖) 1
    refine hshift.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun k ↦ ?_)
    refine ⟨norm_nonneg _, ?_⟩
    dsimp [D_pt]
    simp only [add_zero]
    exact le_rfl
  have hLhat_le_L0_add : ∀ k ω, Lhat k ω ≤ L0 k ω + D_lip k ω := by
    intro k ω
    have h1 := abs_lipConstOn_sub_le
      (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦhat_maps u ω) (fun u ↦ hΦhat_lip u ω)
        r (((k + 1) * r : ℕ) : ℤ))
      (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω) (fun u ↦ hΦ_lip u ω)
        r (((k + 1) * r : ℕ) : ℤ))
    have h2 : |Lhat k ω - L0 k ω| ≤ D_lip k ω := h1
    linarith [(abs_sub_le_iff.mp h2).1]
  have hL0_le_Lhat_add : ∀ k ω, L0 k ω ≤ Lhat k ω + D_lip k ω := by
    intro k ω
    have h1 := abs_lipConstOn_sub_le
      (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦhat_maps u ω) (fun u ↦ hΦhat_lip u ω)
        r (((k + 1) * r : ℕ) : ℤ))
      (iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω) (fun u ↦ hΦ_lip u ω)
        r (((k + 1) * r : ℕ) : ℤ))
    have h2 : |Lhat k ω - L0 k ω| ≤ D_lip k ω := h1
    linarith [(abs_sub_le_iff.mp h2).2]
  -- Step 1 (`eq:WTS`): `‖Yhat (t * r) - Y_{t * r}‖ → 0` e.a.s.
  let d : ℕ → Ω → ℝ := fun t ω ↦ ‖Yhat (t * r) ω - sreLimit Φ₀ θ Y y ((t * r : ℕ) : ℤ) ω‖
  let Z : ℕ → Ω → ℝ := fun k ω ↦
    D_lip k ω * ‖sreLimit Φ₀ θ Y y ((k * r : ℕ) : ℤ) ω - y‖ + D_pt k ω
  have hae_block : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Yhat ((k + 1) * r) ω =
        iterBackward (fun u ↦ Φhat u ω) r (((k + 1) * r : ℕ) : ℤ) (Yhat (k * r) ω) ∧
      sreLimit Φ₀ θ Y y (((k + 1) * r : ℕ) : ℤ) ω =
        iterBackward (fun u ↦ Φ u ω) r (((k + 1) * r : ℕ) : ℤ)
          (sreLimit Φ₀ θ Y y ((k * r : ℕ) : ℤ) ω) := by
    have hae_all : ∀ᵐ ω ∂μ,
        (∀ t : ℕ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω)) ∧
        (∀ s : ℤ, sreLimit Φ₀ θ Y y s ω = Φ s ω (sreLimit Φ₀ θ Y y (s - 1) ω)) :=
      (ae_all_iff.mpr hYhat_sre).and (ae_all_iff.mpr hsol)
    filter_upwards [hae_all] with ω ⟨hYh, hYs⟩ k
    have hstep : ∀ m : ℕ,
        Yhat (k * r + m) ω =
          iterBackward (fun u ↦ Φhat u ω) m (((k * r + m : ℕ) : ℤ)) (Yhat (k * r) ω) ∧
        sreLimit Φ₀ θ Y y ((k * r + m : ℕ) : ℤ) ω =
          iterBackward (fun u ↦ Φ u ω) m (((k * r + m : ℕ) : ℤ))
            (sreLimit Φ₀ θ Y y ((k * r : ℕ) : ℤ) ω) := by
      intro m
      induction m with
      | zero =>
        simp
      | succ m ihm =>
        rcases ihm with ⟨ih1, ih2⟩
        have hsub : (((k * r + (m + 1) : ℕ) : ℤ)) - 1 = ((k * r + m : ℕ) : ℤ) := by
          push_cast
          ring
        refine ⟨?_, ?_⟩
        · rw [iterBackward_succ, Function.comp_apply, hsub, ← ih1, ← Nat.add_assoc]
          exact hYh (k * r + m)
        · rw [iterBackward_succ, Function.comp_apply, hsub, ← ih2]
          have hsol_m := hYs ((k * r + (m + 1) : ℕ) : ℤ)
          rwa [hsub] at hsol_m
    have hkr : k * r + r = (k + 1) * r := by ring
    simpa [hkr] using hstep r
  have hae_mem_all : ∀ᵐ ω ∂μ, ∀ t : ℕ, Yhat t ω ∈ Y := ae_all_iff.mpr hYhat_mem
  have hae_unroll : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      d t ω ≤ (∏ k ∈ Finset.range t, Lhat k ω) * d 0 ω +
        ∑ k ∈ Finset.range t, (∏ l ∈ Finset.Ico (k + 1) t, Lhat l ω) * Z k ω := by
    filter_upwards [hae_block, hae_mem_all] with ω hblk hmem
    have hrec : ∀ k : ℕ, d (k + 1) ω ≤ Lhat k ω * d k ω + Z k ω := by
      intro k
      rcases hblk k with ⟨hb1, hb2⟩
      let xhat : B := Yhat (k * r) ω
      let xtrue : B := sreLimit Φ₀ θ Y y ((k * r : ℕ) : ℤ) ω
      have hxhat_mem : xhat ∈ Y := hmem (k * r)
      have hxtrue_mem : xtrue ∈ Y := sreLimit_mem hy _ ω
      let Fhat : B → B := iterBackward (fun u ↦ Φhat u ω) r (((k + 1) * r : ℕ) : ℤ)
      let Ftrue : B → B := iterBackward (fun u ↦ Φ u ω) r (((k + 1) * r : ℕ) : ℤ)
      have htri : ‖Fhat xhat - Ftrue xtrue‖ ≤
          ‖Fhat xhat - Fhat xtrue‖ +
            ‖(Fhat xtrue - Ftrue xtrue) - (Fhat y - Ftrue y)‖ +
            ‖Fhat y - Ftrue y‖ := by
        have h1 : Fhat xhat - Ftrue xtrue =
            (Fhat xhat - Fhat xtrue) + ((Fhat xtrue - Ftrue xtrue) - (Fhat y - Ftrue y)) +
              (Fhat y - Ftrue y) := by abel
        rw [h1]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hlip_hat : ∃ K : ℝ≥0, LipschitzOnWith K Fhat Y :=
        iterBackward_exists_lipschitzOnWith (fun u ↦ hΦhat_maps u ω)
          (fun u ↦ hΦhat_lip u ω) r _
      have hlip_true : ∃ K : ℝ≥0, LipschitzOnWith K Ftrue Y :=
        iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
          (fun u ↦ hΦ_lip u ω) r _
      have hb_1 : ‖Fhat xhat - Fhat xtrue‖ ≤ Lhat k ω * d k ω :=
        norm_sub_le_lipConstOn_mul hlip_hat hxhat_mem hxtrue_mem
      have hb_2 : ‖(Fhat xtrue - Ftrue xtrue) - (Fhat y - Ftrue y)‖ ≤
          D_lip k ω * ‖xtrue - y‖ :=
        norm_sub_le_lipConstOn_mul (exists_lipschitzOnWith_sub hlip_hat hlip_true) hxtrue_mem hy
      dsimp [d, Z, Fhat, Ftrue, xhat, xtrue, D_pt] at hb1 hb2 htri hb_1 hb_2 ⊢
      rw [hb1, hb2]
      linarith
    intro t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      calc d (t + 1) ω
          ≤ Lhat t ω * d t ω + Z t ω := hrec t
        _ ≤ Lhat t ω * ((∏ k ∈ Finset.range t, Lhat k ω) * d 0 ω +
              ∑ k ∈ Finset.range t, (∏ l ∈ Finset.Ico (k + 1) t, Lhat l ω) * Z k ω) +
              Z t ω :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih (lipConstOn_nonneg Y _)) _
        _ = (∏ k ∈ Finset.range (t + 1), Lhat k ω) * d 0 ω +
              ∑ k ∈ Finset.range (t + 1),
                (∏ l ∈ Finset.Ico (k + 1) (t + 1), Lhat l ω) * Z k ω := by
            rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
              Finset.prod_empty, one_mul, mul_add, mul_assoc, Finset.mul_sum]
            simp only [← add_assoc]
            congr 1
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hlt : k + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
              rw [Finset.prod_Ico_succ_top hlt]
              ring
  -- `eq:wts1`: `(∏ k ∈ range t, Lhat k ω) * d 0 ω → 0` e.a.s.
  have hwts1 : TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦ (∏ k ∈ Finset.range t, Lhat k ω) * d 0 ω) := by
    have hprod_eas : TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦ ∏ k ∈ Finset.range t, Lhat k ω) :=
      tendstoExpAE_finset_prod_of_ae_le_add herg_r hX₀_meas hX₀_nn hneg
        (fun _ _ ↦ lipConstOn_nonneg Y _)
        (Eventually.of_forall fun ω k ↦ by
          rw [← hL0_eq_shift]
          exact hLhat_le_L0_add k ω)
        hD_lip_eas
    have hmul := hprod_eas.mul_ae_const (fun ω ↦ d 0 ω)
    refine hmul.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun t ↦ ?_)
    refine ⟨mul_nonneg (Finset.prod_nonneg fun k _ ↦ lipConstOn_nonneg Y _) (norm_nonneg _), ?_⟩
    rw [mul_comm]
  -- `eq:wts2`: `∑ k ∈ range t, (∏ l ∈ Ico (k + 1) t, Lhat l ω) * Z k ω → 0` e.a.s.
  have hZ_eas : TendstoExpAE μ Z := by
    let Ysub₀ : Ω → ℝ := fun ω ↦ ‖sreLimit Φ₀ θ Y y 0 ω - y‖
    have hYsub₀_meas : Measurable Ysub₀ :=
      ((measurable_sreLimit hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy 0).sub
        measurable_const).norm
    have hterm_Z1 : TendstoExpAE μ
        (fun k ω ↦ D_lip k ω * ‖sreLimit Φ₀ θ Y y ((k * r : ℕ) : ℤ) ω - y‖) := by
      have heq : (fun k ω ↦ D_lip k ω * ‖sreLimit Φ₀ θ Y y ((k * r : ℕ) : ℤ) ω - y‖) =
          fun k ω ↦ D_lip k ω * Ysub₀ (zpowEquiv θ ((k * r : ℕ) : ℤ) ω) := by
        ext k ω
        dsimp [Ysub₀]
        rw [sreLimit_eq_zero_shift]
      rw [heq]
      have hY_int0 : Integrable
          (fun ω ↦ log⁺ (Ysub₀ (zpowEquiv θ ((0 * r : ℕ) : ℤ) ω))) μ := by
        simpa [Ysub₀] using hlog_Y₀_sub
      refine tendstoExpAE_mul_of_identDistrib
        (fun _ _ ↦ lipConstOn_nonneg Y _)
        (fun _ _ ↦ norm_nonneg _)
        (fun k ↦ hYsub₀_meas.comp (zpowEquiv θ ((k * r : ℕ) : ℤ)).measurable)
        (fun k ↦ ?_) hY_int0 hD_lip_eas
      have hmp := zpowEquiv_measurePreserving herg.toMeasurePreserving ((k * r : ℕ) : ℤ)
      have hmp0 := zpowEquiv_measurePreserving herg.toMeasurePreserving ((0 * r : ℕ) : ℤ)
      change Measure.map (Ysub₀ ∘ zpowEquiv θ ((k * r : ℕ) : ℤ)) μ =
        Measure.map (Ysub₀ ∘ zpowEquiv θ ((0 * r : ℕ) : ℤ)) μ
      rw [← Measure.map_map hYsub₀_meas hmp.measurable, hmp.map_eq,
        ← Measure.map_map hYsub₀_meas hmp0.measurable, hmp0.map_eq]
    exact hterm_Z1.add hD_pt_eas
  obtain ⟨γ₁, hγ₁_pos, hγ₁_lt, hae_Z_bound⟩ := hZ_eas.exists_geometric_bound
  obtain ⟨εtilde, hεtilde_pos, hneg_Xtilde, hneg_Ytilde⟩ :=
    exists_add_pos_between_log_hasNegLogExpectation hX₀_meas hX₀_nn hneg hγ₁_pos hγ₁_lt
  let Xtilde₀ : Ω → ℝ := fun ω ↦ X₀ ω + εtilde
  let Ytilde₀ : Ω → ℝ := fun ω ↦ γ₁ / (X₀ ω + εtilde)
  let Ltilde : ℕ → Ω → ℝ := fun l ω ↦ L0 l ω + εtilde
  let Lhat_tilde : ℕ → Ω → ℝ := fun l ω ↦ Lhat l ω + εtilde
  have hLtilde_pos : ∀ l ω, 0 < Ltilde l ω := fun l ω ↦ by
    linarith [lipConstOn_nonneg Y (iterBackward (fun u ↦ Φ u ω) r (((l + 1) * r : ℕ) : ℤ))]
  have hLhat_tilde_pos : ∀ l ω, 0 < Lhat_tilde l ω := fun l ω ↦ by
    linarith [lipConstOn_nonneg Y (iterBackward (fun u ↦ Φhat u ω) r (((l + 1) * r : ℕ) : ℤ))]
  have hYtilde₀_meas : Measurable Ytilde₀ :=
    measurable_const.div (hX₀_meas.add measurable_const)
  have hYtilde₀_nn : ∀ ω, 0 ≤ Ytilde₀ ω := fun ω ↦
    div_nonneg hγ₁_pos.le (add_nonneg (hX₀_nn ω) hεtilde_pos.le)
  have hdenom_prod : TendstoExpAE μ
      (fun (m : ℕ) (ω : Ω) ↦ ∏ l ∈ Finset.range m, (γ₁ / Lhat_tilde l ω)) := by
    refine tendstoExpAE_finset_prod_of_ae_le_add herg_r hYtilde₀_meas hYtilde₀_nn hneg_Ytilde
      (fun l ω ↦ div_nonneg hγ₁_pos.le (hLhat_tilde_pos l ω).le)
      (Eventually.of_forall fun ω l ↦ ?_)
      (hD_lip_eas.mul_ae_const (fun _ : Ω ↦ γ₁ / εtilde ^ 2))
    have hshift_eq : Ytilde₀ (((zpowEquiv θ (r : ℤ))^[l + 1]) ω) = γ₁ / Ltilde l ω := by
      change γ₁ / (X₀ (((zpowEquiv θ (r : ℤ))^[l + 1]) ω) + εtilde) = γ₁ / (L0 l ω + εtilde)
      rw [hL0_eq_shift]
    rw [hshift_eq]
    have h1 : γ₁ / Lhat_tilde l ω - γ₁ / Ltilde l ω =
        γ₁ * (Ltilde l ω - Lhat_tilde l ω) / (Lhat_tilde l ω * Ltilde l ω) := by
      field_simp [(hLhat_tilde_pos l ω).ne', (hLtilde_pos l ω).ne']
    have hnum : Ltilde l ω - Lhat_tilde l ω ≤ D_lip l ω := by
      dsimp [Ltilde, Lhat_tilde]
      linarith [hL0_le_Lhat_add l ω]
    have hden : εtilde ^ 2 ≤ Lhat_tilde l ω * Ltilde l ω := by
      have hge1 : εtilde ≤ Lhat_tilde l ω := le_add_of_nonneg_left (lipConstOn_nonneg Y _)
      have hge2 : εtilde ≤ Ltilde l ω := le_add_of_nonneg_left (lipConstOn_nonneg Y _)
      nlinarith
    have hquot : γ₁ * (Ltilde l ω - Lhat_tilde l ω) / (Lhat_tilde l ω * Ltilde l ω) ≤
        (γ₁ / εtilde ^ 2) * D_lip l ω := by
      rw [div_le_iff₀ (mul_pos (hLhat_tilde_pos l ω) (hLtilde_pos l ω))]
      calc γ₁ * (Ltilde l ω - Lhat_tilde l ω)
          ≤ γ₁ * D_lip l ω := mul_le_mul_of_nonneg_left hnum hγ₁_pos.le
        _ = ((γ₁ / εtilde ^ 2) * D_lip l ω) * εtilde ^ 2 := by
            field_simp [hεtilde_pos.ne']
        _ ≤ ((γ₁ / εtilde ^ 2) * D_lip l ω) * (Lhat_tilde l ω * Ltilde l ω) :=
            mul_le_mul_of_nonneg_left hden
              (mul_nonneg (div_nonneg hγ₁_pos.le (sq_nonneg εtilde)) (lipConstOn_nonneg Y _))
    linarith
  obtain ⟨γ₂, hγ₂_pos, hγ₂_lt, hae_denom_bound⟩ := hdenom_prod.exists_geometric_bound
  have hnum_prod : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ∏ l ∈ Finset.range t, Lhat_tilde l ω) := by
    refine tendstoExpAE_finset_prod_of_ae_le_add herg_r
      (hX₀_meas.add measurable_const) (fun ω ↦ add_nonneg (hX₀_nn ω) hεtilde_pos.le) hneg_Xtilde
      (fun l ω ↦ (hLhat_tilde_pos l ω).le)
      (Eventually.of_forall fun ω l ↦ ?_) hD_lip_eas
    change Lhat l ω + εtilde ≤ (X₀ (((zpowEquiv θ (r : ℤ))^[l + 1]) ω) + εtilde) + D_lip l ω
    rw [← hL0_eq_shift]
    linarith [hLhat_le_L0_add l ω]
  let C_sum : Ω → ℝ := fun ω ↦
    ((if h : ∃ C ≥ 0, ∀ k : ℕ, Z k ω ≤ C * γ₁ ^ k then Classical.choose h else 0) * γ₁⁻¹) *
      ((if h : ∃ C ≥ 0, ∀ m : ℕ,
          ∏ l ∈ Finset.range m, (γ₁ / Lhat_tilde l ω) ≤ C * γ₂ ^ m then Classical.choose h else 0) /
        (1 - γ₂))
  have hwts2 : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        ∑ k ∈ Finset.range t, (∏ l ∈ Finset.Ico (k + 1) t, Lhat l ω) * Z k ω) := by
    have hmul := hnum_prod.mul_ae_const C_sum
    refine hmul.mono ?_
    filter_upwards [hae_Z_bound, hae_denom_bound] with ω hZω hDω
    obtain ⟨C₁, hC₁_nn, hC₁_b⟩ := hZω
    obtain ⟨C₂, hC₂_nn, hC₂_b⟩ := hDω
    let C₁' : ℝ :=
      if h : ∃ C ≥ 0, ∀ k : ℕ, Z k ω ≤ C * γ₁ ^ k then Classical.choose h else 0
    let C₂' : ℝ :=
      if h : ∃ C ≥ 0, ∀ m : ℕ,
        ∏ l ∈ Finset.range m, (γ₁ / Lhat_tilde l ω) ≤ C * γ₂ ^ m then Classical.choose h else 0
    have hC₁'_nn : 0 ≤ C₁' := by
      by_cases hex₁ : ∃ C ≥ 0, ∀ k : ℕ, Z k ω ≤ C * γ₁ ^ k
      · simp only [C₁', hex₁, ↓reduceDIte]
        exact (Classical.choose_spec hex₁).1
      · exact False.elim (hex₁ ⟨C₁, hC₁_nn, hC₁_b⟩)
    have hC₁'_b : ∀ k : ℕ, Z k ω ≤ C₁' * γ₁ ^ k := by
      by_cases hex₁ : ∃ C ≥ 0, ∀ k : ℕ, Z k ω ≤ C * γ₁ ^ k
      · simp only [C₁', hex₁, ↓reduceDIte]
        exact (Classical.choose_spec hex₁).2
      · exact False.elim (hex₁ ⟨C₁, hC₁_nn, hC₁_b⟩)
    have hC₂'_nn : 0 ≤ C₂' := by
      by_cases hex₂ : ∃ C ≥ 0, ∀ m : ℕ, ∏ l ∈ Finset.range m, (γ₁ / Lhat_tilde l ω) ≤ C * γ₂ ^ m
      · simp only [C₂', hex₂, ↓reduceDIte]
        exact (Classical.choose_spec hex₂).1
      · exact False.elim (hex₂ ⟨C₂, hC₂_nn, hC₂_b⟩)
    have hC₂'_b : ∀ m : ℕ, ∏ l ∈ Finset.range m, (γ₁ / Lhat_tilde l ω) ≤ C₂' * γ₂ ^ m := by
      by_cases hex₂ : ∃ C ≥ 0, ∀ m : ℕ, ∏ l ∈ Finset.range m, (γ₁ / Lhat_tilde l ω) ≤ C * γ₂ ^ m
      · simp only [C₂', hex₂, ↓reduceDIte]
        exact (Classical.choose_spec hex₂).2
      · exact False.elim (hex₂ ⟨C₂, hC₂_nn, hC₂_b⟩)
    refine Eventually.of_forall fun t ↦ ?_
    refine ⟨Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Finset.prod_nonneg fun l _ ↦ lipConstOn_nonneg Y _)
        (add_nonneg (mul_nonneg (lipConstOn_nonneg Y _) (norm_nonneg _)) (norm_nonneg _)), ?_⟩
    have h1 : ∑ k ∈ Finset.range t, (∏ l ∈ Finset.Ico (k + 1) t, Lhat l ω) * Z k ω ≤
        ∑ k ∈ Finset.range t,
          (∏ l ∈ Finset.Ico (k + 1) t, Lhat_tilde l ω) * (C₁' * γ₁ ^ k) := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul ?_ (hC₁'_b k)
        (add_nonneg (mul_nonneg (lipConstOn_nonneg Y _) (norm_nonneg _)) (norm_nonneg _))
        (Finset.prod_nonneg fun l _ ↦ (hLhat_tilde_pos l ω).le)
      induction Finset.Ico (k + 1) t using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (le_add_of_nonneg_right hεtilde_pos.le) ih
          (Finset.prod_nonneg fun l _ ↦ lipConstOn_nonneg Y _) (hLhat_tilde_pos a ω).le
    have h2 : ∀ k ∈ Finset.range t,
        (∏ l ∈ Finset.Ico (k + 1) t, Lhat_tilde l ω) * (C₁' * γ₁ ^ k) =
          (C₁' * γ₁⁻¹) * (∏ l ∈ Finset.range t, Lhat_tilde l ω) *
            (∏ l ∈ Finset.range (k + 1), (γ₁ / Lhat_tilde l ω)) := by
      intro k hk
      have hkt : k + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hsplit := Finset.prod_range_mul_prod_Ico (fun l ↦ Lhat_tilde l ω) hkt
      have hne_pre : (∏ l ∈ Finset.range (k + 1), Lhat_tilde l ω) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ (hLhat_tilde_pos l ω).ne'
      have hdiv_prod : ∏ l ∈ Finset.range (k + 1), (γ₁ / Lhat_tilde l ω) =
          γ₁ ^ (k + 1) / ∏ l ∈ Finset.range (k + 1), Lhat_tilde l ω := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      rw [hdiv_prod, ← hsplit]
      have hpow : γ₁ ^ (k + 1) = γ₁ * γ₁ ^ k := by ring
      rw [hpow]
      field_simp [hne_pre, hγ₁_pos.ne']
    have hgeom : ∑ k ∈ Finset.range t, (∏ l ∈ Finset.range (k + 1), (γ₁ / Lhat_tilde l ω)) ≤
        C₂' / (1 - γ₂) := by
      calc ∑ k ∈ Finset.range t, (∏ l ∈ Finset.range (k + 1), (γ₁ / Lhat_tilde l ω))
          ≤ ∑ k ∈ Finset.range t, C₂' * γ₂ ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact (hC₂'_b (k + 1)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ₂_pos.le hγ₂_lt.le (by omega))
                hC₂'_nn)
        _ = C₂' * ∑ k ∈ Finset.range t, γ₂ ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ C₂' * (1 - γ₂)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ ↦ pow_nonneg hγ₂_pos.le _)
              (hasSum_geometric_of_lt_one hγ₂_pos.le hγ₂_lt)) hC₂'_nn
        _ = C₂' / (1 - γ₂) := (div_eq_mul_inv C₂' (1 - γ₂)).symm
    have hC_sum_eq : C_sum ω = (C₁' * γ₁⁻¹) * (C₂' / (1 - γ₂)) := rfl
    calc ∑ k ∈ Finset.range t, (∏ l ∈ Finset.Ico (k + 1) t, Lhat l ω) * Z k ω
        ≤ ∑ k ∈ Finset.range t,
            (∏ l ∈ Finset.Ico (k + 1) t, Lhat_tilde l ω) * (C₁' * γ₁ ^ k) := h1
      _ = ∑ k ∈ Finset.range t,
            (C₁' * γ₁⁻¹) * (∏ l ∈ Finset.range t, Lhat_tilde l ω) *
              (∏ l ∈ Finset.range (k + 1), (γ₁ / Lhat_tilde l ω)) :=
          Finset.sum_congr rfl h2
      _ = (C₁' * γ₁⁻¹) * (∏ l ∈ Finset.range t, Lhat_tilde l ω) *
            ∑ k ∈ Finset.range t, (∏ l ∈ Finset.range (k + 1), (γ₁ / Lhat_tilde l ω)) := by
          rw [Finset.mul_sum]
      _ ≤ (C₁' * γ₁⁻¹) * (∏ l ∈ Finset.range t, Lhat_tilde l ω) * (C₂' / (1 - γ₂)) :=
          mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (mul_nonneg hC₁'_nn (inv_nonneg.mpr hγ₁_pos.le))
              (Finset.prod_nonneg fun l _ ↦ (hLhat_tilde_pos l ω).le))
      _ = C_sum ω * ∏ l ∈ Finset.range t, Lhat_tilde l ω := by
          rw [hC_sum_eq]
          ring
  have hWTS : TendstoExpAE μ d := by
    refine (hwts1.add hwts2).mono ?_
    filter_upwards [hae_unroll] with ω hunroll
    refine Eventually.of_forall fun t ↦ ?_
    exact ⟨norm_nonneg _, hunroll t⟩
  -- Step 2: deduce `‖Yhat t - Y_t‖ → 0` e.a.s. across all residue classes `j < r`.
  let d_rem : ℕ → ℕ → Ω → ℝ := fun j t ω ↦
    ‖Yhat (t * r + j) ω - sreLimit Φ₀ θ Y y ((t * r + j : ℕ) : ℤ) ω‖
  have hd_rem : ∀ j : ℕ, TendstoExpAE μ (d_rem j) := by
    intro j
    induction j with
    | zero =>
      simpa [d_rem, d] using hWTS
    | succ j ih =>
      let L_diff_j : ℕ → Ω → ℝ := fun t ω ↦
        lipConstOn Y (fun x ↦
          Φhat ((t * r + (j + 1) : ℕ) : ℤ) ω x - Φ ((t * r + (j + 1) : ℕ) : ℤ) ω x)
      have hL_diff_j : TendstoExpAE μ L_diff_j := hpert_lip.subseq_mul hr (j + 1)
      let D_pt_j : ℕ → Ω → ℝ := fun t ω ↦
        ‖Φhat ((t * r + (j + 1) : ℕ) : ℤ) ω y - Φ ((t * r + (j + 1) : ℕ) : ℤ) ω y‖
      have hD_pt_j : TendstoExpAE μ D_pt_j := hpert_pt.subseq_mul hr (j + 1)
      have hterm1 : TendstoExpAE μ (fun t ω ↦ L_diff_j t ω * d_rem j t ω) :=
        TendstoExpAE.mul (fun _ _ ↦ lipConstOn_nonneg Y _) (fun _ _ ↦ norm_nonneg _)
          hL_diff_j ih
      let L_base : Ω → ℝ := fun ω ↦ lipConstOn Y (Φ₀ ω)
      have hL_base_meas : Measurable L_base := measurable_lipConstOn hΦ₀_meas hΦ₀_lip
      have hterm2 : TendstoExpAE μ
          (fun t ω ↦ lipConstOn Y (Φ₀ ((θ^[t * r + (j + 1)]) ω)) * d_rem j t ω) := by
        have heq : (fun t ω ↦ lipConstOn Y (Φ₀ ((θ^[t * r + (j + 1)]) ω)) * d_rem j t ω) =
            fun t ω ↦ d_rem j t ω * L_base ((θ^[t * r + (j + 1)]) ω) := by
          ext t ω
          dsimp [L_base]
          ring
        rw [heq]
        have hmp0 := herg.toMeasurePreserving.iterate (0 * r + (j + 1))
        have hemp0 : MeasurableEmbedding ((θ^[0 * r + (j + 1)])) := by
          induction (0 * r + (j + 1)) with
          | zero => exact MeasurableEmbedding.id
          | succ m ihm =>
            rw [Function.iterate_succ']
            exact θ.measurableEmbedding.comp ihm
        have hL_base_int0 : Integrable (fun ω ↦ log⁺ (L_base ((θ^[0 * r + (j + 1)]) ω))) μ :=
          (hmp0.integrable_comp_emb hemp0).mpr hlog_lip₀
        refine tendstoExpAE_mul_of_identDistrib
          (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ lipConstOn_nonneg Y _)
          (fun t ↦ hL_base_meas.comp (θ.measurable.iterate (t * r + (j + 1))))
          (fun t ↦ ?_) hL_base_int0 ih
        have hmpt := herg.toMeasurePreserving.iterate (t * r + (j + 1))
        change Measure.map (L_base ∘ (θ^[t * r + (j + 1)])) μ =
          Measure.map (L_base ∘ (θ^[0 * r + (j + 1)])) μ
        rw [← Measure.map_map hL_base_meas hmpt.measurable, hmpt.map_eq,
          ← Measure.map_map hL_base_meas hmp0.measurable, hmp0.map_eq]
      let Ysub₀ : Ω → ℝ := fun ω ↦ ‖sreLimit Φ₀ θ Y y 0 ω - y‖
      have hYsub₀_meas : Measurable Ysub₀ :=
        ((measurable_sreLimit hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy 0).sub
          measurable_const).norm
      have hterm3 : TendstoExpAE μ
          (fun t ω ↦ L_diff_j t ω * ‖sreLimit Φ₀ θ Y y ((t * r + j : ℕ) : ℤ) ω - y‖) := by
        have heq : (fun t ω ↦ L_diff_j t ω * ‖sreLimit Φ₀ θ Y y ((t * r + j : ℕ) : ℤ) ω - y‖) =
            fun t ω ↦ L_diff_j t ω * Ysub₀ (zpowEquiv θ ((t * r + j : ℕ) : ℤ) ω) := by
          ext t ω
          dsimp [Ysub₀]
          rw [sreLimit_eq_zero_shift]
        rw [heq]
        have hmp0 := zpowEquiv_measurePreserving herg.toMeasurePreserving ((0 * r + j : ℕ) : ℤ)
        have hY_int0 : Integrable
            (fun ω ↦ log⁺ (Ysub₀ (zpowEquiv θ ((0 * r + j : ℕ) : ℤ) ω))) μ :=
          (hmp0.integrable_comp_emb
            (zpowEquiv θ ((0 * r + j : ℕ) : ℤ)).measurableEmbedding).mpr hlog_Y₀_sub
        refine tendstoExpAE_mul_of_identDistrib
          (fun _ _ ↦ lipConstOn_nonneg Y _)
          (fun _ _ ↦ norm_nonneg _)
          (fun t ↦ hYsub₀_meas.comp (zpowEquiv θ ((t * r + j : ℕ) : ℤ)).measurable)
          (fun t ↦ ?_) hY_int0 hL_diff_j
        have hmpt := zpowEquiv_measurePreserving herg.toMeasurePreserving ((t * r + j : ℕ) : ℤ)
        change Measure.map (Ysub₀ ∘ zpowEquiv θ ((t * r + j : ℕ) : ℤ)) μ =
          Measure.map (Ysub₀ ∘ zpowEquiv θ ((0 * r + j : ℕ) : ℤ)) μ
        rw [← Measure.map_map hYsub₀_meas hmpt.measurable, hmpt.map_eq,
          ← Measure.map_map hYsub₀_meas hmp0.measurable, hmp0.map_eq]
      have hsum := ((hterm1.add hterm2).add hterm3).add hD_pt_j
      have hae_all : ∀ᵐ ω ∂μ,
          (∀ t : ℕ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω)) ∧
          (∀ s : ℤ, sreLimit Φ₀ θ Y y s ω = Φ s ω (sreLimit Φ₀ θ Y y (s - 1) ω)) ∧
          (∀ t : ℕ, Yhat t ω ∈ Y) :=
        (ae_all_iff.mpr hYhat_sre).and ((ae_all_iff.mpr hsol).and hae_mem_all)
      refine hsum.mono ?_
      filter_upwards [hae_all] with ω ⟨hYh, hYs, hmem⟩
      refine Eventually.of_forall fun t ↦ ?_
      refine ⟨norm_nonneg _, ?_⟩
      let s : ℕ := t * r + (j + 1)
      have hs_eq : t * r + j + 1 = s := by omega
      have hsub : ((s : ℕ) : ℤ) - 1 = ((t * r + j : ℕ) : ℤ) := by
        dsimp [s]
        ring
      have hyhat_step : Yhat s ω = Φhat (s : ℤ) ω (Yhat (t * r + j) ω) := by
        rw [← hs_eq]
        exact hYh (t * r + j)
      have hysre_step : sreLimit Φ₀ θ Y y (s : ℤ) ω =
          Φ (s : ℤ) ω (sreLimit Φ₀ θ Y y ((t * r + j : ℕ) : ℤ) ω) := by
        have h1 := hYs (s : ℤ)
        rwa [hsub] at h1
      let xhat : B := Yhat (t * r + j) ω
      let xtrue : B := sreLimit Φ₀ θ Y y ((t * r + j : ℕ) : ℤ) ω
      have hxhat_mem : xhat ∈ Y := hmem (t * r + j)
      have hxtrue_mem : xtrue ∈ Y := sreLimit_mem hy _ ω
      have htri : ‖Φhat (s : ℤ) ω xhat - Φ (s : ℤ) ω xtrue‖ ≤
          ‖Φhat (s : ℤ) ω xhat - Φhat (s : ℤ) ω xtrue‖ +
            ‖(Φhat (s : ℤ) ω xtrue - Φ (s : ℤ) ω xtrue) - (Φhat (s : ℤ) ω y - Φ (s : ℤ) ω y)‖ +
            ‖Φhat (s : ℤ) ω y - Φ (s : ℤ) ω y‖ := by
        have h1 : Φhat (s : ℤ) ω xhat - Φ (s : ℤ) ω xtrue =
            (Φhat (s : ℤ) ω xhat - Φhat (s : ℤ) ω xtrue) +
              ((Φhat (s : ℤ) ω xtrue - Φ (s : ℤ) ω xtrue) - (Φhat (s : ℤ) ω y - Φ (s : ℤ) ω y)) +
              (Φhat (s : ℤ) ω y - Φ (s : ℤ) ω y) := by abel
        rw [h1]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hb1 : ‖Φhat (s : ℤ) ω xhat - Φhat (s : ℤ) ω xtrue‖ ≤
          lipConstOn Y (Φhat (s : ℤ) ω) * ‖xhat - xtrue‖ :=
        norm_sub_le_lipConstOn_mul (hΦhat_lip (s : ℤ) ω) hxhat_mem hxtrue_mem
      have hb2 : ‖(Φhat (s : ℤ) ω xtrue - Φ (s : ℤ) ω xtrue) -
          (Φhat (s : ℤ) ω y - Φ (s : ℤ) ω y)‖ ≤
          L_diff_j t ω * ‖xtrue - y‖ :=
        norm_sub_le_lipConstOn_mul
          (exists_lipschitzOnWith_sub (hΦhat_lip (s : ℤ) ω) (hΦ_lip (s : ℤ) ω)) hxtrue_mem hy
      have hLhat_le : lipConstOn Y (Φhat (s : ℤ) ω) ≤
          L_diff_j t ω + lipConstOn Y (Φ₀ ((θ^[s]) ω)) := by
        have hdecomp : Φhat (s : ℤ) ω =
            fun x ↦ (Φhat (s : ℤ) ω x - Φ (s : ℤ) ω x) + Φ (s : ℤ) ω x :=
          funext fun x ↦ (sub_add_cancel _ _).symm
        have h1 : lipConstOn Y (Φhat (s : ℤ) ω) ≤ L_diff_j t ω + lipConstOn Y (Φ (s : ℤ) ω) := by
          conv_lhs => rw [hdecomp]
          exact lipConstOn_add_le
            (exists_lipschitzOnWith_sub (hΦhat_lip (s : ℤ) ω) (hΦ_lip (s : ℤ) ω))
            (hΦ_lip (s : ℤ) ω)
        have h2 : Φ (s : ℤ) ω = Φ₀ ((θ^[s]) ω) := by
          dsimp [Φ]
          rw [shiftMap_def, zpowEquiv_natCast_apply]
        rwa [h2] at h1
      have hmul_le : lipConstOn Y (Φhat (s : ℤ) ω) * ‖xhat - xtrue‖ ≤
          L_diff_j t ω * ‖xhat - xtrue‖ + lipConstOn Y (Φ₀ ((θ^[s]) ω)) * ‖xhat - xtrue‖ := by
        calc lipConstOn Y (Φhat (s : ℤ) ω) * ‖xhat - xtrue‖
            ≤ (L_diff_j t ω + lipConstOn Y (Φ₀ ((θ^[s]) ω))) * ‖xhat - xtrue‖ :=
              mul_le_mul_of_nonneg_right hLhat_le (norm_nonneg _)
          _ = L_diff_j t ω * ‖xhat - xtrue‖ + lipConstOn Y (Φ₀ ((θ^[s]) ω)) * ‖xhat - xtrue‖ :=
              add_mul _ _ _
      dsimp [d_rem, D_pt_j, xhat, xtrue, s] at hyhat_step hysre_step htri hb1 hb2 hmul_le ⊢
      change ‖Yhat (t * r + (j + 1)) ω - sreLimit Φ₀ θ Y y ((t : ℤ) * ↑r + (↑j + 1)) ω‖ ≤ _
      rw [hyhat_step, hysre_step]
      linarith
  exact TendstoExpAE.of_mul_r hr (fun j _ ↦ hd_rem j)

/-- **Proposition 3 (`note_3.tex`, Section `\ref{sec:results}`, `r = 1` case)**:
When the contraction condition holds at `r = 1` (`-∞ ≤ 𝔼[log Λ(Φ_0)] < 0`), Proposition 3 holds
unconditionally for arbitrary nonlinear Lipschitz maps on `Y ⊆ B`. -/
theorem proposition_3_of_r_eq_one
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B} {Φhat : ℤ → Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    (hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y)
    (hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    (hneg : HasNegLogExpectation μ (fun ω ↦ lipConstOn Y (Φ₀ ω)))
    (hlog_Y₀ : Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y 0 ω‖) μ)
    (hpert_pt : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω y - shiftMap Φ₀ θ (t : ℤ) ω y‖))
    (hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)))
    {Yhat : ℕ → Ω → B}
    (hYhat_mem : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat t ω ∈ Y)
    (hYhat_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω)) :
    TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Yhat t ω - sreLimit Φ₀ θ Y y (t : ℤ) ω‖) := by
  have hneg1 : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 1 0)) := by
    have heq : (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 1 0)) =
        fun ω ↦ lipConstOn Y (Φ₀ ω) := by
      ext ω
      rw [iterBackward_one, shiftMap_def, zpowEquiv_zero, MeasurableEquiv.refl_apply]
    rwa [heq]
  have herg1 : Ergodic (zpowEquiv θ (1 : ℤ)) μ := by
    rwa [zpowEquiv_one]
  have hpert_lip1 : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) 1 (t : ℤ) x -
            iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 1 (t : ℤ) x)) := by
    have heq : (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) 1 (t : ℤ) x -
            iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 1 (t : ℤ) x)) =
        fun (t : ℕ) (ω : Ω) ↦
          lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x) := by
      ext t ω
      rw [iterBackward_one, iterBackward_one]
    rwa [heq]
  exact proposition_3_of_iterBackward_lip_tendsto herg hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip
    hΦhat_maps hΦhat_lip hy hlog_diff hlog_lip₀ le_rfl hneg1 herg1 hlog_Y₀ hpert_pt hpert_lip
    hpert_lip1 hYhat_mem hYhat_sre

/-- **Proposition 3 (`note_3.tex`, Section `\ref{sec:results}`, affine `Φhat` case)**:
For arbitrary `r ≥ 1`, when `θ^r` is ergodic and `Φhat_t` satisfies the affine
difference-of-differences Lipschitz bound on `Y`, Equation `\eqref{eq:C3}` holds for all `n` and
any perturbed solution `Yhat_t = Φhat_t(Yhat_{t-1})` converges e.a.s. to `Y_t`. -/
theorem proposition_3_of_affine
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} (hY_complete : IsComplete Y)
    {Φ₀ : Ω → B → B} {Φhat : ℤ → Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    (hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y)
    (hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y)
    (hΦhat_aff : ∀ t : ℤ, ∀ ω, ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, ∀ d ∈ Y,
      ‖(Φhat t ω a - Φhat t ω b) - (Φhat t ω c - Φhat t ω d)‖ ≤
        lipConstOn Y (Φhat t ω) * ‖(a - b) - (c - d)‖)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    {r : ℕ} (hr : 1 ≤ r)
    (hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) r 0)))
    (herg_r : Ergodic (zpowEquiv θ (r : ℤ)) μ)
    (hlog_Y₀ : Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y 0 ω‖) μ)
    (hpert_pt : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω y - shiftMap Φ₀ θ (t : ℤ) ω y‖))
    (hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)))
    {Yhat : ℕ → Ω → B}
    (hYhat_mem : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat t ω ∈ Y)
    (hYhat_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω)) :
    TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Yhat t ω - sreLimit Φ₀ θ Y y (t : ℤ) ω‖) :=
  proposition_3_of_iterBackward_lip_tendsto herg hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip
    hΦhat_maps hΦhat_lip hy hlog_diff hlog_lip₀ hr hneg herg_r hlog_Y₀ hpert_pt hpert_lip
    (tendstoExpAE_lipConstOn_iterBackward_sub_of_affine herg hΦ₀_maps hΦ₀_meas hΦ₀_lip
      hΦhat_maps hΦhat_lip hΦhat_aff hlog_lip₀ hpert_lip r)
    hYhat_mem hYhat_sre

end Proposition3

end Papers.arxiv_2510_05716
