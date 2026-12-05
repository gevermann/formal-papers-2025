module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.Defs
public import PaperLib.Statistics.Whitening.Procedures

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Stochastic Order (`O_P`) Algebra and Matrix Perturbation Helpers (`arxiv-2508.11619`)

This module provides reusable `IsBigOProb` algebra, finite-maximum Markov/moment bounds, vector
2-norm (`vecNorm`) and Frobenius/spectral matrix norm inequalities, Schur's row-sum bound,
Dalekii–Krein matrix square-root Lipschitz continuity, and sorted eigenvalue perturbation helpers
for `PCAConsistency` and `Prop1Repaired`.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Finite Maxima, `IsBigOProb` Algebra, and Moment/Markov Helpers -/

section BigOProbHelpers

lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

lemma le_fold_max_zero {α : Type*} (s : Finset α) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max 0 f :=
  ((Finset.fold_max_le (s.fold max 0 f)).mp le_rfl).2 x hx

lemma isBigOProb_of_good_event {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {r : ι → ℝ} (E : ι → Set Ω)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, μ.real (E m)ᶜ < ε)
    (hle : ∀ᶠ m in l, ∀ ω ∈ E m, |X m ω| ≤ |Y m ω|) (hY : IsBigOProb μ l Y r) :
    IsBigOProb μ l X r := by
  rw [isBigOProb_def] at hY ⊢; intro ε hε; obtain ⟨C, hC, hEvY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨C, hC, ((hE (ε / 2) (half_pos hε)).and (hle.and hEvY)).mono fun m ⟨_, hm_le, hmY⟩ ↦ ?_⟩
  classical
  have hsub : {ω | C * |r m| < |X m ω|} ⊆ (E m)ᶜ ∪ {ω | C * |r m| < |Y m ω|} := fun ω hω ↦
    if hm : ω ∈ E m then Or.inr ((Set.mem_ofPred_eq.mp hω).trans_le (hm_le ω hm)) else Or.inl hm
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

lemma isBigOProb_of_abs_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {r : ι → ℝ}
    (hle : ∀ᶠ m in l, ∀ ω, |X m ω| ≤ |Y m ω|) (hY : IsBigOProb μ l Y r) :
    IsBigOProb μ l X r :=
  isBigOProb_of_good_event (fun _ ↦ Set.univ)
    (fun _ hε ↦ .of_forall fun _ ↦ by simpa using hε) (hle.mono fun _ h ω _ ↦ h ω) hY

lemma isBigOProb_of_good_nonneg_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {r : ι → ℝ} (E : ι → Set Ω)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, μ.real (E m)ᶜ < ε)
    (hle : ∀ᶠ m in l, ∀ ω ∈ E m, 0 ≤ X m ω ∧ X m ω ≤ Y m ω) (hY : IsBigOProb μ l Y r) :
    IsBigOProb μ l X r :=
  isBigOProb_of_good_event E hE (hle.mono fun _ h ω hω ↦ by
    rw [abs_of_nonneg (h ω hω).1]; exact (h ω hω).2.trans (le_abs_self _)) hY

lemma isBigOProb_of_nonneg_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {r : ι → ℝ}
    (hle : ∀ᶠ m in l, ∀ ω, 0 ≤ X m ω ∧ X m ω ≤ Y m ω) (hY : IsBigOProb μ l Y r) :
    IsBigOProb μ l X r :=
  isBigOProb_of_abs_le (hle.mono fun _ h ω ↦ by
    rw [abs_of_nonneg (h ω).1]; exact (h ω).2.trans (le_abs_self _)) hY

lemma isBigOProb_of_rate_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r₁ r₂ : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hle : ∀ᶠ m in l, |r₁ m| ≤ M * |r₂ m|) (hX : IsBigOProb μ l X r₁) :
    IsBigOProb μ l X r₂ := by
  rw [isBigOProb_def] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C * M, mul_pos hC hM, (hle.and hEv).mono fun m ⟨h1, h2⟩ ↦
    (measureReal_mono fun ω hω ↦ ?_).trans_lt h2⟩
  calc C * |r₁ m| ≤ C * (M * |r₂ m|) := mul_le_mul_of_nonneg_left h1 hC.le
    _ < |X m ω| := by rw [← mul_assoc]; exact Set.mem_ofPred_eq.mp hω

lemma isBigOProb_of_rate_nonneg_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r₁ r₂ : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hle : ∀ᶠ m in l, 0 ≤ r₁ m ∧ r₁ m ≤ M * r₂ m) (hX : IsBigOProb μ l X r₁) :
    IsBigOProb μ l X r₂ :=
  isBigOProb_of_rate_le hM (hle.mono fun _ ⟨h1, h2⟩ ↦ by
    rw [abs_of_nonneg h1]; exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM.le)) hX

lemma isBigOProb_of_det_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} {X : ι → Ω → ℝ} {r : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᶠ m in l, ∀ ω, |X m ω| ≤ M * |r m|) : IsBigOProb μ l X r := by
  rw [isBigOProb_def]; intro ε hε; refine ⟨M + 1, by linarith, hle.mono fun m hm ↦ ?_⟩
  have he : {ω | (M + 1) * |r m| < |X m ω|} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
    not_lt_of_ge ((hm ω).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))) hω
  rw [he, measureReal_empty]; exact hε

lemma isBigOProb_const_bound {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} {X : ι → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᶠ m in l, ∀ ω, |X m ω| ≤ M) : IsBigOProb μ l X (fun _ ↦ (1 : ℝ)) :=
  isBigOProb_of_det_le hM (hle.mono fun m hm ω ↦ by simpa using hm ω)

lemma isBigOProb_self {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (l : Filter ι) (r : ι → ℝ) : IsBigOProb μ l (fun m _ ↦ r m) r :=
  isBigOProb_of_det_le zero_le_one (.of_forall fun _ _ ↦ (one_mul _).ge)

lemma isBigOProb_const_mul {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r : ι → ℝ} (c : ℝ)
    (hX : IsBigOProb μ l X r) : IsBigOProb μ l (fun m ω ↦ c * X m ω) r := by
  by_cases hc : c = 0
  · subst hc; exact isBigOProb_of_det_le le_rfl (.of_forall fun _ _ ↦ by simp)
  · rw [isBigOProb_def] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
    refine ⟨C * |c|, mul_pos hC (abs_pos.mpr hc), hEv.mono fun m hm ↦
      (measureReal_mono fun ω hω ↦ ?_).trans_lt hm⟩
    have hlt := Set.mem_ofPred_eq.mp hω; rw [abs_mul] at hlt
    exact lt_of_mul_lt_mul_left (by nlinarith [abs_nonneg c]) (abs_nonneg c)

lemma isBigOProb_add_same {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {r : ι → ℝ}
    (hX : IsBigOProb μ l X r) (hY : IsBigOProb μ l Y r) :
    IsBigOProb μ l (fun m ω ↦ X m ω + Y m ω) r := by
  rw [isBigOProb_def] at hX hY ⊢; intro ε hε
  obtain ⟨C₁, hC₁, hEv₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂, hEv₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, (hEv₁.and hEv₂).mono fun m ⟨h1, h2⟩ ↦ ?_⟩
  have hsub : {ω | (C₁ + C₂) * |r m| < |X m ω + Y m ω|} ⊆
      {ω | C₁ * |r m| < |X m ω|} ∪ {ω | C₂ * |r m| < |Y m ω|} := fun ω hω ↦ by
    by_contra hn; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    exact not_lt_of_ge ((abs_add_le _ _).trans ((add_le_add hn.1 hn.2).trans_eq (by ring))) hω
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

lemma isBigOProb_add {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ᶠ m in l, 0 ≤ r₁ m) (hr₂ : ∀ᶠ m in l, 0 ≤ r₂ m)
    (hX : IsBigOProb μ l X r₁) (hY : IsBigOProb μ l Y r₂) :
    IsBigOProb μ l (fun m ω ↦ X m ω + Y m ω) (fun m ↦ r₁ m + r₂ m) :=
  isBigOProb_add_same
    (isBigOProb_of_rate_nonneg_le one_pos ((hr₁.and hr₂).mono fun _ ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩) hX)
    (isBigOProb_of_rate_nonneg_le one_pos ((hr₁.and hr₂).mono fun _ ⟨_, h2⟩ ↦ ⟨h2, by linarith⟩) hY)

lemma isBigOProb_finset_sum {ι Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} (s : Finset α) {X : α → ι → Ω → ℝ} {r : ι → ℝ}
    (hX : ∀ a ∈ s, IsBigOProb μ l (X a) r) :
    IsBigOProb μ l (fun m ω ↦ ∑ a ∈ s, X a m ω) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigOProb_of_det_le le_rfl (.of_forall fun _ _ ↦ by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isBigOProb_add_same (hX a (Finset.mem_insert_self _ _))
      (ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb))

lemma isBigOProb_mul {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X₁ X₂ : ι → Ω → ℝ} {r₁ r₂ : ι → ℝ}
    (hX₁ : IsBigOProb μ l X₁ r₁) (hX₂ : IsBigOProb μ l X₂ r₂) :
    IsBigOProb μ l (fun m ω ↦ X₁ m ω * X₂ m ω) (fun m ↦ r₁ m * r₂ m) := by
  rw [isBigOProb_def] at hX₁ hX₂ ⊢; intro ε hε
  obtain ⟨C₁, hC₁, hEv₁⟩ := hX₁ (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂, hEv₂⟩ := hX₂ (ε / 2) (half_pos hε)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, (hEv₁.and hEv₂).mono fun m ⟨h1, h2⟩ ↦ ?_⟩
  have hsub : {ω | (C₁ * C₂) * |r₁ m * r₂ m| < |X₁ m ω * X₂ m ω|} ⊆
      {ω | C₁ * |r₁ m| < |X₁ m ω|} ∪ {ω | C₂ * |r₂ m| < |X₂ m ω|} := fun ω hω ↦ by
    by_contra hn; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    rw [Set.mem_ofPred_eq, abs_mul, abs_mul] at hω
    exact not_lt_of_ge ((mul_le_mul hn.1 hn.2 (abs_nonneg _)
      (mul_nonneg hC₁.le (abs_nonneg _))).trans_eq (by ring)) hω
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

lemma isBigOProb_mul_det {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r : ι → ℝ} (a : ι → ℝ)
    (hX : IsBigOProb μ l X r) : IsBigOProb μ l (fun m ω ↦ a m * X m ω) (fun m ↦ a m * r m) :=
  isBigOProb_mul (isBigOProb_self l a) hX

lemma isBigOProb_pow_two {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r : ι → ℝ}
    (hX : IsBigOProb μ l X r) : IsBigOProb μ l (fun m ω ↦ (X m ω) ^ 2) (fun m ↦ (r m) ^ 2) := by
  rw [isBigOProb_def] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C ^ 2, sq_pos_of_pos hC, hEv.mono fun m hm ↦
    (measureReal_mono fun ω hω ↦ ?_).trans_lt hm⟩
  rw [Set.mem_ofPred_eq, abs_pow, abs_pow, ← mul_pow] at hω
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hω

lemma isBigOProb_tendsto_zero_event {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r : ι → ℝ}
    (hX : IsBigOProb μ l X r) (hr : Tendsto r l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, μ.real {ω | δ ≤ |X m ω|} < ε := by
  rw [isBigOProb_def] at hX; intro ε hε; obtain ⟨C, _, hEv⟩ := hX ε hε
  have hlim : Tendsto (fun m ↦ C * |r m|) l (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hr.abs
  refine ((hlim.eventually (gt_mem_nhds hδ)).and hEv).mono fun m ⟨h1, h2⟩ ↦ ?_
  have hsub : {ω | δ ≤ |X m ω|} ⊆ {ω | C * |r m| < |X m ω|} :=
    fun ω hω ↦ h1.trans_le (Set.mem_ofPred_eq.mp hω)
  exact (measureReal_mono hsub).trans_lt h2

lemma isBigOProb_fold_max_of_rpow_moment {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {α : ι → Type*} [∀ m, Fintype (α m)]
    {X : ∀ m, α m → Ω → ℝ} {s : ι → ℝ} {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hm : ∀ᶠ m in l, 0 < Fintype.card (α m) ∧ 0 < s m ∧
      ∀ a : α m, Integrable (fun ω ↦ |X m a ω| ^ p) μ ∧ ∫ ω, |X m a ω| ^ p ∂μ ≤ M * (s m) ^ p) :
    IsBigOProb μ l
      (fun m ω ↦ (Finset.univ : Finset (α m)).fold max 0 (fun a ↦ |X m a ω|))
      (fun m ↦ (Fintype.card (α m) : ℝ) ^ (1 / p) * s m) := by
  rw [isBigOProb_def]; intro ε hε
  let C : ℝ := ((M + 1) / ε) ^ (1 / p)
  have hC : 0 < C := Real.rpow_pos_of_pos (div_pos (by linarith) hε) _
  have hCp : C ^ p = (M + 1) / ε := by
    rw [← Real.rpow_mul (div_nonneg (by linarith) hε.le), one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨C, hC, hm.mono fun m ⟨hcard_pos, hs_pos, hbd⟩ ↦ ?_⟩
  have hcard_r : (0 : ℝ) < Fintype.card (α m) := Nat.cast_pos.mpr hcard_pos
  have hr_pos : 0 < (Fintype.card (α m) : ℝ) ^ (1 / p) * s m := by positivity
  let thr : ℝ := (C * ((Fintype.card (α m) : ℝ) ^ (1 / p) * s m)) ^ p
  have hthr_eq : thr = C ^ p * (Fintype.card (α m) : ℝ) * (s m) ^ p := by
    dsimp only [thr]
    rw [Real.mul_rpow hC.le hr_pos.le, Real.mul_rpow (Real.rpow_nonneg hcard_r.le _) hs_pos.le,
      ← Real.rpow_mul hcard_r.le, one_div_mul_cancel hp.ne', Real.rpow_one, mul_assoc]
  have hsub : {ω | C * |(Fintype.card (α m) : ℝ) ^ (1 / p) * s m| <
        |(Finset.univ : Finset (α m)).fold max 0 (fun a ↦ |X m a ω|)|} ⊆
      ⋃ a : α m, {ω | thr ≤ |X m a ω| ^ p} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, abs_of_pos hr_pos, abs_of_nonneg (fold_max_zero_nonneg _ _)] at hω
    by_contra hn; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hn
    exact not_lt_of_ge ((Finset.fold_max_le _).mpr ⟨by positivity, fun a _ ↦
      (Real.rpow_le_rpow_iff (abs_nonneg _) (by positivity) hp).mp (hn a).le⟩) hω
  have hterm : ∀ a : α m, μ.real {ω | thr ≤ |X m a ω| ^ p} ≤ (M / C ^ p) / Fintype.card (α m) :=
    fun a ↦ by
      rw [le_div_iff₀ hcard_r, le_div_iff₀ (Real.rpow_pos_of_pos hC p)]
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hs_pos p)
      calc μ.real {ω | thr ≤ |X m a ω| ^ p} * Fintype.card (α m) * C ^ p * (s m) ^ p
          = thr * μ.real {ω | thr ≤ |X m a ω| ^ p} := by rw [hthr_eq]; ring
        _ ≤ ∫ ω, |X m a ω| ^ p ∂μ := mul_meas_ge_le_integral_of_nonneg
            (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) (hbd a).1 thr
        _ ≤ M * (s m) ^ p := (hbd a).2
  have hunion : μ.real (⋃ a : α m, {ω | thr ≤ |X m a ω| ^ p}) ≤ M / C ^ p :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_r.ne']))
  exact ((measureReal_mono hsub).trans hunion).trans_lt
    (by rw [hCp, div_div_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)

lemma isBigOProb_of_second_moment {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {r : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ᶠ m in l, 0 < r m ∧ Integrable (fun ω ↦ (X m ω) ^ 2) μ ∧
      ∫ ω, (X m ω) ^ 2 ∂μ ≤ M * (r m) ^ 2) : IsBigOProb μ l X r := by
  rw [isBigOProb_def]; intro ε hε
  let C : ℝ := Real.sqrt ((M + 1) / ε)
  have hC : 0 < C := Real.sqrt_pos.mpr (div_pos (by linarith) hε)
  have hCsq : C ^ 2 = (M + 1) / ε := Real.sq_sqrt (div_nonneg (by linarith) hε.le)
  refine ⟨C, hC, hm.mono fun m ⟨hr, hInt, hbd⟩ ↦ ?_⟩
  have hsub : {ω | C * |r m| < |X m ω|} ⊆ {ω | (C * r m) ^ 2 ≤ (X m ω) ^ 2} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, abs_of_pos hr] at hω
    rw [Set.mem_ofPred_eq, ← sq_abs (X m ω)]
    exact pow_le_pow_left₀ (mul_nonneg hC.le hr.le) hω.le 2
  have hmk := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hInt
    ((C * r m) ^ 2)).trans hbd
  rw [mul_pow, hCsq, mul_assoc, mul_comm (r m ^ 2), ← mul_assoc] at hmk
  have hmk2 := le_of_mul_le_mul_right hmk (pow_pos hr 2)
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hmk2
  have hset : {ω | (C * r m) ^ 2 ≤ (X m ω) ^ 2} = {ω | (M + 1) / ε * r m ^ 2 ≤ (X m ω) ^ 2} := by
    simp [mul_pow, hCsq]
  exact ((measureReal_mono hsub).trans_eq (congrArg μ.real hset)).trans_lt (by nlinarith)

end BigOProbHelpers

/-! ### 2. Matrix Norm, Schur, Dalekii–Krein, and Spectral Helpers -/

section MatrixHelpers

lemma abs_eigenvalues₀_sub_le_spectralNorm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ Matrix.spectralNorm (A - B) := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]; exact hA.abs_eigenvalues₀_sub_le_norm hB i

open scoped Matrix.Norms.Frobenius

lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, Finset.sum_comm]; rfl)

lemma abs_entry_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, frobenius_norm_sq_eq]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

lemma vecNorm_col_le_frobenius_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    vecNorm (A.col j) ≤ ‖A‖ := by
  refine (sq_le_sq₀ (vecNorm_nonneg _) (norm_nonneg _)).mp ?_
  rw [vecNorm_apply, vecSqNorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    frobenius_norm_sq_eq, Finset.sum_comm]
  exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)

lemma frobenius_norm_le_sqrt_card_mul_spectralNorm {m : Type*} [Fintype m]
    {K : ℕ} (A : Matrix m (Fin K) ℝ) : ‖A‖ ≤ Real.sqrt (K : ℝ) * Matrix.spectralNorm A := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  let e : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j 1
  have hn : ‖A.toEuclideanLin e‖ ^ 2 = ∑ i : m, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  rw [← hn]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [e] using Matrix.norm_toEuclideanLin_le_spectralNorm A e) 2

lemma frobenius_norm_mul_le_spectralNorm_mul_frobenius {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    ‖A * B‖ ≤ Matrix.spectralNorm A * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq, mul_pow, frobenius_norm_sq_eq, Finset.sum_comm,
    Finset.sum_comm (f := fun i j ↦ B i j ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun r ↦ B r j)
  have hL : ‖A.toEuclideanLin x‖ ^ 2 = ∑ i : m, ((A * B) i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Real.norm_eq_abs, sq_abs]
  have hx : ‖x‖ ^ 2 = ∑ r : n, (B r j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [x, Real.norm_eq_abs, sq_abs]
  rw [← hL, ← hx, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm A x) 2

lemma frobenius_norm_mul_le_frobenius_mul_spectralNorm {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    ‖A * B‖ ≤ ‖A‖ * Matrix.spectralNorm B := by
  classical
  rw [← frobenius_norm_transpose (A * B), Matrix.transpose_mul,
    ← Matrix.spectralNorm_transpose B, ← frobenius_norm_transpose A, mul_comm]
  exact frobenius_norm_mul_le_spectralNorm_mul_frobenius Bᵀ Aᵀ

lemma frobenius_norm_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ i : n, (d i) ^ 2 := by
  rw [frobenius_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diagonal_apply]

lemma vecNorm_add_le {K : ℕ} (u v : Fin K → ℝ) :
    vecNorm (fun k ↦ u k + v k) ≤ vecNorm u + vecNorm v := by
  rw [vecNorm_eq_euclideanNorm, vecNorm_eq_euclideanNorm, vecNorm_eq_euclideanNorm]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma vecNorm_smul_eq {K : ℕ} (c : ℝ) (v : Fin K → ℝ) :
    vecNorm (fun k ↦ c * v k) = |c| * vecNorm v := by
  rw [vecNorm_eq_euclideanNorm, vecNorm_eq_euclideanNorm, ← Real.norm_eq_abs, ← norm_smul]
  exact congrArg norm (by ext k; rfl)

lemma vecNorm_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecNorm (fun i ↦ ∑ j : Fin n, A i j * v j) ≤ ‖A‖ * vecNorm v := by
  refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (norm_nonneg A) (vecNorm_nonneg v))).mp ?_
  rw [vecNorm_apply, vecSqNorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_pow, frobenius_norm_sq_eq, vecNorm_apply, vecSqNorm_apply,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) v

lemma vecNorm_transpose_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) :
    vecNorm (fun j ↦ ∑ i : Fin m, A i j * v i) ≤ ‖A‖ * vecNorm v := by
  simpa only [Matrix.transpose_apply, frobenius_norm_transpose] using vecNorm_mulVec_le Aᵀ v

lemma vecNorm_sum_le {ι : Type*} {K : ℕ} (s : Finset ι) (a : ι → ℝ) (v : ι → Fin K → ℝ) :
    vecNorm (fun k : Fin K ↦ ∑ i ∈ s, a i * v i k) ≤ ∑ i ∈ s, |a i| * vecNorm (v i) := by
  have hvec : WithLp.toLp 2 (fun k : Fin K ↦ ∑ i ∈ s, a i * v i k) =
      ∑ i ∈ s, a i • WithLp.toLp 2 (v i) := by ext k; simp [Finset.sum_apply]
  rw [vecNorm_eq_euclideanNorm, hvec]
  refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, ← vecNorm_eq_euclideanNorm]

lemma schur_spectralNorm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hSym : Aᵀ = A) {R : ℝ} (hR : 0 ≤ R) (hRow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R) :
    Matrix.spectralNorm A ≤ R := by
  refine (Matrix.spectralNorm_le_iff hR).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  have hcs : ∀ i : Fin n, ‖(A.toEuclideanLin x) i‖ ^ 2 ≤ R * ∑ j : Fin n, |A i j| * ‖x j‖ ^ 2 :=
    fun i ↦ by
      have hi : (A.toEuclideanLin x) i = ∑ j : Fin n, A i j * x j := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, hi]
      have habs : |∑ j : Fin n, A i j * x j| ≤
          ∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x j|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)])
      have hsq := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Real.sqrt |A i j|)
          (fun j ↦ Real.sqrt |A i j| * |x j|))
      have hs1 : (∑ j : Fin n, Real.sqrt |A i j| ^ 2) = ∑ j : Fin n, |A i j| :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
      have hs2 : (∑ j : Fin n, (Real.sqrt |A i j| * |x j|) ^ 2) =
          ∑ j : Fin n, |A i j| * ‖x j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs]
      rw [hs1, hs2] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (hRow i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hcol : ∀ j : Fin n, ∑ i : Fin n, |A i j| ≤ R := fun j ↦
    (Finset.sum_congr rfl fun i _ ↦ by nth_rw 1 [← hSym]; rfl).trans_le (hRow j)
  calc ∑ i : Fin n, ‖(A.toEuclideanLin x) i‖ ^ 2
      ≤ ∑ i : Fin n, R * ∑ j : Fin n, |A i j| * ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcs i
    _ = R * ∑ j : Fin n, (∑ i : Fin n, |A i j|) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg (R * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul])
    _ ≤ R * ∑ j : Fin n, R * ‖x j‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = R ^ 2 * ∑ j : Fin n, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]; ring

lemma dalekii_krein_covSqrt {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Matrix (Fin K) (Fin K) ℝ}, A.PosSemidef →
      ‖Matrix.covSqrt A - Matrix.covSqrt B‖ ≤ c * ‖A - B‖ := by
  by_cases hK : K = 0
  · subst hK; exact ⟨1, one_pos, fun {A} _ ↦ by
      rw [Subsingleton.elim (Matrix.covSqrt A - Matrix.covSqrt B) 0, norm_zero]; positivity⟩
  · obtain ⟨β, V, hV_eig⟩ := hB.posDef_covSqrt.exists_isSortedEigenDecomp
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hK⟩, by simp⟩
    let μMin : ℝ := Finset.univ.inf' hne β
    have hμMin : 0 < μMin := (Finset.lt_inf'_iff hne).mpr fun j _ ↦
      hV_eig.eigenvalues_pos hB.posDef_covSqrt j
    refine ⟨μMin⁻¹, inv_pos.mpr hμMin, fun {A} hA ↦ ?_⟩
    obtain ⟨α, U, hU, _, hSA⟩ :=
      (Matrix.posSemidef_covSqrt A).isHermitian.exists_isSortedEigenDecomp
    rcases hV_eig with ⟨hV, _, hSB⟩
    have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
    have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hV
    have hUt_SA_U : Uᵀ * Matrix.covSqrt A * U = Matrix.diagonal α := by
      calc Uᵀ * Matrix.covSqrt A * U
          = (Uᵀ * U) * Matrix.diagonal α * (Uᵀ * U) := by rw [hSA]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal α := by rw [hUtU, one_mul, mul_one]
    have hα_nn : ∀ i : Fin K, 0 ≤ α i := fun i ↦ by
      have hquad := (Matrix.posSemidef_covSqrt A).dotProduct_mulVec_nonneg (U.col i)
      simp only [star_trivial] at hquad
      have hii : (Uᵀ * Matrix.covSqrt A * U) i i = U.col i ⬝ᵥ (Matrix.covSqrt A *ᵥ U.col i) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
          Matrix.col_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      linarith [hquad, show (Uᵀ * Matrix.covSqrt A * U) i i = α i by
        rw [hUt_SA_U, Matrix.diagonal_apply_eq]]
    let D : Matrix (Fin K) (Fin K) ℝ := Uᵀ * (Matrix.covSqrt A - Matrix.covSqrt B) * V
    have hSylv : Matrix.covSqrt A * (Matrix.covSqrt A - Matrix.covSqrt B) +
        (Matrix.covSqrt A - Matrix.covSqrt B) * Matrix.covSqrt B = A - B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hA.covSqrt_mul_self, hB.posSemidef.covSqrt_mul_self]; abel
    have hconj : Uᵀ * (A - B) * V = Matrix.diagonal α * D + D * Matrix.diagonal β := by
      rw [← hSylv, Matrix.mul_add, Matrix.add_mul]
      have hL : Uᵀ * (Matrix.covSqrt A * (Matrix.covSqrt A - Matrix.covSqrt B)) * V =
          Matrix.diagonal α * D := by
        calc Uᵀ * (Matrix.covSqrt A * (Matrix.covSqrt A - Matrix.covSqrt B)) * V
            = (Uᵀ * U) * Matrix.diagonal α * (Uᵀ * (Matrix.covSqrt A - Matrix.covSqrt B) * V) := by
              nth_rw 1 [hSA]; simp [Matrix.mul_assoc]
          _ = Matrix.diagonal α * D := by rw [hUtU, one_mul]
      have hR : Uᵀ * ((Matrix.covSqrt A - Matrix.covSqrt B) * Matrix.covSqrt B) * V =
          D * Matrix.diagonal β := by
        calc Uᵀ * ((Matrix.covSqrt A - Matrix.covSqrt B) * Matrix.covSqrt B) * V
            = (Uᵀ * (Matrix.covSqrt A - Matrix.covSqrt B) * V) *
                (Matrix.diagonal β * (Vᵀ * V)) := by
              nth_rw 2 [hSB]; simp [Matrix.mul_assoc]
          _ = D * Matrix.diagonal β := by rw [hVtV, mul_one]
      rw [hL, hR]
    have horth : ∀ M : Matrix (Fin K) (Fin K) ℝ, ‖Uᵀ * M * V‖ = ‖M‖ := fun M ↦ by
      have hU' : Uᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
        (by rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff _ _).mp hU)
      have hV' : Vᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
        (by rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff _ _).mp hV)
      calc ‖Uᵀ * M * V‖ = ‖(Uᵀ * M) * (Vᵀ)ᵀ‖ := by rw [Matrix.transpose_transpose]
        _ = ‖Uᵀ * M‖ := hV'.frobenius_norm_mul_transpose_right _
        _ = ‖M‖ := hU'.frobenius_norm_mul_left_eq M
    have hsq : μMin ^ 2 * ‖D‖ ^ 2 ≤ ‖Uᵀ * (A - B) * V‖ ^ 2 := by
      rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hent : (Uᵀ * (A - B) * V) i j = (α i + β j) * D i j := by
        rw [hconj, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      rw [hent, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμMin.le
        (by linarith [hα_nn i, Finset.inf'_le β (Finset.mem_univ j)]) 2) (sq_nonneg _)
    rw [show ‖D‖ = ‖Matrix.covSqrt A - Matrix.covSqrt B‖ from horth _, horth _, ← mul_pow] at hsq
    exact (le_inv_mul_iff₀ hμMin).mpr
      ((sq_le_sq₀ (mul_nonneg hμMin.le (norm_nonneg _)) (norm_nonneg _)).mp hsq)

lemma eigenvalues₀_mul_transpose_eq_transpose_mul {T K : ℕ}
    (B : Matrix (Fin T) (Fin K) ℝ) (hKT : K ≤ T)
    (h1 : (B * Bᵀ).IsHermitian) (h2 : (Bᵀ * B).IsHermitian) (k : Fin K) :
    h1.eigenvalues₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp [hKT])⟩ =
      h2.eigenvalues₀ ⟨k.1, by simp⟩ := by
  let L := B.toEuclideanLin
  have hadj : LinearMap.adjoint L = Bᵀ.toEuclideanLin := by
    have hBt : Bᵀ = Bᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hBt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hLadjL : LinearMap.adjoint L ∘ₗ L = (Bᵀ * B).toEuclideanLin := by
    rw [hadj]; ext x i; simp [L]
  have hLLadj : L ∘ₗ LinearMap.adjoint L = (B * Bᵀ).toEuclideanLin := by
    rw [hadj]; ext x i; simp [L]
  have hkT : k.1 < Fintype.card (Fin T) := by
    rw [Fintype.card_fin]; exact Nat.lt_of_lt_of_le k.2 hKT
  have hsym := L.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint
    (m := Fintype.card (Fin K)) (n := Fintype.card (Fin T))
    finrank_euclideanSpace finrank_euclideanSpace (i := k.1)
    (by rw [Fintype.card_fin]; exact k.2) hkT
  have heq1 : h1.eigenvalues₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp [hKT])⟩ =
      L.isSymmetric_self_comp_adjoint.eigenvalues finrank_euclideanSpace
        ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp [hKT])⟩ :=
    congrFun (LinearMap.IsSymmetric.eigenvalues_congr hLLadj.symm
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1) L.isSymmetric_self_comp_adjoint
      finrank_euclideanSpace) _
  have heq2 : h2.eigenvalues₀ ⟨k.1, by simp⟩ =
      L.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace ⟨k.1, by simp⟩ :=
    congrFun (LinearMap.IsSymmetric.eigenvalues_congr hLadjL.symm
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr h2) L.isSymmetric_adjoint_comp_self
      finrank_euclideanSpace) _
  rw [heq1, heq2]; exact hsym.symm

lemma posSemidef_sampleLoadingsCov {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) :
    (sampleLoadingsCov loadings N).PosSemidef := by
  rw [sampleLoadingsCov_def]
  refine Matrix.PosSemidef.smul (Finset.sum_induction (fun i : Fin N ↦ outerProd (loadings i.1))
    Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext j k; simp [mul_comm], fun x ↦ ?_⟩
  have hsq : star x ⬝ᵥ (outerProd (loadings i.1) *ᵥ x) =
      (∑ j : Fin K, x j * loadings i.1 j) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, outerProd_apply, Finset.mul_sum,
      sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq]; exact sq_nonneg _

lemma popGramMat_posDef {K : ℕ} {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ}
    (hL : SigmaL.PosDef) (hF : SigmaF.PosDef) : (popGramMat SigmaL SigmaF).PosDef := by
  rw [popGramMat_def]
  have hu : IsUnit (Matrix.covSqrt SigmaL) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hL.posDef_covSqrt.det_pos.ne')
  nth_rw 1 [← (Matrix.isSymm_covSqrt SigmaL).eq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hu (x := SigmaF)).mpr hF

private noncomputable def orthonormalBasisOfSortedEigenDecomp {M : ℕ}
    {A U : Matrix (Fin M) (Fin M) ℝ} {lam : Fin M → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) :
    OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)) :=
  (EuclideanSpace.basisFun (Fin M) ℝ).map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, heig.1⟩)

private lemma orthonormalBasisOfSortedEigenDecomp_apply {M : ℕ}
    {A U : Matrix (Fin M) (Fin M) ℝ} {lam : Fin M → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (k i : Fin M) :
    orthonormalBasisOfSortedEigenDecomp heig k i = U i k := by
  simp only [orthonormalBasisOfSortedEigenDecomp, OrthonormalBasis.map_apply,
    EuclideanSpace.basisFun_apply]
  change (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, heig.1⟩ (EuclideanSpace.single k 1)) i =
    U i k
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_single]; rfl

private lemma orthonormalBasisOfSortedEigenDecomp_eig {M : ℕ}
    {A U : Matrix (Fin M) (Fin M) ℝ} {lam : Fin M → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (k : Fin M) :
    A.toEuclideanLin (orthonormalBasisOfSortedEigenDecomp heig k) =
      lam k • orthonormalBasisOfSortedEigenDecomp heig k := by
  ext i
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp heig.1
  have hcol : (orthonormalBasisOfSortedEigenDecomp heig k).ofLp = U.col k :=
    funext fun r ↦ orthonormalBasisOfSortedEigenDecomp_apply heig k r
  have hmul : A *ᵥ (orthonormalBasisOfSortedEigenDecomp heig k).ofLp =
      lam k • (orthonormalBasisOfSortedEigenDecomp heig k).ofLp := by
    rw [hcol, heig.2.2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hUt_col : Uᵀ *ᵥ U.col k = Pi.single k 1 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        Matrix.col, eq_comm] using congrFun (congrFun hUtU r) k
    rw [hUt_col, Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single]; simp [Matrix.col]
  exact congrFun hmul i

lemma eigenvalues₀_eq_of_isSortedEigenDecomp {M : ℕ}
    {A U : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) {lam : Fin M → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) :
    ∀ k : Fin M, hA.eigenvalues₀ (finCongr (Fintype.card_fin M).symm k) = lam k := by
  let eCard : Fin M ≃ Fin (Fintype.card (Fin M)) := finCongr (Fintype.card_fin M).symm
  let w0 := (orthonormalBasisOfSortedEigenDecomp heig).reindex eCard
  have hAw0 : ∀ k, A.toEuclideanLin (w0 k) = lam (eCard.symm k) • w0 k := fun k ↦ by
    dsimp only [w0]; rw [OrthonormalBasis.reindex_apply]
    exact orthonormalBasisOfSortedEigenDecomp_eig heig (eCard.symm k)
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace w0 (fun i j hij ↦ heig.2.1 (Fin.mk_le_mk.mpr hij)) hAw0
  intro k; simpa [Matrix.IsHermitian.eigenvalues₀, eCard] using congrFun heq (eCard k)

end MatrixHelpers

end Papers.arxiv_2508_11619
