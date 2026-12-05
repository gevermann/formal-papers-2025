module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20927.PwaPartitioning
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section VI PWA MPC Continuity Counterexample and 3D Intended-Domain Witness

Formalization of Section VI (`\label{sec:example}`, `\eqref{eq:pwa_example}`–`\eqref{eq:domain}`,
pp. 7–8) of Francesco Cordiano, Matin Jafarian, and Bart De Schutter, *"Uncertainty Partitioning
with Probabilistic Feasibility and Performance Guarantees for Chance-Constrained Optimization"*
(`arXiv:2505.20927v1`), under standard Lean axioms:

1. `exists_counterexample_section6_pwa_discontinuous`: demonstrates that the exact matrices
   $A_1, A_2, A_3, B, C$ of `\eqref{eq:pwa_example}` over regions
   $\Omega_1 = \{s_1 \le -1\}$, $\Omega_2 = \{-1 \le s_1 \le 1\}$, $\Omega_3 = \{s_1 \ge 1\}$
   do not satisfy `IsPwaDynamicsOn` for **any** choice of affine offsets $v_l$ (and in particular
   conflict at $s = (-1, 1, 0)^\top$ when $v_l = 0$), and cannot admit any continuous piecewise
   function agreeing with modes $0$ and $1$ on their interiors.
2. `exists_continuous_pwa_mpc_3d_witness`: constructs a genuine continuous 3-state, 3-mode,
   2-disturbance, 1-input PWA MPC benchmark matching Section VI's dimensions, control/state bounds,
   uncertainty domain `Set.boxSet`, `iterativeBoxGrid` partition, continuous uniform measure,
   `IsCostBiLipschitz` certification, `mem_pwaOcpChanceFeasible_iff` reduction,
   `probabilistic_feasibility`, and `probabilistic_optimal_value_bounds_of_robust_feasible`.

## Main declarations

- `Papers.arxiv_2505_20927.exists_counterexample_section6_pwa_discontinuous`.
- `Papers.arxiv_2505_20927.exists_continuous_pwa_mpc_3d_witness`.

## Source correspondence

- `root.tex`:
  - Section VI (`\label{sec:example}`, `\eqref{eq:pwa_example}`–`\eqref{eq:domain}`, lines
    687–750): both main declarations.

## Formalization notes

In `arXiv:2505.20927v1`, Section VI (p. 7, lines 723–727): (a) the third region on line 724 is
labeled $\Omega_1$ instead of $\Omega_3$; (b) contrary to line 727, `\eqref{eq:pwa_example}` with
$v_l = 0$ (indeed for any $v_l$) is discontinuous across $s_1 = -1$ because columns 2 and 3 of
$A_1$ and $A_2$ differ, whereas continuity across $s_1 = \pm 1$ holds when only column 1 switches
with compensating offsets $v_l$.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2505_20927

/-! ### 1. Discontinuity counterexample for three-mode piecewise-affine dynamics -/

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mulVec_apply {α ι₁ ι₂ : Type*} [TopologicalSpace α] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) {g : α → ι₂ → ℝ} (hg : ∀ j, Continuous fun a ↦ g a j) (i : ι₁) :
    Continuous fun a ↦ (M *ᵥ g a) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_sum Finset.univ fun j _ ↦ continuous_const.mul (hg j)

section Section6Counterexample

private lemma eval_boundary_of_continuous_interior
    {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3 → Matrix (Fin 3) (Fin 1) ℝ}
    {C : Fin 3 → Matrix (Fin 3) (Fin 2) ℝ} {v : Fin 3 → Fin 3 → ℝ}
    {f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hcont : Continuous f)
    (h0 : ∀ p, p.1 0 < -1 → f p = pwaModeStep A B C v 0 p.1 p.2.1 p.2.2)
    (h1 : ∀ p, -1 < p.1 0 → p.1 0 < 1 → f p = pwaModeStep A B C v 1 p.1 p.2.1 p.2.2)
    (y : ℝ) :
    A 0 *ᵥ ![-1, y, 0] + v 0 = A 1 *ᵥ ![-1, y, 0] + v 1 := by
  let p0 : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) := (![-1, y, 0], 0, 0)
  let qL : ℕ → (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
    fun n ↦ (fun i ↦ if i = 0 then -1 - ((n + 1 : ℕ) : ℝ)⁻¹ else ![-1, y, 0] i, 0, 0)
  let qR : ℕ → (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
    fun n ↦ (fun i ↦ if i = 0 then -1 + ((n + 2 : ℕ) : ℝ)⁻¹ else ![-1, y, 0] i, 0, 0)
  have hinv1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hinv2 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
  have hqL_lim : Tendsto qL atTop (nhds p0) := by
    refine Tendsto.prodMk_nhds ?_
      (tendsto_const_nhds (x := ((0 : Fin 1 → ℝ), (0 : Fin 2 → ℝ))))
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa [qL, p0] using tendsto_const_nhds.sub hinv1
    · simp
    · simp
  have hqR_lim : Tendsto qR atTop (nhds p0) := by
    refine Tendsto.prodMk_nhds ?_
      (tendsto_const_nhds (x := ((0 : Fin 1 → ℝ), (0 : Fin 2 → ℝ))))
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa [qR, p0] using tendsto_const_nhds.add hinv2
    · simp
    · simp
  have hf_L : Tendsto (fun n ↦ f (qL n)) atTop (nhds (A 0 *ᵥ ![-1, y, 0] + v 0)) := by
    have heq : (fun n ↦ f (qL n)) = fun n ↦ A 0 *ᵥ (qL n).1 + v 0 := funext fun n ↦ by
      have hlt : (qL n).1 0 < -1 := by
        have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        simp only [qL, ↓reduceIte]; linarith
      rw [h0 (qL n) hlt, pwaModeStep_def]
      simp [qL]
    rw [heq]
    have hcont0 : Continuous (fun s : Fin 3 → ℝ ↦ A 0 *ᵥ s + v 0) := by
      refine continuous_pi fun i ↦ ?_
      simp only [Pi.add_apply]
      exact (continuous_mulVec_apply (A 0) (fun j ↦ continuous_apply j) i).add continuous_const
    exact (hcont0.tendsto p0.1).comp (continuous_fst.continuousAt.tendsto.comp hqL_lim)
  have hf_R : Tendsto (fun n ↦ f (qR n)) atTop (nhds (A 1 *ᵥ ![-1, y, 0] + v 1)) := by
    have heq : (fun n ↦ f (qR n)) = fun n ↦ A 1 *ᵥ (qR n).1 + v 1 := funext fun n ↦ by
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hle1 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
        linarith
      have hlt1 : -1 < (qR n).1 0 := by simp only [qR, ↓reduceIte]; linarith
      have hlt2 : (qR n).1 0 < 1 := by simp only [qR, ↓reduceIte]; linarith
      rw [h1 (qR n) hlt1 hlt2, pwaModeStep_def]
      simp [qR]
    rw [heq]
    have hcont1 : Continuous (fun s : Fin 3 → ℝ ↦ A 1 *ᵥ s + v 1) := by
      refine continuous_pi fun i ↦ ?_
      simp only [Pi.add_apply]
      exact (continuous_mulVec_apply (A 1) (fun j ↦ continuous_apply j) i).add continuous_const
    exact (hcont1.tendsto p0.1).comp (continuous_fst.continuousAt.tendsto.comp hqR_lim)
  have h1' : f p0 = A 0 *ᵥ ![-1, y, 0] + v 0 :=
    tendsto_nhds_unique ((hcont.tendsto p0).comp hqL_lim) hf_L
  have h2' : f p0 = A 1 *ᵥ ![-1, y, 0] + v 1 :=
    tendsto_nhds_unique ((hcont.tendsto p0).comp hqR_lim) hf_R
  exact h1'.symm.trans h2'

/-- **Three-mode piecewise-affine boundary discontinuity counterexample**:
For the three-mode `3 × 3` state matrices `A₁, A₂, A₃`, `B`, `C` and closed state regions
`Ω₁ = {s | s 0 ≤ -1}`, `Ω₂ = {s | -1 ≤ s 0 ∧ s 0 ≤ 1}`, `Ω₃ = {s | 1 ≤ s 0}`:
1. `⋃ l, Ω l = Set.univ`;
2. Even with `v = 0`, `A₁` and `A₂` already disagree at the shared boundary point `![-1, 1, 0]`;
3. For **every** offset vector family `v`, no single-valued `f` satisfies `IsPwaDynamicsOn`;
4. Any extension `f` matching mode `0` on `{s 0 < -1}` and mode `1` on `{-1 < s 0 < 1}` is
   discontinuous across `s 0 = -1`. -/
theorem exists_counterexample_section6_pwa_discontinuous :
    let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![!![4 / 5, 1, 1; 0, 9 / 10, 1; 0, 0, 1 / 5],
        !![4 / 5, 1, 1; 0, -9 / 10, 1; 0, 0, -1 / 5],
        !![4 / 5, 1, 1; 0, 1 / 2, 1; 0, 0, 1 / 2]]
    let B : Fin 3 → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ !![0; 0; 1]
    let C : Fin 3 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ !![0, 0; 1, 0; 0, 1]
    let Ω : Fin 3 → Set (Fin 3 → ℝ) :=
      ![{s | s 0 ≤ -1}, {s | -1 ≤ s 0 ∧ s 0 ≤ 1}, {s | 1 ≤ s 0}]
    (⋃ l : Fin 3, Ω l) = Set.univ ∧
      ((![-1, 1, 0] : Fin 3 → ℝ) ∈ Ω 0 ∩ Ω 1 ∧
        A 0 *ᵥ ![-1, 1, 0] ≠ A 1 *ᵥ ![-1, 1, 0]) ∧
      (∀ (v : Fin 3 → Fin 3 → ℝ)
        (f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ),
        ¬ IsPwaDynamicsOn (stateOnlyRegions Ω) A B C v f) ∧
      (∀ (v : Fin 3 → Fin 3 → ℝ)
        (f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ),
        (∀ p, p.1 0 < -1 → f p = pwaModeStep A B C v 0 p.1 p.2.1 p.2.2) →
        (∀ p, -1 < p.1 0 → p.1 0 < 1 → f p = pwaModeStep A B C v 1 p.1 p.2.1 p.2.2) →
        ¬ Continuous f) := by
  intro A B C Ω
  have huniv : (⋃ l : Fin 3, Ω l) = Set.univ := by
    ext s; simp only [Set.mem_univ, iff_true]
    rcases le_or_gt (s 0) (-1) with h0 | h0
    · exact Set.mem_iUnion.mpr ⟨0, h0⟩
    · rcases le_or_gt (s 0) 1 with h1 | h1
      · exact Set.mem_iUnion.mpr ⟨1, ⟨h0.le, h1⟩⟩
      · exact Set.mem_iUnion.mpr ⟨2, h1.le⟩
  have hmem01 : (![-1, 1, 0] : Fin 3 → ℝ) ∈ Ω 0 ∩ Ω 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change (![-1, 1, 0] : Fin 3 → ℝ) 0 ≤ -1; norm_num
    · change -1 ≤ (![-1, 1, 0] : Fin 3 → ℝ) 0; norm_num
    · change (![-1, 1, 0] : Fin 3 → ℝ) 0 ≤ 1; norm_num
  have hmem01_zero : (![-1, 0, 0] : Fin 3 → ℝ) ∈ Ω 0 ∩ Ω 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change (![-1, 0, 0] : Fin 3 → ℝ) 0 ≤ -1; norm_num
    · change -1 ≤ (![-1, 0, 0] : Fin 3 → ℝ) 0; norm_num
    · change (![-1, 0, 0] : Fin 3 → ℝ) 0 ≤ 1; norm_num
  have hdiff_v0 : A 0 *ᵥ ![-1, 1, 0] ≠ A 1 *ᵥ ![-1, 1, 0] := by
    intro h
    have h1 := congrFun h 1
    simp [A] at h1
    norm_num at h1
  have hno_pwa : ∀ (v : Fin 3 → Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ),
      ¬ IsPwaDynamicsOn (stateOnlyRegions Ω) A B C v f := by
    intro v f hf
    have hp1_a := hf.2 0 (![-1, 1, 0], 0, 0) hmem01.1
    have hp1_b := hf.2 1 (![-1, 1, 0], 0, 0) hmem01.2
    have hp0_a := hf.2 0 (![-1, 0, 0], 0, 0) hmem01_zero.1
    have hp0_b := hf.2 1 (![-1, 0, 0], 0, 0) hmem01_zero.2
    have heq1 := congrFun (hp1_a.symm.trans hp1_b) 1
    have heq0 := congrFun (hp0_a.symm.trans hp0_b) 1
    simp [pwaModeStep_def, A] at heq1 heq0
    linarith
  have hno_cont : ∀ (v : Fin 3 → Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ),
      (∀ p, p.1 0 < -1 → f p = pwaModeStep A B C v 0 p.1 p.2.1 p.2.2) →
      (∀ p, -1 < p.1 0 → p.1 0 < 1 → f p = pwaModeStep A B C v 1 p.1 p.2.1 p.2.2) →
      ¬ Continuous f := by
    intro v f hf0 hf1 hcont
    have heq1 := congrFun (eval_boundary_of_continuous_interior hcont hf0 hf1 1) 1
    have heq0 := congrFun (eval_boundary_of_continuous_interior hcont hf0 hf1 0) 1
    simp [A] at heq1 heq0
    linarith
  exact ⟨huniv, ⟨hmem01, hdiff_v0⟩, hno_pwa, hno_cont⟩

end Section6Counterexample

/-! ### 2. Continuous 3-state 3-mode PWA MPC intended-domain witness -/

section ContinuousPwaWitness

private lemma stateCoordAffine_isConvexPolyhedron (c a : ℝ) :
    TauCeti.IsConvexPolyhedron
      {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) | c * p.1 0 + a ≤ 0} := by
  let L : ((Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ c * p.1 0
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun r x ↦ by simp; ring }
  let g : ((Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ :=
    L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ a
  have heq : {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) | c * p.1 0 + a ≤ 0} =
      {p | g p ≤ 0} := rfl
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_le g

private lemma continuous_pwaModeStep {m n_s n_u n_η : ℕ}
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ) (l : Fin m) :
    Continuous fun p : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) ↦
      pwaModeStep A B C v l p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun i ↦ ?_
  simp only [pwaModeStep_def, Pi.add_apply]
  have h1 := continuous_mulVec_apply (α := (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))
    (A l) (fun j ↦ (continuous_apply j).comp continuous_fst) i
  have h2 := continuous_mulVec_apply (α := (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))
    (B l) (fun j ↦ (continuous_apply j).comp (continuous_fst.comp continuous_snd)) i
  have h3 := continuous_mulVec_apply (α := (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))
    (C l) (fun j ↦ (continuous_apply j).comp (continuous_snd.comp continuous_snd)) i
  exact ((h1.add h2).add continuous_const).add h3

private lemma isBounded_boxSet {d : ℕ} (lo hi : Fin d → ℝ) : IsBounded (Set.boxSet lo hi) := by
  let M : ℝ := 1 + ∑ i : Fin d, max |lo i| |hi i|
  have hM_nn : 0 ≤ M := add_nonneg zero_le_one
    (Finset.sum_nonneg fun j _ ↦ le_trans (abs_nonneg (lo j)) (le_max_left |lo j| |hi j|))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, fun θ hθ ↦ (pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := Set.mem_boxSet_iff.mp hθ i
  have habs : |θ i| ≤ max |lo i| |hi i| := by
    rcases abs_cases (θ i) with ⟨hp, _⟩ | ⟨hn, _⟩
    · rw [hp]; exact hhi.trans ((le_abs_self (hi i)).trans (le_max_right |lo i| |hi i|))
    · rw [hn]; exact (neg_le_neg hlo).trans ((neg_le_abs (lo i)).trans (le_max_left |lo i| |hi i|))
  have hsum : max |lo i| |hi i| ≤ ∑ j : Fin d, max |lo j| |hi j| :=
    Finset.single_le_sum
      (fun j _ ↦ le_trans (abs_nonneg (lo j)) (le_max_left |lo j| |hi j|))
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs]; linarith

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {B : ℝ} (hB : ∀ i ∈ s, |f i - g i| ≤ B) :
    |s.sup' hs f - s.sup' hs g| ≤ B := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : s.sup' hs g ≤ s.sup' hs f + B := Finset.sup'_le hs _ fun i hi ↦ by
      linarith [(abs_le.mp (hB i hi)).1, Finset.le_sup' f hi]
    linarith
  · have h2 : s.sup' hs f ≤ s.sup' hs g + B := Finset.sup'_le hs _ fun i hi ↦ by
      linarith [(abs_le.mp (hB i hi)).2, Finset.le_sup' g hi]
    linarith

private lemma l1_coord_abs_le_l1VecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ Matrix.l1VecNorm v := by
  rw [Matrix.l1VecNorm_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

private lemma continuous_pwaHorizonCost_eta {n_s n_u n_η N_pred : ℕ}
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : Continuous f) (s₀ : Fin n_s → ℝ) (u : EuclideanSpace ℝ (Fin (N_pred * n_u))) :
    Continuous (pwaHorizonCost Q R f s₀ u) := by
  have hroll : ∀ k : Fin (N_pred + 1),
      Continuous fun η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) ↦
        pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k := fun k ↦ by
    induction k using Fin.induction with
    | zero =>
      simp only [pwaSysRollout_zero]
      exact continuous_const
    | succ r ih =>
      simp only [pwaSysRollout_succ]
      have hηr : Continuous fun η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) ↦
          unstackVec η.ofLp r :=
        continuous_pi fun i ↦
          (continuous_apply (finProdFinEquiv (r, i))).comp (PiLp.continuous_ofLp 1 _)
      exact hf.comp (ih.prodMk (continuous_const.prodMk hηr))
  have heq : pwaHorizonCost Q R f s₀ u = fun η ↦ ∑ k : Fin N_pred,
      pwaStageCost Q R (pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ)
        (unstackVec u.ofLp k) := funext (pwaHorizonCost_def Q R f s₀ u)
  rw [heq]
  refine continuous_sum Finset.univ fun k _ ↦ ?_
  simp only [pwaStageCost_def, Matrix.l1VecNorm_def]
  refine (continuous_sum Finset.univ fun i _ ↦ ?_).add continuous_const
  exact continuous_abs.comp
    (continuous_mulVec_apply Q (fun j ↦ (continuous_apply j).comp (hroll k.succ)) i)

private lemma stackedStateConstraint_le_iff {m n_s n_r n_cs N_pred : ℕ}
    (E_reg : Fin m → Matrix (Fin n_r) (Fin n_s) ℝ) (e_reg : Fin m → Fin n_r → ℝ)
    (H_s : Matrix (Fin n_cs) (Fin n_s) ℝ) (d_s : Fin n_cs → ℝ)
    (h : Fin N_pred → Fin m) (s_seq : Fin (N_pred + 1) → Fin n_s → ℝ) :
    pwaStackedStateConstraintMat E_reg H_s h *ᵥ stackVec s_seq ≤
      pwaStackedStateConstraintRhs e_reg d_s h ↔
      (∀ k : Fin N_pred, E_reg (h k) *ᵥ s_seq k.castSucc ≤ e_reg (h k)) ∧
        ∀ k : Fin N_pred, H_s *ᵥ s_seq k.succ ≤ d_s := by
  constructor
  · intro hle
    refine ⟨fun k ir ↦ ?_, fun k ic ↦ ?_⟩
    · have h0 := hle (finProdFinEquiv (k, finSumFinEquiv (Sum.inl ir)))
      rwa [pwaStackedStateConstraintMat_mulVec_inl, pwaStackedStateConstraintRhs_inl] at h0
    · have h0 := hle (finProdFinEquiv (k, finSumFinEquiv (Sum.inr ic)))
      rwa [pwaStackedStateConstraintMat_mulVec_inr, pwaStackedStateConstraintRhs_inr] at h0
  · rintro ⟨hreg, hsafe⟩ r_idx
    have hr : finProdFinEquiv (finProdFinEquiv.symm r_idx) = r_idx :=
      finProdFinEquiv.apply_symm_apply r_idx
    set k := (finProdFinEquiv.symm r_idx).1
    set s_idx := (finProdFinEquiv.symm r_idx).2
    have hks : finProdFinEquiv (k, s_idx) = r_idx := hr
    rw [← hks]
    have hs_eq : finSumFinEquiv (finSumFinEquiv.symm s_idx) = s_idx :=
      finSumFinEquiv.apply_symm_apply s_idx
    cases hsum : finSumFinEquiv.symm s_idx with
    | inl ir =>
      have hs : finSumFinEquiv (Sum.inl ir) = s_idx := hsum ▸ hs_eq
      rw [← hs, pwaStackedStateConstraintMat_mulVec_inl, pwaStackedStateConstraintRhs_inl]
      exact hreg k ir
    | inr ic =>
      have hs : finSumFinEquiv (Sum.inr ic) = s_idx := hsum ▸ hs_eq
      rw [← hs, pwaStackedStateConstraintMat_mulVec_inr, pwaStackedStateConstraintRhs_inr]
      exact hsafe k ic

private lemma measureReal_le_of_subset_union_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {S T N : Set α} (hN : μ N = 0)
    (hsub : S ⊆ T ∪ N) : μ.real S ≤ μ.real T := by
  calc μ.real S ≤ μ.real (T ∪ N) := measureReal_mono hsub
    _ ≤ μ.real T + μ.real N := measureReal_union_le T N
    _ = μ.real T := by simp [Measure.real, hN]

/-- **Continuous 3-state, 3-mode, 2-disturbance PWA MPC intended-domain witness**:
Switches column 1 across `Ω₁, Ω₂, Ω₃` with continuous boundary offsets
`v = ![![-2/5, 0, 0], ![0, 0, 0], ![3/10, 0, 0]]`, and jointly certifies:
1. Polyhedral `Ω` covering `ℝ³`, `IsPwaDynamicsOn`, global `Continuous f`, and a non-trivial
   safety constraint `∃ s, ¬ (H_s *ᵥ s ≤ d_s)`;
2. Positive horizon cost constants `pwaLipschitzU`, `pwaLipschitzEta` and `IsCostBiLipschitz`;
3. A continuous uniform probability measure `P_raw` on `Set.boxSet (-ρ_bar) ρ_bar` (pushed to
   `PiLp 1`), `K = 2` cells from `iterativeBoxGrid` forming `IsUncertaintyPartition`, and
   `HasSampleComplexity N 2 (1 / 20) (1 / 10000)`;
4. Exact pointwise safety equivalence (`minConstraint g_ocp u η ≤ 0 ↔ ...`) and chance-constrained
   PWA OCP equivalence via `mem_pwaOcpChanceFeasible_iff`;
5. Robust cell feasibility `∃ u₀ ∈ 𝒳, ∀ j, IsCellRobustSatisfied Dcell g_ocp u₀ j`, nonempty
   `chanceFeasibleSet`, simultaneous `probabilistic_feasibility` (`1 - 10⁻⁴`, with nonempty
   `partitionFeasibleSet`), and `probabilistic_optimal_value_bounds_of_robust_feasible`
   (`1 - 3·10⁻⁴`, with nonempty `partitionFeasibleSet` and `relaxedFeasibleSet`) at `ε = 0.15,
   δ = 0.05`.
-/
theorem exists_continuous_pwa_mpc_3d_witness :
    ∃ (N : ℕ)
      (P_raw : Measure (Fin (2 * 2) → ℝ)) (_ : IsProbabilityMeasure P_raw)
      (P : Measure (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ))) (_ : IsProbabilityMeasure P)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (2 * 1))))
      (D : Set (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)))
      (Dcell : Fin 2 → Set (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)))
      (defaultRep : Fin 2 → PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ))
      (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → Matrix (Fin 3) (Fin 1) ℝ)
      (C : Fin 3 → Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → Fin 3 → ℝ)
      (E_reg : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ) (e_reg : Fin 3 → Fin 2 → ℝ)
      (H_s : Matrix (Fin 2) (Fin 3) ℝ) (d_s : Fin 2 → ℝ)
      (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ) (s₀ : Fin 3 → ℝ)
      (f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ)
      (g_ocp : Fin (3 ^ 2) → EuclideanSpace ℝ (Fin (2 * 1)) →
        PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ) → ℝ)
      (L_g : Fin (3 ^ 2) → EuclideanSpace ℝ (Fin (2 * 1)) → ℝ),
      let Ω := fun l : Fin 3 ↦ {s | E_reg l *ᵥ s ≤ e_reg l}
      let L_u := pwaLipschitzU (N_pred := 2) Q R A B
      let L_η := pwaLipschitzEta (N_pred := 2) Q A C
      let J := pwaHorizonCost Q R f s₀
      let r : ℝ := 1 / 2
      IsPwaDynamicsOn (stateOnlyRegions Ω) A B C v f ∧ Continuous f ∧
      (∀ l : Fin 3, TauCeti.IsConvexPolyhedron (stateOnlyRegions (n_u := 1) (n_η := 2) Ω l)) ∧
      (∃ s : Fin 3 → ℝ, ¬ (H_s *ᵥ s ≤ d_s)) ∧
      IsUncertaintyPartition P D D Dcell ∧ IsCompact 𝒳 ∧ IsBounded D ∧
      IsCostBiLipschitz 𝒳 D J L_u L_η ∧ (∀ u ∈ 𝒳, Measurable (J u)) ∧
      HasSampleComplexity N 2 (1 / 20) (1 / 10000) ∧ 0 < r ∧ r ≤ Metric.diam 𝒳 ∧
      (∀ θs : Fin N → PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ),
        (∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ D) ∧
        IsRelaxationBound 𝒳 Dcell g_ocp (sampleCellMean Dcell θs defaultRep)
          (lipschitzRelaxationBound Dcell L_g)) ∧
      (∀ (u : EuclideanSpace ℝ (Fin (2 * 1))) (η : PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)),
        minConstraint g_ocp u η ≤ 0 ↔ ∀ k : Fin 2,
          H_s *ᵥ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ ≤ d_s) ∧
      (∀ (u : EuclideanSpace ℝ (Fin (2 * 1))) (ε : ℝ),
        u ∈ chanceFeasibleSet P 𝒳 (minConstraint g_ocp) ε ↔
          u ∈ 𝒳 ∧ 1 - ε ≤ P_raw.real {η | ∀ k : Fin 2,
            H_s *ᵥ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η) k.succ ≤ d_s}) ∧
      (∃ u₀ ∈ 𝒳, ∀ j : Fin 2, IsCellRobustSatisfied Dcell g_ocp u₀ j) ∧
      (chanceFeasibleSet P 𝒳 (minConstraint g_ocp) (3 / 20)).Nonempty ∧
      (1 - (1 / 10000 : ℝ) ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs |
          (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp
            (3 / 20 - 1 / 20)).Nonempty ∧
          partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp (3 / 20 - 1 / 20) ⊆
            chanceFeasibleSet P 𝒳 (minConstraint g_ocp) (3 / 20)}) ∧
      (1 - 3 * (1 / 10000 : ℝ) ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs |
          (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp
            (3 / 20 - 1 / 20)).Nonempty ∧
          (relaxedFeasibleSet 𝒳 (sampleCellMean Dcell θs defaultRep)
            (empiricalCellProb Dcell θs) g_ocp (lipschitzRelaxationBound Dcell L_g)
            (3 / 20 + 1 / 20)).Nonempty ∧
          relaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (sampleCellMean Dcell θs defaultRep) J
              g_ocp (lipschitzRelaxationBound Dcell L_g) (3 / 20 + 1 / 20) -
            totalPerformanceError Dcell L_u L_η (Metric.diam D) (2 * 1) (1 / 10000)
              (Metric.diam 𝒳) r (sampleCellMean Dcell θs defaultRep) θs ≤
            chanceOptVal P 𝒳 J (minConstraint g_ocp) (3 / 20) ∧
          chanceOptVal P 𝒳 J (minConstraint g_ocp) (3 / 20) ≤
            partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs)
                (sampleCellMean Dcell θs defaultRep) J g_ocp (3 / 20 - 1 / 20) +
              totalPerformanceError Dcell L_u L_η (Metric.diam D) (2 * 1) (1 / 10000)
                (Metric.diam 𝒳) r (sampleCellMean Dcell θs defaultRep) θs}) := by
  let A : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![!![2 / 5, 1, 1; 0, 1 / 2, 1; 0, 0, 1 / 2],
      !![4 / 5, 1, 1; 0, 1 / 2, 1; 0, 0, 1 / 2],
      !![1 / 2, 1, 1; 0, 1 / 2, 1; 0, 0, 1 / 2]]
  let B : Fin 3 → Matrix (Fin 3) (Fin 1) ℝ := fun _ ↦ !![0; 0; 1]
  let C : Fin 3 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ !![0, 0; 1, 0; 0, 1]
  let v : Fin 3 → Fin 3 → ℝ := ![![-2 / 5, 0, 0], ![0, 0, 0], ![3 / 10, 0, 0]]
  let E_reg : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ := fun l ↦
    Matrix.of fun r c ↦
      if c = 0 then
        if l = 0 then (if r = 0 then 1 else 0)
        else if l = 1 then (if r = 0 then -1 else 1)
        else (if r = 0 then -1 else 0)
      else 0
  let e_reg : Fin 3 → Fin 2 → ℝ := fun l r ↦
    if l = 1 then 1 else if r = 0 then -1 else 0
  let H_s : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun r c ↦ if 2 = c then (if r = 0 then 1 else -1) else 0
  let d_s : Fin 2 → ℝ := fun _ ↦ 7 / 10
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s₀ : Fin 3 → ℝ := ![3 / 2, 2, 1]
  let f : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦
    if p.1 0 ≤ -1 then pwaModeStep A B C v 0 p.1 p.2.1 p.2.2
    else if p.1 0 ≤ 1 then pwaModeStep A B C v 1 p.1 p.2.1 p.2.2
    else pwaModeStep A B C v 2 p.1 p.2.1 p.2.2
  have hl_cases : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := fun l ↦ by fin_cases l <;> decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hreg_iff (l : Fin 3) (s : Fin 3 → ℝ) :
      E_reg l *ᵥ s ≤ e_reg l ↔
        (if l = 0 then s 0 ≤ -1 else if l = 1 then -1 ≤ s 0 ∧ s 0 ≤ 1 else 1 ≤ s 0) := by
    rcases hl_cases l with rfl | rfl | rfl
    · simp only [E_reg, e_reg, Pi.le_def, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, zero_ne_one, one_ne_zero, h20, ↓reduceIte]
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩
    · simp only [E_reg, e_reg, Pi.le_def, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, one_ne_zero, h20, ↓reduceIte]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · simp only [E_reg, e_reg, Pi.le_def, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, one_ne_zero, h20, h21, ↓reduceIte]
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hf_agree01 {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)} (hp : p.1 0 = -1) :
      pwaModeStep A B C v 0 p.1 p.2.1 p.2.2 = pwaModeStep A B C v 1 p.1 p.2.1 p.2.2 := by
    ext i; fin_cases i <;>
      simp [pwaModeStep_def, A, B, C, v, dotProduct, Fin.sum_univ_three, hp]; ring
  have hf_agree12 {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)} (hp : p.1 0 = 1) :
      pwaModeStep A B C v 1 p.1 p.2.1 p.2.2 = pwaModeStep A B C v 2 p.1 p.2.1 p.2.2 := by
    ext i; fin_cases i <;>
      simp [pwaModeStep_def, A, B, C, v, dotProduct, Fin.sum_univ_three, hp]; ring
  have hpwa_dyn : IsPwaDynamicsOn (stateOnlyRegions fun l ↦ {s | E_reg l *ᵥ s ≤ e_reg l})
      A B C v f := by
    refine ⟨?_, ?_⟩
    · ext p; simp only [Set.mem_univ, iff_true]
      rcases le_or_gt (p.1 0) (-1) with h0 | h0
      · exact Set.mem_iUnion.mpr ⟨0, by simp [mem_stateOnlyRegions_iff, hreg_iff, h0]⟩
      · rcases le_or_gt (p.1 0) 1 with h1 | h1
        · exact Set.mem_iUnion.mpr ⟨1, by simp [mem_stateOnlyRegions_iff, hreg_iff, h0.le, h1]⟩
        · exact Set.mem_iUnion.mpr ⟨2, by
            simp [mem_stateOnlyRegions_iff, hreg_iff, h20, h21, h1.le]⟩
    · intro l p hp
      simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff] at hp
      rcases hl_cases l with rfl | rfl | rfl
      · simp only [↓reduceIte] at hp; simp [f, hp]
      · simp only [one_ne_zero, ↓reduceIte] at hp
        rcases eq_or_lt_of_le hp.1 with h_eq | h_lt
        · simp only [f, ite_eq_left h_eq.symm.le, hf_agree01 h_eq.symm]
        · simp only [f, ite_eq_right (not_le_of_gt h_lt), ite_eq_left hp.2]
      · simp only [h20, h21, ↓reduceIte] at hp
        rcases eq_or_lt_of_le hp with h_eq | h_lt
        · have hnot : ¬ p.1 0 ≤ -1 := by linarith
          simp only [f, ite_eq_right hnot, ite_eq_left h_eq.symm.le, hf_agree12 h_eq.symm]
        · have hnot1 : ¬ p.1 0 ≤ -1 := by linarith
          have hnot2 : ¬ p.1 0 ≤ 1 := not_le_of_gt h_lt
          simp only [f, ite_eq_right hnot1, ite_eq_right hnot2]
  have hpoly : ∀ l : Fin 3,
      TauCeti.IsConvexPolyhedron
        (stateOnlyRegions (n_u := 1) (n_η := 2) (fun l ↦ {s | E_reg l *ᵥ s ≤ e_reg l}) l) := by
    intro l
    rcases hl_cases l with rfl | rfl | rfl
    · have heq : stateOnlyRegions (fun l ↦ {s | E_reg l *ᵥ s ≤ e_reg l}) 0 =
          {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) | 1 * p.1 0 + 1 ≤ 0} := by
        ext p; simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff, ↓reduceIte]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]; exact stateCoordAffine_isConvexPolyhedron 1 1
    · have heq : stateOnlyRegions (fun l ↦ {s | E_reg l *ᵥ s ≤ e_reg l}) 1 =
          {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) | (-1) * p.1 0 + (-1) ≤ 0} ∩
            {p | 1 * p.1 0 + (-1) ≤ 0} := by
        ext p; simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff, one_ne_zero,
          ↓reduceIte, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
          fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [heq]
      exact (stateCoordAffine_isConvexPolyhedron (-1) (-1)).inter
        (stateCoordAffine_isConvexPolyhedron 1 (-1))
    · have heq : stateOnlyRegions (fun l ↦ {s | E_reg l *ᵥ s ≤ e_reg l}) 2 =
          {p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) | (-1) * p.1 0 + 1 ≤ 0} := by
        ext p; simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff, h20, h21,
          ↓reduceIte]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]; exact stateCoordAffine_isConvexPolyhedron (-1) 1
  have hcont_f : Continuous f := by
    have hcoord0 : Continuous fun p : (Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0 :=
      (continuous_apply 0).comp continuous_fst
    let S0 : Set ((Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)) := {p | p.1 0 ≤ -1}
    let S1 : Set ((Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)) := {p | -1 ≤ p.1 0 ∧ p.1 0 ≤ 1}
    let S2 : Set ((Fin 3 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)) := {p | 1 ≤ p.1 0}
    have hS0 : IsClosed S0 := isClosed_le hcoord0 continuous_const
    have hS1 : IsClosed S1 := (isClosed_le continuous_const hcoord0).inter
      (isClosed_le hcoord0 continuous_const)
    have hS2 : IsClosed S2 := isClosed_le continuous_const hcoord0
    have hc0 : ContinuousOn f S0 := (continuous_pwaModeStep A B C v 0).continuousOn.congr
      fun p hp ↦ hpwa_dyn.2 0 p (by
        simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff, ↓reduceIte]
        exact hp)
    have hc1 : ContinuousOn f S1 := (continuous_pwaModeStep A B C v 1).continuousOn.congr
      fun p hp ↦ hpwa_dyn.2 1 p (by
        simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff, one_ne_zero, ↓reduceIte]
        exact hp)
    have hc2 : ContinuousOn f S2 := (continuous_pwaModeStep A B C v 2).continuousOn.congr
      fun p hp ↦ hpwa_dyn.2 2 p (by
        simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq, hreg_iff, h20, h21, ↓reduceIte]
        exact hp)
    have hunion : S0 ∪ (S1 ∪ S2) = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S0, S1, S2]
      rcases le_or_gt (p.1 0) (-1) with h0 | h0
      · exact Or.inl h0
      · rcases le_or_gt (p.1 0) 1 with h1 | h1
        · exact Or.inr (Or.inl ⟨h0.le, h1⟩)
        · exact Or.inr (Or.inr h1.le)
    rw [← continuousOn_univ, ← hunion]
    exact hc0.union_of_isClosed (hc1.union_of_isClosed hc2 hS1 hS2) hS0 (hS1.union hS2)
  let ρ_bar : Fin (2 * 2) → ℝ := ![3 / 50, 9 / 100, 3 / 25, 9 / 50]
  have hρ_pos : ∀ p : Fin (2 * 2), 0 < ρ_bar p := fun p ↦ by fin_cases p <;> norm_num [ρ_bar]
  have hρ_le : -ρ_bar ≤ ρ_bar := fun p ↦ by simp only [Pi.neg_apply]; linarith [hρ_pos p]
  let μCoord : Fin (2 * 2) → Measure ℝ := fun p ↦
    (ENNReal.ofReal (2 * ρ_bar p)⁻¹) • volume.restrict (Set.Icc (-ρ_bar p) (ρ_bar p))
  have hprob_coord : ∀ p : Fin (2 * 2), IsProbabilityMeasure (μCoord p) := fun p ↦ ⟨by
    have h2pos : 0 < 2 * ρ_bar p := by linarith [hρ_pos p]
    simp only [μCoord, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne',
      ENNReal.ofReal_one]⟩
  let P_raw : Measure (Fin (2 * 2) → ℝ) := Measure.pi μCoord
  have hP_raw_prob : IsProbabilityMeasure P_raw := inferInstance
  let P : Measure (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)) := P_raw.map (WithLp.toLp 1)
  have htoLp_meas : Measurable (WithLp.toLp 1 : (Fin (2 * 2) → ℝ) →
      PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)) := (PiLp.continuous_toLp 1 _).measurable
  have hofLp_meas : Measurable (WithLp.ofLp : PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ) →
      (Fin (2 * 2) → ℝ)) := (PiLp.continuous_ofLp 1 _).measurable
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff htoLp_meas.aemeasurable).mpr hP_raw_prob
  let D_raw : Set (Fin (2 * 2) → ℝ) := Set.boxSet (-ρ_bar) ρ_bar
  let Dcell_raw : Fin 2 → Set (Fin (2 * 2) → ℝ) := iterativeBoxGrid (-ρ_bar) ρ_bar 1
  have hnull_raw : P_raw D_rawᶜ = 0 := by
    have hcov : D_rawᶜ ⊆ ⋃ p : Fin (2 * 2), eval p ⁻¹' (Set.Icc (-ρ_bar p) (ρ_bar p))ᶜ :=
        fun θ hθ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_boxSet_iff, D_raw, not_forall] at hθ
      obtain ⟨p, hp⟩ := hθ
      exact Set.mem_iUnion.mpr ⟨p, hp⟩
    refine measure_mono_null hcov (measure_iUnion_null fun p ↦ ?_)
    rw [(MeasureTheory.measurePreserving_eval μCoord p).measure_preimage
      (measurableSet_Icc.compl.nullMeasurableSet)]
    simp [μCoord, Measure.restrict_apply measurableSet_Icc.compl]
  have hhyper_raw : ∀ (p : Fin (2 * 2)) (c : ℝ), P_raw {θ | θ p = c} = 0 := fun p c ↦ by
    have heq : {θ : Fin (2 * 2) → ℝ | θ p = c} = eval p ⁻¹' ({c} : Set ℝ) := rfl
    rw [heq, (MeasureTheory.measurePreserving_eval μCoord p).measure_preimage
      (measurableSet_singleton c).nullMeasurableSet]
    simp [μCoord, Measure.restrict_apply (measurableSet_singleton c),
      measure_mono_null Set.inter_subset_left Real.volume_singleton]
  have hpart_raw : IsUncertaintyPartition P_raw D_raw D_raw Dcell_raw :=
    isUncertaintyPartition_iterativeBoxGrid P_raw hρ_le Subset.rfl hnull_raw hhyper_raw 1
  let D : Set (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)) := WithLp.toLp 1 '' D_raw
  let Dcell : Fin 2 → Set (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)) :=
    fun j ↦ WithLp.toLp 1 '' Dcell_raw j
  have himg_pre (S : Set (Fin (2 * 2) → ℝ)) :
      (WithLp.toLp 1 '' S : Set (PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ))) =
        WithLp.ofLp ⁻¹' S := by
    ext η; exact ⟨fun ⟨_, hy, heq⟩ ↦ heq ▸ hy, fun h ↦ ⟨η.ofLp, h, rfl⟩⟩
  have hP_map_img {S : Set (Fin (2 * 2) → ℝ)} (hS : MeasurableSet S) :
      P (WithLp.toLp 1 '' S) = P_raw S := by
    rw [himg_pre S, Measure.map_apply htoLp_meas (hofLp_meas hS)]
    congr 1
  have hpart : IsUncertaintyPartition P D D Dcell := by
    refine ⟨Subset.rfl, ?_, fun j ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · dsimp only [D]
      rw [himg_pre D_raw, ← Set.preimage_compl, Measure.map_apply htoLp_meas
        (hofLp_meas (measurableSet_boxSet _ _).compl)]
      exact hpart_raw.measure_compl_overapprox
    · obtain ⟨θ₀, hθ₀⟩ := hpart_raw.cell_nonempty j
      exact ⟨WithLp.toLp 1 θ₀, ⟨θ₀, hθ₀, rfl⟩⟩
    · dsimp only [Dcell]
      rw [himg_pre]; exact hofLp_meas (hpart_raw.cell_measurable j)
    · have hinter : Dcell i ∩ Dcell j = WithLp.toLp 1 '' (Dcell_raw i ∩ Dcell_raw j) := by
        simp only [Dcell, himg_pre, ← Set.preimage_inter]
      rw [hinter, hP_map_img ((hpart_raw.cell_measurable i).inter (hpart_raw.cell_measurable j))]
      exact hpart_raw.ae_disjoint i j hij
    · simp only [D, Dcell, himg_pre, ← Set.preimage_iUnion, hpart_raw.iUnion_cells]
  have hcell_convex (j : Fin 2) : Convex ℝ (Dcell j) := by
    intro x hx y hy a b ha hb hab
    dsimp only [Dcell, Dcell_raw] at hx hy ⊢
    rw [himg_pre, Set.mem_preimage, iterativeBoxGrid_def, Set.mem_boxSet_iff] at hx hy ⊢
    intro p
    have hx' := hx p; have hy' := hy p
    have hconv := convex_Icc (𝕜 := ℝ) ((iterativeBoxGridBounds (-ρ_bar) ρ_bar 1 j).1 p)
      ((iterativeBoxGridBounds (-ρ_bar) ρ_bar 1 j).2 p)
    simpa [smul_eq_mul] using hconv hx' hy' ha hb hab
  let defaultRep : Fin 2 → PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ) :=
    fun j ↦ WithLp.toLp 1 (Classical.choose (hpart_raw.cell_nonempty j))
  have hdef_mem : ∀ j : Fin 2, defaultRep j ∈ Dcell j := fun j ↦
    ⟨_, Classical.choose_spec (hpart_raw.cell_nonempty j), rfl⟩
  let 𝒳 : Set (EuclideanSpace ℝ (Fin (2 * 1))) := {u | ∀ p, |u.ofLp p| ≤ 7 / 10}
  have hX_0 : (0 : EuclideanSpace ℝ (Fin (2 * 1))) ∈ 𝒳 := fun _ ↦ by simp; norm_num
  have hX_cl : IsClosed 𝒳 := by
    have heq : 𝒳 = ⋂ p : Fin (2 * 1), {u | |u.ofLp p| ≤ 7 / 10} := by ext u; simp [𝒳]
    rw [heq]
    exact isClosed_iInter fun p ↦
      isClosed_le (continuous_abs.comp ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)))
        continuous_const
  have hX_bdd : IsBounded 𝒳 := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨2, fun u hu ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : |u.ofLp 0| ^ 2 ≤ 49 / 100 := by nlinarith [hu 0, abs_nonneg (u.ofLp 0)]
    have h1 : |u.ofLp 1| ^ 2 ≤ 49 / 100 := by nlinarith [hu 1, abs_nonneg (u.ofLp 1)]
    have hsum : |u.ofLp 0| ^ 2 + |u.ofLp 1| ^ 2 ≤ 4 := by linarith
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hX_comp : IsCompact 𝒳 := Metric.isCompact_of_isClosed_isBounded hX_cl hX_bdd
  have hD_bdd : IsBounded D := by
    rw [Bornology.isBounded_induced]
    have himg : WithLp.ofLp '' D = D_raw := by
      ext θ
      exact ⟨fun ⟨_, ⟨θ₀, hθ₀, rfl⟩, h⟩ ↦ h ▸ hθ₀, fun h ↦ ⟨WithLp.toLp 1 θ, ⟨θ, h, rfl⟩, rfl⟩⟩
    rw [himg]; exact isBounded_boxSet (-ρ_bar) ρ_bar
  have hdiam_X : (1 / 2 : ℝ) ≤ Metric.diam 𝒳 := by
    let u1 : EuclideanSpace ℝ (Fin (2 * 1)) := !₂[(7 / 10 : ℝ), 0]
    have hu1_X : u1 ∈ 𝒳 := fun p ↦ by fin_cases p <;> simp [u1] <;> norm_num
    have hdist : dist u1 0 = 7 / 10 := by
      simp [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, u1,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
    have hle := Metric.dist_le_diam_of_mem hX_bdd hu1_X hX_0
    rw [hdist] at hle; linarith
  have hQ_pos : 0 < Matrix.l1OpNorm Q := by
    have hcol := sum_abs_col_le_l1OpNorm Q 0
    have hval : (∑ i : Fin 3, |Q i 0|) = 2 := by simp [Fin.sum_univ_three, Q]
    linarith
  have hR_pos : 0 < Matrix.l1OpNorm R := by
    have hcol := sum_abs_col_le_l1OpNorm R 0
    have hval : (∑ i : Fin 1, |R i 0|) = 1 := by simp [R]
    linarith
  have hGam_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun h : Fin 2 → Fin 3 ↦ Matrix.l1OpNorm (pwaDisturbanceMat A C h)) := by
    let h1 : Fin 2 → Fin 3 := fun _ ↦ 1
    have hsup := Finset.le_sup'
      (fun h : Fin 2 → Fin 3 ↦ Matrix.l1OpNorm (pwaDisturbanceMat A C h))
      (Finset.mem_univ h1)
    let p0 : Fin ((2 + 1) * 3) := finProdFinEquiv ((0 : Fin 2).succ, (1 : Fin 3))
    let q0 : Fin (2 * 2) := finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))
    have hcol := sum_abs_col_le_l1OpNorm (pwaDisturbanceMat A C h1) q0
    have hent : |pwaDisturbanceMat A C h1 p0 q0| = 1 := by
      have htb : pwaTransBlock A h1 1 1 = 1 := pwaTransBlock_succ A h1 1 0
      rw [pwaDisturbanceMat_def]; simp [p0, q0, pwaPropBlock_def, htb, C]
    have hsingle := Finset.single_le_sum (fun r _ ↦ abs_nonneg (pwaDisturbanceMat A C h1 r q0))
      (Finset.mem_univ p0)
    linarith
  have hLη_pos : 0 < pwaLipschitzEta (N_pred := 2) Q A C := by
    rw [pwaLipschitzEta_def]; exact mul_pos hQ_pos hGam_pos
  have hLu_pos : 0 < pwaLipschitzU (N_pred := 2) Q R A B := by
    rw [pwaLipschitzU_def]
    refine mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg hQ_pos.le ?_) hR_pos)
      (Real.sqrt_pos.mpr (by norm_num))
    exact (Matrix.l1OpNorm_nonneg _).trans
      (Finset.le_sup' (fun h : Fin 2 → Fin 3 ↦ Matrix.l1OpNorm (pwaInputMat A B h))
        (Finset.mem_univ (fun _ ↦ 0)))
  have hJlip := isCostBiLipschitz_pwaHorizonCost hpoly hpwa_dyn s₀ 𝒳 D hLu_pos hLη_pos
  have hJmeas : ∀ u ∈ 𝒳, Measurable (pwaHorizonCost Q R f s₀ u) := fun u _ ↦
    (continuous_pwaHorizonCost_eta Q R hcont_f s₀ u).measurable
  let L_sh := fun z : Fin (3 ^ 2) ↦
    pwaStackedStateConstraintMat E_reg H_s (modeSeqEquiv 3 2 z)
  let l_sh := fun z : Fin (3 ^ 2) ↦
    pwaStackedStateConstraintRhs e_reg d_s (modeSeqEquiv 3 2 z)
  let C_ocp := fun z : Fin (3 ^ 2) ↦ L_sh z * pwaInputMat A B (modeSeqEquiv 3 2 z)
  let D_ocp := fun z : Fin (3 ^ 2) ↦ L_sh z * pwaDisturbanceMat A C (modeSeqEquiv 3 2 z)
  let b_ocp := fun z : Fin (3 ^ 2) ↦
    L_sh z *ᵥ (pwaStateMat A (modeSeqEquiv 3 2 z) *ᵥ s₀ +
      pwaOffsetVec A v (modeSeqEquiv 3 2 z)) - l_sh z
  let g_row : Fin (3 ^ 2) → Fin (2 * (2 + 2)) →
      EuclideanSpace ℝ (Fin (2 * 1)) → (Fin (2 * 2) → ℝ) → ℝ :=
    fun z l u η ↦ (C_ocp z *ᵥ u.ofLp + D_ocp z *ᵥ η + b_ocp z) l
  let g_ocp : Fin (3 ^ 2) → EuclideanSpace ℝ (Fin (2 * 1)) →
      PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ) → ℝ :=
    fun z u η ↦ maxConstraint (g_row z) u η.ofLp
  let L_g : Fin (3 ^ 2) → EuclideanSpace ℝ (Fin (2 * 1)) → ℝ :=
    fun z _ ↦ Matrix.l1OpNorm (D_ocp z)
  let N : ℕ := Nat.ceil (((2 : ℝ) * Real.log 2 + Real.log (1 / (1 / 10000 : ℝ))) /
    (2 * (1 / 20 : ℝ) ^ 2)) + 1
  have hsample : HasSampleComplexity N 2 (1 / 20) (1 / 10000) :=
    HasSampleComplexity.of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hrep_and_rel : ∀ θs : Fin N → PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ),
      (∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ D) ∧
      IsRelaxationBound 𝒳 Dcell g_ocp (sampleCellMean Dcell θs defaultRep)
        (lipschitzRelaxationBound Dcell L_g) := by
    intro θs
    refine ⟨fun j ↦ hpart.cell_subset j (sampleCellMean_mem θs (hcell_convex j) (hdef_mem j)),
      isRelaxationBound_lipschitzRelaxationBound hpart.cell_nonempty
        (fun j ↦ hD_bdd.subset (hpart.cell_subset j)) (fun z _ _ ↦ Matrix.l1OpNorm_nonneg _)
        fun j z u _ η hη ↦ ?_⟩
    have hdiff_row : ∀ l ∈ (Finset.univ : Finset (Fin (2 * (2 + 2)))),
        |g_row z l u (sampleCellMean Dcell θs defaultRep j).ofLp - g_row z l u η.ofLp| ≤
          Matrix.l1OpNorm (D_ocp z) * dist (sampleCellMean Dcell θs defaultRep j) η := fun l _ ↦ by
      have hlin : g_row z l u (sampleCellMean Dcell θs defaultRep j).ofLp - g_row z l u η.ofLp =
          (D_ocp z *ᵥ (sampleCellMean Dcell θs defaultRep j - η).ofLp) l := by
        simp only [g_row, Pi.add_apply]
        have hm : (D_ocp z *ᵥ (sampleCellMean Dcell θs defaultRep j - η).ofLp) l =
            (D_ocp z *ᵥ (sampleCellMean Dcell θs defaultRep j).ofLp) l -
            (D_ocp z *ᵥ η.ofLp) l := by
          rw [show (sampleCellMean Dcell θs defaultRep j - η).ofLp =
            (sampleCellMean Dcell θs defaultRep j).ofLp - η.ofLp from rfl,
            Matrix.mulVec_sub, Pi.sub_apply]
        linarith
      rw [hlin, dist_eq_norm, l1VecNorm_piLp_eq]
      exact (l1_coord_abs_le_l1VecNorm _ l).trans (l1VecNorm_mulVec_le _ _)
    exact (le_abs_self _).trans
      (abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ hdiff_row)
  have hsafe_nontrivial : ∃ s : Fin 3 → ℝ, ¬ (H_s *ᵥ s ≤ d_s) := by
    refine ⟨![0, 0, 1], fun h ↦ ?_⟩
    have h0 : (H_s *ᵥ ![0, 0, 1]) 0 ≤ d_s 0 := h 0
    have hH0 : H_s 0 0 = 0 := by simp only [H_s, Matrix.of_apply, h20, ↓reduceIte]
    have hH1 : H_s 0 1 = 0 := by simp only [H_s, Matrix.of_apply, h21, ↓reduceIte]
    have hH2 : H_s 0 2 = 1 := by simp [H_s]
    have hs2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := by
      rw [← Fin.succ_one_eq_two, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hd0 : d_s 0 = 7 / 10 := rfl
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hH0, hH1, hH2, hs2, hd0, zero_mul,
      zero_mul] at h0
    norm_num at h0
  have hocp_pt_iff : ∀ (u : EuclideanSpace ℝ (Fin (2 * 1)))
      (η : PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)),
      minConstraint g_ocp u η ≤ 0 ↔ ∀ k : Fin 2,
        H_s *ᵥ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ ≤ d_s := by
    intro u η
    simp only [g_ocp, minConstraint_le_zero_iff, maxConstraint_le_zero_iff]
    rw [(modeSeqEquiv 3 2).exists_congr_left]
    have hmem_safe := pwaSysRollout_mem_iff_exists_modeSeq hpwa_dyn {s | H_s *ᵥ s ≤ d_s} s₀
      (unstackVec u.ofLp) (unstackVec η.ofLp)
    simp only [mem_stateOnlyRegions_iff, Set.mem_ofPred_eq] at hmem_safe
    rw [hmem_safe]
    refine exists_congr fun h ↦ ?_
    let z := (modeSeqEquiv 3 2).symm h
    have hz : modeSeqEquiv 3 2 z = h := (modeSeqEquiv 3 2).apply_symm_apply h
    have hlin : C_ocp z *ᵥ u.ofLp + D_ocp z *ᵥ η.ofLp + b_ocp z =
        pwaStackedStateConstraintMat E_reg H_s h *ᵥ
          stackVec (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η.ofLp)) -
          pwaStackedStateConstraintRhs e_reg d_s h := by
      dsimp only [C_ocp, D_ocp, b_ocp, L_sh, l_sh]
      rw [hz, stackVec_pwaModeRollout_eq, stackVec_unstackVec, stackVec_unstackVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
    change (∀ l, (C_ocp z *ᵥ u.ofLp + D_ocp z *ᵥ η.ofLp + b_ocp z) l ≤ 0) ↔ _
    rw [hlin]
    change (pwaStackedStateConstraintMat E_reg H_s h *ᵥ
        stackVec (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η.ofLp)) -
        pwaStackedStateConstraintRhs e_reg d_s h ≤ 0) ↔ _
    rw [sub_nonpos, stackedStateConstraint_le_iff]
  have hocp_equiv : ∀ (u : EuclideanSpace ℝ (Fin (2 * 1))) (ε : ℝ),
      u ∈ chanceFeasibleSet P 𝒳 (minConstraint g_ocp) ε ↔
        u ∈ 𝒳 ∧ 1 - ε ≤ P_raw.real {η | ∀ k : Fin 2,
          H_s *ᵥ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η) k.succ ≤ d_s} := by
    intro u ε
    have hmem_raw := mem_pwaOcpChanceFeasible_iff P_raw 𝒳 A B C v E_reg e_reg H_s d_s
      hpwa_dyn s₀ ε u
    dsimp only at hmem_raw
    rw [← hmem_raw, mem_chanceFeasibleSet_iff, mem_chanceFeasibleSet_iff]
    refine and_congr_right fun _ ↦ ?_
    have hpre : {η : PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ) | minConstraint g_ocp u η ≤ 0} =
        WithLp.toLp 1 '' {η : Fin (2 * 2) → ℝ |
          minConstraint (fun z ↦ maxConstraint (g_row z)) u η ≤ 0} := by
      ext η; simp [g_ocp, minConstraint_def, maxConstraint_def, himg_pre]
    have hmeas_raw : MeasurableSet {η : Fin (2 * 2) → ℝ |
        minConstraint (fun z ↦ maxConstraint (g_row z)) u η ≤ 0} := by
      refine measurableSet_le ?_ measurable_const
      refine measurable_minConstraint fun z ↦ measurable_maxConstraint fun l ↦ ?_
      simp only [g_row, Pi.add_apply]
      exact Continuous.measurable ((continuous_const.add
        (continuous_mulVec_apply (D_ocp z) (fun p ↦ continuous_apply p) l)).add continuous_const)
    rw [hpre, Measure.real, hP_map_img hmeas_raw]
    rfl
  let u_rob : EuclideanSpace ℝ (Fin (2 * 1)) :=
    WithLp.toLp 2 (stackVec ![fun _ ↦ (-1 / 2 : ℝ), fun _ ↦ (0 : ℝ)])
  have hu_rob_X : u_rob ∈ 𝒳 := fun p ↦ by
    have h0 : (0 : Fin (2 * 1)) = finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) := by decide
    have h1 : (1 : Fin (2 * 1)) = finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) := by decide
    fin_cases p
    · change |stackVec ![fun _ ↦ (-1 / 2 : ℝ), fun _ ↦ (0 : ℝ)] 0| ≤ 7 / 10
      rw [h0, stackVec_finProdFinEquiv]
      norm_num
    · change |stackVec ![fun _ ↦ (-1 / 2 : ℝ), fun _ ↦ (0 : ℝ)] 1| ≤ 7 / 10
      rw [h1, stackVec_finProdFinEquiv]
      norm_num
  have hrob : ∃ u₀ ∈ 𝒳, ∀ j : Fin 2, IsCellRobustSatisfied Dcell g_ocp u₀ j := by
    let h₀ : Fin 2 → Fin 3 := fun _ ↦ 2
    let z₀ : Fin (3 ^ 2) := (modeSeqEquiv 3 2).symm h₀
    refine ⟨u_rob, hu_rob_X, fun j ↦ ⟨z₀, fun η hη ↦ ?_⟩⟩
    have hη_box : η.ofLp ∈ Set.boxSet (-ρ_bar) ρ_bar := by
      have hD := hpart.cell_subset j hη
      dsimp only [D] at hD
      rwa [himg_pre D_raw] at hD
    have hη_bd := Set.mem_boxSet_iff.mp hη_box
    have hz₀ : modeSeqEquiv 3 2 z₀ = h₀ := (modeSeqEquiv 3 2).apply_symm_apply h₀
    have hu0 : unstackVec u_rob.ofLp 0 0 = -1 / 2 := by
      rw [unstackVec_def]
      change stackVec ![fun _ ↦ (-1 / 2 : ℝ), fun _ ↦ (0 : ℝ)]
        (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) = -1 / 2
      rw [stackVec_finProdFinEquiv]
      norm_num
    have hu1 : unstackVec u_rob.ofLp 1 0 = 0 := by
      rw [unstackVec_def]
      change stackVec ![fun _ ↦ (-1 / 2 : ℝ), fun _ ↦ (0 : ℝ)]
        (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) = 0
      rw [stackVec_finProdFinEquiv]
      norm_num
    have hroll_0 : pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 0 =
        s₀ := rfl
    have hroll_1 : pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 1 =
        pwaModeStep A B C v 2 s₀ (unstackVec u_rob.ofLp 0) (unstackVec η.ofLp 0) := rfl
    have hroll_2 : pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 2 =
        pwaModeStep A B C v 2
          (pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 1)
          (unstackVec u_rob.ofLp 1) (unstackVec η.ofLp 1) := rfl
    have hs1_0 : pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 1 0 =
        81 / 20 := by
      rw [hroll_1, pwaModeStep_def]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp [A, B, C, v, s₀]
      norm_num
    have hs1_2 : pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 1 2 =
        η.ofLp (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) := by
      rw [hroll_1, pwaModeStep_def]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_one, Fin.sum_univ_two, hu0]
      simp [A, B, C, v, s₀, unstackVec_def]
      norm_num
    have hs2_2 : pwaModeRollout A B C v h₀ s₀ (unstackVec u_rob.ofLp) (unstackVec η.ofLp) 2 2 =
        (1 / 2 : ℝ) * η.ofLp (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
          η.ofLp (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) := by
      rw [hroll_2, pwaModeStep_def]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_one, Fin.sum_univ_two, hs1_2, hu1]
      simp [A, B, C, v, unstackVec_def]
    have hlin : C_ocp z₀ *ᵥ u_rob.ofLp + D_ocp z₀ *ᵥ η.ofLp + b_ocp z₀ =
        L_sh z₀ *ᵥ stackVec (pwaModeRollout A B C v h₀ s₀
          (unstackVec u_rob.ofLp) (unstackVec η.ofLp)) - l_sh z₀ := by
      dsimp only [C_ocp, D_ocp, b_ocp]
      rw [stackVec_pwaModeRollout_eq, hz₀, stackVec_unstackVec, stackVec_unstackVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
      ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
    dsimp only [g_ocp]
    rw [maxConstraint_le_zero_iff]
    intro r_idx
    have hr := congrFun hlin r_idx
    simp only [g_row] at ⊢
    rw [hr, Pi.sub_apply, sub_nonpos]
    set kp := finProdFinEquiv.symm r_idx
    have h01_bd : |η.ofLp (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))| ≤ 9 / 100 := by
      have h := hη_bd (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
      have hidx : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := by decide
      have hval : ρ_bar (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) = 9 / 100 := by
        rw [hidx]; simp [ρ_bar]
      dsimp only [Pi.neg_apply] at h
      rw [hval] at h
      exact abs_le.mpr h
    have h11_bd : |η.ofLp (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))| ≤ 9 / 50 := by
      have h := hη_bd (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))
      have hidx : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := by decide
      have hval : ρ_bar (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) = 9 / 50 := by
        rw [hidx]; simp [ρ_bar]
      dsimp only [Pi.neg_apply] at h
      rw [hval] at h
      exact abs_le.mpr h
    have hr_eq : finProdFinEquiv (kp.1, kp.2) = r_idx := finProdFinEquiv.apply_symm_apply r_idx
    have hs_eq : finSumFinEquiv (finSumFinEquiv.symm kp.2) = kp.2 :=
      finSumFinEquiv.apply_symm_apply kp.2
    have h2_fin : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> decide
    dsimp only [L_sh, l_sh]
    rw [hz₀, ← hr_eq]
    cases hsum : finSumFinEquiv.symm kp.2 with
    | inl ir =>
      have hs : finSumFinEquiv (Sum.inl ir) = kp.2 := hsum ▸ hs_eq
      rw [← hs, pwaStackedStateConstraintMat_mulVec_inl, pwaStackedStateConstraintRhs_inl]
      rcases h2_fin kp.1 with hk | hk <;> rcases h2_fin ir with hi | hi <;> rw [hk, hi]
      · rw [Fin.castSucc_zero, hroll_0]
        simp only [h₀, E_reg, e_reg, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, h20, h21, one_ne_zero, ↓reduceIte, s₀, Matrix.cons_val_zero]
        norm_num
      · rw [Fin.castSucc_zero, hroll_0]
        simp only [h₀, E_reg, e_reg, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, h20, h21, one_ne_zero, ↓reduceIte]
        norm_num
      · rw [Fin.castSucc_one]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hs1_0]
        simp only [h₀, E_reg, e_reg, Matrix.of_apply, h20, h21, one_ne_zero, ↓reduceIte]
        norm_num
      · rw [Fin.castSucc_one]
        simp only [h₀, E_reg, e_reg, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, h20, h21, one_ne_zero, ↓reduceIte]
        norm_num
    | inr ic =>
      have hs : finSumFinEquiv (Sum.inr ic) = kp.2 := hsum ▸ hs_eq
      rw [← hs, pwaStackedStateConstraintMat_mulVec_inr, pwaStackedStateConstraintRhs_inr]
      have h1_abs := abs_le.mp h01_bd
      have h2_abs := abs_le.mp h11_bd
      rcases h2_fin kp.1 with hk | hk <;> rcases h2_fin ic with hi | hi <;> rw [hk, hi] <;>
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, H_s, d_s, Matrix.of_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, h20, h21, one_ne_zero, ↓reduceIte,
          hs1_2, hs2_2] <;> linarith
  have hfeas_prob := probabilistic_feasibility P 𝒳 hpart g_ocp (3 / 20)
    (δ := 1 / 20) (β := 1 / 10000) (by norm_num) (by norm_num) (by norm_num) hsample
  have hperf_prob := probabilistic_optimal_value_bounds_of_robust_feasible P 𝒳 hpart
    ⟨0, hX_0⟩ hX_bdd hD_bdd hJlip hJmeas g_ocp (fun θs ↦ sampleCellMean Dcell θs defaultRep)
    (fun θs j ↦ (hrep_and_rel θs).1 j) (fun _ ↦ lipschitzRelaxationBound Dcell L_g)
    (fun θs ↦ (hrep_and_rel θs).2) hrob (ε := 3 / 20) (δ := 1 / 20) (β := 1 / 10000) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsample (by norm_num) hdiam_X
  obtain ⟨u₀, hu₀, hu₀_rob⟩ := id hrob
  have hchance_ne : (chanceFeasibleSet P 𝒳 (minConstraint g_ocp) (3 / 20)).Nonempty := by
    refine ⟨u₀, hu₀, ?_⟩
    have hD_sub : D ⊆ {η | minConstraint g_ocp u₀ η ≤ 0} := fun η hη ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hpart.iUnion_cells.symm ▸ hη)
      obtain ⟨z, hz⟩ := hu₀_rob j
      exact (minConstraint_le g_ocp z u₀ η).trans (hz η hj)
    linarith [hpart.measureReal_overapprox, measureReal_mono (μ := P) hD_sub]
  let μN := Measure.pi (fun _ : Fin N ↦ P)
  let E_sum : Set (Fin N → PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)) :=
    {θs | ∑ j : Fin 2, empiricalCellProb Dcell θs j = 1}
  have hE_null : μN E_sumᶜ = 0 := ae_iff.mp (hpart.ae_sum_empiricalCellProb (Nat.succ_pos _))
  have hu₀_PP_of_sum : ∀ {θs : Fin N → PiLp 1 (fun _ : Fin (2 * 2) ↦ ℝ)},
      θs ∈ E_sum →
      u₀ ∈ partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp (3 / 20 - 1 / 20) := by
    intro θs hsum
    refine ⟨hu₀, ?_⟩
    have heq : (∑ j : Fin 2, {j | IsCellRobustSatisfied Dcell g_ocp u₀ j}.indicator
          (empiricalCellProb Dcell θs) j) =
        ∑ j : Fin 2, empiricalCellProb Dcell θs j :=
      Finset.sum_congr rfl fun j _ ↦ Set.indicator_of_mem (hu₀_rob j) _
    rw [heq, hsum]
    norm_num
  have hfeas_prob' : 1 - (1 / 10000 : ℝ) ≤ μN.real
      {θs |
        (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp
          (3 / 20 - 1 / 20)).Nonempty ∧
        partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp (3 / 20 - 1 / 20) ⊆
          chanceFeasibleSet P 𝒳 (minConstraint g_ocp) (3 / 20)} := by
    refine hfeas_prob.trans (measureReal_le_of_subset_union_null μN hE_null fun θs hθs ↦ ?_)
    by_cases hsum : θs ∈ E_sum
    · exact Or.inl ⟨⟨u₀, hu₀_PP_of_sum hsum⟩, hθs⟩
    · exact Or.inr hsum
  let L_u := pwaLipschitzU (N_pred := 2) Q R A B
  let L_η := pwaLipschitzEta (N_pred := 2) Q A C
  let J := pwaHorizonCost (N_pred := 2) Q R f s₀
  let r : ℝ := 1 / 2
  have hperf_prob' : 1 - 3 * (1 / 10000 : ℝ) ≤ μN.real
      {θs |
        (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g_ocp
          (3 / 20 - 1 / 20)).Nonempty ∧
        (relaxedFeasibleSet 𝒳 (sampleCellMean Dcell θs defaultRep)
          (empiricalCellProb Dcell θs) g_ocp (lipschitzRelaxationBound Dcell L_g)
          (3 / 20 + 1 / 20)).Nonempty ∧
        relaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (sampleCellMean Dcell θs defaultRep) J g_ocp
            (lipschitzRelaxationBound Dcell L_g) (3 / 20 + 1 / 20) -
          totalPerformanceError Dcell L_u L_η (Metric.diam D) (2 * 1) (1 / 10000) (Metric.diam 𝒳)
            r (sampleCellMean Dcell θs defaultRep) θs ≤
          chanceOptVal P 𝒳 J (minConstraint g_ocp) (3 / 20) ∧
        chanceOptVal P 𝒳 J (minConstraint g_ocp) (3 / 20) ≤
          partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs)
              (sampleCellMean Dcell θs defaultRep) J g_ocp (3 / 20 - 1 / 20) +
            totalPerformanceError Dcell L_u L_η (Metric.diam D) (2 * 1) (1 / 10000)
              (Metric.diam 𝒳) r (sampleCellMean Dcell θs defaultRep) θs} := by
    refine hperf_prob.trans (measureReal_le_of_subset_union_null μN hE_null fun θs hθs ↦ ?_)
    by_cases hsum : θs ∈ E_sum
    · have hu₀_PP := hu₀_PP_of_sum hsum
      have hu₀_RP := relaxedFeasibleSet_mono 𝒳 (sampleCellMean Dcell θs defaultRep)
        (empiricalCellProb Dcell θs) g_ocp (lipschitzRelaxationBound Dcell L_g)
        (ε₂ := 3 / 20 + 1 / 20) (by norm_num)
        (partitionFeasibleSet_subset_relaxedFeasibleSet 𝒳 hpart.cell_nonempty
          (empiricalCellProb_nonneg Dcell θs) (sampleCellMean Dcell θs defaultRep) g_ocp
          (lipschitzRelaxationBound Dcell L_g) (hrep_and_rel θs).2 (3 / 20 - 1 / 20) hu₀_PP)
      exact Or.inl ⟨⟨u₀, hu₀_PP⟩, ⟨u₀, hu₀_RP⟩, hθs.1, hθs.2⟩
    · exact Or.inr hsum
  exact ⟨N, P_raw, hP_raw_prob, P, hP_prob, 𝒳, D, Dcell, defaultRep, A, B, C, v, E_reg, e_reg,
    H_s, d_s, Q, R, s₀, f, g_ocp, L_g, hpwa_dyn, hcont_f, hpoly, hsafe_nontrivial, hpart, hX_comp,
    hD_bdd, hJlip, hJmeas, hsample, by norm_num, hdiam_X, hrep_and_rel, hocp_pt_iff, hocp_equiv,
    hrob, hchance_ne, hfeas_prob', hperf_prob'⟩

end ContinuousPwaWitness

end Papers.arxiv_2505_20927
