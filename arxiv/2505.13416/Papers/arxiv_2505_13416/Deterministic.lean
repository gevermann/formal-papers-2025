module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_13416.AuxiliaryLemmas
public import Papers.arxiv_2505_13416.Examples

/-!
# Deterministic Gluon Convergence, Remark 4 Analysis, and PŁ Rates

Formalization of all deterministic convergence results of `Gluon` (`arXiv:2505.13416v1`):

1. **Per-step descent & telescoping** (`eq:aousghr`, `eq:telescoping`, lines 739–750):
   `detGluon_step_descent`, `detGluon_telescoping`.
2. **General nonconvex convergence** (`theorem:1`, `theorem:1_full`, lines 295–307, 670–696):
   `detGluon_convergence_full_part1`, `detGluon_convergence_full_part1_pos`,
   `detGluon_convergence_full_part2`, `detGluon_convergence`,
   `detGluon_convergence_full_part2_pos`, `detGluonIter_convergence`.
3. **Remark 4 (`rem:det`, lines 698–709) + Errata 2 counterexample and sharp repairs**:
   `inv_harmonicMeanInv_le_sup'`, `remDet_chebyshev_counterexample`,
   `remDet_le_sum_of_antitone_ratio`, `sum_le_remDet_of_opposite_order`.
4. **Layer-wise PŁ convergence** (`theorem:1-pl`, lines 831–903):
   `detGluon_pl_convergence_part1`, `detGluon_pl_convergence_part2`.
5. **Intended-domain joint non-vacuity witness**:
   `UnScionWitnessSpace`, `unScionWitnessObj`, `unScionWitnessX0`, `unScionWitness_joint`.

## Main declarations

* `Papers.arxiv_2505_13416.detGluon_step_descent`,
  `Papers.arxiv_2505_13416.detGluon_telescoping`
* `Papers.arxiv_2505_13416.detGluon_convergence_full_part1`,
  `Papers.arxiv_2505_13416.detGluon_convergence_full_part2`,
  `Papers.arxiv_2505_13416.detGluon_convergence`,
  `Papers.arxiv_2505_13416.detGluonIter_convergence`
* `Papers.arxiv_2505_13416.inv_harmonicMeanInv_le_sup'`,
  `Papers.arxiv_2505_13416.remDet_chebyshev_counterexample`,
  `Papers.arxiv_2505_13416.remDet_le_sum_of_antitone_ratio`,
  `Papers.arxiv_2505_13416.sum_le_remDet_of_opposite_order`
* `Papers.arxiv_2505_13416.detGluon_pl_convergence_part1`,
  `Papers.arxiv_2505_13416.detGluon_pl_convergence_part2`,
  `Papers.arxiv_2505_13416.unScionWitness_joint`

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`): lines 295–307 (Theorem 1), lines 670–696 (Theorem 3),
  lines 698–814
  (Remark 4 and proofs), and lines 831–903 (Theorem 5).

## Formalization Notes

* **Remark 4 (`\label{rem:det}`, lines 698–707 of `arXiv:2505.13416v1`)**:
  Opposite ordering of `L0` and `L1` puts `L0` and `(L1)⁻¹` (and `L0 / L1` and `(L1)⁻¹`) in the
  same order, reversing both Chebyshev steps. We formalize `remDet_chebyshev_counterexample` on
  `Fin 2` (`L0 = ![2, 1], L1 = ![1, 2]` and its reverse) and both sharp repairs
  `remDet_le_sum_of_antitone_ratio` and `sum_le_remDet_of_opposite_order`.
-/

public section

namespace Papers.arxiv_2505_13416

open Optimization Set
open scoped InnerProductSpace Matrix

/-! ### 1. Per-Step Descent (`eq:aousghr`) and Telescoping (`eq:telescoping`) -/

section StepDescent

variable {ι : Type*} [Fintype ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, FiniteDimensional ℝ (S i)]

private lemma dualNorm_eq_zero_of_add_mul_eq_zero {N : ∀ i, Seminorm ℝ (S i)}
    (hN : ∀ i, (N i).IsDefinite) {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    (Z : PiLp 2 S) (i : ι) (hden : L0 i + L1 i * dualNorm (N i) (layerGrad f Z i) = 0) :
    dualNorm (N i) (layerGrad f Z i) = 0 := by
  have hg := dualNorm_nonneg (N i) (hN i) (layerGrad f Z i)
  have hL0 := hsmooth.L0_nonneg i; have hL1 := hsmooth.L1_nonneg i
  have hL0_zero : L0 i = 0 := by nlinarith
  rcases mul_eq_zero.mp (by linarith : L1 i * dualNorm (N i) (layerGrad f Z i) = 0) with
    hL1_zero | hg0
  · rw [layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd hL0_zero hL1_zero Z,
      dualNorm_zero]
  · exact hg0

private lemma detGluon_step_quad_bound {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S} (hX : IsDetGluonTrajectory N f t X) (k : ℕ) :
    f (X (k + 1)) ≤ f (X k) + ∑ i : ι,
      (-(t k i) * dualNorm (N i) (layerGrad f (X k) i) +
        (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)) / 2 * t k i ^ 2) := by
  have hdesc := apply_le_add_inner_gradient_add_sum hN hsmooth (X k) (X (k + 1))
  rw [inner_gradient_eq_sum_layerGrad, add_assoc, ← Finset.sum_add_distrib] at hdesc
  have htraj := (isDetGluonTrajectory_def N f t X).mp hX
  have hterm : ∑ i : ι, (⟪layerGrad f (X k) i, (X (k + 1) - X k) i⟫_ℝ +
      (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)) / 2 *
        N i (X k i - X (k + 1) i) ^ 2) ≤
      ∑ i : ι, (-(t k i) * dualNorm (N i) (layerGrad f (X k) i) +
        (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)) / 2 * t k i ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases htraj k i with ⟨htnn, hlmo⟩
    have hinner : ⟪layerGrad f (X k) i, (X (k + 1) - X k) i⟫_ℝ =
        -(t k i) * dualNorm (N i) (layerGrad f (X k) i) := by
      rw [PiLp.sub_apply]; exact inner_sub_eq_neg_mul_dualNorm (hN i) htnn hlmo
    have hnorm : N i (X k i - X (k + 1) i) ≤ t k i := by
      rw [← neg_sub (X (k + 1) i) (X k i), map_neg_eq_map]; exact mem_seminormBall_iff.mp hlmo.mem
    have hcoeff : 0 ≤ (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)) / 2 := by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f (X k) i); positivity
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg (N i) _) hnorm 2) hcoeff]
  linarith

/-- **Per-step descent inequality** (`arXiv:2505.13416v1`, eq. `eq:aousghr`, line 739). -/
theorem detGluon_step_descent {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S}
    (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) (k : ℕ) :
    f (X (k + 1)) ≤ f (X k) - ∑ i : ι,
      dualNorm (N i) (layerGrad f (X k) i) ^ 2 /
        (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i))) := by
  have hquad := detGluon_step_quad_bound hN hsmooth hX k
  have hrew : ∑ i : ι,
      (-(t k i) * dualNorm (N i) (layerGrad f (X k) i) +
        (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)) / 2 * t k i ^ 2) =
      -(∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) ^ 2 /
        (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set g := dualNorm (N i) (layerGrad f (X k) i); set A := L0 i + L1 i * g
    have hti : t k i = g / A := by rw [ht k i, detAdaptiveStepsize_def]
    by_cases hA : A = 0
    · have hg0 : g = 0 := dualNorm_eq_zero_of_add_mul_eq_zero hN hsmooth hbdd (X k) i hA
      rw [hti, hA, hg0]; norm_num
    · rw [hti]; field_simp; ring
  linarith

/-- **Telescoping descent sum** (`arXiv:2505.13416v1`, eq. `eq:telescoping`, lines 744–750). -/
theorem detGluon_telescoping {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S}
    (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ i : ι,
      dualNorm (N i) (layerGrad f (X k) i) ^ 2 /
        (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i))) ≤
      initSuboptimality f (X 0) := by
  calc ∑ k ∈ Finset.range K, ∑ i : ι,
        dualNorm (N i) (layerGrad f (X k) i) ^ 2 /
          (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i)))
      ≤ ∑ k ∈ Finset.range K, (f (X k) - f (X (k + 1))) := Finset.sum_le_sum fun k _ ↦ by
          linarith [detGluon_step_descent hN hsmooth hbdd hX ht k]
    _ = f (X 0) - f (X K) := Finset.sum_range_sub' (fun k ↦ f (X k)) K
    _ ≤ initSuboptimality f (X 0) := sub_le_initSuboptimality hbdd (X 0) (X K)

end StepDescent

/-! ### 2. Convergence Theorems (`theorem:1_full` and `theorem:1`) -/

section NonconvexConvergence

private noncomputable def smoothPhi (A B s : ℝ) : ℝ :=
  s ^ 2 / (2 * (A + B * s))

private lemma eq_zero_of_add_nonneg_le_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 0) : a = 0 ∧ b = 0 :=
  ⟨le_antisymm (by linarith) ha, le_antisymm (by linarith) hb⟩

private lemma add_mul_pos_of_ne_zero {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s)
    (hne : ¬ (a = 0 ∧ b = 0)) : 0 < a + b * s := by
  rcases lt_or_eq_of_le ha with h1 | h1
  · exact add_pos_of_pos_of_nonneg h1 (mul_nonneg hb hs.le)
  · exact add_pos_of_nonneg_of_pos ha
      (mul_pos (lt_of_le_of_ne hb fun heq ↦ hne ⟨h1.symm, heq.symm⟩) hs)

private lemma hmInv_pos {ι : Type*} [Fintype ι] [Nonempty ι] {L1 : ι → ℝ} (hL1 : ∀ i, 0 < L1 i) :
    0 < (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹ :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hL1 j)) Finset.univ_nonempty)

private lemma smoothPhi_strictMono {A B s₁ s₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs1 : 0 < s₁) (hs : s₁ < s₂) (hden1 : 0 < A + B * s₁) :
    smoothPhi A B s₁ < smoothPhi A B s₂ := by
  have hs2 : 0 < s₂ := hs1.trans hs
  have hden2 : 0 < A + B * s₂ :=
    lt_of_lt_of_le hden1 (add_le_add_right (mul_le_mul_of_nonneg_left hs.le hB) A)
  dsimp [smoothPhi]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hAB : 0 < A ∨ 0 < B := by
    by_contra hnot; push Not at hnot
    rw [le_antisymm hnot.1 hA, le_antisymm hnot.2 hB, zero_mul, add_zero] at hden1
    exact hden1.false
  have hlin : 0 < A * (s₂ + s₁) + B * s₁ * s₂ := by
    rcases hAB with hAp | hBp
    · exact add_pos_of_pos_of_nonneg (mul_pos hAp (by linarith)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  nlinarith [sub_pos.mpr hs]

private lemma detGluon_contradiction_of_smoothPhi {A B s0 Δ0 : ℝ} {K : ℕ}
    {step G : ℕ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs0 : 0 < s0) (hden : 0 < A + B * s0)
    (hK : 1 ≤ K) (hG : ∀ k < K, s0 < G k) (hstep : ∀ k, smoothPhi A B (G k) ≤ step k)
    (htel : ∑ k ∈ Finset.range K, step k ≤ Δ0) (hceil : Δ0 / smoothPhi A B s0 ≤ K) : False := by
  have hphi_pos : 0 < smoothPhi A B s0 := by dsimp [smoothPhi]; positivity
  have hlt_k : ∀ k ∈ Finset.range K, smoothPhi A B s0 < step k := fun k hk ↦
    (smoothPhi_strictMono hA hB hs0 (hG k (Finset.mem_range.mp hk)) hden).trans_le (hstep k)
  have hsum_lt := (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hK⟩ hlt_k).trans_le htel
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
  linarith [(lt_div_iff₀ hphi_pos).mpr hsum_lt]

private lemma dualNorm_eq_zero_of_L0_sum_L1_max_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL0 : ∑ i : ι, L0 i = 0)
    (hL1 : Finset.univ.sup' Finset.univ_nonempty L1 = 0) (X : PiLp 2 S) (i : ι) :
    dualNorm (N i) (layerGrad f X i) = 0 := by
  have hL0i := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hsmooth.L0_nonneg k).mp
    hL0 i (Finset.mem_univ i)
  have hL1i := le_antisymm ((Finset.le_sup' L1 (Finset.mem_univ i)).trans_eq hL1)
    (hsmooth.L1_nonneg i)
  rw [layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd hL0i hL1i X, dualNorm_zero]

private lemma dualNorm_eq_zero_of_initSuboptimality_eq_zero {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S}
    (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i)
    (hΔ : initSuboptimality f (X 0) = 0) (i : ι) :
    dualNorm (N i) (layerGrad f (X 0) i) = 0 := by
  have htel := detGluon_telescoping hN hsmooth hbdd hX ht 1
  rw [Finset.sum_range_one, hΔ] at htel
  have hnn : ∀ j : ι, 0 ≤ dualNorm (N j) (layerGrad f (X 0) j) ^ 2 /
      (2 * (L0 j + L1 j * dualNorm (N j) (layerGrad f (X 0) j))) := fun j ↦ by
    have := hsmooth.L0_nonneg j; have := hsmooth.L1_nonneg j
    have := dualNorm_nonneg (N j) (hN j) (layerGrad f (X 0) j); positivity
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
    (le_antisymm htel (Finset.sum_nonneg fun j _ ↦ hnn j)) i (Finset.mem_univ i)
  have := dualNorm_nonneg (N i) (hN i) (layerGrad f (X 0) i)
  have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
  by_cases hden : L0 i + L1 i * dualNorm (N i) (layerGrad f (X 0) i) = 0
  · exact dualNorm_eq_zero_of_add_mul_eq_zero hN hsmooth hbdd (X 0) i hden
  · have hden_pos : 0 < 2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X 0) i)) :=
      mul_pos two_pos (lt_of_le_of_ne (by positivity) (Ne.symm hden))
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hzero).resolve_right hden_pos.ne')

private lemma smoothPhi_sum_le_step_part1 {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (Z : PiLp 2 S) :
    let L1_max := Finset.univ.sup' Finset.univ_nonempty L1
    smoothPhi (∑ i : ι, L0 i) L1_max (∑ i : ι, dualNorm (N i) (layerGrad f Z i)) ≤
      ∑ i : ι, dualNorm (N i) (layerGrad f Z i) ^ 2 /
        (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f Z i))) := by
  classical
  intro L1_max
  let g : ι → ℝ := fun i ↦ dualNorm (N i) (layerGrad f Z i)
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ dualNorm_nonneg (N i) (hN i) _
  have hL1_le : ∀ i, L1 i ≤ L1_max := fun i ↦ Finset.le_sup' L1 (Finset.mem_univ i)
  have hupper : ∑ i : ι, g i ^ 2 / (2 * (L0 i + L1_max * g i)) ≤
      ∑ i : ι, g i ^ 2 / (2 * (L0 i + L1 i * g i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hL0 := hsmooth.L0_nonneg i; have hL1 := hsmooth.L1_nonneg i; have hgi := hg_nn i
    by_cases hden : L0 i + L1 i * g i = 0
    · have hg0 : g i = 0 := dualNorm_eq_zero_of_add_mul_eq_zero hN hsmooth hbdd Z i hden
      simp [hg0]
    · exact div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos two_pos (lt_of_le_of_ne (by positivity) (Ne.symm hden)))
        (by linarith [mul_le_mul_of_nonneg_right (hL1_le i) hgi])
  let act : Finset ι := Finset.univ.filter (fun i ↦ 0 < L0 i + L1_max * g i)
  have hzero_out : ∀ i ∉ act, g i = 0 := fun i hi ↦ by
    have hnot : ¬ (0 < L0 i + L1_max * g i) := by
      simpa [act, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hL0 := hsmooth.L0_nonneg i; have hL1 := hsmooth.L1_nonneg i; have hgi := hg_nn i
    exact dualNorm_eq_zero_of_add_mul_eq_zero hN hsmooth hbdd Z i
      (by linarith [mul_le_mul_of_nonneg_right (hL1_le i) hgi, mul_nonneg hL1 hgi])
  by_cases hact : act.Nonempty
  · have : Nonempty {i : ι // i ∈ act} := ⟨⟨hact.choose, hact.choose_spec⟩⟩
    have hcs := sq_sum_mul_div_sum_mul_sq_le
      (x := fun _ : {i : ι // i ∈ act} ↦ (1 : ℝ)) (y := fun i : {i : ι // i ∈ act} ↦ g i.1)
      (z := fun i : {i : ι // i ∈ act} ↦ 2 * (L0 i.1 + L1_max * g i.1))
      ⟨Classical.arbitrary _, one_ne_zero⟩ fun i ↦ mul_pos two_pos (Finset.mem_filter.mp i.2).2
    have hsum_g : ∑ i : {i : ι // i ∈ act}, g i.1 = ∑ i : ι, g i := by
      rw [Finset.sum_coe_sort act g, Finset.sum_subset (Finset.subset_univ act)]
      exact fun i _ hi ↦ hzero_out i hi
    have hsum_L0_le : ∑ i : {i : ι // i ∈ act}, L0 i.1 ≤ ∑ i : ι, L0 i := by
      rw [Finset.sum_coe_sort act L0]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ act)
        fun i _ _ ↦ hsmooth.L0_nonneg i
    have hsum_rhs : ∑ i : {i : ι // i ∈ act}, g i.1 ^ 2 / (2 * (L0 i.1 + L1_max * g i.1)) ≤
        ∑ i : ι, g i ^ 2 / (2 * (L0 i + L1_max * g i)) := by
      rw [Finset.sum_coe_sort act (fun i ↦ g i ^ 2 / (2 * (L0 i + L1_max * g i)))]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ act) fun i _ _ ↦ ?_
      have := hsmooth.L0_nonneg i
      have := (hsmooth.L1_nonneg i).trans (hL1_le i); have := hg_nn i; positivity
    have hden_sub : (∑ i : {i : ι // i ∈ act}, (2 * (L0 i.1 + L1_max * g i.1)) * (1 : ℝ) ^ 2) =
        2 * (∑ i : {i : ι // i ∈ act}, L0 i.1 + L1_max * ∑ i : ι, g i) := by
      rw [← hsum_g, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hden_pos : 0 < 2 * (∑ i : {i : ι // i ∈ act}, L0 i.1 + L1_max * ∑ i : ι, g i) := by
      rw [← hden_sub]
      exact Finset.sum_pos (fun i _ ↦ by
        have := (Finset.mem_filter.mp i.2).2; positivity) Finset.univ_nonempty
    have hphi_le : smoothPhi (∑ i : ι, L0 i) L1_max (∑ i : ι, g i) ≤
        (∑ i : {i : ι // i ∈ act}, 1 * g i.1) ^ 2 /
          ∑ i : {i : ι // i ∈ act}, 2 * (L0 i.1 + L1_max * g i.1) * 1 ^ 2 := by
      rw [show ∑ i : {i : ι // i ∈ act}, (1 : ℝ) * g i.1 = ∑ i : ι, g i by
            simpa [one_mul] using hsum_g,
          hden_sub]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos
        (mul_le_mul_of_nonneg_left (add_le_add hsum_L0_le le_rfl) zero_le_two)
    exact hphi_le.trans (hcs.trans (hsum_rhs.trans hupper))
  · rw [Finset.not_nonempty_iff_eq_empty] at hact
    rw [Finset.sum_eq_zero fun i _ ↦ hzero_out i (by simp [hact])]
    dsimp [smoothPhi]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact Finset.sum_nonneg fun i _ ↦ by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i; have := hg_nn i; positivity

private lemma smoothPhi_sum_le_step_part2 {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hL1 : ∀ i, 0 < L1 i) (Z : PiLp 2 S) :
    smoothPhi (∑ i : ι, L0 i / L1 i ^ 2) 1
        (∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f Z i)) ≤
      ∑ i : ι, dualNorm (N i) (layerGrad f Z i) ^ 2 /
        (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f Z i))) := by
  classical
  let g : ι → ℝ := fun i ↦ dualNorm (N i) (layerGrad f Z i)
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ dualNorm_nonneg (N i) (hN i) _
  let act : Finset ι := Finset.univ.filter (fun i ↦ 0 < L0 i + L1 i * g i)
  have hzero_out : ∀ i ∉ act, g i = 0 ∧ L0 i = 0 := fun i hi ↦ by
    have hnot : ¬ (0 < L0 i + L1 i * g i) := by
      simpa [act, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    have hL0 := hsmooth.L0_nonneg i; have hL1i := hL1 i
    have hL0_zero : L0 i = 0 := by nlinarith [mul_nonneg hL1i.le (hg_nn i)]
    exact ⟨(mul_eq_zero.mp (by linarith [mul_nonneg hL1i.le (hg_nn i)])).resolve_left hL1i.ne',
      hL0_zero⟩
  by_cases hgrad : ∀ i : ι, layerGrad f Z i = 0
  · have hsum_zero : ∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f Z i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hgrad i, dualNorm_zero, mul_zero]
    rw [hsum_zero]; dsimp [smoothPhi]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact Finset.sum_nonneg fun i _ ↦ by
      have := hsmooth.L0_nonneg i; have := (hL1 i).le; have := hg_nn i; positivity
  · push Not at hgrad; rcases hgrad with ⟨i₀, hi₀⟩
    have hi₀_act : i₀ ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      add_pos_of_nonneg_of_pos (hsmooth.L0_nonneg i₀)
        (mul_pos (hL1 i₀) (dualNorm_pos_of_ne_zero (hN i₀) hi₀))⟩
    have : Nonempty {i : ι // i ∈ act} := ⟨⟨i₀, hi₀_act⟩⟩
    have hcs := sq_sum_mul_div_sum_mul_sq_le
      (x := fun i : {i : ι // i ∈ act} ↦ (L1 i.1)⁻¹) (y := fun i : {i : ι // i ∈ act} ↦ g i.1)
      (z := fun i : {i : ι // i ∈ act} ↦ 2 * (L0 i.1 + L1 i.1 * g i.1))
      ⟨⟨i₀, hi₀_act⟩, inv_ne_zero (hL1 i₀).ne'⟩ fun i ↦ mul_pos two_pos (Finset.mem_filter.mp i.2).2
    have hsum_num : ∑ i : {i : ι // i ∈ act}, (L1 i.1)⁻¹ * g i.1 = ∑ i : ι, (L1 i)⁻¹ * g i := by
      rw [Finset.sum_coe_sort act (fun i ↦ (L1 i)⁻¹ * g i),
        Finset.sum_subset (Finset.subset_univ act)]
      exact fun i _ hi ↦ by rw [(hzero_out i hi).1, mul_zero]
    have hsum_L0 : ∑ i : {i : ι // i ∈ act}, L0 i.1 / L1 i.1 ^ 2 = ∑ i : ι, L0 i / L1 i ^ 2 := by
      rw [Finset.sum_coe_sort act (fun i ↦ L0 i / L1 i ^ 2),
        Finset.sum_subset (Finset.subset_univ act)]
      exact fun i _ hi ↦ by rw [(hzero_out i hi).2, zero_div]
    have hden_eq : ∑ i : {i : ι // i ∈ act}, 2 * (L0 i.1 + L1 i.1 * g i.1) * ((L1 i.1)⁻¹) ^ 2 =
        2 * (∑ i : ι, L0 i / L1 i ^ 2 + 1 * ∑ i : ι, (L1 i)⁻¹ * g i) := by
      rw [one_mul, ← hsum_L0, ← hsum_num, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hL1_ne : L1 i.1 ≠ 0 := (hL1 i.1).ne'; field_simp
    have hsum_rhs : ∑ i : {i : ι // i ∈ act}, g i.1 ^ 2 / (2 * (L0 i.1 + L1 i.1 * g i.1)) ≤
        ∑ i : ι, g i ^ 2 / (2 * (L0 i + L1 i * g i)) := by
      rw [Finset.sum_coe_sort act (fun i ↦ g i ^ 2 / (2 * (L0 i + L1 i * g i)))]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ act) fun i _ _ ↦ ?_
      have := hsmooth.L0_nonneg i; have := (hL1 i).le; have := hg_nn i; positivity
    rw [hsum_num, hden_eq] at hcs
    exact hcs.trans hsum_rhs

section MainDetTheorems

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, FiniteDimensional ℝ (S i)]

/-- **Theorem 3, Part 1 (`theorem:1_full`, `eq:det_rate1`, `arXiv:2505.13416v1`, lines 674–682)**:
with `L1_max = max_i L1 i` and
`K = ⌈2 Δ⁰ (∑ i, L0 i) / ε² + 2 Δ⁰ L1_max / ε⌉`, there exists `k < max 1 K` with
`∑ i, ‖∇_i f(X^k)‖_{(i)⋆} ≤ ε`. -/
theorem detGluon_convergence_full_part1 {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S}
    (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let L1_max := Finset.univ.sup' Finset.univ_nonempty L1
    let K := Nat.ceil (2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i) / ε ^ 2 +
      2 * initSuboptimality f (X 0) * L1_max / ε)
    ∃ k < max 1 K, ∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) ≤ ε := by
  intro L1_max K
  have hL0_sum_nn : 0 ≤ ∑ i : ι, L0 i := Finset.sum_nonneg fun i _ ↦ hsmooth.L0_nonneg i
  have hL1_max_nn : 0 ≤ L1_max := (hsmooth.L1_nonneg (Classical.arbitrary ι)).trans
    (Finset.le_sup' L1 (Finset.mem_univ (Classical.arbitrary ι)))
  have hΔ_nn : 0 ≤ initSuboptimality f (X 0) := initSuboptimality_nonneg hbdd (X 0)
  by_cases hK : K = 0
  · refine ⟨0, by simp [hK], ?_⟩
    obtain ⟨ht1, ht2⟩ := eq_zero_of_add_nonneg_le_zero (by positivity) (by positivity)
      (Nat.ceil_eq_zero.mp hK)
    have hzero : ∑ i : ι, dualNorm (N i) (layerGrad f (X 0) i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
        · exact dualNorm_eq_zero_of_initSuboptimality_eq_zero hN hsmooth hbdd hX ht hΔ0.symm i
        · have hL0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp ht1).resolve_right
            (pow_ne_zero 2 hε.ne'))).resolve_left (by positivity)
          have hL1 := (mul_eq_zero.mp ((div_eq_zero_iff.mp ht2).resolve_right
            hε.ne')).resolve_left (by positivity)
          exact dualNorm_eq_zero_of_L0_sum_L1_max_zero hN hsmooth hbdd hL0 hL1 (X 0) i
    linarith
  · have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    rw [max_eq_right hK_pos]
    by_cases hLall : (∑ i : ι, L0 i) = 0 ∧ L1_max = 0
    · refine ⟨0, hK_pos, ?_⟩
      have hzero : ∑ i : ι, dualNorm (N i) (layerGrad f (X 0) i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          dualNorm_eq_zero_of_L0_sum_L1_max_zero hN hsmooth hbdd hLall.1 hLall.2 (X 0) i
      linarith
    · have hden_pos := add_mul_pos_of_ne_zero hL0_sum_nn hL1_max_nn hε hLall
      by_contra hcontra; push Not at hcontra
      have hratio : initSuboptimality f (X 0) / smoothPhi (∑ i : ι, L0 i) L1_max ε ≤ (K : ℝ) := by
        rw [show initSuboptimality f (X 0) / smoothPhi (∑ i : ι, L0 i) L1_max ε =
            2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i) / ε ^ 2 +
              2 * initSuboptimality f (X 0) * L1_max / ε by dsimp [smoothPhi]; field_simp]
        exact Nat.le_ceil _
      exact detGluon_contradiction_of_smoothPhi hL0_sum_nn hL1_max_nn hε hden_pos hK_pos hcontra
        (fun k ↦ smoothPhi_sum_le_step_part1 hN hsmooth hbdd (X k))
        (detGluon_telescoping hN hsmooth hbdd hX ht K) hratio

/-- Positive-iteration specialization of `detGluon_convergence_full_part1` when `0 < Δ⁰` and
`(∃ i, 0 < L0 i) ∨ 0 < L1_max`. -/
theorem detGluon_convergence_full_part1_pos {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f))
    (hLpos : (∃ i : ι, 0 < L0 i) ∨ 0 < Finset.univ.sup' Finset.univ_nonempty L1)
    {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S} (hX : IsDetGluonTrajectory N f t X)
    (hΔ : 0 < initSuboptimality f (X 0))
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let L1_max := Finset.univ.sup' Finset.univ_nonempty L1
    let K := Nat.ceil (2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i) / ε ^ 2 +
      2 * initSuboptimality f (X 0) * L1_max / ε)
    1 ≤ K ∧ ∃ k < K, ∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) ≤ ε := by
  intro L1_max K
  have hL0_sum_nn : 0 ≤ ∑ i : ι, L0 i := Finset.sum_nonneg fun i _ ↦ hsmooth.L0_nonneg i
  have hL1_max_nn : 0 ≤ L1_max := (hsmooth.L1_nonneg (Classical.arbitrary ι)).trans
    (Finset.le_sup' L1 (Finset.mem_univ (Classical.arbitrary ι)))
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr <| by
    rcases hLpos with ⟨i₀, hi₀⟩ | _
    · have := Finset.sum_pos' (fun i _ ↦ hsmooth.L0_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hconv := detGluon_convergence_full_part1 hN hsmooth hbdd hX ht hε
  dsimp only at hconv; rw [max_eq_right hK1] at hconv; exact ⟨hK1, hconv⟩

/-- **Theorem 3, Part 2 (`theorem:1_full`, `eq:det_precision2`, `eq:det_rate2`,
`arXiv:2505.13416v1`, lines 684–696)**:
with `hL1 : ∀ i, 0 < L1 i`, `hmInv = (1/p) ∑ j, (L1 j)⁻¹`, and
`K = ⌈2 Δ⁰ (∑ i, L0 i / L1 i^2) / (ε^2 hmInv^2) + 2 Δ⁰ / (ε hmInv)⌉`, there exists `k < max 1 K`
with `∑ i, ((L1 i)⁻¹ / hmInv) * ‖∇_i f(X^k)‖_{(i)⋆} ≤ ε`. -/
theorem detGluon_convergence_full_part2 {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, 0 < L1 i)
    {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S} (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K := Nat.ceil (2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i / L1 i ^ 2) /
      (ε ^ 2 * hmInv ^ 2) + 2 * initSuboptimality f (X 0) / (ε * hmInv))
    ∃ k < max 1 K, ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k) i) ≤ ε := by
  intro hmInv K
  have hhm_pos := hmInv_pos hL1
  have hS0_nn : 0 ≤ ∑ i : ι, L0 i / L1 i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg _)
  have hΔ_nn := initSuboptimality_nonneg hbdd (X 0)
  by_cases hK : K = 0
  · refine ⟨0, by simp [hK], ?_⟩
    obtain ⟨_, ht2⟩ := eq_zero_of_add_nonneg_le_zero (by positivity) (by positivity)
      (Nat.ceil_eq_zero.mp hK)
    have hΔ0 : initSuboptimality f (X 0) = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp ht2).resolve_right
        (mul_pos hε hhm_pos).ne')).resolve_left two_ne_zero
    have hzero : ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X 0) i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [dualNorm_eq_zero_of_initSuboptimality_eq_zero hN hsmooth hbdd hX ht hΔ0 i, mul_zero]
    linarith
  · have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    rw [max_eq_right hK_pos]
    by_contra hcontra; push Not at hcontra
    have heps_pos := mul_pos hε hhm_pos
    have hG : ∀ k < K,
        ε * hmInv < ∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f (X k) i) := fun k hk ↦ by
      have hrew : ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k) i) =
          (∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f (X k) i)) / hmInv := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact (lt_div_iff₀ hhm_pos).mp (hrew ▸ hcontra k hk)
    have hratio : initSuboptimality f (X 0) /
        smoothPhi (∑ i : ι, L0 i / L1 i ^ 2) 1 (ε * hmInv) ≤ (K : ℝ) := by
      rw [show initSuboptimality f (X 0) / smoothPhi (∑ i : ι, L0 i / L1 i ^ 2) 1 (ε * hmInv) =
          2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i / L1 i ^ 2) / (ε ^ 2 * hmInv ^ 2) +
            2 * initSuboptimality f (X 0) / (ε * hmInv) by dsimp [smoothPhi]; field_simp]
      exact Nat.le_ceil _
    exact detGluon_contradiction_of_smoothPhi hS0_nn zero_le_one heps_pos
      (add_pos_of_nonneg_of_pos hS0_nn (by linarith)) hK_pos hG
      (fun k ↦ smoothPhi_sum_le_step_part2 hN hsmooth hL1 (X k))
      (detGluon_telescoping hN hsmooth hbdd hX ht K) hratio

/-- **Theorem 1 (`theorem:1`, `arXiv:2505.13416v1`, lines 295–307)**:
main convergence guarantee for deterministic Gluon with adaptive stepsizes. -/
theorem detGluon_convergence {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, 0 < L1 i)
    {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S} (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K := Nat.ceil (2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i / L1 i ^ 2) /
      (ε ^ 2 * hmInv ^ 2) + 2 * initSuboptimality f (X 0) / (ε * hmInv))
    ∃ k < max 1 K, ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k) i) ≤ ε :=
  detGluon_convergence_full_part2 hN hsmooth hbdd hL1 hX ht hε

/-- Positive-iteration specialization of `detGluon_convergence_full_part2` when `0 < Δ⁰`. -/
theorem detGluon_convergence_full_part2_pos {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, 0 < L1 i)
    {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S} (hX : IsDetGluonTrajectory N f t X)
    (hΔ : 0 < initSuboptimality f (X 0))
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K := Nat.ceil (2 * initSuboptimality f (X 0) * (∑ i : ι, L0 i / L1 i ^ 2) /
      (ε ^ 2 * hmInv ^ 2) + 2 * initSuboptimality f (X 0) / (ε * hmInv))
    1 ≤ K ∧ ∃ k < K, ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k) i) ≤ ε := by
  intro hmInv K
  have hhm_pos := hmInv_pos hL1
  have hS0_nn : 0 ≤ ∑ i : ι, L0 i / L1 i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg _)
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
  have hconv := detGluon_convergence_full_part2 hN hsmooth hbdd hL1 hX ht hε
  dsimp only at hconv; rw [max_eq_right hK1] at hconv; exact ⟨hK1, hconv⟩

/-- Constructive convergence theorem for the canonical `detGluonIter` trajectory. -/
theorem detGluonIter_convergence {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, 0 < L1 i) (X0 : PiLp 2 S) {ε : ℝ} (hε : 0 < ε) :
    let X := detGluonIter N hN f (fun _ Xk i ↦ detAdaptiveStepsize N L0 L1 f Xk i) X0
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K := Nat.ceil (2 * initSuboptimality f X0 * (∑ i : ι, L0 i / L1 i ^ 2) /
      (ε ^ 2 * hmInv ^ 2) + 2 * initSuboptimality f X0 / (ε * hmInv))
    ∃ k < max 1 K, ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k) i) ≤ ε := by
  intro X hmInv K
  have hX := isDetGluonTrajectory_detGluonIter N hN f
    (fun _ Xk i ↦ detAdaptiveStepsize N L0 L1 f Xk i)
    (fun _ Xk i ↦ detAdaptiveStepsize_nonneg hN hsmooth.L0_nonneg hsmooth.L1_nonneg f Xk i) X0
  simpa [X, detGluonIter_zero] using
    detGluon_convergence hN hsmooth hbdd hL1 hX (fun _ _ ↦ rfl) hε

end MainDetTheorems

end NonconvexConvergence

/-! ### 3. Remark 4 (`rem:det`), Counterexample, and Sharp Repairs -/

section Remark4

private lemma sum_mul_le_card_inv_mul_sum_mul_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (h : ∀ i j : ι, (a i - a j) * (b i - b j) ≤ 0) :
    ∑ i : ι, a i * b i ≤ (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, a i) * (∑ j : ι, b j) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, ∑ j : ι, (a i - a j) * (b i - b j) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ h i j
  have hexp : ∑ i : ι, ∑ j : ι, (a i - a j) * (b i - b j) =
      2 * ((Fintype.card ι : ℝ) * (∑ i : ι, a i * b i) - (∑ i : ι, a i) * (∑ j : ι, b j)) := by
    have hsplit : ∀ i j : ι, (a i - a j) * (b i - b j) =
        a i * b i - a i * b j - a j * b i + a j * b j := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]; ring
  rw [hexp] at hsum
  have hmul : (Fintype.card ι : ℝ) * (∑ i : ι, a i * b i) ≤ (∑ i : ι, a i) * (∑ j : ι, b j) := by
    linarith
  calc ∑ i : ι, a i * b i
      = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ∑ i : ι, a i * b i) := by field_simp
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ((∑ i : ι, a i) * (∑ j : ι, b j)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hcard.le)
    _ = (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, a i) * (∑ j : ι, b j) := by ring

private lemma card_inv_mul_sum_mul_sum_le_sum_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (h : ∀ i j : ι, 0 ≤ (a i - a j) * (b i - b j)) :
    (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, a i) * (∑ j : ι, b j) ≤ ∑ i : ι, a i * b i := by
  have hle := sum_mul_le_card_inv_mul_sum_mul_sum (a := fun i ↦ -a i) (b := b) fun i j ↦ by
    have := h i j
    linarith [show (-a i - -a j) * (b i - b j) = -((a i - a j) * (b i - b j)) by ring]
  simp only [Finset.sum_neg_distrib, neg_mul, mul_neg] at hle; linarith

/-- **Remark 4 harmonic–max comparison (`rem:det`, `arXiv:2505.13416v1`, line 699)**:
`((1/p) ∑ j, (L1 j)⁻¹)⁻¹ ≤ max_i L1 i` for positive `L1`. -/
theorem inv_harmonicMeanInv_le_sup' {ι : Type*} [Fintype ι] [Nonempty ι] {L1 : ι → ℝ}
    (hL1 : ∀ i, 0 < L1 i) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹)⁻¹ ≤
      Finset.univ.sup' Finset.univ_nonempty L1 := by
  set L1_max := Finset.univ.sup' Finset.univ_nonempty L1
  have hmax_pos : 0 < L1_max :=
    (hL1 (Classical.arbitrary ι)).trans_le (Finset.le_sup' L1 (Finset.mem_univ _))
  have hsum_ge : (Fintype.card ι : ℝ) * L1_max⁻¹ ≤ ∑ j : ι, (L1 j)⁻¹ := by
    calc (Fintype.card ι : ℝ) * L1_max⁻¹ = ∑ _ : ι, L1_max⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j : ι, (L1 j)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦ inv_anti₀ (hL1 j) (Finset.le_sup' L1 (Finset.mem_univ j))
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ge : L1_max⁻¹ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at h
  exact (inv_anti₀ (inv_pos.mpr hmax_pos) hm_ge).trans_eq (inv_inv L1_max)

/-- **Counterexample to Remark 4 (`rem:det`, `arXiv:2505.13416v1`, lines 700–707)**:
on `Fin 2`, `L0 = ![2, 1], L1 = ![1, 2]` and its reverse both have `∑ i, L0 i = 3 < 4 = LHS`. -/
theorem remDet_chebyshev_counterexample :
    (let L0 : Fin 2 → ℝ := ![2, 1]
     let L1 : Fin 2 → ℝ := ![1, 2]
     (L0 1 ≤ L0 0 ∧ L1 0 ≤ L1 1) ∧ (∀ i, 0 ≤ L0 i ∧ 0 < L1 i) ∧
       ∑ i : Fin 2, L0 i <
         (∑ i : Fin 2, L0 i / L1 i ^ 2) / (((2 : ℝ)⁻¹ * ∑ j : Fin 2, (L1 j)⁻¹) ^ 2)) ∧
    (let L0 : Fin 2 → ℝ := ![1, 2]
     let L1 : Fin 2 → ℝ := ![2, 1]
     (L0 0 ≤ L0 1 ∧ L1 1 ≤ L1 0) ∧ (∀ i, 0 ≤ L0 i ∧ 0 < L1 i) ∧
       ∑ i : Fin 2, L0 i <
         (∑ i : Fin 2, L0 i / L1 i ^ 2) / (((2 : ℝ)⁻¹ * ∑ j : Fin 2, (L1 j)⁻¹) ^ 2)) := by
  refine ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩⟩

/-- **Sharp Repair 2a of Remark 4 (`rem:det`)**: when both `(L0 / L1, (L1)⁻¹)` and `(L0, (L1)⁻¹)`
are oppositely ordered, `(∑ i, L0 i / L1 i^2) / ((1/p) ∑ j, (L1 j)⁻¹)^2 ≤ ∑ i, L0 i`. -/
theorem remDet_le_sum_of_antitone_ratio {ι : Type*} [Fintype ι] [Nonempty ι] {L0 L1 : ι → ℝ}
    (hL1 : ∀ i, 0 < L1 i)
    (h1 : ∀ i j : ι, (L0 i / L1 i - L0 j / L1 j) * ((L1 i)⁻¹ - (L1 j)⁻¹) ≤ 0)
    (h2 : ∀ i j : ι, (L0 i - L0 j) * ((L1 i)⁻¹ - (L1 j)⁻¹) ≤ 0) :
    (∑ i : ι, L0 i / L1 i ^ 2) / ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹) ^ 2 ≤
      ∑ i : ι, L0 i := by
  set hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
  have hhm_pos := hmInv_pos hL1
  have hs1 : ∑ i : ι, L0 i / L1 i ^ 2 ≤ (∑ i : ι, L0 i / L1 i) * hmInv := by
    have hc := sum_mul_le_card_inv_mul_sum_mul_sum h1
    rw [show ∑ i : ι, (L0 i / L1 i) * (L1 i)⁻¹ = ∑ i : ι, L0 i / L1 i ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by ring] at hc
    linarith [show (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, L0 i / L1 i) * (∑ j : ι, (L1 j)⁻¹) =
      (∑ i : ι, L0 i / L1 i) * hmInv by dsimp [hmInv]; ring]
  have hs2 : ∑ i : ι, L0 i / L1 i ≤ (∑ i : ι, L0 i) * hmInv := by
    have hc := sum_mul_le_card_inv_mul_sum_mul_sum h2
    rw [show ∑ i : ι, L0 i * (L1 i)⁻¹ = ∑ i : ι, L0 i / L1 i from
      Finset.sum_congr rfl fun i _ ↦ by ring] at hc
    linarith [show (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, L0 i) * (∑ j : ι, (L1 j)⁻¹) =
      (∑ i : ι, L0 i) * hmInv by dsimp [hmInv]; ring]
  exact (div_le_iff₀ (sq_pos_of_pos hhm_pos)).mpr (by nlinarith [hs1, hs2, hhm_pos])

/-- **Sharp Repair 2b of Remark 4 (`rem:det`)**: under Remark 4's stated hypothesis that
`L0` and `L1` are oppositely ordered (`∀ i j, (L0 i - L0 j) * (L1 i - L1 j) ≤ 0`) with
`0 ≤ L0 i` and `0 < L1 i`, the reversed inequality holds. -/
theorem sum_le_remDet_of_opposite_order {ι : Type*} [Fintype ι] [Nonempty ι] {L0 L1 : ι → ℝ}
    (hL0 : ∀ i, 0 ≤ L0 i) (hL1 : ∀ i, 0 < L1 i)
    (hopp : ∀ i j : ι, (L0 i - L0 j) * (L1 i - L1 j) ≤ 0) :
    ∑ i : ι, L0 i ≤
      (∑ i : ι, L0 i / L1 i ^ 2) / ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹) ^ 2 := by
  set hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
  have hhm_pos := hmInv_pos hL1
  have h_inv_nonneg : ∀ i j : ι, 0 ≤ (L0 i - L0 j) * ((L1 i)⁻¹ - (L1 j)⁻¹) := fun i j ↦ by
    have hL1i := hL1 i; have hL1j := hL1 j
    rw [show (L0 i - L0 j) * ((L1 i)⁻¹ - (L1 j)⁻¹) =
      -((L0 i - L0 j) * (L1 i - L1 j)) / (L1 i * L1 j) by field_simp; ring]
    exact div_nonneg (neg_nonneg.mpr (hopp i j)) (mul_pos hL1i hL1j).le
  have h_ratio_nonneg : ∀ i j : ι,
      0 ≤ (L0 i / L1 i - L0 j / L1 j) * ((L1 i)⁻¹ - (L1 j)⁻¹) := fun i j ↦ by
    rw [show (L0 i / L1 i - L0 j / L1 j) * ((L1 i)⁻¹ - (L1 j)⁻¹) =
      (L1 i)⁻¹ * ((L0 i - L0 j) * ((L1 i)⁻¹ - (L1 j)⁻¹)) +
        L0 j * ((L1 i)⁻¹ - (L1 j)⁻¹) ^ 2 by ring]
    exact add_nonneg (mul_nonneg (inv_pos.mpr (hL1 i)).le (h_inv_nonneg i j))
      (mul_nonneg (hL0 j) (sq_nonneg _))
  have hs1 : (∑ i : ι, L0 i / L1 i) * hmInv ≤ ∑ i : ι, L0 i / L1 i ^ 2 := by
    have hc := card_inv_mul_sum_mul_sum_le_sum_mul h_ratio_nonneg
    rw [show ∑ i : ι, (L0 i / L1 i) * (L1 i)⁻¹ = ∑ i : ι, L0 i / L1 i ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by ring] at hc
    linarith [show (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, L0 i / L1 i) * (∑ j : ι, (L1 j)⁻¹) =
      (∑ i : ι, L0 i / L1 i) * hmInv by dsimp [hmInv]; ring]
  have hs2 : (∑ i : ι, L0 i) * hmInv ≤ ∑ i : ι, L0 i / L1 i := by
    have hc := card_inv_mul_sum_mul_sum_le_sum_mul h_inv_nonneg
    rw [show ∑ i : ι, L0 i * (L1 i)⁻¹ = ∑ i : ι, L0 i / L1 i from
      Finset.sum_congr rfl fun i _ ↦ by ring] at hc
    linarith [show (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, L0 i) * (∑ j : ι, (L1 j)⁻¹) =
      (∑ i : ι, L0 i) * hmInv by dsimp [hmInv]; ring]
  exact (le_div_iff₀ (sq_pos_of_pos hhm_pos)).mpr (by nlinarith [hs1, hs2, hhm_pos])

end Remark4

/-! ### 4. Convergence under the Layer-Wise PŁ Condition (`theorem:1-pl`) -/

section PLConvergence

private lemma sum_sq_le_sq_sum_nonneg_univ {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) : ∑ i : ι, a i ^ 2 ≤ (∑ i : ι, a i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)) (ha i)

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, FiniteDimensional ℝ (S i)]

/-- **Theorem 5, Part 1 (`theorem:1-pl`, `arXiv:2505.13416v1`, lines 835–840)**:
general `0 ≤ L1 i` rate under `IsLayerwiseL0L1Smooth` and `IsLayerwisePL`. -/
theorem detGluon_pl_convergence_part1 {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {μ : ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hpl : IsLayerwisePL N μ f) {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S}
    (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let L1_max := Finset.univ.sup' Finset.univ_nonempty L1
    let K := Nat.ceil ((∑ i : ι, L0 i) * initSuboptimality f (X 0) / (μ * ε) +
      Real.sqrt 2 * L1_max * initSuboptimality f (X 0) / Real.sqrt (μ * ε))
    ∃ k < max 1 K, f (X k) - sInf (Set.range f) ≤ ε := by
  intro L1_max K
  rcases (isLayerwisePL_def N μ f).mp hpl with ⟨hμ_pos, hbdd, hpl_ineq⟩
  have hL0_sum_nn : 0 ≤ ∑ i : ι, L0 i := Finset.sum_nonneg fun i _ ↦ hsmooth.L0_nonneg i
  have hL1_max_nn : 0 ≤ L1_max := (hsmooth.L1_nonneg (Classical.arbitrary ι)).trans
    (Finset.le_sup' L1 (Finset.mem_univ (Classical.arbitrary ι)))
  have hΔ_nn := initSuboptimality_nonneg hbdd (X 0)
  have h_of_Lzero : (∑ i : ι, L0 i) = 0 → L1_max = 0 → f (X 0) - sInf (Set.range f) ≤ ε :=
    fun hL0 hL1 ↦ by
      have hgrad : ∑ i : ι, dualNorm (N i) (layerGrad f (X 0) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [dualNorm_eq_zero_of_L0_sum_L1_max_zero hN hsmooth hbdd hL0 hL1 (X 0) i, sq, mul_zero]
      have hpl0 := hpl_ineq (X 0); rw [hgrad] at hpl0; nlinarith
  by_cases hK : K = 0
  · refine ⟨0, by simp [hK], ?_⟩
    obtain ⟨ht1, ht2⟩ := eq_zero_of_add_nonneg_le_zero (by positivity) (by positivity)
      (Nat.ceil_eq_zero.mp hK)
    rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
    · rw [← initSuboptimality_def]; linarith
    · exact h_of_Lzero
        ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht1).resolve_right
          (mul_pos hμ_pos hε).ne')).resolve_right hΔ_pos.ne')
        ((mul_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht2).resolve_right
          (Real.sqrt_pos.mpr (mul_pos hμ_pos hε)).ne')).resolve_right hΔ_pos.ne')).resolve_left
          (Real.sqrt_pos.mpr zero_lt_two).ne')
  · have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    rw [max_eq_right hK_pos]
    by_cases hLall : (∑ i : ι, L0 i) = 0 ∧ L1_max = 0
    · exact ⟨0, hK_pos, h_of_Lzero hLall.1 hLall.2⟩
    · set s0 : ℝ := Real.sqrt (2 * μ * ε)
      have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
      have hden_pos := add_mul_pos_of_ne_zero hL0_sum_nn hL1_max_nn hs0_pos hLall
      by_contra hcontra; push Not at hcontra
      have hG : ∀ k < K, s0 < ∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) := fun k hk ↦ by
        have hk_gap := hcontra k hk
        have hsum_nn : 0 ≤ ∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) :=
          Finset.sum_nonneg fun i _ ↦ dualNorm_nonneg (N i) (hN i) (layerGrad f (X k) i)
        have hsq_lt : s0 ^ 2 < (∑ i : ι, dualNorm (N i) (layerGrad f (X k) i)) ^ 2 := by
          have hs0_sq : s0 ^ 2 = 2 * μ * ε := Real.sq_sqrt (by positivity)
          have hplk := hpl_ineq (X k)
          have hsq := sum_sq_le_sq_sum_nonneg_univ fun i ↦
            dualNorm_nonneg (N i) (hN i) (layerGrad f (X k) i)
          nlinarith
        nlinarith [hs0_pos, hsum_nn]
      have hratio : initSuboptimality f (X 0) / smoothPhi (∑ i : ι, L0 i) L1_max s0 ≤ (K : ℝ) := by
        have hs0_sq : s0 ^ 2 = 2 * μ * ε := Real.sq_sqrt (by positivity)
        have hs0_split : s0 = Real.sqrt 2 * Real.sqrt (μ * ε) := by
          dsimp [s0]; rw [mul_assoc, Real.sqrt_mul zero_le_two]
        have hsqrt_ne : Real.sqrt (μ * ε) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ_pos hε)).ne'
        have hμ_sq : Real.sqrt (μ * ε) ^ 2 = μ * ε := Real.sq_sqrt (by positivity)
        have hid : initSuboptimality f (X 0) / smoothPhi (∑ i : ι, L0 i) L1_max s0 =
            (∑ i : ι, L0 i) * initSuboptimality f (X 0) / (μ * ε) +
              Real.sqrt 2 * L1_max * initSuboptimality f (X 0) / Real.sqrt (μ * ε) := by
          dsimp [smoothPhi]; rw [div_div_eq_mul_div, hs0_sq, hs0_split]; field_simp [hsqrt_ne]
          calc initSuboptimality f (X 0) * Real.sqrt (μ * ε) *
                (∑ i : ι, L0 i + L1_max * Real.sqrt 2 * Real.sqrt (μ * ε))
              = initSuboptimality f (X 0) * ((∑ i : ι, L0 i) * Real.sqrt (μ * ε) +
                  L1_max * Real.sqrt 2 * Real.sqrt (μ * ε) ^ 2) := by ring
            _ = initSuboptimality f (X 0) * ((∑ i : ι, L0 i) * Real.sqrt (μ * ε) +
                  L1_max * Real.sqrt 2 * μ * ε) := by rw [hμ_sq]; ring
        rw [hid]; exact Nat.le_ceil _
      exact detGluon_contradiction_of_smoothPhi hL0_sum_nn hL1_max_nn hs0_pos hden_pos hK_pos hG
        (fun k ↦ smoothPhi_sum_le_step_part1 hN hsmooth hbdd (X k))
        (detGluon_telescoping hN hsmooth hbdd hX ht K) hratio

/-- **Theorem 5, Part 2 (`theorem:1-pl`, `arXiv:2505.13416v1`, lines 841–847)**:
linear convergence `f(X^K) - inf f ≤ ε` when `∀ i, L1 i = 0`. -/
theorem detGluon_pl_convergence_part2 {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {μ : ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (hpl : IsLayerwisePL N μ f) (hL1 : ∀ i, L1 i = 0)
    {t : ℕ → ι → ℝ} {X : ℕ → PiLp 2 S} (hX : IsDetGluonTrajectory N f t X)
    (ht : ∀ k i, t k i = detAdaptiveStepsize N L0 L1 f (X k) i) {ε : ℝ} (hε : 0 < ε) :
    let L0_max := Finset.univ.sup' Finset.univ_nonempty L0
    let K := Nat.ceil ((L0_max / μ) * Real.log (initSuboptimality f (X 0) / ε))
    f (X K) - sInf (Set.range f) ≤ ε := by
  intro L0_max K
  rcases (isLayerwisePL_def N μ f).mp hpl with ⟨hμ_pos, hbdd, hpl_ineq⟩
  have hmono : ∀ k : ℕ, f (X (k + 1)) ≤ f (X k) := fun k ↦ by
    have hd := detGluon_step_descent hN hsmooth hbdd hX ht k
    have hnn : 0 ≤ ∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) ^ 2 /
        (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i))) :=
      Finset.sum_nonneg fun i _ ↦ by
        have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
        have := dualNorm_nonneg (N i) (hN i) (layerGrad f (X k) i); positivity
    linarith
  have hle_init : ∀ k : ℕ, f (X k) - sInf (Set.range f) ≤ initSuboptimality f (X 0) := fun k ↦ by
    have hfk : f (X k) ≤ f (X 0) := by
      induction k with
      | zero => exact le_rfl
      | succ m ih => exact (hmono m).trans ih
    rw [initSuboptimality_def]; linarith
  by_cases hΔ_le : initSuboptimality f (X 0) ≤ ε
  · exact (hle_init K).trans hΔ_le
  · have hΔ_pos : 0 < initSuboptimality f (X 0) := hε.trans (lt_of_not_ge hΔ_le)
    have hL0_le : ∀ i, L0 i ≤ L0_max := fun i ↦ Finset.le_sup' L0 (Finset.mem_univ i)
    have hL0_max_pos : 0 < L0_max := by
      by_contra hnot; push Not at hnot
      have hmax0 := le_antisymm hnot ((hsmooth.L0_nonneg (Classical.arbitrary ι)).trans (hL0_le _))
      have hgrad : ∑ i : ι, dualNorm (N i) (layerGrad f (X 0) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hL0i := le_antisymm ((hL0_le i).trans_eq hmax0) (hsmooth.L0_nonneg i)
          rw [layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd hL0i (hL1 i) (X 0),
            dualNorm_zero, sq, mul_zero]
      have hpl0 := hpl_ineq (X 0); rw [hgrad, ← initSuboptimality_def] at hpl0; nlinarith
    have hstep_contract : ∀ k : ℕ,
        f (X (k + 1)) - sInf (Set.range f) ≤
          (1 - μ / L0_max) * (f (X k) - sInf (Set.range f)) := fun k ↦ by
      have hd := detGluon_step_descent hN hsmooth hbdd hX ht k
      have hsum_ge :
          (∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) ^ 2) / (2 * L0_max) ≤
            ∑ i : ι, dualNorm (N i) (layerGrad f (X k) i) ^ 2 /
              (2 * (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k) i))) := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hL1 i, zero_mul, add_zero]
        by_cases hL0i : L0 i = 0
        · rw [layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd hL0i (hL1 i) (X k),
            dualNorm_zero]; simp
        · have := lt_of_le_of_ne (hsmooth.L0_nonneg i) (Ne.symm hL0i)
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hL0_le i])
      have hplk :=
        div_le_div_of_nonneg_right (hpl_ineq (X k)) (by positivity : (0 : ℝ) ≤ 2 * L0_max)
      have hfrac : 2 * μ * (f (X k) - sInf (Set.range f)) / (2 * L0_max) =
          (μ / L0_max) * (f (X k) - sInf (Set.range f)) := by field_simp
      linarith
    have hr_nn : 0 ≤ 1 - μ / L0_max := by
      have h0 := hstep_contract 0
      rw [zero_add, ← initSuboptimality_def f (X 0)] at h0
      have h1_nn : 0 ≤ f (X 1) - sInf (Set.range f) :=
        sub_nonneg.mpr (sInf_range_le_apply hbdd (X 1))
      by_contra hneg; push Not at hneg
      linarith [mul_neg_of_neg_of_pos hneg hΔ_pos]
    have hpow_le : f (X K) - sInf (Set.range f) ≤
        (1 - μ / L0_max) ^ K * initSuboptimality f (X 0) := by
      rw [initSuboptimality_def]
      induction K with
      | zero => simp
      | succ m ih =>
        calc f (X (m + 1)) - sInf (Set.range f)
            ≤ (1 - μ / L0_max) * (f (X m) - sInf (Set.range f)) := hstep_contract m
          _ ≤ (1 - μ / L0_max) * ((1 - μ / L0_max) ^ m * (f (X 0) - sInf (Set.range f))) :=
              mul_le_mul_of_nonneg_left ih hr_nn
          _ = (1 - μ / L0_max) ^ (m + 1) * (f (X 0) - sInf (Set.range f)) := by
              rw [pow_succ']; ring
    have hr_exp : (1 - μ / L0_max) ^ K ≤ Real.exp ((K : ℝ) * -(μ / L0_max)) :=
      (pow_le_pow_left₀ hr_nn (by linarith [Real.add_one_le_exp (-(μ / L0_max))]) K).trans_eq
        (Real.exp_nat_mul (-(μ / L0_max)) K).symm
    have hK_log : Real.log (initSuboptimality f (X 0) / ε) ≤ (K : ℝ) * (μ / L0_max) := by
      have hceil : (L0_max / μ) * Real.log (initSuboptimality f (X 0) / ε) ≤ (K : ℝ) :=
        Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hceil (div_pos hμ_pos hL0_max_pos).le
      have hid : ((L0_max / μ) * Real.log (initSuboptimality f (X 0) / ε)) * (μ / L0_max) =
          Real.log (initSuboptimality f (X 0) / ε) := by field_simp [hμ_pos.ne', hL0_max_pos.ne']
      linarith
    have hexp_bound : Real.exp ((K : ℝ) * -(μ / L0_max)) ≤ ε / initSuboptimality f (X 0) := by
      calc Real.exp ((K : ℝ) * -(μ / L0_max))
          ≤ Real.exp (-Real.log (initSuboptimality f (X 0) / ε)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (initSuboptimality f (X 0) / ε)))⁻¹ := Real.exp_neg _
        _ = ε / initSuboptimality f (X 0) := by
              rw [Real.exp_log (div_pos hΔ_pos hε), inv_div]
    calc f (X K) - sInf (Set.range f)
        ≤ (1 - μ / L0_max) ^ K * initSuboptimality f (X 0) := hpow_le
      _ ≤ Real.exp ((K : ℝ) * -(μ / L0_max)) * initSuboptimality f (X 0) :=
          mul_le_mul_of_nonneg_right hr_exp hΔ_pos.le
      _ ≤ (ε / initSuboptimality f (X 0)) * initSuboptimality f (X 0) :=
          mul_le_mul_of_nonneg_right hexp_bound hΔ_pos.le
      _ = ε := div_mul_cancel₀ ε hΔ_pos.ne'

end PLConvergence

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness (`UnScionLLMParamSpace`) -/

section NonVacuityWitness

/-- Concrete 2-layer `unScion` LLM parameter space `ℝ^{2 × 3} × ℝ^{3 × 2}` (`q = 1`). -/
abbrev UnScionWitnessSpace : Type := UnScionLLMParamSpace (q := 1) ![2, 3] ![3, 2]

/-- Quadratic objective `f(X) = (1 / 2) * ‖X‖^2` on `UnScionWitnessSpace`. -/
noncomputable def unScionWitnessObj (X : UnScionWitnessSpace) : ℝ :=
  (1 / 2 : ℝ) * ‖X‖ ^ 2

lemma unScionWitnessObj_def :
    unScionWitnessObj = fun X : UnScionWitnessSpace ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2 := by rfl

@[simp]
lemma unScionWitnessObj_apply (X : UnScionWitnessSpace) :
    unScionWitnessObj X = (1 / 2 : ℝ) * ‖X‖ ^ 2 := by rfl

/-- Concrete nonzero initial parameter `X0` on `UnScionWitnessSpace` with all entries equal to `1`.
-/
noncomputable def unScionWitnessX0 : UnScionWitnessSpace :=
  WithLp.toLp 2 (Fin.lastCases (Matrix.of fun _ _ ↦ (1 : ℝ)) fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ))

private lemma hasGradientAt_unScionWitnessObj (X : UnScionWitnessSpace) :
    HasGradientAt unScionWitnessObj X X := by
  rw [show unScionWitnessObj = fun Z ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2 from funext unScionWitnessObj_apply,
    hasGradientAt_iff_hasFDerivAt]
  exact ((hasFDerivAt_id X).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext Z; simp; rfl)

private lemma layerGrad_unScionWitnessObj (X : UnScionWitnessSpace) (i : Fin 2) :
    layerGrad unScionWitnessObj X i = X i := by
  rw [layerGrad_apply, (hasGradientAt_unScionWitnessObj X).gradient]

private lemma bddBelow_unScionWitnessObj : BddBelow (Set.range unScionWitnessObj) :=
  ⟨0, by rintro _ ⟨X, rfl⟩; rw [unScionWitnessObj_apply]; positivity⟩

private lemma sInf_range_unScionWitnessObj : sInf (Set.range unScionWitnessObj) = 0 :=
  le_antisymm (csInf_le bddBelow_unScionWitnessObj ⟨0, by simp⟩)
    (le_csInf ⟨0, ⟨0, by simp⟩⟩ fun _ ⟨_, hX⟩ ↦ by rw [← hX, unScionWitnessObj_apply]; positivity)

private lemma nuclearNorm_le_two_mul_spectralNorm (A : Matrix (Fin 2) (Fin 3) ℝ) :
    A.nuclearNorm ≤ 2 * A.spectralNorm := by
  have hsum : A.nuclearNorm = ∑ i : Fin 3, (Matrix.toEuclideanLin A).singularValues i := by
    rw [Matrix.nuclearNorm_eq_sum_singularValues]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) _ _ (fun _ ↦ rfl)
  rw [hsum, Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h0 : (Matrix.toEuclideanLin A).singularValues 0 = A.spectralNorm := by
    rw [← Matrix.singularValue_def, Matrix.singularValue_zero_eq_spectralNorm]
  have h1 : (Matrix.toEuclideanLin A).singularValues 1 ≤ A.spectralNorm := by
    rw [← Matrix.singularValue_def, ← Matrix.singularValue_zero_eq_spectralNorm]
    exact A.singularValue_antitone (by decide : 0 ≤ 1)
  have h2 : (Matrix.toEuclideanLin A).singularValues 2 = 0 := by
    rw [← Matrix.singularValue_def]
    exact A.singularValue_eq_zero_of_rank_le (by simpa using A.rank_le_card_height)
  linarith

private lemma dualNorm_unScionHidden23_le (A : Matrix (Fin 2) (Fin 3) ℝ) :
    dualNorm (unScionHiddenSeminorm 2 3) A ≤ (4 / 3 : ℝ) * unScionHiddenSeminorm 2 3 A := by
  rw [dualNorm_unScionHiddenSeminorm (by norm_num) (by norm_num), unScionHiddenSeminorm_apply]
  push_cast
  have hsqrt : Real.sqrt (2 / 3) = (2 / 3 : ℝ) * Real.sqrt (3 / 2) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  rw [hsqrt]; nlinarith [Real.sqrt_nonneg (3 / 2), nuclearNorm_le_two_mul_spectralNorm A]

private lemma dualNorm_unScionEmbed32_le (B : Matrix (Fin 3) (Fin 2) ℝ) :
    dualNorm (unScionEmbedSeminorm 3 2) B ≤ (3 / 2 : ℝ) * unScionEmbedSeminorm 3 2 B := by
  rw [dualNorm_unScionEmbedSeminorm 3 (by norm_num), unScionEmbedSeminorm_apply]
  have hsum : ∑ r : Fin 3, ∑ c : Fin 2, |B r c| ≤ 6 * l1ToLinftySeminorm 3 2 B := by
    calc ∑ r : Fin 3, ∑ c : Fin 2, |B r c|
        ≤ ∑ _ : Fin 3, ∑ _ : Fin 2, l1ToLinftySeminorm 3 2 B := Finset.sum_le_sum fun r _ ↦
            Finset.sum_le_sum fun c _ ↦ abs_entry_le_l1ToLinftySeminorm B r c
      _ = 6 * l1ToLinftySeminorm 3 2 B := by simp only [Finset.sum_const, Finset.card_fin]; ring
  norm_num at hsum ⊢; linarith

private lemma frobenius_sq_le_unScionHidden23_sq (A : Matrix (Fin 2) (Fin 3) ℝ) :
    (2 / 3 : ℝ) * ‖A‖ ^ 2 ≤ dualNorm (unScionHiddenSeminorm 2 3) A ^ 2 := by
  have hfn : ‖A‖ ≤ A.nuclearNorm := by
    open scoped Matrix.Norms.Frobenius in exact Matrix.frobenius_norm_le_nuclearNorm A
  have hfn_sq := pow_le_pow_left₀ (norm_nonneg _) hfn 2
  rw [dualNorm_unScionHiddenSeminorm (by norm_num) (by norm_num), mul_pow,
    Real.sq_sqrt (by norm_num)]
  linarith

private lemma frobenius_sq_le_unScionEmbed32_sq (B : Matrix (Fin 3) (Fin 2) ℝ) :
    (1 / 4 : ℝ) * ‖B‖ ^ 2 ≤ dualNorm (unScionEmbedSeminorm 3 2) B ^ 2 := by
  have hnorm_sq : ‖B‖ ^ 2 = ∑ r : Fin 3, ∑ c : Fin 2, (B r c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hsum_sq : ∑ r : Fin 3, ∑ c : Fin 2, (B r c) ^ 2 ≤
      (∑ r : Fin 3, ∑ c : Fin 2, |B r c|) ^ 2 := by
    have hflat : (∑ r : Fin 3, ∑ c : Fin 2, |B r c| ^ 2) ≤
        (∑ r : Fin 3, ∑ c : Fin 2, |B r c|) ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun q _ ↦ abs_nonneg (B q.1 q.2)) (Finset.mem_univ p))
        (abs_nonneg _)
    simpa only [sq_abs] using hflat
  rw [dualNorm_unScionEmbedSeminorm 3 (by norm_num), mul_pow]
  norm_num at hnorm_sq hsum_sq ⊢; linarith

/-- **Intended-domain joint non-vacuity witness**: on the 2-layer `unScion` LLM parameter space
`UnScionWitnessSpace` (`Fin 2` with layers `2 × 3` hidden and `3 × 2` shared embedding),
`unScionWitnessObj` simultaneously satisfies `IsLayerwiseL0L1Smooth` (for `L1 = ![1, 1]` and
`L1 = ![0, 0]`), `IsLayerwisePL` (`μ = 1 / 4`), `0 < initSuboptimality ... unScionWitnessX0`,
and `IsDetGluonTrajectory` for `detGluonIter` driven by `detAdaptiveStepsize`. -/
theorem unScionWitness_joint :
    let m : Fin 2 → ℕ := ![2, 3]
    let n : Fin 2 → ℕ := ![3, 2]
    let hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> decide
    let hn : ∀ i, 0 < n i := fun i ↦ by fin_cases i <;> decide
    let N := unScionLLMSeminorm m n
    let hN := isDefinite_unScionLLMSeminorm hm hn
    let L0 : Fin 2 → ℝ := ![4 / 3, 3 / 2]
    let L1Pos : Fin 2 → ℝ := ![1, 1]
    let L1Zero : Fin 2 → ℝ := ![0, 0]
    let XPos := detGluonIter N hN unScionWitnessObj
      (fun _ Xk i ↦ detAdaptiveStepsize N L0 L1Pos unScionWitnessObj Xk i) unScionWitnessX0
    let XZero := detGluonIter N hN unScionWitnessObj
      (fun _ Xk i ↦ detAdaptiveStepsize N L0 L1Zero unScionWitnessObj Xk i) unScionWitnessX0
    IsLayerwiseL0L1Smooth N L0 L1Pos unScionWitnessObj ∧
      IsLayerwiseL0L1Smooth N L0 L1Zero unScionWitnessObj ∧
      IsLayerwisePL N (1 / 4) unScionWitnessObj ∧
      0 < initSuboptimality unScionWitnessObj unScionWitnessX0 ∧
      IsDetGluonTrajectory N unScionWitnessObj
        (fun k i ↦ detAdaptiveStepsize N L0 L1Pos unScionWitnessObj (XPos k) i) XPos ∧
      IsDetGluonTrajectory N unScionWitnessObj
        (fun k i ↦ detAdaptiveStepsize N L0 L1Zero unScionWitnessObj (XZero k) i) XZero := by
  intro m n hm hn N hN L0 L1Pos L1Zero XPos XZero
  have hsmooth_gen : ∀ L1 : Fin 2 → ℝ, (∀ i, 0 ≤ L1 i) →
      IsLayerwiseL0L1Smooth N L0 L1 unScionWitnessObj := fun L1 hL1 ↦ by
    rw [isLayerwiseL0L1Smooth_def]
    refine ⟨fun X ↦ (hasGradientAt_unScionWitnessObj X).differentiableAt,
      fun i ↦ ⟨by fin_cases i <;> norm_num [L0], hL1 i⟩, fun i X Y ↦ ?_⟩
    rw [layerGrad_unScionWitnessObj X i, layerGrad_unScionWitnessObj Y i]
    have hL0_bound : dualNorm (N i) (X i - Y i) ≤ L0 i * N i (X i - Y i) := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [show L0 (Fin.last 1) = 3 / 2 by norm_num [L0]]
        dsimp only [N]; rw [unScionLLMSeminorm_last]
        exact dualNorm_unScionEmbed32_le (X (Fin.last 1) - Y (Fin.last 1))
      · have hj : j = 0 := Subsingleton.elim j 0; subst hj
        rw [show L0 (Fin.castSucc 0) = 4 / 3 by norm_num [L0]]
        dsimp only [N]; rw [unScionLLMSeminorm_castSucc]
        exact dualNorm_unScionHidden23_le (X (Fin.castSucc 0) - Y (Fin.castSucc 0))
    have hextra : 0 ≤ L1 i * dualNorm (N i) (X i) * N i (X i - Y i) :=
      mul_nonneg (mul_nonneg (hL1 i) (dualNorm_nonneg (N i) (hN i) _)) (apply_nonneg (N i) _)
    rw [add_mul]; linarith
  have hpl : IsLayerwisePL N (1 / 4) unScionWitnessObj := by
    rw [isLayerwisePL_def]
    refine ⟨by norm_num, bddBelow_unScionWitnessObj, fun X ↦ ?_⟩
    rw [sInf_range_unScionWitnessObj, sub_zero, unScionWitnessObj_apply,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [layerGrad_unScionWitnessObj]
    have h0' : (2 / 3 : ℝ) * ‖X 0‖ ^ 2 ≤ dualNorm (N 0) (X 0) ^ 2 := by
      rw [show N 0 = unScionLLMSeminorm m n (Fin.castSucc 0) from rfl,
        unScionLLMSeminorm_castSucc]; exact frobenius_sq_le_unScionHidden23_sq (X 0)
    have h1' : (1 / 4 : ℝ) * ‖X 1‖ ^ 2 ≤ dualNorm (N 1) (X 1) ^ 2 := by
      rw [show N 1 = unScionLLMSeminorm m n (Fin.last 1) from rfl,
        unScionLLMSeminorm_last]; exact frobenius_sq_le_unScionEmbed32_sq (X 1)
    nlinarith [sq_nonneg ‖X 0‖, sq_nonneg ‖X 1‖]
  have hΔ : 0 < initSuboptimality unScionWitnessObj unScionWitnessX0 := by
    rw [initSuboptimality_def, sInf_range_unScionWitnessObj, sub_zero, unScionWitnessObj_apply,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hpos1 : 0 < ‖unScionWitnessX0 1‖ ^ 2 := by
      have hne : unScionWitnessX0 (Fin.last 1) ≠ 0 := fun h0 ↦ by
        have h := congrFun (congrFun h0 ⟨0, by decide⟩) ⟨0, by decide⟩
        simp only [unScionWitnessX0, WithLp.ofLp_toLp, Fin.lastCases_last, Matrix.of_apply] at h
        norm_num at h
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    nlinarith [sq_nonneg ‖unScionWitnessX0 0‖]
  have htraj : ∀ L1 : Fin 2 → ℝ, (∀ i, 0 ≤ L1 i) →
      let X := detGluonIter N hN unScionWitnessObj
        (fun _ Xk i ↦ detAdaptiveStepsize N L0 L1 unScionWitnessObj Xk i) unScionWitnessX0
      IsDetGluonTrajectory N unScionWitnessObj
        (fun k i ↦ detAdaptiveStepsize N L0 L1 unScionWitnessObj (X k) i) X := fun L1 hL1 ↦
    isDetGluonTrajectory_detGluonIter N hN unScionWitnessObj
      (fun _ Xk i ↦ detAdaptiveStepsize N L0 L1 unScionWitnessObj Xk i)
      (fun _ Xk i ↦ detAdaptiveStepsize_nonneg hN
        (fun j ↦ by fin_cases j <;> norm_num [L0]) hL1 unScionWitnessObj Xk i) unScionWitnessX0
  exact ⟨hsmooth_gen L1Pos (fun i ↦ by fin_cases i <;> norm_num [L1Pos]),
    hsmooth_gen L1Zero (fun i ↦ by fin_cases i <;> norm_num [L1Zero]),
    hpl, hΔ, htraj L1Pos (fun i ↦ by fin_cases i <;> norm_num [L1Pos]),
    htraj L1Zero (fun i ↦ by fin_cases i <;> norm_num [L1Zero])⟩

end NonVacuityWitness

end Papers.arxiv_2505_13416
