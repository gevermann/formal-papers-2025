module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Belal A. Alashqar,
   Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev, "Mirror Descent Methods with Weighting
   Scheme for Outputs for Constrained Variational Inequality Problems", arXiv:2501.04034,
   https://arxiv.org/abs/2501.04034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_04034.Defs
public import Papers.arxiv_2501_04034.FunctionalConstraints
public import Papers.arxiv_2501_04034.MirrorDescent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Convergence Rates and Counterexamples for Weighted Mirror Descent

Time-varying step-size rates (`m = 0`, `m ≥ 0`, `m ≥ 1`, `m = -1`) for Algorithm 2 from
`arXiv:2501.04034` Section 4, step-normalized telescoping for `L_F ≠ M_g`, productive-index
nonemptiness under iteration bounds, and errata counterexamples under standard Lean axioms.

## Source correspondence & errata (`main_old.tex`)
- Lines 502–617, 661–749: `funcMirrorDescent_stepNormalized_bound`,
  `funcMirrorDescent_productive_nonempty_of_iterBound`, `corollary_func_m_0`,
  `funcMirrorDescent_rate_rpow`, `funcMirrorDescent_rate_rpow_of_nonneg`,
  `funcMirrorDescent_rate_neg_one_le`, `funcMirrorDescent_rate_neg_one`.
- Errata: strict `<` in `\eqref{main_ineq_MD_func_cons}` and `\eqref{stop_criter1_alg2}` fails
  for `J = ∅` (`funcMirrorDescent_strict_lt_counterexample`); `\eqref{iter_bound_alg3}` omits
  `(m + 2) / 2` (`funcMirrorDescent_cor43_counterexample`); the remark for `m = -1` assumes
  `I = {1, ..., |I|}` (`remark_m_neg_one_sum_counterexample`), and the `m ≥ 1` proof step fails
  for `0 < m < 1` (`proof_step_rpow_counterexample`). -/

public section

open Filter Set
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2501_04034

section StepNormalizedBound
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma subgrad_sub_le_mul_diam {Q : Set E} {D : ℝ}
    (hD_bd : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D) {g : E → ℝ} {sg : E → StrongDual ℝ E} {M_g : ℝ}
    (hsg : ∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ M_g)
    {x xStar : E} (hx : x ∈ Q) (hxStar : xStar ∈ Q) : g x - g xStar ≤ M_g * D := by
  have hop := (le_abs_self (sg x (x - xStar))).trans
    ((Real.norm_eq_abs _).symm ▸ (sg x).le_opNorm (x - xStar))
  rw [map_sub] at hop; linarith [(hsg x hx).1 xStar hxStar, map_sub (sg x) xStar x,
    mul_le_mul (hsg x hx).2 (hD_bd x hx xStar hxStar) (norm_nonneg _)
      ((norm_nonneg _).trans (hsg x hx).2)]

/-- **Step-normalized telescoping inequality** for Algorithm 2 with time-varying rules
`γF k = √(2σ) / (L_F √k)` and `γg k = √(2σ) / (M_g √k)`, valid for `0 < L_F`, `0 < M_g`
(without assuming `L_F = M_g` or combined monotonicity) and any `m ≥ -1`. -/
theorem funcMirrorDescent_stepNormalized_bound {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {F : E → StrongDual ℝ E} {δ : ℝ}
    (hF_mono : IsDeltaMonotoneOn Q δ F) {L_F : ℝ} (hL : 0 < L_F) (hF_bdd : IsBoundedOpOn Q L_F F)
    {g : E → ℝ} {sg : E → StrongDual ℝ E} {M_g : ℝ} (hM_g : 0 < M_g)
    (hsg : ∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ M_g)
    {x₁ : E} (hx₁ : x₁ ∈ Q) {ε m : ℝ} (hm : -1 ≤ m) {N : ℕ} (hN : 1 ≤ N)
    {x : E} (hx : x ∈ Q) :
    let γF := mirrorDescentStepRule σ L_F; let γg := mirrorDescentStepRule σ M_g
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    (1 / L_F) * ∑ k ∈ I, (Real.sqrt k) ^ m * (F x (seq k - x) - δ) +
        (1 / M_g) * ∑ k ∈ J, (Real.sqrt k) ^ m * (g (seq k) - g x) ≤
      (1 / Real.sqrt (2 * σ)) *
        (R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) := by
  intro γF γg seq I J; let w := mirrorDescentStepRule σ 1; let s : ℝ := Real.sqrt (2 * σ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hw_eq (k : ℕ) : w k = s / Real.sqrt k := by dsimp [w, s]; simp
  have hseq_mem : ∀ k, seq k ∈ Q := funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont
  let ΔD k := bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))
  have hpart (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) {L : ℝ} (hL' : 0 < L) (a nrm : ℕ → ℝ)
      (hnrm : ∀ k ∈ S, nrm k ^ 2 ≤ L ^ 2)
      (ha : ∀ k ∈ S, a k ≤ (mirrorDescentStepRule σ L k)⁻¹ * ΔD k +
        mirrorDescentStepRule σ L k / (2 * σ) * (nrm k) ^ 2) :
      (1 / L) * ∑ k ∈ S, (Real.sqrt k) ^ m * a k ≤ s ^ m * ∑ k ∈ S, (w k) ^ (-(m + 1)) * ΔD k +
        s⁻¹ * ∑ k ∈ S, (Real.sqrt k) ^ (m - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsk : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hS k hk)
    have h1 : (1 / L) * a k ≤ (s / Real.sqrt k)⁻¹ * ΔD k + (s / Real.sqrt k) / (2 * σ) := by
      have hsq := mul_le_mul_of_nonneg_left (hnrm k hk)
        (div_nonneg (mirrorDescentStepRule_pos hσ hL' (hS k hk)).le (by positivity : 0 ≤ 2 * σ))
      refine (mul_le_mul_of_nonneg_left (by linarith [ha k hk] : a k ≤
        (mirrorDescentStepRule σ L k)⁻¹ * ΔD k + mirrorDescentStepRule σ L k / (2 * σ) * L ^ 2)
        (by positivity)).trans_eq ?_
      dsimp [s]; rw [mirrorDescentStepRule_apply]; field_simp [hL'.ne', hσ.ne']
    refine (by ring : (1 / L) * ((Real.sqrt k) ^ m * a k) = (Real.sqrt k) ^ m *
      ((1 / L) * a k)).trans_le ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
    rw [mul_add, hw_eq k, inv_div, Real.rpow_neg (by positivity),
      Real.div_rpow hs_pos.le hsk.le, inv_div, Real.rpow_add hs_pos, Real.rpow_add hsk,
      Real.rpow_one, Real.rpow_one, Real.rpow_sub hsk, Real.rpow_one,
      show 2 * σ = s ^ 2 from (Real.sq_sqrt (by positivity)).symm]
    field_simp [hs_pos.ne', hsk.ne', (Real.rpow_pos_of_pos hs_pos m).ne']
  have hI_sum := hpart I (fun k hk ↦ (mem_productiveIndices_iff.mp hk).1) hL
    (fun k ↦ F x (seq k - x) - δ) (fun k ↦ ‖F (seq k)‖)
    (fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hF_bdd.norm_le (hseq_mem k)) 2) fun k hk ↦ by
      obtain ⟨hk1, -, hgk⟩ := mem_productiveIndices_iff.mp hk
      have hs := funcMirrorDescent_one_step_productive hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁
        (mirrorDescentStepRule_pos hσ hL hk1) hk1 hgk hx
      dsimp only [ΔD] at *; linarith [hF_mono.sub_le hx (hseq_mem k)]
  have hJ_sum := hpart J (fun k hk ↦ (mem_nonProductiveIndices_iff.mp hk).1) hM_g
    (fun k ↦ g (seq k) - g x) (fun k ↦ ‖sg (seq k)‖)
    (fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hsg (seq k) (hseq_mem k)).2 2) fun k hk ↦ by
      obtain ⟨hk1, -, hgk⟩ := mem_nonProductiveIndices_iff.mp hk
      have hs := funcMirrorDescent_one_step_nonProductive hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁
        (mirrorDescentStepRule_pos hσ hM_g hk1) hk1 hgk hx
      dsimp only [ΔD] at *; linarith [(hsg (seq k) (hseq_mem k)).1 x hx,
        map_sub (sg (seq k)) x (seq k), map_sub (sg (seq k)) (seq k) x]
  have htel := mul_le_mul_of_nonneg_left (bregmanDivergence_telescope_le hψ_sc hσ.le hψ_diff hR_bd
    hseq_mem (fun k hk ↦ mirrorDescentStepRule_pos hσ zero_lt_one (Finset.mem_Icc.mp hk).1)
    (fun k hk ↦ mirrorDescentStepRule_antitone σ zero_lt_one
      (Finset.mem_Icc.mp hk).1 (Nat.le_succ k)) hm hN hx) (Real.rpow_pos_of_pos hs_pos m).le
  have hN_eq : s ^ m * (R / (w N) ^ (m + 1)) = s⁻¹ * (R * (Real.sqrt N) ^ (m + 1)) := by
    have hsN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    rw [hw_eq N, Real.div_rpow hs_pos.le hsN.le, div_div_eq_mul_div, Real.rpow_add hs_pos,
      Real.rpow_one]; field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hs_pos m).ne']
  have hsum := add_le_add hI_sum hJ_sum
  rw [add_add_add_comm, ← mul_add, ← mul_add, sum_productive_add_nonProductive,
    sum_productive_add_nonProductive] at hsum
  rw [one_div s, mul_add]; linarith [hsum, show s ^ m * ∑ k ∈ Finset.Icc 1 N,
    (w k) ^ (-(m + 1)) * ΔD k ≤ s⁻¹ * (R * (Real.sqrt N) ^ (m + 1)) from htel.trans_eq hN_eq]

/-- **Productive-index nonemptiness under an iteration bound**: under `∃ xStar ∈ Q, g xStar ≤ 0`
and `c * (M * A / (√(2σ) * √N) + M * D * (|J| / N)) ≤ ε` (`1 ≤ c`, `0 < A`, `0 < M`, `M_g ≤ M`,
`1 ≤ N`), `|J| < N`, so `I.Nonempty`. -/
theorem funcMirrorDescent_productive_nonempty_of_iterBound {Q : Set E} {ψ : E → ℝ} {D : ℝ}
    (hD_bd : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D) {F : E → StrongDual ℝ E} {g : E → ℝ}
    {sg : E → StrongDual ℝ E} {M_g : ℝ}
    (hsg : ∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ M_g)
    (hfeas : ∃ xStar ∈ Q, g xStar ≤ 0) {x₁ : E} (hx₁ : x₁ ∈ Q) (γF γg : ℕ → ℝ)
    {σ M A c ε : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hMg_le : M_g ≤ M) (hA : 0 < A) (hc : 1 ≤ c)
    {N : ℕ} (hN : 1 ≤ N)
    (hiter :
      let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
      c * (M * A / (Real.sqrt (2 * σ) * Real.sqrt N) +
        M * D * (((nonProductiveIndices g ε seq N).card : ℝ) / N)) ≤ ε) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    (nonProductiveIndices g ε seq N).card < N ∧ (productiveIndices g ε seq N).Nonempty := by
  intro seq; let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
  have hcard := Finset.card_union_of_disjoint (productive_disjoint_nonProductive g ε seq N)
  rw [productive_union_nonProductive, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hI_ne : I.Nonempty := by_contra fun hI_empty ↦ by
    have h0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hI_empty)
    have hJN : J.card = N := by dsimp only [I, J] at hcard h0 ⊢; omega
    have hD0 : 0 ≤ D := (norm_nonneg (x₁ - x₁)).trans (hD_bd x₁ hx₁ x₁ hx₁)
    dsimp only at hiter; rw [hJN, div_self (by positivity), mul_one] at hiter
    obtain ⟨xStar, hxStar, hgStar⟩ := hfeas
    have hgx1 := (funcMirrorDescentIter_one Q ψ F g sg γF γg ε x₁).symm ▸
      subgrad_sub_le_mul_diam hD_bd hsg hx₁ hxStar
    linarith [mul_le_mul_of_nonneg_right hMg_le hD0, le_mul_of_one_le_left
      (by positivity : 0 ≤ M * A / (Real.sqrt (2 * σ) * Real.sqrt N) + M * D) hc,
      (lt_of_not_ge fun hle ↦ hI_empty ⟨1, mem_productiveIndices_iff.mpr ⟨le_rfl, hN, hle⟩⟩ :
        ε < g (seq 1)), (by positivity : 0 < M * A / (Real.sqrt (2 * σ) * Real.sqrt N))]
  exact ⟨by have h0 := Finset.card_pos.mpr hI_ne; dsimp only [I, J] at hcard h0 ⊢; omega, hI_ne⟩

end StepNormalizedBound

section RateBounds

/-- **Strict integral-comparison lower bound** for `0 < m` and `1 ≤ N`:
`2 * (Real.sqrt N) ^ (m + 2) / (m + 2) < ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m`. -/
theorem strict_two_div_add_two_mul_rpow_lt_sum_sqrt_rpow {m : ℝ} (hm : 0 < m) {N : ℕ}
    (hN : 1 ≤ N) :
    2 * (Real.sqrt N) ^ (m + 2) / (m + 2) < ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m := by
  let p : ℝ := (m + 2) / 2; have hp_gt : 1 < p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hmvt (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) ^ p - ((k : ℝ) - 1) ^ p) / p ≤ (k : ℝ) ^ (p - 1) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun x ↦ p * x ^ (p - 1)) (by linarith : (k : ℝ) - 1 < k)
      (Real.continuous_rpow_const (by linarith)).continuousOn
      fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
    rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, div_one] at hslope
    rw [div_le_iff₀ hp_pos, ← hslope, mul_comm]; exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by linarith [hc.1]) hc.2.le (by linarith)) hp_pos.le
  refine lt_of_eq_of_lt ?_ (Finset.sum_lt_sum (s := Finset.Icc 1 N) (fun k hk ↦
    (show (k : ℝ) ^ (p - 1) = (Real.sqrt k) ^ m by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg k)]; congr 1; dsimp [p]; ring) ▸
      hmvt k (Finset.mem_Icc.mp hk).1)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by
      simpa [Real.zero_rpow hp_pos.ne', inv_lt_one_iff₀] using Or.inr hp_gt⟩)
  rw [← Finset.sum_div, show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, show ∑ x ∈ Finset.range N,
    (((1 + x : ℕ) : ℝ) ^ p - (((1 + x : ℕ) : ℝ) - 1) ^ p) = (N : ℝ) ^ p by
      simpa [Nat.cast_add, add_comm 1, Real.zero_rpow hp_pos.ne'] using
        Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ p) N, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg N), show (1 / 2 : ℝ) * (m + 2) = p by dsimp [p]; ring]
  dsimp [p]; field_simp

private lemma weightedAvg_mirrorDescentStepRule_sub_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ L_F : ℝ} {I : Finset ℕ} (hI : I.Nonempty) (hσ : 0 < σ) (hL : 0 < L_F)
    (hI_pos : ∀ k ∈ I, 1 ≤ k) (m δ : ℝ) (seq : ℕ → E) (F : E → StrongDual ℝ E) (x : E) :
    let γF := mirrorDescentStepRule σ L_F
    (∑ k ∈ I, (Real.sqrt k) ^ m) * (F x (weightedAvg I γF m seq - x) - δ) =
      ∑ k ∈ I, (Real.sqrt k) ^ m * (F x (seq k - x) - δ) := by
  intro γF; let S_I := ∑ k ∈ I, (Real.sqrt k) ^ m; let c : ℝ := Real.sqrt (2 * σ) / L_F
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcm0 : c ^ (-m) ≠ 0 := (Real.rpow_pos_of_pos hc_pos (-m)).ne'
  have hγF_rpow (k) (hk : k ∈ I) : (γF k) ^ (-m) = c ^ (-m) * (Real.sqrt k) ^ m := by
    have hsk : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hI_pos k hk)
    rw [show γF k = c * (Real.sqrt k)⁻¹ by dsimp [γF, c]; simp; ring,
      Real.mul_rpow hc_pos.le (inv_nonneg.mpr hsk.le), ← Real.rpow_neg_one,
      ← Real.rpow_mul hsk.le, neg_one_mul, neg_neg]
  have hS_I_pos : 0 < S_I := Finset.sum_pos (fun k hk ↦
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hI_pos k hk)) m) hI
  have hden : ∑ k ∈ I, (γF k) ^ (-m) = c ^ (-m) * S_I := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hγF_rpow
  rw [weightedAvg_sub_apply (by rw [hden]; exact mul_ne_zero hcm0 hS_I_pos.ne'), hden,
    show ∑ k ∈ I, (γF k) ^ (-m) * F x (seq k - x) =
      c ^ (-m) * ∑ k ∈ I, (Real.sqrt k) ^ m * F x (seq k - x) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hγF_rpow k hk, mul_assoc],
    mul_inv, mul_assoc, mul_left_comm S_I⁻¹, inv_mul_cancel_left₀ hcm0]
  change S_I * (S_I⁻¹ * ∑ k ∈ I, (Real.sqrt k) ^ m * F x (seq k - x) - δ) = _
  rw [mul_sub, mul_inv_cancel_left₀ hS_I_pos.ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S_I]

section RateCorollaries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} (hQ_comp : IsCompact Q)
  {ψ : E → ℝ} (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
  (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R D : ℝ}
  (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R)
  (hD_bd : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D) {F : E → StrongDual ℝ E} (hF_cont : ContinuousOn F Q)
  {δ : ℝ} (hF_mono : IsDeltaMonotoneOn Q δ F) {L_F : ℝ} (hL : 0 < L_F)
  (hF_bdd : IsBoundedOpOn Q L_F F) {g : E → ℝ} (hg_conv : ConvexOn ℝ Q g)
  {sg : E → StrongDual ℝ E} {M_g : ℝ} (hMg : 0 < M_g)
  (hsg : ∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ M_g)
  (hfeas : ∃ xStar ∈ Q, g xStar ≤ 0) {x₁ : E} (hx₁ : x₁ ∈ Q)

section Unified
include hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_cont hF_mono hL hF_bdd hMg hsg hfeas hx₁

private lemma funcMirrorDescent_rate_unified {ε m : ℝ} (hε : 0 < ε) (hm : -1 ≤ m) {N : ℕ}
    (hN : 1 ≤ N) (hI_ne : (productiveIndices g ε (funcMirrorDescentIter Q ψ F g sg
      (mirrorDescentStepRule σ L_F) (mirrorDescentStepRule σ M_g) ε x₁) N).Nonempty) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    let M := max L_F M_g; let S_I := ∑ k ∈ I, (Real.sqrt k) ^ m
    let S_J := ∑ k ∈ J, (Real.sqrt k) ^ m; let S_all := ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m
    let xHat := weightedAvg I γF m seq
    restrictedGap Q F xHat ≤ S_I⁻¹ * (M / Real.sqrt (2 * σ) * (R * (Real.sqrt N) ^ (m + 1) +
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) + M * D * S_J) + δ ∧
    (M / Real.sqrt (2 * σ) * (R * (Real.sqrt N) ^ (m + 1) +
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) + M * D * S_J < ε * S_all →
      restrictedGap Q F xHat < ε + δ) := by
  intro γF seq I J M S_I S_J S_all xHat; have hM : 0 < M := lt_of_lt_of_le hL (le_max_left _ _)
  let B := R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)
  have hS_I_pos : 0 < S_I := Finset.sum_pos (fun k hk ↦ Real.rpow_pos_of_pos
    (Real.sqrt_pos.mpr (by exact_mod_cast (mem_productiveIndices_iff.mp hk).1)) m) hI_ne
  have hS_J0 : 0 ≤ S_J := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) m
  obtain ⟨xStar, hxStar, hgStar⟩ := hfeas
  have hpt : ∀ x ∈ Q, 0 ≤ F x (xHat - x) - δ → S_I * (F x (xHat - x) - δ) ≤
      M / Real.sqrt (2 * σ) * B + (M * D - ε) * S_J := fun x hx hnn ↦ by
    have hnormM := mul_le_mul_of_nonneg_left (funcMirrorDescent_stepNormalized_bound hQ_comp
      hψ_cont hψ_sc hσ hψ_diff hR_bd hF_mono hL hF_bdd hMg hsg hx₁ (ε := ε) hm hN hx) hM.le
    rw [mul_add, show M * (1 / Real.sqrt (2 * σ) * B) = M / Real.sqrt (2 * σ) * B by ring]
      at hnormM
    have hI_le : S_I * (F x (xHat - x) - δ) ≤
        M * ((1 / L_F) * ∑ k ∈ I, (Real.sqrt k) ^ m * (F x (seq k - x) - δ)) := by
      rw [← weightedAvg_mirrorDescentStepRule_sub_apply hI_ne hσ hL
        (fun k hk ↦ (mem_productiveIndices_iff.mp hk).1) m δ seq F x,
        show M * ((1 / L_F) * (S_I * (F x (weightedAvg I γF m seq - x) - δ))) =
          (M / L_F) * (S_I * (F x (xHat - x) - δ)) by dsimp [γF, xHat]; ring]
      exact le_mul_of_one_le_left (mul_nonneg hS_I_pos.le hnn)
        ((one_le_div hL).mpr (le_max_left _ _))
    have hJ1 : (ε - M_g * D) * S_J ≤ ∑ k ∈ J, (Real.sqrt k) ^ m * (g (seq k) - g x) := by
      have := subgrad_sub_le_mul_diam hD_bd hsg hx hxStar; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_left (by
        linarith [(mem_nonProductiveIndices_iff.mp hk).2.2])
        (Real.rpow_nonneg (Real.sqrt_nonneg _) m)).trans_eq' (mul_comm _ _)
    have hεM := le_mul_of_one_le_left hε.le ((one_le_div hMg).mpr (le_max_right L_F M_g))
    linarith [mul_le_mul_of_nonneg_left hJ1 (div_nonneg hM.le hMg.le),
      mul_le_mul_of_nonneg_right (by linarith : ε - M * D ≤ M / M_g * ε - M * D) hS_J0,
      show (M / M_g * ε - M * D) * S_J = M / M_g * ((ε - M_g * D) * S_J) by field_simp [hMg.ne'],
      show M * ((1 / M_g) * ∑ k ∈ J, (Real.sqrt k) ^ m * (g (seq k) - g x)) =
        M / M_g * ∑ k ∈ J, (Real.sqrt k) ^ m * (g (seq k) - g x) by ring]
  have hnum0 : 0 ≤ M / Real.sqrt (2 * σ) * B + M * D * S_J := by
    have := (bregmanDivergence_self ψ x₁).symm ▸ hR_bd x₁ hx₁ x₁ hx₁
    have := (norm_nonneg (x₁ - x₁)).trans (hD_bd x₁ hx₁ x₁ hx₁)
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 1 N) ↦
      Real.rpow_nonneg (Real.sqrt_nonneg k) (m - 1); positivity
  refine ⟨(restrictedGap_le_iff hQ_comp ⟨x₁, hx₁⟩ hF_cont).mpr fun x hx ↦ ?_,
    fun hstrict ↦ (restrictedGap_lt_iff hQ_comp ⟨x₁, hx₁⟩ hF_cont).mpr fun x hx ↦ ?_⟩
  · rcases le_or_gt 0 (F x (xHat - x) - δ) with hnn | hneg
    · rw [← sub_le_iff_le_add, inv_mul_eq_div, le_div_iff₀' hS_I_pos]
      linarith [hpt x hx hnn, mul_nonneg hε.le hS_J0]
    · linarith [mul_nonneg (inv_nonneg.mpr hS_I_pos.le) hnum0]
  · rcases le_or_gt 0 (F x (xHat - x) - δ) with hnn | hneg
    · have hsp := sum_productive_add_nonProductive g ε seq N fun k ↦ (Real.sqrt k) ^ m
      exact sub_lt_iff_lt_add.mp (lt_of_mul_lt_mul_left (by
        linarith [hpt x hx hnn, show (M * D - ε) * S_J = M * D * S_J - ε * S_J by ring,
          show ε * S_all = ε * S_I + ε * S_J by dsimp [S_all, S_I, S_J]; rw [← hsp]; ring] :
        S_I * (F x (xHat - x) - δ) < S_I * ε) hS_I_pos.le)
    · linarith

include hg_conv

private lemma funcMirrorDescent_rate_nonneg_aux {ε m A : ℝ} (hε : 0 < ε) (hm : 0 ≤ m)
    (hA : 0 < A) {N : ℕ} (hN : 1 ≤ N)
    (hstrict : max L_F M_g / Real.sqrt (2 * σ) * (R * (Real.sqrt N) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) + ε * (2 * (Real.sqrt N) ^ (m + 2) /
        (m + 2)) < max L_F M_g / Real.sqrt (2 * σ) * (A * (Real.sqrt N) ^ (m + 1)) +
        ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m)
    (hiter : ((m + 2) / 2) * (max L_F M_g * A / (Real.sqrt (2 * σ) * Real.sqrt N) +
        max L_F M_g * D * (((nonProductiveIndices g ε (funcMirrorDescentIter Q ψ F g sg
          (mirrorDescentStepRule σ L_F) (mirrorDescentStepRule σ M_g) ε x₁) N).card : ℝ) / N))
        ≤ ε) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let xHat := weightedAvg I γF m seq
    I.Nonempty ∧ restrictedGap Q F xHat < ε + δ ∧ g xHat ≤ ε := by
  intro γF seq I xHat; let J := nonProductiveIndices g ε seq N; let M := max L_F M_g
  have hM : 0 < M := lt_of_lt_of_le hL (le_max_left _ _)
  have hD0 : 0 ≤ D := (norm_nonneg (x₁ - x₁)).trans (hD_bd x₁ hx₁ x₁ hx₁)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hsN_pos := Real.sqrt_pos.mpr hN_pos
  have hne := (funcMirrorDescent_productive_nonempty_of_iterBound (ψ := ψ) (F := F) (ε := ε)
    hD_bd hsg hfeas hx₁ _ (mirrorDescentStepRule σ M_g) hσ hM (le_max_right L_F M_g) hA
    (by linarith : 1 ≤ (m + 2) / 2) hN hiter).2
  have huni := (funcMirrorDescent_rate_unified hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd
    hF_cont hF_mono hL hF_bdd hMg hsg hfeas hx₁ hε (by linarith : -1 ≤ m) hN hne).2
  have hS_J_le : ∑ k ∈ J, (Real.sqrt k) ^ m ≤ (J.card : ℝ) * (Real.sqrt N) ^ m :=
    (Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (mem_nonProductiveIndices_iff.mp hk).2.1)) hm).trans_eq
      (by dsimp [J]; simp)
  have hmulW : M / Real.sqrt (2 * σ) * (A * (Real.sqrt N) ^ (m + 1)) +
      M * D * ((J.card : ℝ) * (Real.sqrt N) ^ m) ≤
      (2 * (Real.sqrt N) ^ (m + 2) / (m + 2)) * ε := by
    have hp2 : (Real.sqrt N) ^ (m + 2) = (Real.sqrt N) ^ (m + 1) * Real.sqrt N := by
      rw [show m + 2 = (m + 1) + 1 by ring, Real.rpow_add hsN_pos, Real.rpow_one]
    have hpN : (Real.sqrt N) ^ (m + 2) = (N : ℝ) * (Real.sqrt N) ^ m := by
      rw [show m + 2 = 2 + m by ring, Real.rpow_add hsN_pos]; simp [hN_pos.le]
    refine (mul_le_mul_of_nonneg_left hiter (by positivity)).trans_eq' ?_
    dsimp only [M, J, seq, γF]; rw [← mul_assoc, show 2 * (Real.sqrt N) ^ (m + 2) / (m + 2) *
      ((m + 2) / 2) = (Real.sqrt N) ^ (m + 2) by field_simp [show m + 2 ≠ 0 by linarith],
      mul_add]; nth_rw 1 [hp2]; rw [hpN]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)).ne', hsN_pos.ne', hN_pos.ne']
  exact ⟨hne, huni (by linarith [mul_le_mul_of_nonneg_left hS_J_le (mul_nonneg hM.le hD0)]),
    maxConstraint_weightedAvg_le_eps hQ_comp hψ_cont hg_conv hx₁
      (fun k hk ↦ mirrorDescentStepRule_pos hσ hL (mem_productiveIndices_iff.mp hk).1) m hne⟩

/-- **Optimal convergence rate for `m = 0`** (`corollary_func_m_0`, generalized to
`L_F, M_g > 0`): under `M * (2 + R) / (√(2σ) * √N) + M * D * (|J| / N) ≤ ε` with
`M = max L_F M_g`, `I.Nonempty`, `Gap(xBar) < ε + δ`, and `g xBar ≤ ε`. -/
theorem corollary_func_m_0 {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    (hiter :
      let seq := funcMirrorDescentIter Q ψ F g sg (mirrorDescentStepRule σ L_F)
        (mirrorDescentStepRule σ M_g) ε x₁
      max L_F M_g * (2 + R) / (Real.sqrt (2 * σ) * Real.sqrt N) +
        max L_F M_g * D * (((nonProductiveIndices g ε seq N).card : ℝ) / N) ≤ ε) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let xBar := weightedAvg I γF 0 seq
    I.Nonempty ∧ restrictedGap Q F xBar < ε + δ ∧ g xBar ≤ ε := by
  have hR0 : 0 ≤ R := by simpa [bregmanDivergence_self] using hR_bd x₁ hx₁ x₁ hx₁
  refine funcMirrorDescent_rate_nonneg_aux hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_cont
    hF_mono hL hF_bdd hg_conv hMg hsg hfeas hx₁ hε le_rfl (by linarith : 0 < 2 + R) hN ?_
    (by simpa only [zero_add, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using hiter)
  simp only [zero_add, zero_sub, Real.rpow_one, Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg N),
    Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  linarith [mul_lt_mul_of_pos_left (by
      simp_rw [Real.rpow_neg_one]; linarith [sum_inv_sqrt_lt_two_mul_sqrt hN] :
      R * Real.sqrt N + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (-1 : ℝ) < (2 + R) * Real.sqrt N)
    (div_pos (lt_of_lt_of_le hL (le_max_left L_F M_g))
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)))]

/-- **Repaired convergence rate for `1 ≤ m`** (`\eqref{iter_bound_alg3}`): with `(m + 2) / 2`
restored, `((m + 2) / 2) * (M * (1 + R) / (√(2σ) * √N) + M * D * (|J| / N)) ≤ ε` yields
`I.Nonempty`, `Gap(xHat) < ε + δ`, and `g xHat ≤ ε`. -/
theorem funcMirrorDescent_rate_rpow {ε m : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N)
    (hiter :
      let seq := funcMirrorDescentIter Q ψ F g sg (mirrorDescentStepRule σ L_F)
        (mirrorDescentStepRule σ M_g) ε x₁
      ((m + 2) / 2) * (max L_F M_g * (1 + R) / (Real.sqrt (2 * σ) * Real.sqrt N) +
        max L_F M_g * D * (((nonProductiveIndices g ε seq N).card : ℝ) / N)) ≤ ε) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let xHat := weightedAvg I γF m seq
    I.Nonempty ∧ restrictedGap Q F xHat < ε + δ ∧ g xHat ≤ ε := by
  have hR0 : 0 ≤ R := by simpa [bregmanDivergence_self] using hR_bd x₁ hx₁ x₁ hx₁
  refine funcMirrorDescent_rate_nonneg_aux hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_cont
    hF_mono hL hF_bdd hg_conv hMg hsg hfeas hx₁ hε (by linarith) (by linarith) hN ?_ hiter
  linarith [mul_le_mul_of_nonneg_left (by linarith [sum_sqrt_rpow_sub_one_le hm hN] :
      R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤
        (1 + R) * (Real.sqrt N) ^ (m + 1))
    (div_nonneg (lt_of_lt_of_le hL (le_max_left L_F M_g)).le (Real.sqrt_nonneg (2 * σ))),
    mul_lt_mul_of_pos_left
      (strict_two_div_add_two_mul_rpow_lt_sum_sqrt_rpow (by linarith : 0 < m) hN) hε]

/-- **Repaired convergence rate for `0 ≤ m`** (replacing `1 + R` by `2 + R` and restoring
`(m + 2) / 2`): covers all `0 ≤ m`, reducing `m = 0` directly to `corollary_func_m_0`. -/
theorem funcMirrorDescent_rate_rpow_of_nonneg {ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) {N : ℕ}
    (hN : 1 ≤ N)
    (hiter :
      let seq := funcMirrorDescentIter Q ψ F g sg (mirrorDescentStepRule σ L_F)
        (mirrorDescentStepRule σ M_g) ε x₁
      ((m + 2) / 2) * (max L_F M_g * (2 + R) / (Real.sqrt (2 * σ) * Real.sqrt N) +
        max L_F M_g * D * (((nonProductiveIndices g ε seq N).card : ℝ) / N)) ≤ ε) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let xHat := weightedAvg I γF m seq
    I.Nonempty ∧ restrictedGap Q F xHat < ε + δ ∧ g xHat ≤ ε := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · exact corollary_func_m_0 hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_cont hF_mono hL
      hF_bdd hg_conv hMg hsg hfeas hx₁ hε hN
      (by simpa only [zero_add, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using hiter)
  · have hR0 : 0 ≤ R := by simpa [bregmanDivergence_self] using hR_bd x₁ hx₁ x₁ hx₁
    refine funcMirrorDescent_rate_nonneg_aux hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_cont
      hF_mono hL hF_bdd hg_conv hMg hsg hfeas hx₁ hε hm (by linarith) hN ?_ hiter
    linarith [mul_le_mul_of_nonneg_left (by linarith [sum_sqrt_rpow_sub_one_le_of_nonneg hm hN] :
        R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤
          (2 + R) * (Real.sqrt N) ^ (m + 1))
      (div_nonneg (lt_of_lt_of_le hL (le_max_left L_F M_g)).le (Real.sqrt_nonneg (2 * σ))),
      mul_lt_mul_of_pos_left (strict_two_div_add_two_mul_rpow_lt_sum_sqrt_rpow hm_pos hN) hε]

/-- **Repaired denominator-form rate for `m = -1`**: assuming `I.Nonempty`, `Gap(xHat)` obeys the
explicit `(∑ k ∈ I, (√k)⁻¹)⁻¹` bound and `g xHat ≤ ε`. -/
theorem funcMirrorDescent_rate_neg_one_le {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    (hI_ne : (productiveIndices g ε (funcMirrorDescentIter Q ψ F g sg
      (mirrorDescentStepRule σ L_F) (mirrorDescentStepRule σ M_g) ε x₁) N).Nonempty) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    let xHat := weightedAvg I γF (-1) seq
    restrictedGap Q F xHat ≤ (∑ k ∈ I, (Real.sqrt k)⁻¹)⁻¹ * (max L_F M_g / Real.sqrt (2 * σ) *
      (1 + R + Real.log N + Real.sqrt (2 * σ) * D * ∑ k ∈ J, (Real.sqrt k)⁻¹)) + δ ∧
      g xHat ≤ ε := by
  intro γF seq I J xHat
  have huni := (funcMirrorDescent_rate_unified hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd
    hF_cont hF_mono hL hF_bdd hMg hsg hfeas hx₁ hε (le_rfl : (-1 : ℝ) ≤ -1) hN hI_ne).1
  simp only [Real.rpow_neg_one] at huni; rw [neg_add_cancel, Real.rpow_zero, mul_one] at huni
  have hsum : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ ((-1 : ℝ) - 1) ≤ 1 + Real.log N :=
    (Finset.sum_congr rfl fun (k : ℕ) _ ↦ show (Real.sqrt k) ^ ((-1 : ℝ) - 1) = (k : ℝ)⁻¹ by
      rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg (Real.sqrt_nonneg _),
        Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg k)]).trans_le (sum_Icc_inv_le_one_add_log N)
  exact ⟨huni.trans (add_le_add (mul_le_mul_of_nonneg_left (by
      nth_rw 2 [mul_add]; refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg
        (lt_of_lt_of_le hL (le_max_left _ _)).le (Real.sqrt_nonneg _)))
        (le_of_eq (by dsimp only [J, seq, γF]; field_simp
          [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)).ne'])))
    (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg k)))) le_rfl),
    maxConstraint_weightedAvg_le_eps hQ_comp hψ_cont hg_conv hx₁
      (fun k hk ↦ mirrorDescentStepRule_pos hσ hL (mem_productiveIndices_iff.mp hk).1) (-1) hI_ne⟩

/-- **Repaired strict convergence rate for `m = -1`**: under the valid threshold using
`∑_{k ∈ I} (√k)⁻¹`, `I.Nonempty` holds automatically together with `Gap(xHat) < ε + δ` and
`g xHat ≤ ε`. -/
theorem funcMirrorDescent_rate_neg_one {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    (hiter :
      let seq := funcMirrorDescentIter Q ψ F g sg (mirrorDescentStepRule σ L_F)
        (mirrorDescentStepRule σ M_g) ε x₁
      max L_F M_g / Real.sqrt (2 * σ) * (1 + R + Real.log N +
        Real.sqrt (2 * σ) * D * ∑ k ∈ nonProductiveIndices g ε seq N, (Real.sqrt k)⁻¹) <
        ε * ∑ k ∈ productiveIndices g ε seq N, (Real.sqrt k)⁻¹) :
    let γF := mirrorDescentStepRule σ L_F
    let seq := funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁
    let I := productiveIndices g ε seq N; let xHat := weightedAvg I γF (-1) seq
    I.Nonempty ∧ restrictedGap Q F xHat < ε + δ ∧ g xHat ≤ ε := by
  intro γF seq I xHat; let J := nonProductiveIndices g ε seq N
  have := lt_of_lt_of_le hL (le_max_left L_F M_g)
  have := (bregmanDivergence_self ψ x₁).symm ▸ hR_bd x₁ hx₁ x₁ hx₁
  have := (norm_nonneg (x₁ - x₁)).trans (hD_bd x₁ hx₁ x₁ hx₁)
  have hSI_pos : 0 < ∑ k ∈ I, (Real.sqrt k)⁻¹ := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hN)
    have := Finset.sum_nonneg fun k (_ : k ∈ J) ↦ inv_nonneg.mpr (Real.sqrt_nonneg k)
    nlinarith [(by positivity : 0 < max L_F M_g / Real.sqrt (2 * σ) * (1 + R + Real.log N +
      Real.sqrt (2 * σ) * D * ∑ k ∈ J, (Real.sqrt k)⁻¹)).trans hiter]
  have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0, Finset.sum_empty] at hSI_pos; exact lt_irrefl 0 hSI_pos
  have hle := funcMirrorDescent_rate_neg_one_le hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd
    hF_cont hF_mono hL hF_bdd hg_conv hMg hsg hfeas hx₁ hε hN hI_ne
  exact ⟨hI_ne, by
    have := (inv_mul_lt_iff₀ hSI_pos).mpr (by rw [mul_comm]; exact hiter)
    linarith [hle.1], hle.2⟩

end Unified
end RateCorollaries
end RateBounds

section ErrataCounterexamples

/-- **Erratum (`\eqref{main_ineq_MD_func_cons}` and `\eqref{stop_criter1_alg2}` strict `<`
fails when `J = ∅`)**: on `E = ℝ`, `Q = [0, 1]`, `ψ x = x ^ 2 / 2`, `F x = (-1 - δ * x) • id`
(`0 ≤ δ`), `g x = x - 1`, `sg _ = id`, `N = 1`, `x₁ = 0`, `γF = γg = 1`, `m = 0`:
at `ε = 1 / 2`, `I = {1}`, `J = ∅`, and `restrictedGap Q F xHat = 1 + δ` equals the RHS;
at `ε = 1`, `\eqref{stop_criter1_alg2}` holds (`1 ≥ 1`), yet strict `<` fails. -/
theorem funcMirrorDescent_strict_lt_counterexample {δ : ℝ} (hδ : 0 ≤ δ) :
    let Q : Set ℝ := Set.Icc 0 1; let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let F : ℝ → StrongDual ℝ ℝ := fun x ↦ (-1 - δ * x) • ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → ℝ := fun x ↦ x - 1
    let sg : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let γF : ℕ → ℝ := fun _ ↦ 1; let γg : ℕ → ℝ := fun _ ↦ 1
    let seqHalf := funcMirrorDescentIter Q ψ F g sg γF γg (1 / 2) 0
    let IHalf := productiveIndices g (1 / 2) seqHalf 1
    let JHalf := nonProductiveIndices g (1 / 2) seqHalf 1
    let γHalf := combinedStepSize g (1 / 2) seqHalf γF γg
    let seqOne := funcMirrorDescentIter Q ψ F g sg γF γg 1 0
    let IOne := productiveIndices g 1 seqOne 1; let JOne := nonProductiveIndices g 1 seqOne 1
    let γOne := combinedStepSize g 1 seqOne γF γg
    IsCompact Q ∧ Convex ℝ Q ∧ ContinuousOn ψ Q ∧ StrongConvexOn Q 1 ψ ∧
      (∀ z ∈ Q, DifferentiableAt ℝ ψ z) ∧ (∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ 1 / 2) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ 1) ∧ ContinuousOn F Q ∧ IsDeltaMonotoneOn Q δ F ∧
      IsBoundedOpOn Q (1 + δ) F ∧ ConvexOn ℝ Q g ∧
      (∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ 1) ∧
      (IsMintyVISol Q F 1 ∧ g 1 ≤ 0) ∧ (0 : ℝ) ∈ Q ∧ IHalf = ({1} : Finset ℕ) ∧ JHalf = ∅ ∧
      restrictedGap Q F (weightedAvg IHalf γF 0 seqHalf) = 1 + δ ∧
      (∑ k ∈ IHalf, (γF k) ^ (-(0 : ℝ)))⁻¹ * ((1 / 2 : ℝ) / (γHalf 1) ^ ((0 : ℝ) + 1) +
        (2 * (1 : ℝ))⁻¹ * ∑ k ∈ IHalf, ‖F (seqHalf k)‖ ^ 2 / (γF k) ^ ((0 : ℝ) - 1) +
        (2 * (1 : ℝ))⁻¹ * ∑ k ∈ JHalf, ‖sg (seqHalf k)‖ ^ 2 / (γg k) ^ ((0 : ℝ) - 1) -
        (1 / 2 - 1 * 1) * ∑ k ∈ JHalf, (γg k) ^ (-(0 : ℝ))) + δ = 1 + δ ∧
      IOne = ({1} : Finset ℕ) ∧ JOne = ∅ ∧
      ((1 : ℝ) * 1 * ∑ k ∈ IOne, (γF k) ^ (-(0 : ℝ)) ≥ (1 / 2 : ℝ) / (γOne 1) ^ ((0 : ℝ) + 1) +
        (2 * (1 : ℝ))⁻¹ * ∑ k ∈ IOne, ‖F (seqOne k)‖ ^ 2 / (γF k) ^ ((0 : ℝ) - 1) +
        (2 * (1 : ℝ))⁻¹ * ∑ k ∈ JOne, ‖sg (seqOne k)‖ ^ 2 / (γg k) ^ ((0 : ℝ) - 1) +
        (1 * 1 - 1) * ∑ k ∈ Finset.Icc 1 1, (γOne k) ^ (-(0 : ℝ))) ∧
      ¬ (restrictedGap Q F (weightedAvg IOne γF 0 seqOne) < 1 + δ) := by
  intro Q ψ F g sg γF γg seqHalf IHalf JHalf γHalf seqOne IOne JOne γOne
  have hQ_conv : Convex ℝ Q := convex_Icc 0 1
  have hψ_eq : ψ = fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by ext z; simp [ψ, Real.norm_eq_abs]
  have hD_bd : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ 1 := fun x hx y hy ↦ by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hF_cont : ContinuousOn F Q := by dsimp [F]; fun_prop
  have hI_eq (ε : ℝ) (hε : -1 ≤ ε) :
      productiveIndices g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε 0) 1 = {1} := Finset.ext
    fun k ↦ by simp only [mem_productiveIndices_iff, Finset.mem_singleton]; exact
      ⟨fun _ ↦ by omega, fun h ↦ by subst h; simp [g]; linarith⟩
  have hJ_eq (ε : ℝ) (hε : -1 ≤ ε) :
      nonProductiveIndices g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε 0) 1 = ∅ :=
    Finset.ext fun k ↦ by
      simp only [mem_nonProductiveIndices_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _ _; rcases (by omega : k = 1) with rfl; simp [g]; linarith
  have havg (ε : ℝ) (hε : -1 ≤ ε) : weightedAvg (productiveIndices g ε (funcMirrorDescentIter
      Q ψ F g sg γF γg ε 0) 1) γF 0 (funcMirrorDescentIter Q ψ F g sg γF γg ε 0) = 0 := by
    rw [hI_eq ε hε, weightedAvg_def]; simp [γF]
  have hgap0 : restrictedGap Q F (0 : ℝ) = 1 + δ := le_antisymm
    ((restrictedGap_le_iff isCompact_Icc ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hF_cont).mpr fun u hu ↦ by
      simp only [F, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, zero_sub]
      nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left (by nlinarith [hu.1, hu.2] : u ^ 2 ≤ 1)
        hδ]) <| by simpa [F, add_comm] using
      le_restrictedGap (0 : ℝ) isCompact_Icc hF_cont (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Q)
  refine ⟨isCompact_Icc, hQ_conv, (continuous_const.mul (continuous_pow 2)).continuousOn,
    hψ_eq ▸ Optimization.strongConvexOn_half_norm_sq hQ_conv,
    fun z _ ↦ hψ_eq ▸ (hasFDerivAt_half_norm_sq z).differentiableAt, fun x hx y hy ↦ by
      rw [hψ_eq, bregmanDivergence_half_norm_sq]
      nlinarith [hD_bd x hx y hy, norm_nonneg (x - y)],
    hD_bd, hF_cont, isDeltaMonotoneOn_iff.mpr fun x hx y hy ↦ by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, F]
      nlinarith [(sq_abs (y - x)).symm ▸
        pow_le_one₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hD_bd y hy x hx)],
    isBoundedOpOn_iff.mpr fun x hx ↦ by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by nlinarith [hx.1])]; nlinarith [hx.2],
    ⟨hQ_conv, fun x _ y _ a b _ _ hab ↦ by simp only [g, smul_eq_mul]; nlinarith⟩,
    fun x _ ↦ ⟨fun y _ ↦ by simp [g, sg], by simp [sg, ContinuousLinearMap.norm_id]⟩,
    ⟨isMintyVISol_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, fun x hx ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, F]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) (by linarith [hx.2])⟩,
      by norm_num [g]⟩, ⟨le_rfl, zero_le_one⟩, hI_eq (1 / 2) (by norm_num),
    hJ_eq (1 / 2) (by norm_num), by rw [havg _ (by norm_num), hgap0],
    by dsimp only [IHalf, JHalf, γHalf, seqHalf]; rw [hI_eq _ (by norm_num),
         hJ_eq _ (by norm_num), combinedStepSize_of_le g _ γF γg (by simp [g]; norm_num)]
       simp [funcMirrorDescentIter_one, F, norm_smul, ContinuousLinearMap.norm_id, γF]; norm_num,
    hI_eq 1 (by norm_num), hJ_eq 1 (by norm_num),
    by dsimp only [IOne, JOne, γOne, seqOne]; rw [hI_eq _ (by norm_num), hJ_eq _ (by norm_num),
         Finset.Icc_self, combinedStepSize_of_le g _ γF γg (by norm_num [g])]
       simp [funcMirrorDescentIter_one, F, norm_smul, ContinuousLinearMap.norm_id, γF]; norm_num,
    by rw [havg 1 (by norm_num), hgap0]; exact lt_irrefl _⟩

private lemma bregmanProx_closedBall_orthog_norm {x v : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hxv : ⟪x, v⟫_ℝ = 0) {γ : ℝ} (hγ : 0 < γ) :
    ‖Optimization.bregmanProx (Metric.closedBall 0 1) (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ v) (1 / γ) x‖ = 1 := by
  let z : EuclideanSpace ℝ (Fin 2) := x - (1 / γ)⁻¹ • v; let p := ‖z‖⁻¹ • z
  have hz_gt : 1 < ‖z‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) (by
    rw [one_pow, show ‖z‖ ^ 2 = 1 + γ ^ 2 by
      dsimp [z]; rw [one_div, inv_inv, norm_sub_sq_real, inner_smul_right, hxv, mul_zero,
        norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, hx, hv]; ring]
    linarith [sq_pos_of_pos hγ])
  have hp : ‖p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  rw [Optimization.bregmanProx_eq_of_isMinOn (Optimization.strongConvexOn_half_norm_sq
    (convex_closedBall 0 1)) zero_lt_one (one_div_pos.mpr hγ) (mem_closedBall_zero_iff.mpr hp.le)
    ((Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff (one_div_pos.mpr hγ)).mpr fun y hy ↦ by
      have hpz : ‖p - z‖ = ‖z‖ - 1 := by
        rw [show p - z = (‖z‖⁻¹ - 1) • z by dsimp [p]; rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_iff₀.mpr (Or.inr hz_gt.le)))]
        field_simp [show ‖z‖ ≠ 0 by linarith]; ring
      have h2 := norm_add_le (z - y) y; rw [sub_add_cancel, norm_sub_rev z y] at h2
      change ‖p - z‖ ^ 2 ≤ ‖y - z‖ ^ 2; rw [hpz]
      exact pow_le_pow_left₀ (by linarith) (by linarith [mem_closedBall_zero_iff.mp hy]) 2), hp]

/-- **Erratum (`\eqref{iter_bound_alg3}` fails without `(m + 2) / 2`)**: on
`EuclideanSpace ℝ (Fin 2)` with `Q = closedBall 0 1`, `ψ z = ‖z‖ ^ 2 / 2`, `F = planarRotDual`,
`g x = x 0 - 1`, `sg _ = innerSL ℝ e₀`, `N = 5`, `m = 50`, `ε = 3 / √10`, `x₁ = e₀`, and
`0 ≤ δ ≤ 1 / 100`, all unscaled bound hypotheses hold, yet `ε + δ < restrictedGap Q F xHat`. -/
theorem funcMirrorDescent_cor43_counterexample {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let F := planarRotDual; let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 1
    let sg : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ innerSL ℝ e₀
    let γF := mirrorDescentStepRule 1 1; let γg := mirrorDescentStepRule 1 1
    let ε : ℝ := 3 / Real.sqrt 10
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε e₀
    let I := productiveIndices g ε seq 5; let J := nonProductiveIndices g ε seq 5
    let γ := combinedStepSize g ε seq γF γg; let xHat := weightedAvg I γF 50 seq
    IsCompact Q ∧ Convex ℝ Q ∧ ContinuousOn ψ Q ∧ StrongConvexOn Q 1 ψ ∧
      (∀ z ∈ Q, DifferentiableAt ℝ ψ z) ∧ (∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ 2) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ 2) ∧ ContinuousOn F Q ∧ IsDeltaMonotoneOn Q δ F ∧
      IsBoundedOpOn Q 1 F ∧ ConvexOn ℝ Q g ∧
      (∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ 1) ∧
      (IsMintyVISol Q F 0 ∧ g 0 ≤ 0) ∧ e₀ ∈ Q ∧
      (∀ k ∈ Finset.Icc 1 5, 0 < γ k) ∧ (∀ k ∈ Finset.Icc 1 (5 - 1), γ (k + 1) ≤ γ k) ∧
      I = Finset.Icc 1 5 ∧ J = ∅ ∧
      (1 : ℝ) * (1 + 2) / (Real.sqrt (2 * 1) * Real.sqrt 5) +
        (1 : ℝ) * 2 * ((J.card : ℝ) / 5) = ε ∧
      ε + δ < restrictedGap Q F xHat := by
  intro Q ψ e₀ F g sg γF γg ε seq I J γ xHat
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hD_bd : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ 2 := fun x hx y hy ↦ (norm_sub_le x y).trans
    (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy])
  have hF_cont : ContinuousOn F Q := by rw [show F = _ from planarRotDual_def]; fun_prop
  have hnsq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have he₀ : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [hnsq, e₀])
  have hgx {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) : g x ≤ ε := by
    have := hnsq x; rw [hx] at this; dsimp [g]
    nlinarith [sq_nonneg (x 1), show 0 < ε by positivity]
  have hseq_norm : ∀ k : ℕ, ‖seq k‖ = 1 := fun k ↦ by
    induction k with | zero => simpa [seq] using he₀ | succ k ih =>
    cases k with | zero => simpa [seq] using he₀ | succ j =>
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![seq (j + 1) 1, -seq (j + 1) 0]
    change ‖funcMirrorDescentIter Q ψ F g sg γF γg ε e₀ (j + 2)‖ = 1
    rw [funcMirrorDescentIter_add_two, funcMirrorDescentStep_of_le _ _ _ _ _ _ _ (hgx ih),
      show F (seq (j + 1)) = innerSL ℝ v from ContinuousLinearMap.ext fun y ↦ by
        rw [show F (seq (j + 1)) y = planarRotDual (seq (j + 1)) y from rfl, planarRotDual_apply,
          innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; ring]
    exact bregmanProx_closedBall_orthog_norm ih ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← ih, hnsq, hnsq]; simp [v]; ring)) (by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; ring)
      (mirrorDescentStepRule_pos zero_lt_one zero_lt_one (by omega))
  have hI_eq : I = Finset.Icc 1 5 := Finset.ext fun k ↦ by
    simp only [I, mem_productiveIndices_iff, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hgx (hseq_norm k)⟩⟩
  have hJ_eq : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
    absurd (hgx (hseq_norm k)) (not_le.mpr (mem_nonProductiveIndices_iff.mp hk).2.2)
  have hxHat_gt : ε + δ < ‖xHat‖ := by
    have hw (k : ℕ) : (γF k) ^ (-(50 : ℝ)) = (1 / 2 ^ 25 : ℝ) * (k : ℝ) ^ 25 := by
      rw [show γF k = Real.sqrt 2 / Real.sqrt k by norm_num [γF], Real.rpow_neg (by positivity),
        show (50 : ℝ) = ((2 * 25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, inv_div,
        pow_mul, pow_mul, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
    have hxHat_eq : xHat = (∑ k ∈ Finset.Icc (1 : ℕ) 5, (k : ℝ) ^ 25)⁻¹ •
        ∑ k ∈ Finset.Icc (1 : ℕ) 5, (k : ℝ) ^ 25 • seq k := by
      dsimp [xHat]; rw [weightedAvg_def, hI_eq]; simp_rw [hw, mul_smul]
      rw [← Finset.mul_sum, ← Finset.smul_sum, smul_smul]; congr 1; field_simp
    let S4 : ℝ := 1 + 2 ^ 25 + 3 ^ 25 + 4 ^ 25
    let s4 := ∑ k ∈ Finset.Icc (1 : ℕ) 4, (k : ℝ) ^ 25 • seq k
    have hS4 : ∑ k ∈ Finset.Icc (1 : ℕ) 4, (k : ℝ) ^ 25 = S4 := by
      rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; norm_num [S4]
    have hs4_le : ‖s4‖ ≤ S4 := (norm_sum_le _ _).trans_eq ((Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hseq_norm k, mul_one]).trans hS4)
    have htri := norm_sub_le ((5 : ℝ) ^ 25 • seq 5 + s4) s4
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity), hseq_norm 5] at htri
    have hlb : (5 ^ 25 - S4) / (S4 + 5 ^ 25) ≤ ‖xHat‖ := by
      rw [hxHat_eq, show Finset.Icc (1 : ℕ) 5 = insert 5 (Finset.Icc (1 : ℕ) 4) by decide,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), hS4, inv_mul_eq_div, Nat.cast_ofNat,
        add_comm ((5 : ℝ) ^ 25)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [((div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (lt_of_pow_lt_pow_left₀ 2
      (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)) : ε < 95 / 100),
      show (96 / 100 : ℝ) < (5 ^ 25 - S4) / (S4 + 5 ^ 25) by norm_num [S4]]
  have hxHat_pos : 0 < ‖xHat‖ := lt_trans (by positivity : 0 < ε + δ) hxHat_gt
  let u : EuclideanSpace ℝ (Fin 2) := ‖xHat‖⁻¹ • WithLp.toLp 2 ![-xHat 1, xHat 0]
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, show ‖WithLp.toLp 2 ![-xHat 1, xHat 0]‖ = ‖xHat‖
      from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hnsq, hnsq]; simp; ring),
      inv_mul_cancel₀ hxHat_pos.ne']
  have hFu_eq : F u (xHat - u) = ‖xHat‖ := by rw [show F u (xHat - u) = ‖xHat‖⁻¹ * ‖xHat‖ ^ 2 by
    rw [hnsq]; simp [F, planarRotDual_apply, u]; ring]; field_simp [hxHat_pos.ne']
  have hγ_eq : γ = γF := funext fun k ↦ by dsimp [γ]; rw [combinedStepSize_def]; split_ifs <;> rfl
  refine ⟨hQ_comp, hQ_conv, (continuous_const.mul (continuous_norm.pow 2)).continuousOn,
    Optimization.strongConvexOn_half_norm_sq hQ_conv,
    fun z _ ↦ (hasFDerivAt_half_norm_sq z).differentiableAt, fun x hx y hy ↦ by
      rw [bregmanDivergence_half_norm_sq]; nlinarith [hD_bd x hx y hy, norm_nonneg (x - y)],
    hD_bd, hF_cont, isDeltaMonotoneOn_iff.mpr fun x _ y _ ↦ by
      simp only [sub_apply, F, planarRotDual_apply, PiLp.sub_apply]; linarith,
    isBoundedOpOn_iff.mpr fun x hx ↦ (le_of_eq ((sq_eq_sq₀ (norm_nonneg (F x))
      (norm_nonneg x)).mp (by
        dsimp [F]; rw [planarRotDual_def, LinearIsometryEquiv.norm_map]
        simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, EuclideanSpace.equiv]; ring))).trans
      (mem_closedBall_zero_iff.mp hx),
    ⟨hQ_conv, fun x _ y _ a b _ _ hab ↦ by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
    fun x _ ↦ ⟨fun y _ ↦ by simp [sg, PiLp.inner_apply, Fin.sum_univ_two, e₀, g],
      by rw [show sg x = innerSL ℝ e₀ from rfl, innerSL_apply_norm, he₀]⟩,
    ⟨isMintyVISol_iff.mpr ⟨Metric.mem_closedBall_self zero_le_one, fun x _ ↦ by
      simp [F, planarRotDual_apply]; linarith⟩, by norm_num [g]⟩,
    by rw [mem_closedBall_zero_iff, he₀],
    fun k hk ↦ hγ_eq ▸ mirrorDescentStepRule_pos zero_lt_one zero_lt_one (Finset.mem_Icc.mp hk).1,
    fun k hk ↦ hγ_eq ▸ mirrorDescentStepRule_antitone 1 zero_lt_one
      (Finset.mem_Icc.mp hk).1 (Nat.le_succ k),
    hI_eq, hJ_eq, by rw [hJ_eq, mul_one (2 : ℝ), ← Real.sqrt_mul zero_le_two]; norm_num [ε],
    hxHat_gt.trans_le (hFu_eq ▸
      le_restrictedGap xHat hQ_comp hF_cont (by rw [mem_closedBall_zero_iff, hu_norm]))⟩

/-- **Erratum**: disproves the non-indexed remark bound for `m = -1`:
for `I = {10}`, `∑ k ∈ I, (√k)⁻¹ < 2 * √(I.card + 1) - 2`. -/
theorem remark_m_neg_one_sum_counterexample :
    let I : Finset ℕ := {10}
    ∑ k ∈ I, (Real.sqrt k)⁻¹ < 2 * Real.sqrt ((I.card : ℝ) + 1) - 2 := by
  intro I; simp only [I, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hinv : (Real.sqrt 10)⁻¹ < 3⁻¹ := (inv_lt_inv₀ (by positivity) (by norm_num)).mpr
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num)); norm_num at hs2 hinv ⊢; linarith

/-- **Erratum**: disproves the intermediate step `(√N)^(m + 1) ≥ ∑_{k=1}^N (√k)^(m - 1)` for
`0 < m < 1`: at `N = 2` and `m = 1 / 2`, `(√2)^(m + 1) < ∑ k ∈ Icc 1 2, (√k)^(m - 1)`. -/
theorem proof_step_rpow_counterexample :
    let N : ℕ := 2; let m : ℝ := 1 / 2
    (Real.sqrt N) ^ (m + 1) < ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) := by
  intro N m; have hs2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hpow := Real.rpow_lt_one_of_one_lt_of_neg hs2 (by norm_num [m] : m - 1 < 0)
  have hmul : (Real.sqrt 2) ^ (m + 1) = 2 * (Real.sqrt 2) ^ (m - 1) := by
    rw [show m + 1 = (2 : ℝ) + (m - 1) by ring, Real.rpow_add (by linarith), Real.rpow_two,
      Real.sq_sqrt zero_le_two]
  simp [N, show Finset.Icc 1 2 = {1, 2} by decide]; linarith

end ErrataCounterexamples

end Papers.arxiv_2501_04034
