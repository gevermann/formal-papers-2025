module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.AlgebraicSingularity

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Darboux's Algebraic Singularity Theorem and Uniform Coefficient Extraction

This module formalizes the single-term algebraic singularity model $G(x) = (1 - x)^\alpha g(x)$,
Darboux's asymptotic formula for its Taylor coefficients at $x = 0$, and the quantitative
uniform-in-exponent $O(1/n)$ Darboux ratio bound over $\kappa \in [1/2, 3/2]$ under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2509_26129.algSingFunction`: model $G(x) = (1 - x)^\alpha g(x)$.
- `Papers.arxiv_2509_26129.darboux_single_algebraic_singularity`: little-$o$ Darboux theorem.
- `Papers.arxiv_2509_26129.isEquivalent_darboux_single_algebraic_singularity`: asymptotic
  equivalence $[x^n] G(x) \sim g(1) n^{-\alpha - 1} / \Gamma(-\alpha)$.
- `Papers.arxiv_2509_26129.exists_uniform_darboux_ratio_Icc_half_three_halves`: uniform
  $O(1/n)$ Darboux ratio bound across $\kappa \in [1/2, 3/2]$ and holomorphic $g$ on $B(0, 2)$.

## Source correspondence

Section 2 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
`\label{algsin}`, conditions (i)–(iii), and uniform transfer for `\label{asyy}`.

## Formalization Notes

None.
-/

public section

open scoped Nat Asymptotics

namespace Papers.arxiv_2509_26129

/-- Single algebraic singularity model function $G(x) = (1 - x)^\alpha g(x)$ at $x = 1$. -/
noncomputable def algSingFunction (α : ℂ) (g : ℂ → ℂ) (x : ℂ) : ℂ := (1 - x) ^ α * g x

/-- Unapplied functional definition of `algSingFunction`. -/
theorem algSingFunction_def (α : ℂ) (g : ℂ → ℂ) :
    algSingFunction α g = fun x ↦ (1 - x) ^ α * g x := by rfl

/-- Pointwise evaluation of `algSingFunction`. -/
@[simp, grind =]
theorem algSingFunction_apply (α : ℂ) (g : ℂ → ℂ) (x : ℂ) :
    algSingFunction α g x = (1 - x) ^ α * g x := by rfl

/-! ### Darboux's single algebraic singularity theorem -/

/-- **Darboux's single algebraic singularity theorem (asymptotic equivalence form).** If $1 < R$,
$\alpha \notin \mathbb{N}$, $g$ is holomorphic on $B(0, R)$, and $g(1) \ne 0$, then
$[x^n]\bigl((1 - x)^\alpha g(x)\bigr) \sim g(1) n^{-\alpha - 1} / \Gamma(-\alpha)$. -/
theorem isEquivalent_darboux_single_algebraic_singularity
    {α : ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hα : ∀ k : ℕ, α ≠ (k : ℂ))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg1 : g 1 ≠ 0) :
    (fun n : ℕ ↦ iteratedDeriv n (algSingFunction α g) 0 / (n ! : ℂ)) ~[Filter.atTop]
      (fun n : ℕ ↦ g 1 * (n : ℂ) ^ (-α - 1) / Complex.Gamma (-α)) := by
  let R₁ : ℝ := (1 + R) / 2
  have hR₁ : 1 < R₁ ∧ R₁ < R ∧ 0 < R₁ := ⟨by dsimp [R₁]; linarith, by dsimp [R₁]; linarith,
    by dsimp [R₁]; linarith⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hg.continuousOn.mono (Metric.closedBall_subset_ball hR₁.2.1))
  have hκ : ∀ k : ℕ, -α ≠ -(k : ℂ) := fun k hk ↦ hα k (neg_inj.mp hk)
  obtain ⟨C_err, _, N₀, hmain⟩ := Combinatorics.Analytic.exists_norm_taylorCoeff_add_cpow_sub_le
    le_rfl (le_max_right M₀ 0) (by positivity : 0 < 1 / R₁) ((div_lt_one hR₁.2.2).mpr hR₁.1) hκ
  have hfn : (fun z : ℂ ↦ (0 : ℂ) + g z * (1 - z / (1 : ℂ)) ^ (-(-α))) = algSingFunction α g := by
    ext z; simp [algSingFunction_apply, mul_comm]
  have hbound : ∀ n ≥ N₀, ‖(iteratedDeriv n (algSingFunction α g) 0 / (n ! : ℂ)) /
      Ring.multichoose (-α) n - g 1‖ ≤ C_err / (n : ℝ) := fun n hn ↦ by
    have hstep := hmain (R₁ := R₁) (A := fun _ ↦ 0) (G := g) (differentiableOn_const 0)
      (hg.mono (Metric.ball_subset_ball hR₁.2.1.le)) (fun _ _ ↦ by simp)
      (fun z hz ↦ (hM₀ z (Metric.ball_subset_closedBall hz)).trans (le_max_left M₀ 0))
      (ρ := 1) (by simp) (by simp [one_div, inv_mul_cancel₀ hR₁.2.2.ne']) n hn
    rw [← hfn]; simpa using hstep
  have htend := (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.eventually_atTop.mpr ⟨N₀, hbound⟩)
    (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div_const (g 1)
  rw [div_self hg1] at htend
  refine (Asymptotics.isEquivalent_of_tendsto_one (htend.congr fun n ↦ by
    rw [Pi.div_apply, div_div, mul_comm (Ring.multichoose (-α) n) (g 1)])).trans ?_
  exact ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ g 1)).mul
    (Complex.isEquivalent_multichoose hκ)).congr_right (Filter.Eventually.of_forall fun n : ℕ ↦
      mul_div_assoc' (g 1) ((n : ℂ) ^ (-α - 1)) (Complex.Gamma (-α)))

/-- **Darboux's single algebraic singularity theorem (little-$o$ form).** If $1 < R$,
$\alpha \notin \mathbb{N}$, $g$ is holomorphic on $B(0, R)$, and $g(1) \ne 0$, then
$[x^n]\bigl((1 - x)^\alpha g(x)\bigr) - g(1) n^{-\alpha - 1} / \Gamma(-\alpha) =
o(n^{-\alpha - 1})$ as $n \to \infty$. -/
theorem darboux_single_algebraic_singularity
    {α : ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hα : ∀ k : ℕ, α ≠ (k : ℂ))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg1 : g 1 ≠ 0) :
    (fun n : ℕ ↦ iteratedDeriv n (algSingFunction α g) 0 / (n ! : ℂ) -
        g 1 * (n : ℂ) ^ (-α - 1) / Complex.Gamma (-α)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℂ) ^ (-α - 1)) :=
  (isEquivalent_darboux_single_algebraic_singularity hR hα hg hg1).isLittleO.trans_isBigO <|
    ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℂ) ^ (-α - 1)) Filter.atTop).const_mul_left
      (g 1 / Complex.Gamma (-α))).congr_left fun _ ↦ by ring

/-! ### Uniform $O(1/n)$ Darboux ratio bound for real exponents $\kappa \in [1/2, 3/2]$ -/

private noncomputable def mcRatioReal (κ : ℝ) (m n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico (n - m) n, (((k : ℝ) + 1) / (κ + (k : ℝ)))

private theorem ne_neg_nat_of_pos {κ : ℝ} (hκ : 0 < κ) (k : ℕ) : (κ : ℂ) ≠ -(k : ℂ) := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem multichoose_sub_div_eq_mcRatioReal {κ : ℝ} (hκ : 0 < κ) (m n : ℕ) :
    Ring.multichoose (κ : ℂ) (n - m) / Ring.multichoose (κ : ℂ) n = (mcRatioReal κ m n : ℂ) := by
  have hcast : ∀ r : ℕ, Ring.multichoose (κ : ℂ) r = ((Ring.multichoose κ r : ℝ) : ℂ) := fun r ↦ by
    rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial]
    push_cast; rfl
  rw [hcast, hcast, ← Complex.ofReal_div]; congr 1
  rw [mcRatioReal, Ring.multichoose_eq_prod_range_div_factorial,
    Ring.multichoose_eq_prod_range_div_factorial]
  have hfac : ∀ k : ℕ, (k ! : ℝ) = ∏ j ∈ Finset.range k, ((j : ℝ) + 1) := fun k ↦ by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have h1 : (∏ j ∈ Finset.range (n - m), (κ + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have h2 : (∏ j ∈ Finset.Ico (n - m) n, (κ + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have h3 := hfac (n - m) ▸ (Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero : ((n - m)! : ℝ) ≠ 0)
  rw [hfac n, hfac (n - m),
    ← Finset.prod_range_mul_prod_Ico (fun j ↦ κ + (j : ℝ)) (Nat.sub_le n m),
    ← Finset.prod_range_mul_prod_Ico (fun j ↦ (j : ℝ) + 1) (Nat.sub_le n m),
    Finset.prod_div_distrib]; field_simp

private theorem prod_Ico_succ_div_telescope (a n : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    ∏ k ∈ Finset.Ico a n, (((k : ℝ) + 1) / (k : ℝ)) = (n : ℝ) / (a : ℝ) := by
  induction n, han using Nat.le_induction with
  | base => simp [div_self (Nat.cast_ne_zero.mpr (by omega) : (a : ℝ) ≠ 0)]
  | succ n hle ih =>
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.prod_Ico_succ_top hle, ih]; push_cast; field_simp

private theorem norm_multichoose_sub_div_le_two_mul
    {κ : ℝ} (hκ : 1 / 2 ≤ κ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ‖Ring.multichoose (κ : ℂ) (n - m) / Ring.multichoose (κ : ℂ) n‖ ≤ 2 * (n : ℝ) := by
  have hκ_pos : 0 < κ := by linarith
  rw [multichoose_sub_div_eq_mcRatioReal hκ_pos m n, Complex.norm_real, mcRatioReal,
    Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  have hterm_le : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + 1) / (κ + (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) := fun k hk ↦
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hk) (by linarith)
  rcases Nat.eq_zero_or_pos (n - m) with h0 | hpos
  · rw [h0, ← Finset.prod_Ico_consecutive _ zero_le_one hn,
      show Finset.Ico 0 1 = {0} from rfl, Finset.prod_singleton]
    have h0_le : (((0 : ℕ) : ℝ) + 1) / (κ + ((0 : ℕ) : ℝ)) ≤ 2 := by
      rw [Nat.cast_zero, zero_add, add_zero, div_le_iff₀ hκ_pos]; linarith
    have h1_le : ∏ k ∈ Finset.Ico 1 n, (((k : ℝ) + 1) / (κ + (k : ℝ))) ≤ (n : ℝ) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun k hk ↦ hterm_le k (Finset.mem_Ico.mp hk).1).trans_eq
        ((prod_Ico_succ_div_telescope 1 n le_rfl hn).trans (by simp))
    exact mul_le_mul h0_le h1_le (Finset.prod_nonneg fun _ _ ↦ by positivity) zero_le_two
  · exact ((Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun k hk ↦ hterm_le k (hpos.trans_le (Finset.mem_Ico.mp hk).1)).trans_eq
        (prod_Ico_succ_div_telescope (n - m) n hpos (Nat.sub_le n m))).trans
      ((div_le_self (by positivity) (by exact_mod_cast hpos)).trans
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private theorem abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ i ∈ s, |x i| ≤ δ) :
    |(∏ i ∈ s, (1 + x i)) - 1| ≤ (s.card : ℝ) * δ * (1 + δ) ^ s.card := by
  classical
  have h1 : |(∏ i ∈ s, (1 + x i)) - 1| ≤ (1 + δ) ^ s.card - 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hxa := hx a (Finset.mem_insert_self a s)
      have h1xa : |1 + x a| ≤ 1 + δ := (abs_add_le 1 _).trans (by rw [abs_one]; linarith)
      calc _ = |(1 + x a) * ((∏ i ∈ s, (1 + x i)) - 1) + x a| := by congr 1; ring
        _ ≤ |1 + x a| * |(∏ i ∈ s, (1 + x i)) - 1| + |x a| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (1 + δ) * ((1 + δ) ^ s.card - 1) + δ := add_le_add
            (mul_le_mul h1xa (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
              (abs_nonneg _) (by linarith)) hxa
        _ = (1 + δ) ^ (s.card + 1) - 1 := by rw [pow_succ']; ring
  refine h1.trans ?_
  induction s.card with
  | zero => simp
  | succ m ih =>
    calc (1 + δ) ^ (m + 1) - 1 = (1 + δ) * ((1 + δ) ^ m - 1) + δ := by rw [pow_succ']; ring
      _ ≤ (1 + δ) * ((m : ℝ) * δ * (1 + δ) ^ m) + δ * (1 + δ) ^ (m + 1) := add_le_add
          (mul_le_mul_of_nonneg_left ih (by linarith))
          (le_mul_of_one_le_right hδ (one_le_pow₀ (by linarith)))
      _ = ((m + 1 : ℕ) : ℝ) * δ * (1 + δ) ^ (m + 1) := by rw [pow_succ']; push_cast; ring

private theorem norm_multichoose_sub_div_sub_one_le
    {κ : ℝ} (hκ : κ ∈ Set.Icc (1 / 2) (3 / 2)) {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n / 2) :
    ‖Ring.multichoose (κ : ℂ) (n - m) / Ring.multichoose (κ : ℂ) n - 1‖ ≤
      Real.exp 1 * (m : ℝ) / (n : ℝ) := by
  have hκ_pos : 0 < κ := by linarith [hκ.1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [multichoose_sub_div_eq_mcRatioReal hκ_pos m n, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, mcRatioReal]
  have hdecomp : ∀ k : ℕ, ((k : ℝ) + 1) / (κ + (k : ℝ)) = 1 + (1 - κ) / (κ + (k : ℝ)) := fun k ↦ by
    have hk : κ + (k : ℝ) ≠ 0 := by positivity
    field_simp [hk]; ring
  simp_rw [hdecomp]
  let δ : ℝ := 1 / (n : ℝ)
  have hx : ∀ k ∈ Finset.Ico (n - m) n, |(1 - κ) / (κ + (k : ℝ))| ≤ δ := fun k hk ↦ by
    have hk_ge : n - m ≤ k := (Finset.mem_Ico.mp hk).1
    have hnk : (n : ℝ) / 2 ≤ κ + (k : ℝ) := by
      have h2k : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
      linarith [hκ.1]
    have hnum : |1 - κ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
    rw [abs_div, abs_of_pos (by positivity : 0 < κ + (k : ℝ))]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hnk).trans_eq (by dsimp [δ]; ring)
  have hprod := abs_prod_one_add_sub_one_le (Finset.Ico (n - m) n)
    (fun k ↦ (1 - κ) / (κ + (k : ℝ))) (by positivity) hx
  rw [show (Finset.Ico (n - m) n).card = m by rw [Nat.card_Ico]; omega] at hprod
  have hexp : (1 + δ) ^ m ≤ Real.exp 1 :=
    ((pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m).trans_eq
      (Real.exp_nat_mul δ m).symm).trans <| Real.exp_le_exp.mpr <| by
        dsimp [δ]; rw [mul_one_div, div_le_one hn_pos]
        exact_mod_cast hmn.trans (Nat.div_le_self n 2)
  exact hprod.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
    (by dsimp [δ]; ring))

private theorem cube_mul_two_thirds_pow_half_le_one {n : ℕ} (hn : 64 ≤ n) :
    (n : ℝ) ^ 3 * (2 / 3 : ℝ) ^ (n / 2) ≤ 1 := by
  have hbase : ∀ k : ℕ, 32 ≤ k → (2 * (k : ℝ) + 1) ^ 3 ≤ (3 / 2 : ℝ) ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hle ih =>
      have hk_r : (32 : ℝ) ≤ k := by exact_mod_cast hle
      have hpos : 0 ≤ ((k : ℝ) - 32) * (4 * (k : ℝ) ^ 2 + 110 * (k : ℝ) + 3475) :=
        mul_nonneg (by linarith) (by positivity)
      have hid : (3 / 2 : ℝ) * (2 * (k : ℝ) + 1) ^ 3 - (2 * (k : ℝ) + 3) ^ 3 =
          ((k : ℝ) - 32) * (4 * (k : ℝ) ^ 2 + 110 * (k : ℝ) + 3475) + 222349 / 2 := by ring
      calc (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 3 = (2 * (k : ℝ) + 3) ^ 3 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * (2 * (k : ℝ) + 1) ^ 3 := by linarith
        _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := by gcongr
        _ = (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']
  have hn_le : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have hcb := (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3).trans (hbase (n / 2) (by omega))
  exact (mul_le_mul_of_nonneg_right hcb (by positivity)).trans_eq
    ((mul_pow _ _ _).symm.trans (by norm_num))

private theorem taylorCoeff_one_sub_cpow_neg_mul
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2)) (κ : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z ↦ (1 - z) ^ (-κ) * g z) 0 / (n ! : ℂ) =
      ∑ m ∈ Finset.range (n + 1),
        (iteratedDeriv m g 0 / (m ! : ℂ)) * Ring.multichoose κ (n - m) := by
  let H : ℂ → ℂ := fun z ↦ (1 - z) ^ (-κ)
  have hH_ser : HasFPowerSeriesOnBall H (.ofScalars ℂ fun k ↦ Ring.multichoose κ k) 0 1 :=
    (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose κ).congr fun z _ ↦ by
      simp [H, Complex.cpow_neg]
  have hg_an : AnalyticAt ℂ g 0 :=
    hg.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_two))
  rw [show (fun z ↦ (1 - z) ^ (-κ) * g z) = g * H by ext z; exact mul_comm (H z) (g z),
    iteratedDeriv_mul hg_an.contDiffAt hH_ser.analyticAt.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hH_c : iteratedDeriv (n - m) H 0 = ((n - m)! : ℂ) * Ring.multichoose κ (n - m) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul] using
      (hH_ser.factorial_smul 1 (n - m)).symm
  rw [hH_c]
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hchoose : (n.choose m : ℂ) * (m ! : ℂ) * ((n - m)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  field_simp; linear_combination (iteratedDeriv m g 0 * Ring.multichoose κ (n - m)) * hchoose

/-- **Uniform $O(1/n)$ Darboux ratio bound for real exponents $\kappa \in [1/2, 3/2]$.**
For any $M_G > 0$ and $m_G > 0$, there exist $C_{\mathrm{err}} > 0$ and $N_0 \in \mathbb{N}$ such
that for every $\kappa \in [1/2, 3/2]$, every $g$ holomorphic on $B(0, 2)$ with $\|g(z)\| \le M_G$
on $B(0, 2)$ and $\|g(1)\| \ge m_G$, and every $n \ge N_0$ with $1 \le n$, the ratio of
$[z^n]\bigl((1 - z)^{-\kappa} g(z)\bigr)$ to $g(1) n^{\kappa - 1} / \Gamma(\kappa)$ is within
$C_{\mathrm{err}} / n$ of $1$. -/
theorem exists_uniform_darboux_ratio_Icc_half_three_halves
    {M_G m_G : ℝ} (hM : 0 < M_G) (hm : 0 < m_G) :
    ∃ C_err > 0, ∃ N₀ : ℕ, ∀ {κ : ℝ}, κ ∈ Set.Icc (1 / 2) (3 / 2) →
      ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) →
      (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖g z‖ ≤ M_G) →
      m_G ≤ ‖g 1‖ →
      ∀ n ≥ N₀, 1 ≤ n →
        ‖(iteratedDeriv n (fun z ↦ (1 - z) ^ (-(κ : ℂ)) * g z) 0 / (n ! : ℂ)) /
            (g 1 * (n : ℂ) ^ ((κ : ℂ) - 1) / Complex.Gamma (κ : ℂ)) - 1‖ ≤
          C_err / (n : ℝ) := by
  let C₁ : ℝ := (6 * Real.exp 1 + 6) * M_G
  let C_err : ℝ := 3 * C₁ / m_G + 72
  refine ⟨C_err, by positivity, 64, fun {κ} hκ {g} hg hg_bdd hm_G n hn hn1 ↦ ?_⟩
  have hκ_pos : 0 < κ := by linarith [hκ.1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hg1_ne : g 1 ≠ 0 := norm_pos_iff.mp (hm.trans_le hm_G)
  have hmc_ne : Ring.multichoose (κ : ℂ) n ≠ 0 := by
    rw [Ring.multichoose_eq_prod_range_div_factorial]
    exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ hj ↦
      ne_neg_nat_of_pos hκ_pos j (eq_neg_of_add_eq_zero_left hj))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  let a_n : ℂ := iteratedDeriv n (fun z ↦ (1 - z) ^ (-(κ : ℂ)) * g z) 0 / (n ! : ℂ)
  have hstep4 : ‖a_n / Ring.multichoose (κ : ℂ) n - g 1‖ ≤ C₁ / (n : ℝ) := by
    let q : ℝ := 2 / 3
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by norm_num [q]
    let gc : ℕ → ℂ := fun m ↦ iteratedDeriv m g 0 / (m ! : ℂ)
    have hgc_norm : ∀ m : ℕ, ‖gc m‖ ≤ M_G * q ^ m := fun m ↦ by
      have hsub : Metric.closedBall (0 : ℂ) (3 / 2) ⊆ Metric.ball (0 : ℂ) 2 :=
        Metric.closedBall_subset_ball (by norm_num)
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num : (0 : ℝ) < 3 / 2) ⟨hg.mono (Metric.ball_subset_ball (by norm_num)),
          hg.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩
        fun z hz ↦ hg_bdd z (hsub (Metric.sphere_subset_closedBall hz))
      dsimp [gc, q]
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)]
      exact hc.trans_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring)
    have hsum_q : Summable (fun m : ℕ ↦ q ^ m) := summable_geometric_of_lt_one hq0 hq1
    have hsum_gc : Summable gc := Summable.of_norm_bounded (hsum_q.mul_left M_G) hgc_norm
    have hg1_eq : ∑' m : ℕ, gc m = g 1 := by
      simpa [gc, div_eq_mul_inv, mul_comm] using
        Complex.taylorSeries_eq_on_ball' (by simp [Metric.mem_ball] : (1 : ℂ) ∈ Metric.ball 0 2) hg
    let term : ℕ → ℂ :=
      fun m ↦ gc m * (Ring.multichoose (κ : ℂ) (n - m) / Ring.multichoose (κ : ℂ) n - 1)
    have hdiff_eq : a_n / Ring.multichoose (κ : ℂ) n - g 1 =
        (∑ m ∈ Finset.range (n + 1), term m) - ∑' m : ℕ, gc (m + (n + 1)) := by
      dsimp [a_n]; rw [taylorCoeff_one_sub_cpow_neg_mul hg (κ : ℂ) n, Finset.sum_div, ← hg1_eq,
        ← hsum_gc.sum_add_tsum_nat_add (n + 1), ← sub_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [term]; rw [mul_div_assoc]; ring
    have hcb_q := cube_mul_two_thirds_pow_half_le_one hn
    have hnq2_le : (n : ℝ) ^ 2 * q ^ (n / 2) ≤ 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr <|
      (show (n : ℝ) ^ 2 * q ^ (n / 2) * (n : ℝ) = (n : ℝ) ^ 3 * (2 / 3 : ℝ) ^ (n / 2) by
        dsimp [q]; ring).trans_le hcb_q
    have hq_le : q ^ (n / 2) ≤ 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr <| by
      have : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by omega)
      nlinarith [pow_nonneg hq0 (n / 2), hcb_q]
    have hmain1 : ‖∑ m ∈ Finset.range (n / 2 + 1), term m‖ ≤ 6 * Real.exp 1 * M_G / (n : ℝ) := by
      have hmq_has : HasSum (fun m : ℕ ↦ (m : ℝ) * q ^ m) 6 := by
        convert hasSum_coe_mul_geometric_of_norm_lt_one (r := q) (by norm_num [q]) using 1
        norm_num [q]
      calc _ ≤ ∑ m ∈ Finset.range (n / 2 + 1), ‖term m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (n / 2 + 1), (M_G * q ^ m) * (Real.exp 1 * (m : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum fun m hm ↦ (norm_mul _ _).trans_le (mul_le_mul (hgc_norm m)
              (norm_multichoose_sub_div_sub_one_le hκ hn1
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (norm_nonneg _) (by positivity))
        _ = (Real.exp 1 * M_G / (n : ℝ)) * ∑ m ∈ Finset.range (n / 2 + 1), (m : ℝ) * q ^ m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 6 * Real.exp 1 * M_G / (n : ℝ) := (mul_le_mul_of_nonneg_left
            (hmq_has.tsum_eq ▸ hmq_has.summable.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by positivity)).trans_eq (by ring)
    have hmain2 : ‖∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), term m‖ ≤ 3 * M_G / (n : ℝ) := by
      have hcard : ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) ≤ n := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : n + 1 - (n / 2 + 1) ≤ n)
      calc _ ≤ ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), ‖term m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Ico (n / 2 + 1) (n + 1), (M_G * q ^ (n / 2)) * (3 * (n : ℝ)) :=
            Finset.sum_le_sum fun m hm ↦ (norm_mul _ _).trans_le <| mul_le_mul
              ((hgc_norm m).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hq0 hq1.le (by linarith [(Finset.mem_Ico.mp hm).1])) hM.le))
              ((norm_sub_le _ _).trans <| by
                have h2 := norm_multichoose_sub_div_le_two_mul hκ.1 hn1 m; rw [norm_one]; linarith)
              (norm_nonneg _) (by positivity)
        _ = ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) * (3 * M_G * (n : ℝ) * q ^ (n / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 3 * M_G * ((n : ℝ) ^ 2 * q ^ (n / 2)) :=
            (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
        _ ≤ 3 * M_G / (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hnq2_le (by positivity)).trans_eq (by ring)
    have htail : ‖∑' m : ℕ, gc (m + (n + 1))‖ ≤ 3 * M_G / (n : ℝ) := by
      have hsum_tail := (summable_nat_add_iff (n + 1)).mpr hsum_gc
      calc _ ≤ ∑' m : ℕ, ‖gc (m + (n + 1))‖ := norm_tsum_le_tsum_norm hsum_tail.norm
        _ ≤ ∑' m : ℕ, M_G * q ^ (n + 1) * q ^ m := hsum_tail.norm.tsum_le_tsum
              (fun _ ↦ (hgc_norm _).trans_eq (by rw [pow_add]; ring))
              (hsum_q.mul_left (M_G * q ^ (n + 1)))
        _ = 3 * M_G * q ^ (n + 1) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; norm_num [q]; ring
        _ ≤ 3 * M_G * q ^ (n / 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hq0 hq1.le (by omega)) (by positivity)
        _ ≤ 3 * M_G / (n : ℝ) :=
            (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq (by ring)
    have hsplit : Finset.range (n + 1) =
        Finset.range (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) (n + 1) := by
      ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ico (n / 2 + 1) (n + 1)) :=
      Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        (Nat.not_le_of_gt (Finset.mem_range.mp hm1)) (Finset.mem_Ico.mp hm2).1
    rw [hdiff_eq]
    calc _ ≤ ‖∑ m ∈ Finset.range (n + 1), term m‖ + ‖∑' m : ℕ, gc (m + (n + 1))‖ := norm_sub_le _ _
      _ ≤ ‖∑ m ∈ Finset.range (n / 2 + 1), term m‖ +
            ‖∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), term m‖ + ‖∑' m : ℕ, gc (m + (n + 1))‖ := by
          rw [hsplit, Finset.sum_union hdisj]; gcongr; exact norm_add_le _ _
      _ ≤ 6 * Real.exp 1 * M_G / (n : ℝ) + 3 * M_G / (n : ℝ) + 3 * M_G / (n : ℝ) :=
          add_le_add (add_le_add hmain1 hmain2) htail
      _ = C₁ / (n : ℝ) := by dsimp [C₁]; ring
  let asymp : ℂ := (n : ℂ) ^ ((κ : ℂ) - 1) / Complex.Gamma (κ : ℂ)
  let U : ℂ := (a_n / Ring.multichoose (κ : ℂ) n) / g 1
  let V : ℂ := Ring.multichoose (κ : ℂ) n / asymp
  have hUV : a_n / (g 1 * (n : ℂ) ^ ((κ : ℂ) - 1) / Complex.Gamma (κ : ℂ)) - 1 =
      (U - 1) * V + (V - 1) := by
    have hmul : a_n / (g 1 * (n : ℂ) ^ ((κ : ℂ) - 1) / Complex.Gamma (κ : ℂ)) = U * V := by
      rw [mul_div_assoc (g 1)]
      change a_n / (g 1 * asymp) =
        (a_n / Ring.multichoose (κ : ℂ) n / g 1) * (Ring.multichoose (κ : ℂ) n / asymp)
      exact (mul_div_mul_right a_n (g 1 * asymp) hmc_ne).symm.trans (by ring)
    rw [hmul]; ring
  have hU : ‖U - 1‖ ≤ (C₁ / m_G) / (n : ℝ) := by
    rw [show U - 1 = (a_n / Ring.multichoose (κ : ℂ) n - g 1) / g 1 by
      dsimp [U]; rw [sub_div, div_self hg1_ne], norm_div]
    exact (div_le_div₀ (by positivity) hstep4 hm hm_G).trans_eq (by ring)
  have hV : ‖V - 1‖ ≤ 72 / (n : ℝ) := by
    have hpoch : ∀ m : ℕ, (∏ j ∈ Finset.range m, ((κ : ℂ) + (j : ℂ))) * Complex.Gamma (κ : ℂ) =
        Complex.Gamma ((m : ℂ) + (κ : ℂ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hnz : (m : ℂ) + (κ : ℂ) ≠ 0 := fun h0 ↦
          ne_neg_nat_of_pos hκ_pos m (eq_neg_of_add_eq_zero_left (by linear_combination h0))
        rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_succ,
          show ((m : ℂ) + 1) + (κ : ℂ) = ((m : ℂ) + (κ : ℂ)) + 1 by ring,
          Complex.Gamma_add_one ((m : ℂ) + (κ : ℂ)) hnz]; ring
    have hκ_norm : ‖(κ : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hκ_pos.le]; linarith [hκ.2]
    dsimp [V, asymp]
    rw [div_div_eq_mul_div, Ring.multichoose_eq_prod_range_div_factorial, div_mul_eq_mul_div,
      hpoch n, ← Complex.Gamma_nat_eq_factorial]
    exact (PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le (R := 2) (by norm_num)
      (by linarith) (a := (κ : ℂ)) (b := 1) hκ_norm (by norm_num)).trans_eq (by ring)
  have hV_norm : ‖V‖ ≤ 3 := by
    have h72 : 72 / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    calc ‖V‖ = ‖(V - 1) + 1‖ := by ring_nf
      _ ≤ 3 := ((norm_add_le _ _).trans (add_le_add (hV.trans h72) norm_one.le)).trans_eq (by ring)
  rw [hUV]
  calc _ ≤ ‖U - 1‖ * ‖V‖ + ‖V - 1‖ := (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ ((C₁ / m_G) / (n : ℝ)) * 3 + 72 / (n : ℝ) :=
        add_le_add (mul_le_mul hU hV_norm (norm_nonneg _) (by positivity)) hV
    _ = C_err / (n : ℝ) := by dsimp [C_err]; ring

end Papers.arxiv_2509_26129
