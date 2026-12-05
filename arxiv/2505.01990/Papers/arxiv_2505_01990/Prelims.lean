module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: $L^p$ Log-Convexity, Paley–Zygmund, Spectral Decomposition, and Bonami

Formalizes Section 2 (`prelims.tex`) of Ansh Nagda and Prasad Raghavendra, *On optimal
distinguishers for Planted Clique* (`arXiv:2505.01990`), unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). The $p$-biased global hypercontractivity
results (`lem:p-biased`) live in `Papers.arxiv_2505_01990.Hypercontractivity`.

## Main results

* `log_convexity_L1_L2_L4`, `log_convexity_L2_L4_L8`: log-convexity of finite $L^p$ norms
  (`lemma:log-convexity`, `prelims.tex:8-11`).
* `paley_zygmund_anticoncentrated`, `paley_zygmund_anticoncentrated_sharp`: Paley–Zygmund
  anticoncentration (`lem:paley-zygmund`, `prelims.tex:17-19`).
* `familyAdv_eq_sqrt_sum_sq`: orthonormal-basis formula for subspace distinguishing advantage
  (`claim:ldlr-expression`, `prelims.tex:36-47`).
* `reversible_markov_eigenbasis`, `l2NormPMF_noiseOp_le_of_orthogonal_eigenspaceAbsGt`:
  complete orthogonal eigenbasis of reversible Markov noise operators (`prelims.tex:54-56`)
  and spectral contraction on the orthogonal complement of $\lambda_{|\cdot| > c}(T)$.
* `bonami_lemma_l4`, `bonami_lemma_l8_l4`: Bonami's hypercontractivity lemma on the uniform
  Boolean hypercube (`lem:bonami`, `prelims.tex:64-67`), recalled from
  `Cslib.BitString.expect_pow_four_le`.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Log-Convexity of $L^p$ Norms (`lemma:log-convexity`) -/

section LogConvexity

variable {Ω : Type*} [Fintype Ω]

/-- Core Cauchy–Schwarz moment inequality: for nonnegative `u`,
$(\mathbb{E}_\mu[u^2])^3 \le (\mathbb{E}_\mu[u])^2 \cdot \mathbb{E}_\mu[u^4]$. -/
theorem expectPMF_sq_cube_le (μ : PMF Ω) {u : Ω → ℝ} (hu : ∀ x, 0 ≤ u x) :
    expectPMF μ (fun x ↦ u x ^ 2) ^ 3 ≤
      expectPMF μ u ^ 2 * expectPMF μ (fun x ↦ u x ^ 4) := by
  have h1 : expectPMF μ (fun x ↦ u x ^ 2) ^ 2 ≤
      expectPMF μ u * expectPMF μ (fun x ↦ u x ^ 3) := by
    have hcs := sq_innerPMF_le μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x) * u x)
    have hL : innerPMF μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x) * u x) =
        expectPMF μ (fun x ↦ u x ^ 2) := by
      rw [innerPMF_eq_expectPMF]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1
      calc Real.sqrt (u x) * (Real.sqrt (u x) * u x)
          = (Real.sqrt (u x) * Real.sqrt (u x)) * u x := by ring
        _ = u x * u x := by rw [Real.mul_self_sqrt (hu x)]
        _ = u x ^ 2 := by ring
    have hR1 : expectPMF μ (fun x ↦ Real.sqrt (u x) ^ 2) = expectPMF μ u := by
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only
      rw [Real.sq_sqrt (hu x)]
    have hR2 : expectPMF μ (fun x ↦ (Real.sqrt (u x) * u x) ^ 2) =
        expectPMF μ (fun x ↦ u x ^ 3) := by
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only
      rw [mul_pow, Real.sq_sqrt (hu x)]
      ring
    rwa [hL, hR1, hR2] at hcs
  have h2 : expectPMF μ (fun x ↦ u x ^ 3) ^ 2 ≤
      expectPMF μ (fun x ↦ u x ^ 2) * expectPMF μ (fun x ↦ u x ^ 4) := by
    have hcs := sq_innerPMF_le μ u (fun x ↦ u x ^ 2)
    have hL : innerPMF μ u (fun x ↦ u x ^ 2) = expectPMF μ (fun x ↦ u x ^ 3) := by
      rw [innerPMF_eq_expectPMF]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ring
    have hR2 : expectPMF μ (fun x ↦ (u x ^ 2) ^ 2) = expectPMF μ (fun x ↦ u x ^ 4) := by
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ring
    rwa [hL, hR2] at hcs
  have hE1 : 0 ≤ expectPMF μ u := expectPMF_nonneg μ hu
  have hE2 : 0 ≤ expectPMF μ (fun x ↦ u x ^ 2) := expectPMF_nonneg μ fun _ ↦ sq_nonneg _
  have hE3 : 0 ≤ expectPMF μ (fun x ↦ u x ^ 3) := expectPMF_nonneg μ fun x ↦ pow_nonneg (hu x) 3
  have h4 : expectPMF μ (fun x ↦ u x ^ 2) ^ 4 ≤
      expectPMF μ (fun x ↦ u x ^ 2) * (expectPMF μ u ^ 2 * expectPMF μ (fun x ↦ u x ^ 4)) := by
    calc expectPMF μ (fun x ↦ u x ^ 2) ^ 4
        = (expectPMF μ (fun x ↦ u x ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (expectPMF μ u * expectPMF μ (fun x ↦ u x ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = expectPMF μ u ^ 2 * expectPMF μ (fun x ↦ u x ^ 3) ^ 2 := by ring
      _ ≤ expectPMF μ u ^ 2 *
            (expectPMF μ (fun x ↦ u x ^ 2) * expectPMF μ (fun x ↦ u x ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  rcases hE2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (expectPMF_nonneg μ fun _ ↦ by positivity)
  · refine le_of_mul_le_mul_left ?_ hpos
    simpa [pow_succ'] using h4

/-- Cleared-denominator first inequality of `lemma:log-convexity` (`prelims.tex:10`):
$\|f\|_{2,\mu}^3 \le \|f\|_{1,\mu} \cdot \|f\|_{4,\mu}^2$. -/
theorem l2NormPMF_cube_le_l1_mul_l4_sq (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ^ 3 ≤ l1NormPMF μ f * l4NormPMF μ f ^ 2 := by
  have hcore := expectPMF_sq_cube_le μ (u := fun x ↦ |f x|) (fun _ ↦ abs_nonneg _)
  have h2 : expectPMF μ (fun x ↦ |f x| ^ 2) = l2NormPMF μ f ^ 2 := by
    rw [l2NormPMF_sq]
    exact sum_congr rfl fun x _ ↦ by dsimp only; rw [sq_abs]
  have h4 : expectPMF μ (fun x ↦ |f x| ^ 4) = l4NormPMF μ f ^ 4 := by
    rw [l4NormPMF_pow_four]
    exact sum_congr rfl fun x _ ↦ by
      dsimp only
      rw [show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]
      ring
  rw [h2, h4] at hcore
  have hsq : (l2NormPMF μ f ^ 3) ^ 2 ≤ (l1NormPMF μ f * l4NormPMF μ f ^ 2) ^ 2 := by
    calc (l2NormPMF μ f ^ 3) ^ 2 = (l2NormPMF μ f ^ 2) ^ 3 := by ring
      _ ≤ l1NormPMF μ f ^ 2 * l4NormPMF μ f ^ 4 := hcore
      _ = (l1NormPMF μ f * l4NormPMF μ f ^ 2) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (l1NormPMF_nonneg μ f) (sq_nonneg _)) hsq

/-- **Log-convexity of $L^p$ norms, part 1** (`lemma:log-convexity`, `prelims.tex:8-11`):
$\|f\|_{1,\mu} \ge \|f\|_{2,\mu}^3 / \|f\|_{4,\mu}^2$. -/
theorem log_convexity_L1_L2_L4 (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ^ 3 / l4NormPMF μ f ^ 2 ≤ l1NormPMF μ f := by
  by_cases h4 : l4NormPMF μ f = 0
  · rw [h4, zero_pow two_ne_zero, div_zero]
    exact l1NormPMF_nonneg μ f
  · have hpos : 0 < l4NormPMF μ f ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (l4NormPMF_nonneg μ f) (Ne.symm h4))
    exact (div_le_iff₀ hpos).mpr (l2NormPMF_cube_le_l1_mul_l4_sq μ f)

/-- Cleared-denominator second inequality of `lemma:log-convexity` (`prelims.tex:10`):
$\|f\|_{4,\mu}^3 \le \|f\|_{2,\mu} \cdot \|f\|_{8,\mu}^2$. -/
theorem l4NormPMF_cube_le_l2_mul_l8_sq (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f ^ 3 ≤ l2NormPMF μ f * l8NormPMF μ f ^ 2 := by
  have hcore := expectPMF_sq_cube_le μ (u := fun x ↦ f x ^ 2) (fun _ ↦ sq_nonneg _)
  have h2 : expectPMF μ (fun x ↦ f x ^ 2) = l2NormPMF μ f ^ 2 := (l2NormPMF_sq μ f).symm
  have h4 : expectPMF μ (fun x ↦ (f x ^ 2) ^ 2) = l4NormPMF μ f ^ 4 := by
    rw [l4NormPMF_pow_four]
    exact sum_congr rfl fun x _ ↦ by ring
  have h8 : expectPMF μ (fun x ↦ (f x ^ 2) ^ 4) = l8NormPMF μ f ^ 8 := by
    rw [l8NormPMF_pow_eight]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h4, h2, h8] at hcore
  have hpow4 : (l4NormPMF μ f ^ 3) ^ 4 ≤ (l2NormPMF μ f * l8NormPMF μ f ^ 2) ^ 4 := by
    calc (l4NormPMF μ f ^ 3) ^ 4 = (l4NormPMF μ f ^ 4) ^ 3 := by ring
      _ ≤ (l2NormPMF μ f ^ 2) ^ 2 * l8NormPMF μ f ^ 8 := hcore
      _ = (l2NormPMF μ f * l8NormPMF μ f ^ 2) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (l2NormPMF_nonneg μ f) (sq_nonneg _)) hpow4

/-- **Log-convexity of $L^p$ norms, part 2** (`lemma:log-convexity`, `prelims.tex:8-11`):
$\|f\|_{4,\mu} / \|f\|_{2,\mu} \le \|f\|_{8,\mu}^2 / \|f\|_{4,\mu}^2$. -/
theorem log_convexity_L2_L4_L8 (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f / l2NormPMF μ f ≤ l8NormPMF μ f ^ 2 / l4NormPMF μ f ^ 2 := by
  by_cases h2 : l2NormPMF μ f = 0
  · rw [h2, div_zero]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · have h2pos : 0 < l2NormPMF μ f := lt_of_le_of_ne (l2NormPMF_nonneg μ f) (Ne.symm h2)
    have h4pos : 0 < l4NormPMF μ f := lt_of_lt_of_le h2pos (l2NormPMF_le_l4NormPMF μ f)
    rw [div_le_div_iff₀ h2pos (sq_pos_of_pos h4pos)]
    calc l4NormPMF μ f * l4NormPMF μ f ^ 2 = l4NormPMF μ f ^ 3 := by ring
      _ ≤ l2NormPMF μ f * l8NormPMF μ f ^ 2 := l4NormPMF_cube_le_l2_mul_l8_sq μ f
      _ = l8NormPMF μ f ^ 2 * l2NormPMF μ f := by ring

end LogConvexity

/-! ### Paley–Zygmund Inequality (`lem:paley-zygmund`) -/

section PaleyZygmund

variable {Ω : Type*} [Fintype Ω]

/-- Weighted Paley–Zygmund inequality for a nonnegative random variable `Z` under `μ`:
$((1 - \tau) \mathbb{E}_\mu[Z])^2 \le \Pr_\mu[Z \ge \tau \mathbb{E}_\mu[Z]] \cdot
\mathbb{E}_\mu[Z^2]$. -/
theorem paley_zygmund_nonneg (μ : PMF Ω) {Z : Ω → ℝ} (hZ : ∀ x, 0 ≤ Z x)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((1 - τ) * expectPMF μ Z) ^ 2 ≤
      (μ.toOuterMeasure {x | τ * expectPMF μ Z ≤ Z x}).toReal *
        expectPMF μ (fun x ↦ Z x ^ 2) := by
  classical
  set m := expectPMF μ Z with hm
  have hm0 : 0 ≤ m := expectPMF_nonneg μ hZ
  let E : Ω → ℝ := fun x ↦ if τ * m ≤ Z x then 1 else 0
  have hpt (x : Ω) : Z x ≤ τ * m + E x * Z x := by
    dsimp only [E]
    split_ifs with hx
    · linarith [mul_nonneg hτ0 hm0]
    · push Not at hx
      linarith
  have hsplit : m ≤ τ * m + innerPMF μ E Z := by
    calc m = expectPMF μ Z := rfl
      _ ≤ expectPMF μ (fun x ↦ τ * m + E x * Z x) := expectPMF_mono μ hpt
      _ = τ * m + innerPMF μ E Z := by rw [expectPMF_add, expectPMF_const, innerPMF_eq_expectPMF]
  have h1m : (1 - τ) * m ≤ innerPMF μ E Z := by linarith
  have hEsq : expectPMF μ (fun x ↦ E x ^ 2) =
      (μ.toOuterMeasure {x | τ * m ≤ Z x}).toReal := by
    rw [← expectPMF_indicator_one μ {x | τ * m ≤ Z x}]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : τ * m ≤ Z x <;> simp [E, hx]
  calc ((1 - τ) * m) ^ 2 ≤ innerPMF μ E Z ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hm0) h1m 2
    _ ≤ expectPMF μ (fun x ↦ E x ^ 2) * expectPMF μ (fun x ↦ Z x ^ 2) :=
        sq_innerPMF_le μ E Z
    _ = _ := by rw [hEsq]

/-- Sharp Paley–Zygmund anticoncentration: any random variable `f` is
$((1 - \theta^2)^2 \mathbb{E}[f^2]^2 / \mathbb{E}[f^4], \theta)$-anticoncentrated for
$\theta \in [0, 1]$. -/
theorem paley_zygmund_anticoncentrated_sharp (μ : PMF Ω) (f : Ω → ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsAnticoncentrated μ f
      ((1 - θ ^ 2) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 / expectPMF μ (fun x ↦ f x ^ 4)) θ := by
  rw [isAnticoncentrated_iff]
  have hE4_nn : 0 ≤ expectPMF μ (fun x ↦ f x ^ 4) := expectPMF_nonneg μ fun _ ↦ by positivity
  by_cases hE4 : expectPMF μ (fun x ↦ f x ^ 4) = 0
  · rw [hE4, div_zero]
    exact ENNReal.toReal_nonneg
  · have hE4_pos : 0 < expectPMF μ (fun x ↦ f x ^ 4) := lt_of_le_of_ne hE4_nn (Ne.symm hE4)
    rw [div_le_iff₀ hE4_pos]
    have hset : {x : Ω | θ ^ 2 * expectPMF μ (fun y ↦ f y ^ 2) ≤ f x ^ 2} =
        {x : Ω | θ * l2NormPMF μ f ≤ |f x|} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← sq_le_sq₀ (mul_nonneg hθ0 (l2NormPMF_nonneg μ f)) (abs_nonneg _), mul_pow,
        l2NormPMF_sq, sq_abs]
    have hpz := paley_zygmund_nonneg μ (Z := fun x ↦ f x ^ 2) (fun _ ↦ sq_nonneg _)
      (sq_nonneg θ) (by nlinarith)
    have h4eq : expectPMF μ (fun x ↦ (f x ^ 2) ^ 2) = expectPMF μ (fun x ↦ f x ^ 4) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hset, h4eq] at hpz
    simpa only [mul_pow] using hpz

/-- **Paley–Zygmund inequality** (`lem:paley-zygmund`, `prelims.tex:17-19`):
a real-valued random variable `f` is
$((1 - \sqrt{\theta})^2 \cdot \mathbb{E}[f^2]^2 / \mathbb{E}[f^4], \theta)$-anticoncentrated
for any $\theta \in [0, 1]$. -/
theorem paley_zygmund_anticoncentrated (μ : PMF Ω) (f : Ω → ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsAnticoncentrated μ f
      ((1 - Real.sqrt θ) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 /
        expectPMF μ (fun x ↦ f x ^ 4)) θ := by
  have hsharp := paley_zygmund_anticoncentrated_sharp μ f hθ0 hθ1
  have hsq_le_sqrt : θ ^ 2 ≤ Real.sqrt θ := by
    have h1 : θ ^ 2 ≤ θ := by nlinarith
    have h2 : θ ≤ Real.sqrt θ := by
      conv_lhs => rw [← Real.sqrt_sq hθ0]
      exact Real.sqrt_le_sqrt h1
    exact h1.trans h2
  have hsqrt1 : Real.sqrt θ ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hθ1
  have hcoef : (1 - Real.sqrt θ) ^ 2 ≤ (1 - θ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hfrac : (1 - Real.sqrt θ) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 /
      expectPMF μ (fun x ↦ f x ^ 4) ≤
      (1 - θ ^ 2) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 /
      expectPMF μ (fun x ↦ f x ^ 4) := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    · exact expectPMF_nonneg μ fun _ ↦ by positivity
  exact hfrac.trans hsharp

end PaleyZygmund

/-! ### Subspace Distinguishing Advantage (`claim:ldlr-expression`) -/

section SubspaceAdvantage

variable {Ω : Type*} [Fintype Ω]

/-- Upper bound on `testAdv P N f` for any `f ∈ V` with orthonormal basis `{1, b₁, ..., b_ℓ}`. -/
private theorem testAdv_le_sqrt_sum_sq {P N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {ℓ : ℕ}
    {b : Fin (ℓ + 1) → Ω → ℝ} (hb0 : b 0 = fun _ ↦ 1) (hb : IsOrthonormalPMF N b)
    (hspan : Submodule.span ℝ (Set.range b) = V) {f : Ω → ℝ} (hf : f ∈ V) :
    testAdv P N f ≤ Real.sqrt (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) := by
  have hmean0 (i : Fin ℓ) : expectPMF N (b i.succ) = 0 := by
    have h := hb.2 0 i.succ (Fin.succ_ne_zero i).symm
    simpa only [innerPMF_eq_expectPMF, hb0, one_mul] using h
  have hexpand : ∃ c : Fin (ℓ + 1) → ℝ, f = fun x ↦ ∑ j, c j * b j x := by
    refine ⟨fun j ↦ innerPMF N f (b j), ?_⟩
    rw [← hspan] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      funext x
      rw [Finset.sum_eq_single k]
      · dsimp only; rw [hb.1 k, one_mul]
      · intro j _ hjk
        dsimp only; rw [hb.2 k j hjk.symm, zero_mul]
      · intro h; exact False.elim (h (mem_univ k))
    | zero =>
      funext x
      simp [innerPMF_eq_expectPMF]
    | add g₁ g₂ _ _ hg₁ hg₂ =>
      funext x
      have h1 := congrFun hg₁ x
      have h2 := congrFun hg₂ x
      simp only [Pi.add_apply]
      rw [h1, h2]
      simp_rw [show ∀ j, innerPMF N (g₁ + g₂) (b j) = innerPMF N g₁ (b j) + innerPMF N g₂ (b j)
        from fun j ↦ innerPMF_add_left N g₁ g₂ (b j), add_mul, sum_add_distrib]
    | smul a g _ hg =>
      funext x
      have h1 := congrFun hg x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1]
      simp_rw [show ∀ j, innerPMF N (a • g) (b j) = a * innerPMF N g (b j)
        from fun j ↦ innerPMF_const_mul_left N a g (b j), mul_assoc, ← mul_sum]
  have hnorm_expand (c : Fin (ℓ + 1) → ℝ) :
      expectPMF N (fun x ↦ (∑ j, c j * b j x) ^ 2) = ∑ j, c j ^ 2 := by
    have hcoeff (j : Fin (ℓ + 1)) : innerPMF N (fun x ↦ ∑ i, c i * b i x) (b j) = c j := by
      simp only [innerPMF_eq_expectPMF, sum_mul, expectPMF_sum]
      rw [Finset.sum_eq_single j]
      · simp only [mul_assoc, expectPMF_const_mul]
        have hjj := hb.1 j; rw [innerPMF_eq_expectPMF] at hjj; rw [hjj, mul_one]
      · intro i _ hij
        simp only [mul_assoc, expectPMF_const_mul]
        have hij0 := hb.2 i j hij; rw [innerPMF_eq_expectPMF] at hij0; rw [hij0, mul_zero]
      · intro h; exact False.elim (h (mem_univ j))
    have hproj : projOntoBasis N b (fun x ↦ ∑ j, c j * b j x) = fun x ↦ ∑ j, c j * b j x := by
      funext x
      rw [projOntoBasis_eq_sum]
      exact sum_congr rfl fun j _ ↦ by rw [hcoeff j]
    have hsq := expectPMF_sq_projOntoBasis hb (fun x ↦ ∑ j, c j * b j x)
    rw [hproj] at hsq
    rw [hsq]
    exact sum_congr rfl fun j _ ↦ by rw [hcoeff]
  obtain ⟨c, rfl⟩ := hexpand
  rw [testAdv_eq_div]
  have hdiff : expectPMF P (fun x ↦ ∑ j, c j * b j x) -
      expectPMF N (fun x ↦ ∑ j, c j * b j x) =
      ∑ i : Fin ℓ, c i.succ * expectPMF P (b i.succ) := by
    rw [expectPMF_sum, expectPMF_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp_rw [expectPMF_const_mul, hb0, expectPMF_const, hmean0, mul_zero, sum_const_zero, add_zero]
    ring
  have hden : l2NormPMF N (fun x ↦ ∑ j, c j * b j x) = Real.sqrt (∑ j, c j ^ 2) := by
    rw [l2NormPMF_eq_sqrt, hnorm_expand]
  rw [hdiff, hden]
  by_cases hsum0 : ∑ j, c j ^ 2 = 0
  · rw [hsum0, Real.sqrt_zero, div_zero]
    exact Real.sqrt_nonneg _
  · have hsum_pos : 0 < ∑ j, c j ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
    have hsqrt_pos : 0 < Real.sqrt (∑ j, c j ^ 2) := Real.sqrt_pos.mpr hsum_pos
    rw [div_le_iff₀ hsqrt_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin ℓ))
      (fun i ↦ c i.succ) (fun i ↦ expectPMF P (b i.succ))
    have htail_le : ∑ i : Fin ℓ, c i.succ ^ 2 ≤ ∑ j : Fin (ℓ + 1), c j ^ 2 := by
      rw [Fin.sum_univ_succ]
      linarith [sq_nonneg (c 0)]
    have hsq_le : (∑ i : Fin ℓ, c i.succ * expectPMF P (b i.succ)) ^ 2 ≤
        (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) * (∑ j : Fin (ℓ + 1), c j ^ 2) := by
      calc (∑ i : Fin ℓ, c i.succ * expectPMF P (b i.succ)) ^ 2
          ≤ (∑ i : Fin ℓ, c i.succ ^ 2) * (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) := hcs
        _ ≤ (∑ j : Fin (ℓ + 1), c j ^ 2) * (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) :=
            mul_le_mul_of_nonneg_right htail_le (sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = _ := mul_comm _ _
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq_le)

/-- **Orthonormal-basis formula for subspace distinguishing advantage** (`claim:ldlr-expression`,
`prelims.tex:36-47`): if $V \subseteq L^2(\nu)$ has an orthonormal basis
$\{\mathbf{1}, f_1, \dots, f_\ell\}$, then
$R^{(P, \nu)}[V] = \sqrt{\sum_{i=1}^\ell \mathbb{E}_P[f_i]^2}$. -/
theorem familyAdv_eq_sqrt_sum_sq {P N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {ℓ : ℕ}
    {b : Fin (ℓ + 1) → Ω → ℝ} (hb0 : b 0 = fun _ ↦ 1) (hb : IsOrthonormalPMF N b)
    (hspan : Submodule.span ℝ (Set.range b) = V) :
    familyAdv P N (V : Set (Ω → ℝ)) =
      Real.sqrt (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) := by
  have hmean0 (i : Fin ℓ) : expectPMF N (b i.succ) = 0 := by
    have h := hb.2 0 i.succ (Fin.succ_ne_zero i).symm
    simpa only [innerPMF_eq_expectPMF, hb0, one_mul] using h
  have hnorm_expand (c : Fin (ℓ + 1) → ℝ) :
      expectPMF N (fun x ↦ (∑ j, c j * b j x) ^ 2) = ∑ j, c j ^ 2 := by
    have hcoeff (j : Fin (ℓ + 1)) : innerPMF N (fun x ↦ ∑ i, c i * b i x) (b j) = c j := by
      simp only [innerPMF_eq_expectPMF, sum_mul, expectPMF_sum]
      rw [Finset.sum_eq_single j]
      · simp only [mul_assoc, expectPMF_const_mul]
        have hjj := hb.1 j; rw [innerPMF_eq_expectPMF] at hjj; rw [hjj, mul_one]
      · intro i _ hij
        simp only [mul_assoc, expectPMF_const_mul]
        have hij0 := hb.2 i j hij; rw [innerPMF_eq_expectPMF] at hij0; rw [hij0, mul_zero]
      · intro h; exact False.elim (h (mem_univ j))
    have hproj : projOntoBasis N b (fun x ↦ ∑ j, c j * b j x) = fun x ↦ ∑ j, c j * b j x := by
      funext x
      rw [projOntoBasis_eq_sum]
      exact sum_congr rfl fun j _ ↦ by rw [hcoeff j]
    have hsq := expectPMF_sq_projOntoBasis hb (fun x ↦ ∑ j, c j * b j x)
    rw [hproj] at hsq
    rw [hsq]
    exact sum_congr rfl fun j _ ↦ by rw [hcoeff]
  have hupper : ∀ f ∈ V, testAdv P N f ≤ Real.sqrt (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) :=
    fun _ hf ↦ testAdv_le_sqrt_sum_sq hb0 hb hspan hf
  have hne : (testAdv P N '' (V : Set (Ω → ℝ))).Nonempty :=
    ⟨testAdv P N 0, 0, V.zero_mem, rfl⟩
  have hbdd : BddAbove (testAdv P N '' (V : Set (Ω → ℝ))) :=
    ⟨Real.sqrt (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2), by
      rintro _ ⟨f, hf, rfl⟩; exact hupper f hf⟩
  refine le_antisymm (csSup_le hne (by rintro _ ⟨f, hf, rfl⟩; exact hupper f hf)) ?_
  by_cases hS0 : ∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2 = 0
  · rw [hS0, Real.sqrt_zero]
    have h0mem : testAdv P N 0 ∈ testAdv P N '' (V : Set (Ω → ℝ)) := ⟨0, V.zero_mem, rfl⟩
    have h0val : testAdv P N 0 = 0 := by simp [testAdv_eq_div]
    exact h0val ▸ le_csSup hbdd h0mem
  · let c : Fin (ℓ + 1) → ℝ := Fin.cases 0 (fun i ↦ expectPMF P (b i.succ))
    let fstar : Ω → ℝ := fun x ↦ ∑ j, c j * b j x
    have hfstar_mem : fstar ∈ V := by
      rw [← hspan]
      have : fstar = ∑ j, c j • b j := by funext x; simp [fstar]
      rw [this]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hfstar_val : testAdv P N fstar =
        Real.sqrt (∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2) := by
      rw [testAdv_eq_div, l2NormPMF_eq_sqrt, hnorm_expand]
      have hnum : expectPMF P fstar - expectPMF N fstar =
          ∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2 := by
        simp only [fstar, expectPMF_sum, expectPMF_const_mul, Fin.sum_univ_succ, c,
          Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, hmean0, mul_zero, sum_const_zero,
          sub_zero, sq]
      have hden : ∑ j : Fin (ℓ + 1), c j ^ 2 = ∑ i : Fin ℓ, expectPMF P (b i.succ) ^ 2 := by
        simp [Fin.sum_univ_succ, c]
      rw [hnum, hden, Real.div_sqrt]
    exact hfstar_val ▸ le_csSup hbdd ⟨fstar, hfstar_mem, rfl⟩

/-- Bound on `expectPMF P f - expectPMF N f` in terms of `familyAdv P N V` for any `f ∈ V` when
`V` has an orthonormal basis containing `1`. -/
theorem expectPMF_sub_le_familyAdv_mul {P N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)}
    {q : ℝ} (hV : TractableBasis N V q) {f : Ω → ℝ} (hf : f ∈ V) :
    expectPMF P f - expectPMF N f ≤ familyAdv P N (V : Set (Ω → ℝ)) * l2NormPMF N f := by
  have hadv := familyAdv_eq_sqrt_sum_sq (P := P) hV.basis_zero hV.orthonormal hV.span_eq
  by_cases h0 : l2NormPMF N f = 0
  · have h0f : ∀ x, f x = 0 := by
      have hlinf := hV.smooth f hf
      rw [h0, mul_zero] at hlinf
      intro x
      have hx := (abs_le_lInfNorm f x).trans hlinf
      exact abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
    have hfeq : f = 0 := funext h0f
    rw [h0, mul_zero, hfeq, expectPMF_zero, expectPMF_zero, sub_self]
  · have hpos : 0 < l2NormPMF N f := lt_of_le_of_ne (l2NormPMF_nonneg N f) (Ne.symm h0)
    rw [← div_le_iff₀ hpos, hadv]
    exact testAdv_le_sqrt_sum_sq hV.basis_zero hV.orthonormal hV.span_eq hf

end SubspaceAdvantage

/-! ### Spectral Theorem for Reversible Markov Chains (`prelims.tex:54-56`) -/

section ReversibleSpectral

variable {Ω : Type*} [Fintype Ω]

/-- Conjugated symmetric operator $S = D_\pi^{1/2} T D_\pi^{-1/2}$ on `EuclideanSpace ℝ Ω`. -/
private noncomputable def conjEnd (M : MarkovChain Ω) (π : PMF Ω) :
    Module.End ℝ (EuclideanSpace ℝ Ω) where
  toFun u := WithLp.toLp 2 fun x ↦
    Real.sqrt (π x).toReal * noiseOp M (fun y ↦ u.ofLp y / Real.sqrt (π y).toReal) x
  map_add' u v := WithLp.ofLp_injective 2 <| funext fun x ↦ by
    have hdiv : (fun y ↦ (u.ofLp y + v.ofLp y) / Real.sqrt (π y).toReal) =
        (fun y ↦ u.ofLp y / Real.sqrt (π y).toReal) +
          fun y ↦ v.ofLp y / Real.sqrt (π y).toReal := funext fun y ↦ add_div _ _ _
    change Real.sqrt (π x).toReal * noiseOp M
        (fun y ↦ (u.ofLp y + v.ofLp y) / Real.sqrt (π y).toReal) x = _
    rw [hdiv, map_add, Pi.add_apply, mul_add]
    rfl
  map_smul' c u := WithLp.ofLp_injective 2 <| funext fun x ↦ by
    have hdiv : (fun y ↦ (c * u.ofLp y) / Real.sqrt (π y).toReal) =
        c • fun y ↦ u.ofLp y / Real.sqrt (π y).toReal := funext fun y ↦ mul_div_assoc _ _ _
    change Real.sqrt (π x).toReal * noiseOp M
        (fun y ↦ (c * u.ofLp y) / Real.sqrt (π y).toReal) x = _
    rw [hdiv, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem isSymmetric_conjEnd {M : MarkovChain Ω} {π : PMF Ω}
    (hrev : M.IsReversible π) (hπ : ∀ x, π x ≠ 0) : (conjEnd M π).IsSymmetric := by
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct]
  have hsqrt_pos (x : Ω) : 0 < Real.sqrt (π x).toReal :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (hπ x) (π.apply_ne_top x))
  have hL : ∑ x, v.ofLp x * (conjEnd M π u).ofLp x =
      ∑ x, (π x).toReal * M.stepOp (fun y ↦ u.ofLp y / Real.sqrt (π y).toReal) x *
        (v.ofLp x / Real.sqrt (π x).toReal) := by
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [conjEnd, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, noiseOp_eq_stepOp]
    have hx := (hsqrt_pos x).ne'
    calc v.ofLp x * (Real.sqrt (π x).toReal *
          M.stepOp (fun y ↦ u.ofLp y / Real.sqrt (π y).toReal) x)
        = (Real.sqrt (π x).toReal ^ 2) *
            M.stepOp (fun y ↦ u.ofLp y / Real.sqrt (π y).toReal) x *
            (v.ofLp x / Real.sqrt (π x).toReal) := by field_simp
      _ = _ := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  have hR : ∑ x, (conjEnd M π v).ofLp x * u.ofLp x =
      ∑ x, (π x).toReal * (u.ofLp x / Real.sqrt (π x).toReal) *
        M.stepOp (fun y ↦ v.ofLp y / Real.sqrt (π y).toReal) x := by
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [conjEnd, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, noiseOp_eq_stepOp]
    have hx := (hsqrt_pos x).ne'
    calc (Real.sqrt (π x).toReal *
          M.stepOp (fun y ↦ v.ofLp y / Real.sqrt (π y).toReal) x) * u.ofLp x
        = (Real.sqrt (π x).toReal ^ 2) * (u.ofLp x / Real.sqrt (π x).toReal) *
            M.stepOp (fun y ↦ v.ofLp y / Real.sqrt (π y).toReal) x := by field_simp
      _ = _ := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hL, hR]
  exact (hrev.sum_mul_stepOp_comm _ _).symm

/-- **Spectral theorem for reversible Markov chains** (Fact, `prelims.tex:54-56`):
if $M$ is reversible with strictly positive stationary distribution $\pi$, then $T = \text{noiseOp }
M$
admits a complete orthonormal eigenbasis $\{f_i\}$ in $L^2(\pi)$ with real eigenvalues
$1 = \lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_{|\Omega|} \ge -1$. -/
theorem reversible_markov_eigenbasis {M : MarkovChain Ω} {π : PMF Ω}
    (hrev : M.IsReversible π) (hπ : ∀ x, π x ≠ 0) :
    ∃ (f : Fin (Fintype.card Ω) → Ω → ℝ) (lam : Fin (Fintype.card Ω) → ℝ),
      IsOrthonormalPMF π f ∧
      (∀ i, noiseOp M (f i) = lam i • f i) ∧
      Antitone lam ∧
      (∀ i, |lam i| ≤ 1) ∧
      (∀ g : Ω → ℝ, g = fun x ↦ ∑ i, innerPMF π g (f i) * f i x) := by
  have hsym := isSymmetric_conjEnd hrev hπ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ Ω) = Fintype.card Ω :=
    finrank_euclideanSpace
  let b := hsym.eigenvectorBasis hdim
  let lam := hsym.eigenvalues hdim
  let f : Fin (Fintype.card Ω) → Ω → ℝ := fun i x ↦ (b i).ofLp x / Real.sqrt (π x).toReal
  have hsqrt_pos (x : Ω) : 0 < Real.sqrt (π x).toReal :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (hπ x) (π.apply_ne_top x))
  have hinner_eq (i j : Fin (Fintype.card Ω)) : innerPMF π (f i) (f j) = ⟪b i, b j⟫ := by
    rw [innerPMF_eq_expectPMF, expectPMF_eq_sum, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    refine sum_congr rfl fun x _ ↦ ?_
    have hx := (hsqrt_pos x).ne'
    dsimp only [f]
    calc (π x).toReal * ((b i).ofLp x / Real.sqrt (π x).toReal *
          ((b j).ofLp x / Real.sqrt (π x).toReal))
        = (Real.sqrt (π x).toReal ^ 2) * ((b i).ofLp x / Real.sqrt (π x).toReal *
          ((b j).ofLp x / Real.sqrt (π x).toReal)) := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
      _ = (b j).ofLp x * (b i).ofLp x := by field_simp
  have horth : IsOrthonormalPMF π f := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hinner_eq, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · rw [hinner_eq, b.orthonormal.2 hij]
  have heig (i : Fin (Fintype.card Ω)) : noiseOp M (f i) = lam i • f i := by
    have hbi := congrArg WithLp.ofLp (hsym.apply_eigenvectorBasis hdim i)
    ext x
    have hx := congrFun hbi x
    simp only [conjEnd, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx
    simp only [f, Pi.smul_apply, smul_eq_mul]
    have hs := (hsqrt_pos x).ne'
    have hx' : Real.sqrt (π x).toReal *
        noiseOp M (fun y ↦ (b i).ofLp y / Real.sqrt (π y).toReal) x =
        lam i * (b i).ofLp x := hx
    calc noiseOp M (fun y ↦ (b i).ofLp y / Real.sqrt (π y).toReal) x
        = (Real.sqrt (π x).toReal *
            noiseOp M (fun y ↦ (b i).ofLp y / Real.sqrt (π y).toReal) x) /
            Real.sqrt (π x).toReal := by field_simp
      _ = (lam i * (b i).ofLp x) / Real.sqrt (π x).toReal := by rw [hx']
      _ = lam i * ((b i).ofLp x / Real.sqrt (π x).toReal) := mul_div_assoc _ _ _
  have hle1 (i : Fin (Fintype.card Ω)) : |lam i| ≤ 1 := by
    have hne : f i ≠ 0 := by
      intro h0
      have h1 := horth.1 i
      rw [h0, innerPMF_eq_expectPMF] at h1
      simp at h1
    exact M.abs_eigenvalue_le_one hne (heig i)
  have hexp (g : Ω → ℝ) : g = fun x ↦ ∑ i, innerPMF π g (f i) * f i x := by
    let u : EuclideanSpace ℝ Ω := WithLp.toLp 2 fun x ↦ Real.sqrt (π x).toReal * g x
    have hu := b.sum_repr' u
    have hcoeff (i : Fin (Fintype.card Ω)) : ⟪b i, u⟫ = innerPMF π g (f i) := by
      rw [innerPMF_eq_expectPMF, expectPMF_eq_sum, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [u, f]
      have hs := (hsqrt_pos x).ne'
      calc Real.sqrt (π x).toReal * g x * (b i).ofLp x
          = Real.sqrt (π x).toReal ^ 2 * (g x * ((b i).ofLp x / Real.sqrt (π x).toReal)) := by
              field_simp
        _ = (π x).toReal * (g x * ((b i).ofLp x / Real.sqrt (π x).toReal)) := by
              rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    funext x
    have hx := congrFun (congrArg WithLp.ofLp hu) x
    simp only [u, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hcoeff] at hx
    have hs := (hsqrt_pos x).ne'
    calc g x = (Real.sqrt (π x).toReal * g x) / Real.sqrt (π x).toReal := by field_simp
      _ = (∑ i, innerPMF π g (f i) * (b i).ofLp x) / Real.sqrt (π x).toReal := by rw [← hx]
      _ = ∑ i, innerPMF π g (f i) * ((b i).ofLp x / Real.sqrt (π x).toReal) := by
            rw [sum_div]
            exact sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  exact ⟨f, lam, horth, heig, hsym.eigenvalues_antitone hdim, hle1, hexp⟩

/-- **Spectral contraction on the orthogonal complement of $\lambda_{|\cdot| > c}(T)$**:
if $M$ is reversible with strictly positive $\pi$, $\lambda_{|\cdot| > c}(T) \subseteq V$
for $c \ge 0$, and $g \perp_\pi V$, then $\|T g\|_{2,\pi} \le c \|g\|_{2,\pi}$. -/
theorem l2NormPMF_noiseOp_le_of_orthogonal_eigenspaceAbsGt {M : MarkovChain Ω} {π : PMF Ω}
    (hrev : M.IsReversible π) (hπ : ∀ x, π x ≠ 0) {V : Submodule ℝ (Ω → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (hV : eigenspaceAbsGt M c ≤ V) {g : Ω → ℝ} (hg : ∀ v ∈ V, innerPMF π g v = 0) :
    l2NormPMF π (noiseOp M g) ≤ c * l2NormPMF π g := by
  obtain ⟨f, lam, horth, heig, _, _, hexp⟩ := reversible_markov_eigenbasis hrev hπ
  have hTg : noiseOp M g = fun x ↦ ∑ i, (lam i * innerPMF π g (f i)) * f i x := by
    have hg' : g = ∑ i, innerPMF π g (f i) • f i := by
      conv_lhs => rw [hexp g]
      funext x; simp
    conv_lhs => rw [hg']
    rw [map_sum]
    funext x
    simp only [Finset.sum_apply, map_smul, heig, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  have hparseval (a : Fin (Fintype.card Ω) → ℝ) :
      expectPMF π (fun x ↦ (∑ i, a i * f i x) ^ 2) = ∑ i, a i ^ 2 := by
    have hsq : expectPMF π (fun x ↦ (∑ i, a i * f i x) ^ 2) =
        innerPMF π (fun x ↦ ∑ i, a i * f i x) (fun x ↦ ∑ i, a i * f i x) := by
      simp only [innerPMF_eq_expectPMF, sq]
    rw [hsq]
    simp only [innerPMF_eq_expectPMF, sum_mul, mul_sum, expectPMF_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have : (fun x ↦ a i * f i x * (a i * f i x)) = fun x ↦ a i ^ 2 * (f i x * f i x) := by
        funext x; ring
      rw [this, expectPMF_const_mul]
      have hii := horth.1 i; rw [innerPMF_eq_expectPMF] at hii; rw [hii, mul_one]
    · intro j _ hji
      have : (fun x ↦ a j * f j x * (a i * f i x)) =
          fun x ↦ (a j * a i) * (f j x * f i x) := by funext x; ring
      rw [this, expectPMF_const_mul]
      have hij := horth.2 j i hji; rw [innerPMF_eq_expectPMF] at hij; rw [hij, mul_zero]
    · intro h; exact False.elim (h (mem_univ i))
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (l2NormPMF_nonneg π g))
  rw [mul_pow, l2NormPMF_sq, l2NormPMF_sq, hTg, hparseval]
  conv_rhs => rw [hexp g, hparseval, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hgt : c < |lam i|
  · have hfi : f i ∈ V := hV (Submodule.subset_span ⟨lam i, hgt, heig i⟩)
    rw [hg (f i) hfi]
    simp
  · push Not at hgt
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (lam i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hgt 2

/-- If a reversible Markov chain is positive semidefinite on $L^2(\pi)$, then every eigenvector
has nonnegative eigenvalue, so $\lambda_{|\cdot| > c}(T) = \lambda_{> c}(T)$ for all $c$. -/
theorem eigenspaceAbsGt_eq_eigenspaceGt_of_psd {M : MarkovChain Ω} {π : PMF Ω}
    (hπ : ∀ x, π x ≠ 0) (hpsd : ∀ f : Ω → ℝ, 0 ≤ innerPMF π f (noiseOp M f))
    (c : ℝ) :
    eigenspaceAbsGt M c = eigenspaceGt M c := by
  refine le_antisymm ?_ ?_
  · rw [eigenspaceAbsGt_eq_span, Submodule.span_le]
    rintro f ⟨μ, hμ, hf⟩
    by_cases hf0 : f = 0
    · rw [hf0]; exact Submodule.zero_mem _
    · have hfnorm : 0 < innerPMF π f f := by
        obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf0
        rw [innerPMF_eq_expectPMF, expectPMF_eq_sum]
        exact sum_pos' (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _))
          ⟨x₀, mem_univ x₀, mul_pos (ENNReal.toReal_pos (hπ x₀) (π.apply_ne_top x₀))
            (mul_self_pos.mpr hx₀)⟩
      have hnonneg : 0 ≤ μ * innerPMF π f f := by
        have h := hpsd f
        rw [hf] at h
        have hsc : innerPMF π f (μ • f) = μ * innerPMF π f f :=
          innerPMF_const_mul_right π μ f f
        rwa [hsc] at h
      have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg_left hnonneg hfnorm
      rw [abs_of_nonneg hμ0] at hμ
      exact Submodule.subset_span ⟨μ, hμ, hf⟩
  · rw [eigenspaceGt_eq_span, Submodule.span_le]
    rintro f ⟨μ, hμ, hf⟩
    exact Submodule.subset_span ⟨μ, hμ.trans_le (le_abs_self μ), hf⟩

end ReversibleSpectral

/-! ### Bonami's Lemma on the Uniform Boolean Hypercube (`lem:bonami`) -/

section BonamiUniform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bonami's Lemma** (`lem:bonami`, `prelims.tex:64-67`), recalled from
`Cslib.BitString.expect_pow_four_le`: every degree $\le d$ function on the uniform Boolean
hypercube satisfies $\|f\|_{4,\nu} \le \sqrt{3}^d \|f\|_{2,\nu}$. -/
theorem bonami_lemma_l4 {d : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ Cslib.BitString.lowDegree ℝ ι d) :
    l4NormPMF (PMF.uniformOfFintype (ι → Bool)) f ≤
      Real.sqrt 3 ^ d * l2NormPMF (PMF.uniformOfFintype (ι → Bool)) f := by
  have h4 := Cslib.BitString.expect_pow_four_le hf
  have hE4 : expectPMF (PMF.uniformOfFintype (ι → Bool)) (fun x ↦ f x ^ 4) = 𝔼 x, f x ^ 4 :=
    expectPMF_uniformOfFintype _
  have hE2 : expectPMF (PMF.uniformOfFintype (ι → Bool)) (fun x ↦ f x ^ 2) = 𝔼 x, f x ^ 2 :=
    expectPMF_uniformOfFintype _
  refine le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) d) (l2NormPMF_nonneg _ f)) ?_
  rw [l4NormPMF_pow_four, mul_pow, show (Real.sqrt 3 ^ d) ^ 4 = (9 : ℝ) ^ d by
    rw [← pow_mul, mul_comm, pow_mul, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num,
    show l2NormPMF (PMF.uniformOfFintype (ι → Bool)) f ^ 4 =
      (l2NormPMF (PMF.uniformOfFintype (ι → Bool)) f ^ 2) ^ 2 by ring,
    l2NormPMF_sq, hE4, hE2]
  exact h4

/-- Consequence of Bonami's Lemma for $(4, 8)$-hypercontractivity (`applications.tex:81-83`):
every degree $\le d$ function on the uniform Boolean hypercube satisfies
$\|f\|_{8,\nu} \le \sqrt{3}^d \|f\|_{4,\nu}$. -/
theorem bonami_lemma_l8_l4 {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ Cslib.BitString.lowDegree ℝ ι d) :
    l8NormPMF (PMF.uniformOfFintype (ι → Bool)) f ≤
      Real.sqrt 3 ^ d * l4NormPMF (PMF.uniformOfFintype (ι → Bool)) f := by
  have hf2 : (fun x ↦ f x ^ 2) ∈ Cslib.BitString.lowDegree ℝ ι (2 * d) := by
    have h := Cslib.BitString.mul_mem_lowDegree hf hf
    rw [two_mul]
    convert h using 1
    funext x; simp [sq]
  have h4 := Cslib.BitString.expect_pow_four_le hf2
  have hE8 : expectPMF (PMF.uniformOfFintype (ι → Bool)) (fun x ↦ f x ^ 8) =
      𝔼 x, (f x ^ 2) ^ 4 := by
    rw [expectPMF_uniformOfFintype]
    exact Finset.expect_congr rfl fun x _ ↦ by ring
  have hE4 : expectPMF (PMF.uniformOfFintype (ι → Bool)) (fun x ↦ f x ^ 4) =
      𝔼 x, (f x ^ 2) ^ 2 := by
    rw [expectPMF_uniformOfFintype]
    exact Finset.expect_congr rfl fun x _ ↦ by ring
  refine le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) d) (l4NormPMF_nonneg _ f)) ?_
  rw [l8NormPMF_pow_eight, mul_pow,
    show (Real.sqrt 3 ^ d) ^ 8 = (9 : ℝ) ^ (2 * d) by
      rw [← pow_mul, mul_comm d 8, show 8 * d = 4 * (2 * d) by ring, pow_mul,
        show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]; norm_num,
    show l4NormPMF (PMF.uniformOfFintype (ι → Bool)) f ^ 8 =
      (l4NormPMF (PMF.uniformOfFintype (ι → Bool)) f ^ 4) ^ 2 by ring,
    l4NormPMF_pow_four, hE8, hE4]
  exact h4

end BonamiUniform

end Papers.arxiv_2505_01990
