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

public import Papers.arxiv_2505_01990.SmoothSGD
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment-Matching Hardcore Lemma (`thm:general-2`)

Formalizes Section 4 (`t1.tex`) and the instantiation of Appendix A (`a1.tex:21-45`) of
Ansh Nagda and Prasad Raghavendra, *On optimal distinguishers for Planted Clique*
(`arXiv:2505.01990`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `claim_optim_bound`: coercive lower bound (`claim:optim-bound`, `t1.tex:67-69`, `103-133`).
* `claim_sgd`: high-probability small-gradient guarantee for rounded SGD (`claim:sgd`,
  `t1.tex:59-63`, `a1.tex`).
* `general_2_hardcore`: `thm:general-2` (`t1.tex:6-20`).
* `general_2_exact_zero_moment_match`: compactness remark (`t1.tex:28`).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF RealInnerProductSpace


/-! ### Smoothed Dual Objective, Coercivity (`claim:optim-bound`), and `thm:general-2` -/

section HardcoreLemma

variable {Ω : Type*} [Fintype Ω]

/-- Helper: `BddAbove (testAdv P N '' S)` whenever `P.support ⊆ N.support`. -/
theorem bddAbove_testAdv_of_support_subset {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    (S : Set (Ω → ℝ)) : BddAbove (testAdv P N '' S) := by
  refine ⟨relDensityLInf P N + 1, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  rw [testAdv_eq_div]
  by_cases h0 : l2NormPMF N f = 0
  · rw [h0, div_zero]
    have hdens : 0 ≤ relDensityLInf P N := lInfNorm_nonneg (relDensity P N)
    linarith
  · have hpos : 0 < l2NormPMF N f := lt_of_le_of_ne (l2NormPMF_nonneg N f) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    have hP : expectPMF P f ≤ relDensityLInf P N * l1NormPMF N f :=
      ((le_abs_self _).trans (abs_expectPMF_le P f)).trans
        (expectPMF_le_relDensityLInf_mul hsupp fun _ ↦ abs_nonneg _)
    have hN : -expectPMF N f ≤ l1NormPMF N f := (neg_le_abs _).trans (abs_expectPMF_le N f)
    have hl12 := l1NormPMF_le_l2NormPMF N f
    have hdens_nn : 0 ≤ relDensityLInf P N := lInfNorm_nonneg _
    nlinarith

/-- For any $h \in S$ with `P.support ⊆ N.support`, $|\mathbb{E}_P[h] - \mathbb{E}_N[h]| \le
R^{(P, N)}[S] \cdot \|h\|_{2, N}$ when $S$ is closed under negation. -/
theorem abs_expectPMF_sub_le_familyAdv {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {S : Submodule ℝ (Ω → ℝ)} {h : Ω → ℝ} (hh : h ∈ S) :
    |expectPMF P h - expectPMF N h| ≤ familyAdv P N (S : Set (Ω → ℝ)) * l2NormPMF N h := by
  have hbdd := bddAbove_testAdv_of_support_subset hsupp (S : Set (Ω → ℝ))
  have hadv_nn : 0 ≤ familyAdv P N (S : Set (Ω → ℝ)) := by
    have h0 : testAdv P N 0 = 0 := by simp [testAdv_eq_div]
    exact h0 ▸ le_csSup hbdd ⟨0, S.zero_mem, rfl⟩
  have hone (g : Ω → ℝ) (hg : g ∈ S) :
      expectPMF P g - expectPMF N g ≤ familyAdv P N (S : Set (Ω → ℝ)) * l2NormPMF N g := by
    by_cases h0 : l2NormPMF N g = 0
    · have hN0 : expectPMF N (fun x ↦ g x ^ 2) = 0 := by
        rw [← l2NormPMF_sq, h0, zero_pow two_ne_zero]
      have hgN : ∀ x, N x ≠ 0 → g x = 0 := by
        intro x hx
        have hle : (N x).toReal * g x ^ 2 ≤ expectPMF N (fun y ↦ g y ^ 2) :=
          single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (mem_univ x)
        have hpos : 0 < (N x).toReal := ENNReal.toReal_pos hx (N.apply_ne_top x)
        have hsq0 : g x ^ 2 = 0 := by nlinarith [sq_nonneg (g x)]
        exact sq_eq_zero_iff.mp hsq0
      have hEN : expectPMF N g = 0 := by
        rw [expectPMF_eq_sum]
        refine sum_eq_zero fun x _ ↦ ?_
        by_cases hx : N x = 0
        · simp [hx]
        · simp [hgN x hx]
      have hEP : expectPMF P g = 0 := by
        rw [expectPMF_eq_sum]
        refine sum_eq_zero fun x _ ↦ ?_
        by_cases hx : P x = 0
        · simp [hx]
        · have hNx : N x ≠ 0 :=
            (PMF.mem_support_iff N x).mp (hsupp ((PMF.mem_support_iff P x).mpr hx))
          simp [hgN x hNx]
      rw [hEP, hEN, sub_self, h0, mul_zero]
    · have hpos : 0 < l2NormPMF N g := lt_of_le_of_ne (l2NormPMF_nonneg N g) (Ne.symm h0)
      rw [← div_le_iff₀ hpos]
      exact le_csSup hbdd ⟨g, hg, rfl⟩
  rw [abs_le]
  refine ⟨?_, hone h hh⟩
  have hneg := hone (-h) (S.neg_mem hh)
  have hnorm : l2NormPMF N (-h) = l2NormPMF N h := by
    simp only [l2NormPMF_eq_sqrt, Pi.neg_apply, neg_sq]
  have hEP : expectPMF P (-h) = -expectPMF P h := expectPMF_neg P h
  have hEN : expectPMF N (-h) = -expectPMF N h := expectPMF_neg N h
  rw [hnorm, hEP, hEN] at hneg
  linarith

/-- Monotonicity of `familyAdv` on submodules when `P.support ⊆ N.support`. -/
theorem familyAdv_mono {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V W : Submodule ℝ (Ω → ℝ)} (hVW : V ≤ W) :
    familyAdv P N (V : Set (Ω → ℝ)) ≤ familyAdv P N (W : Set (Ω → ℝ)) := by
  have hne : (testAdv P N '' (V : Set (Ω → ℝ))).Nonempty := ⟨testAdv P N 0, 0, V.zero_mem, rfl⟩
  exact csSup_le_csSup (bddAbove_testAdv_of_support_subset hsupp _) hne (Set.image_mono hVW)

/-- **Coercive lower bound on the smoothed dual objective** (`claim:optim-bound`, `t1.tex:67-69`,
`103-133`): under $(4, 8)$-hypercontractivity $\|f\|_{8,N} \le c^{1/4} \|f\|_{4,N}$ and
$R^{(P,N)}[V^{\odot 4}] \le 1/(8c)$, every mean-zero $g \in V$ satisfies
$\mathbb{E}_P[\sigma(1 + g)] \ge 1 - 4 c \varepsilon + \varepsilon \|g\|_{2, N}$ for ANY
$\varepsilon \in [R^{(P,N)}[V], 1/(8c)]$ (in particular both $\varepsilon = R^{(P,N)}[V]$ and
$\varepsilon = R^{(P,N)}[V^{\odot 4}]$). -/
theorem claim_optim_bound {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V : Submodule ℝ (Ω → ℝ)} (h1V : (1 : Ω → ℝ) ∈ V)
    {c δ L : ℝ} (hc : 1 ≤ c) (σ : SmoothReLU δ L)
    (hhyp : ∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f)
    (hadv4 : familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ)) ≤ 1 / (8 * c))
    {ε : ℝ} (hε_ge : familyAdv P N (V : Set (Ω → ℝ)) ≤ ε) (hε_le : ε ≤ 1 / (8 * c))
    {g : Ω → ℝ} (hg : g ∈ V) (hg0 : expectPMF N g = 0) :
    1 - 4 * c * ε + ε * l2NormPMF N g ≤ expectPMF P (fun x ↦ σ.fn (1 + g x)) := by
  set ε₄ := familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ))
  have hcpos : 0 < c := by linarith
  have hε₄_nn : 0 ≤ ε₄ := by
    have h0 : testAdv P N 0 = 0 := by simp [testAdv_eq_div]
    exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
      ⟨0, (pointwisePow V 4).zero_mem, rfl⟩
  have hε₁_nn : 0 ≤ familyAdv P N (V : Set (Ω → ℝ)) := by
    have h0 : testAdv P N 0 = 0 := by simp [testAdv_eq_div]
    exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _) ⟨0, V.zero_mem, rfl⟩
  have hε_nn : 0 ≤ ε := hε₁_nn.trans hε_ge
  -- Step 1: `(2, 4)`-hypercontractivity `‖f‖_{4, N} ≤ c^{1/2} ‖f‖_{2, N}` (`eqn:hyper-1`).
  have hhyp24 (f : Ω → ℝ) (hf : f ∈ V) : l4NormPMF N f ≤ Real.sqrt c * l2NormPMF N f := by
    have hlog := l4NormPMF_cube_le_l2_mul_l8_sq N f
    have h8 := hhyp f hf
    have h8sq : l8NormPMF N f ^ 2 ≤ Real.sqrt c * l4NormPMF N f ^ 2 := by
      have hsq := pow_le_pow_left₀ (l8NormPMF_nonneg N f) h8 2
      rw [mul_pow, ← Real.rpow_natCast (c ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hcpos.le,
        show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
        ← Real.sqrt_eq_rpow] at hsq
      exact hsq
    have hcube : l4NormPMF N f ^ 3 ≤ l2NormPMF N f * (Real.sqrt c * l4NormPMF N f ^ 2) :=
      hlog.trans (mul_le_mul_of_nonneg_left h8sq (l2NormPMF_nonneg N f))
    by_cases h40 : l4NormPMF N f = 0
    · rw [h40]; exact mul_nonneg (Real.sqrt_nonneg c) (l2NormPMF_nonneg N f)
    · have h4pos : 0 < l4NormPMF N f := lt_of_le_of_ne (l4NormPMF_nonneg N f) (Ne.symm h40)
      nlinarith [sq_pos_of_pos h4pos]
  -- Step 2: Norm preservation on `f = 1 + g ∈ V` (`eqn:norm-preserved`).
  let f : Ω → ℝ := fun x ↦ 1 + g x
  have hfV : f ∈ V := V.add_mem h1V hg
  have hf2N_ge : l2NormPMF N g ≤ l2NormPMF N f := by
    rw [l2NormPMF_eq_sqrt, l2NormPMF_eq_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have hpt : (fun x ↦ f x ^ 2) = fun x ↦ 1 + (2 * g x + g x ^ 2) := funext fun x ↦ by
      dsimp only [f]; ring
    rw [hpt, expectPMF_add, expectPMF_add, expectPMF_const, expectPMF_const_mul, hg0]
    linarith
  have hf2N_ge1 : 1 ≤ l2NormPMF N f := by
    rw [l2NormPMF_eq_sqrt]
    refine Real.le_sqrt_of_sq_le ?_
    have hpt : (fun x ↦ f x ^ 2) = fun x ↦ 1 + (2 * g x + g x ^ 2) := funext fun x ↦ by
      dsimp only [f]; ring
    rw [hpt, expectPMF_add, expectPMF_add, expectPMF_const, expectPMF_const_mul, hg0]
    linarith [expectPMF_nonneg N (f := fun x ↦ g x ^ 2) fun _ ↦ sq_nonneg _]
  have hf2_mem : f ^ 2 ∈ pointwisePow V 4 :=
    pointwisePow_mono_of_one_mem h1V (by decide : 2 ≤ 4) (pow_mem_pointwisePow hfV 2)
  have hf4_mem : f ^ 4 ∈ pointwisePow V 4 := pow_mem_pointwisePow hfV 4
  have h2diff : |expectPMF P (fun x ↦ f x ^ 2) - expectPMF N (fun x ↦ f x ^ 2)| ≤
      ε₄ * l4NormPMF N f ^ 2 := by
    have h := abs_expectPMF_sub_le_familyAdv hsupp hf2_mem
    have hl2 : l2NormPMF N (f ^ 2) = l4NormPMF N f ^ 2 := by
      have hsq_eq : l2NormPMF N (f ^ 2) ^ 2 = (l4NormPMF N f ^ 2) ^ 2 := by
        rw [l2NormPMF_sq, show (l4NormPMF N f ^ 2) ^ 2 = l4NormPMF N f ^ 4 by ring,
          l4NormPMF_pow_four]
        exact sum_congr rfl fun x _ ↦ by simp only [Pi.pow_apply]; ring
      exact le_antisymm (le_of_sq_le_sq hsq_eq.le (sq_nonneg _))
        (le_of_sq_le_sq hsq_eq.ge (l2NormPMF_nonneg _ _))
    rw [hl2] at h
    exact h
  have h4diff : |expectPMF P (fun x ↦ f x ^ 4) - expectPMF N (fun x ↦ f x ^ 4)| ≤
      ε₄ * l8NormPMF N f ^ 4 := by
    have h := abs_expectPMF_sub_le_familyAdv hsupp hf4_mem
    have hl2 : l2NormPMF N (f ^ 4) = l8NormPMF N f ^ 4 := by
      have hsq_eq : l2NormPMF N (f ^ 4) ^ 2 = (l8NormPMF N f ^ 4) ^ 2 := by
        rw [l2NormPMF_sq, show (l8NormPMF N f ^ 4) ^ 2 = l8NormPMF N f ^ 8 by ring,
          l8NormPMF_pow_eight]
        exact sum_congr rfl fun x _ ↦ by simp only [Pi.pow_apply]; ring
      exact le_antisymm (le_of_sq_le_sq hsq_eq.le (pow_nonneg (l8NormPMF_nonneg _ _) 4))
        (le_of_sq_le_sq hsq_eq.ge (l2NormPMF_nonneg _ _))
    rw [hl2] at h
    exact h
  have hf2P_sq : (7 : ℝ) / 8 * l2NormPMF N f ^ 2 ≤ l2NormPMF P f ^ 2 := by
    have h4sq : l4NormPMF N f ^ 2 ≤ c * l2NormPMF N f ^ 2 := by
      have h := pow_le_pow_left₀ (l4NormPMF_nonneg N f) (hhyp24 f hfV) 2
      rwa [mul_pow, Real.sq_sqrt hcpos.le] at h
    have h1 := (abs_le.mp h2diff).1
    rw [← l2NormPMF_sq, ← l2NormPMF_sq] at h1
    have hcε : c * ε₄ ≤ 1 / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hadv4 hcpos.le
      have hcancel : c * (1 / (8 * c)) = 1 / 8 := by field_simp [hcpos.ne']
      linarith
    nlinarith [sq_nonneg (l2NormPMF N f)]
  have hf4P_pow : l4NormPMF P f ^ 4 ≤ (9 : ℝ) / 8 * l4NormPMF N f ^ 4 := by
    have h8pow : l8NormPMF N f ^ 4 ≤ c * l4NormPMF N f ^ 4 := by
      have h := pow_le_pow_left₀ (l8NormPMF_nonneg N f) (hhyp f hfV) 4
      rw [mul_pow, ← Real.rpow_natCast (c ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hcpos.le,
        show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have h1 := (abs_le.mp h4diff).2
    rw [← l4NormPMF_pow_four, ← l4NormPMF_pow_four] at h1
    have hcε : c * ε₄ ≤ 1 / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hadv4 hcpos.le
      have hcancel : c * (1 / (8 * c)) = 1 / 8 := by field_simp [hcpos.ne']
      linarith
    nlinarith [pow_nonneg (l4NormPMF_nonneg N f) 4]
  -- Step 3: Lower bound `‖1 + g‖_{1, P} ≥ (2c)⁻¹ ‖g‖_{2, N}`.
  have hl1P_ge : (2 * c)⁻¹ * l2NormPMF N g ≤ l1NormPMF P f := by
    have hlog := log_convexity_L1_L2_L4 P f
    -- `(‖f‖_{1, P} * ‖f‖_{4, P}^2)^2 ≥ ‖f‖_{2, P}^6 ≥ (7/8)^3 ‖f‖_{2, N}^6`.
    have hsq1 : l2NormPMF P f ^ 6 ≤ l1NormPMF P f ^ 2 * l4NormPMF P f ^ 4 := by
      by_cases h40 : l4NormPMF P f = 0
      · have h20 : l2NormPMF P f = 0 :=
          le_antisymm ((l2NormPMF_le_l4NormPMF P f).trans_eq h40) (l2NormPMF_nonneg P f)
        simp [h20, h40]
      · have h4pos : 0 < l4NormPMF P f := lt_of_le_of_ne (l4NormPMF_nonneg P f) (Ne.symm h40)
        have hmul : l2NormPMF P f ^ 3 ≤ l1NormPMF P f * l4NormPMF P f ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos h4pos)).mp hlog
        have := pow_le_pow_left₀ (pow_nonneg (l2NormPMF_nonneg P f) 3) hmul 2
        simpa only [mul_pow, ← pow_mul] using this
    have hsq2 : ((7 : ℝ) / 8) ^ 3 * l2NormPMF N f ^ 6 ≤ l2NormPMF P f ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hf2P_sq 3
      simpa only [mul_pow, ← pow_mul] using this
    have h4N_pos : 0 < l4NormPMF N f := by
      have := l2NormPMF_le_l4NormPMF N f
      linarith
    have h4N_le : l4NormPMF N f ^ 4 ≤ c ^ 2 * l2NormPMF N f ^ 4 := by
      have h := pow_le_pow_left₀ (l4NormPMF_nonneg N f) (hhyp24 f hfV) 4
      rw [mul_pow, show Real.sqrt c ^ 4 = (Real.sqrt c ^ 2) ^ 2 by ring,
        Real.sq_sqrt hcpos.le] at h
      exact h
    have hsq3 : l1NormPMF P f ^ 2 * l4NormPMF P f ^ 4 ≤
        l1NormPMF P f ^ 2 * ((9 : ℝ) / 8 * (c ^ 2 * l2NormPMF N f ^ 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact hf4P_pow.trans (mul_le_mul_of_nonneg_left h4N_le (by norm_num))
    have hcomb : ((7 : ℝ) / 8) ^ 3 * l2NormPMF N f ^ 6 ≤
        l1NormPMF P f ^ 2 * ((9 : ℝ) / 8 * c ^ 2) * l2NormPMF N f ^ 4 := by
      linarith
    have hf4_pos : 0 < l2NormPMF N f ^ 4 := by positivity
    have hdiv : ((7 : ℝ) / 8) ^ 3 * l2NormPMF N f ^ 2 ≤
        l1NormPMF P f ^ 2 * ((9 : ℝ) / 8 * c ^ 2) := by
      nlinarith
    have hconst : (1 : ℝ) / 4 * ((9 : ℝ) / 8) ≤ ((7 : ℝ) / 8) ^ 3 := by norm_num
    have hfinal_sq : ((2 * c)⁻¹ * l2NormPMF N f) ^ 2 ≤ l1NormPMF P f ^ 2 := by
      have hrew : ((2 * c)⁻¹ * l2NormPMF N f) ^ 2 * ((9 : ℝ) / 8 * c ^ 2) =
          (1 : ℝ) / 4 * ((9 : ℝ) / 8) * l2NormPMF N f ^ 2 := by
        field_simp [hcpos.ne']; ring
      have hpos9 : 0 < (9 : ℝ) / 8 * c ^ 2 := by positivity
      have : ((2 * c)⁻¹ * l2NormPMF N f) ^ 2 * ((9 : ℝ) / 8 * c ^ 2) ≤
          l1NormPMF P f ^ 2 * ((9 : ℝ) / 8 * c ^ 2) := by
        rw [hrew]
        exact (mul_le_mul_of_nonneg_right hconst (sq_nonneg _)).trans hdiv
      nlinarith
    have hl1f : (2 * c)⁻¹ * l2NormPMF N f ≤ l1NormPMF P f :=
      le_of_sq_le_sq hfinal_sq (l1NormPMF_nonneg P f)
    exact (mul_le_mul_of_nonneg_left hf2N_ge (by positivity)).trans hl1f
  -- Step 4: Combine with `t = 4 c ε ≤ 1/2` (`t1.tex:113-131`).
  set t := 4 * c * ε
  have ht0 : 0 ≤ t := by positivity
  have ht_half : t ≤ 1 / 2 := by
    have : c * ε ≤ 1 / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hε_le hcpos.le
      have hcancel : c * (1 / (8 * c)) = 1 / 8 := by field_simp [hcpos.ne']
      linarith
    linarith
  have hEg : -ε * l2NormPMF N g ≤ expectPMF P g := by
    have h := (abs_le.mp (abs_expectPMF_sub_le_familyAdv hsupp hg)).1
    rw [hg0, sub_zero] at h
    nlinarith [l2NormPMF_nonneg N g]
  have hpt (x : Ω) : (1 - t) * f x + t * |f x| ≤ σ.fn (f x) := by
    have hmax : max 0 (f x) = (1 / 2) * f x + (1 / 2) * |f x| := by
      rcases le_total 0 (f x) with hx | hx
      · rw [max_eq_right hx, abs_of_nonneg hx]; ring
      · rw [max_eq_left hx, abs_of_nonpos hx]; ring
    have hle : (1 - t) * f x + t * |f x| ≤ max 0 (f x) := by
      rw [hmax]
      nlinarith [le_abs_self (f x)]
    exact hle.trans (σ.ge_max (f x))
  have hE1 : expectPMF P (fun x ↦ (1 - t) * f x + t * |f x|) ≤ expectPMF P (fun x ↦ σ.fn (f x)) :=
    expectPMF_mono P hpt
  rw [expectPMF_add, expectPMF_const_mul, expectPMF_const_mul] at hE1
  have hEf : expectPMF P f = 1 + expectPMF P g := by
    simp only [f, expectPMF_add, expectPMF_const]
  rw [hEf] at hE1
  have hcoef : (1 - t) * (-ε * l2NormPMF N g) ≤ (1 - t) * expectPMF P g :=
    mul_le_mul_of_nonneg_left hEg (by linarith)
  have hterm : t * ((2 * c)⁻¹ * l2NormPMF N g) = 2 * ε * l2NormPMF N g := by
    simp only [t]; field_simp [hcpos.ne']; ring
  have hterm_le : 2 * ε * l2NormPMF N g ≤ t * l1NormPMF P f := by
    rw [← hterm]
    exact mul_le_mul_of_nonneg_left hl1P_ge ht0
  have hl1def : expectPMF P (fun x ↦ |f x|) = l1NormPMF P f := rfl
  rw [hl1def] at hE1
  have hneg_t : -(t * ε * l2NormPMF N g) ≤ 0 := by
    have : 0 ≤ t * ε * l2NormPMF N g := mul_nonneg (mul_nonneg ht0 hε_nn) (l2NormPMF_nonneg N g)
    linarith
  nlinarith

/-- Linear combination $g_w(x) = \sum_{i : \mathrm{Fin}\ \ell} w_i f_{i+1}(x)$ in the non-constant
basis vectors of `hV`. -/
@[expose] noncomputable def basisLinComb {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q : ℝ}
    (hV : TractableBasis N V q) (w : EuclideanSpace ℝ (Fin hV.dim)) (x : Ω) : ℝ :=
  ∑ i : Fin hV.dim, w.ofLp i * hV.basis i.succ x

/-- Sum formula for `basisLinComb`. -/
theorem basisLinComb_eq_sum {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q : ℝ}
    (hV : TractableBasis N V q) (w : EuclideanSpace ℝ (Fin hV.dim)) (x : Ω) :
    basisLinComb hV w x = ∑ i : Fin hV.dim, w.ofLp i * hV.basis i.succ x :=
  rfl

/-- `basisLinComb hV w` belongs to `V`. -/
theorem basisLinComb_mem {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q : ℝ}
    (hV : TractableBasis N V q) (w : EuclideanSpace ℝ (Fin hV.dim)) :
    basisLinComb hV w ∈ V := by
  have heq : basisLinComb hV w = ∑ i : Fin hV.dim, w.ofLp i • hV.basis i.succ := by
    funext x; simp [basisLinComb]
  have hmem : ∑ i : Fin hV.dim, w.ofLp i • hV.basis i.succ ∈
      Submodule.span ℝ (Set.range hV.basis) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
  rw [hV.span_eq] at hmem
  rwa [heq]

/-- `basisLinComb hV w` has zero mean under `N`. -/
theorem expectPMF_basisLinComb {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q : ℝ}
    (hV : TractableBasis N V q) (w : EuclideanSpace ℝ (Fin hV.dim)) :
    expectPMF N (basisLinComb hV w) = 0 := by
  change expectPMF N (fun x ↦ ∑ i : Fin hV.dim, w.ofLp i * hV.basis i.succ x) = 0
  rw [expectPMF_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [expectPMF_const_mul]
  have h0 := hV.orthonormal.2 0 i.succ (Fin.succ_ne_zero i).symm
  simp only [innerPMF_eq_expectPMF, hV.basis_zero, one_mul] at h0
  rw [h0, mul_zero]

/-- Parseval identity for `basisLinComb`: $\|g_w\|_{2, N} = \|w\|_2$. -/
theorem l2NormPMF_basisLinComb {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q : ℝ}
    (hV : TractableBasis N V q) (w : EuclideanSpace ℝ (Fin hV.dim)) :
    l2NormPMF N (basisLinComb hV w) = ‖w‖ := by
  rw [l2NormPMF_eq_sqrt, EuclideanSpace.norm_eq]
  congr 1
  have hsq : expectPMF N (fun x ↦ basisLinComb hV w x ^ 2) =
      innerPMF N (basisLinComb hV w) (basisLinComb hV w) := by
    simp only [innerPMF_eq_expectPMF, sq]
  rw [hsq]
  conv_lhs => rw [innerPMF_eq_expectPMF]
  simp only [basisLinComb, sum_mul, mul_sum, expectPMF_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have : (fun x ↦ w.ofLp i * hV.basis i.succ x * (w.ofLp i * hV.basis i.succ x)) =
        fun x ↦ w.ofLp i ^ 2 * (hV.basis i.succ x * hV.basis i.succ x) := by funext x; ring
    rw [this, expectPMF_const_mul]
    have hii := hV.orthonormal.1 i.succ
    rw [innerPMF_eq_expectPMF] at hii
    rw [hii, mul_one, Real.norm_eq_abs, sq_abs]
  · intro j _ hji
    have : (fun x ↦ w.ofLp j * hV.basis j.succ x * (w.ofLp i * hV.basis i.succ x)) =
        fun x ↦ (w.ofLp j * w.ofLp i) * (hV.basis j.succ x * hV.basis i.succ x) := by
      funext x; ring
    rw [this, expectPMF_const_mul]
    have hij := hV.orthonormal.2 j.succ i.succ (Fin.succ_injective _ |>.ne hji)
    rw [innerPMF_eq_expectPMF] at hij
    rw [hij, mul_zero]
  · intro h; exact False.elim (h (mem_univ i))

/-- Per-sample dual loss $\ell(w, x) = \sigma(1 + g_w(x))$ (`a1.tex:21`). -/
@[expose] noncomputable def dualLoss {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) (x : Ω) : ℝ :=
  σ.fn (1 + basisLinComb hV w x)

/-- Per-sample dual gradient $\nabla_w \ell(w, x) = \sigma'(1 + g_w(x)) \cdot \mathbf{f}(x)$
(`a1.tex:23`). -/
@[expose] noncomputable def dualGradSample {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) (x : Ω) : EuclideanSpace ℝ (Fin hV.dim) :=
  WithLp.toLp 2 fun i ↦ σ.deriv (1 + basisLinComb hV w x) * hV.basis i.succ x

/-- Coordinate formula for `dualGradSample`. -/
theorem dualGradSample_eq_toLp {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) (x : Ω) :
    dualGradSample hV σ w x =
      WithLp.toLp 2 fun i ↦ σ.deriv (1 + basisLinComb hV w x) * hV.basis i.succ x :=
  rfl

/-- Expected dual objective $F(w) = \mathbb{E}_P[\sigma(1 + g_w(x))]$ (`t1.tex:51`). -/
@[expose] noncomputable def dualObj {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (P : PMF Ω) (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) : ℝ :=
  expectPMF P (dualLoss hV σ w)

/-- Expected dual gradient $\nabla F(w) = \mathbb{E}_P[\sigma'(1 + g_w) \cdot \mathbf{f}]$
(`t1.tex:58`). -/
@[expose] noncomputable def dualGrad {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (P : PMF Ω) (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) : EuclideanSpace ℝ (Fin hV.dim) :=
  WithLp.toLp 2 fun i ↦
    innerPMF P (hV.basis i.succ) (fun x ↦ σ.deriv (1 + basisLinComb hV w x))

/-- Fréchet derivative of `dualObj` is given by `dualGrad`. -/
theorem hasFDerivAt_dualObj {P N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) :
    HasFDerivAt (dualObj P hV σ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin hV.dim))) (dualGrad P hV σ w)) w := by
  have hsample (x : Ω) :
      HasFDerivAt (fun u ↦ dualLoss hV σ u x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin hV.dim))) (dualGradSample hV σ w x))
        w := by
    let v : EuclideanSpace ℝ (Fin hV.dim) := WithLp.toLp 2 fun i ↦ hV.basis i.succ x
    have hlin : (fun u : EuclideanSpace ℝ (Fin hV.dim) ↦ 1 + basisLinComb hV u x) =
        fun u ↦ 1 + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin hV.dim)) v) u := by
      funext u
      simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, basisLinComb, v]
    have hinner : HasFDerivAt (fun u ↦ 1 + basisLinComb hV u x)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin hV.dim)) v) w := by
      rw [hlin]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin hV.dim)) v).hasFDerivAt).const_add 1
    have hcomp := (σ.hasDeriv (1 + basisLinComb hV w x)).comp_hasFDerivAt w hinner
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dualGradSample, v, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hsum : HasFDerivAt
      (fun u ↦ ∑ x : Ω, (P x).toReal * dualLoss hV σ u x)
      (∑ x : Ω, (P x).toReal •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin hV.dim))) (dualGradSample hV σ w x))
      w := HasFDerivAt.fun_sum fun x _ ↦ (hsample x).const_mul (P x).toReal
  refine hsum.congr_fderiv ?_
  ext u
  simp only [sum_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dualGrad, dualGradSample,
    innerPMF_eq_expectPMF, expectPMF_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  refine sum_congr rfl fun x _ ↦ ?_
  ring

/-- Per-sample gradient bound `‖dualGradSample hV σ w x‖ ≤ q ^ 3` (`a1.tex:24-25`). -/
theorem norm_dualGradSample_le {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (hq : 1 ≤ q) (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w : EuclideanSpace ℝ (Fin hV.dim)) (x : Ω) :
    ‖dualGradSample hV σ w x‖ ≤ q ^ 3 := by
  have hb (i : Fin hV.dim) : |hV.basis i.succ x| ≤ q := by
    have hmem : hV.basis i.succ ∈ Submodule.span ℝ (Set.range hV.basis) :=
      Submodule.subset_span ⟨i.succ, rfl⟩
    rw [hV.span_eq] at hmem
    have hsm := hV.smooth _ hmem
    have hnorm : l2NormPMF N (hV.basis i.succ) = 1 := by
      rw [l2NormPMF_eq_sqrt]
      have hii := hV.orthonormal.1 i.succ
      simp only [innerPMF_eq_expectPMF, ← sq] at hii
      rw [hii, Real.sqrt_one]
    rw [hnorm, mul_one] at hsm
    exact (abs_le_lInfNorm _ x).trans hsm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin hV.dim, ‖(dualGradSample hV σ w x).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin hV.dim, q ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        simp only [dualGradSample, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, mul_pow]
        have h1 : |σ.deriv (1 + basisLinComb hV w x)| ≤ 1 := by
          rw [abs_of_nonneg (σ.deriv_nonneg _)]; exact σ.deriv_le_one _
        have h1sq : |σ.deriv (1 + basisLinComb hV w x)| ^ 2 ≤ 1 := by
          nlinarith [abs_nonneg (σ.deriv (1 + basisLinComb hV w x))]
        have h2sq : |hV.basis i.succ x| ^ 2 ≤ q ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
        nlinarith [sq_nonneg |hV.basis i.succ x|]
    _ = (hV.dim : ℝ) * q ^ 2 := by simp
    _ ≤ q * q ^ 2 := mul_le_mul_of_nonneg_right hV.dim_le (sq_nonneg q)
    _ ≤ (q ^ 3) ^ 2 := by
        have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq
        nlinarith [sq_nonneg (q ^ 3 - 1)]

/-- Lipschitz smoothness of `dualGrad`:
`‖dualGrad P hV σ w₁ - dualGrad P hV σ w₂‖ ≤ L * q ^ 3 * ‖w₁ - w₂‖` (`a1.tex:26-34`). -/
theorem norm_dualGrad_sub_le {P N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)} {q δ L : ℝ}
    (hq : 1 ≤ q) (hL : 0 ≤ L) (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (w₁ w₂ : EuclideanSpace ℝ (Fin hV.dim)) :
    ‖dualGrad P hV σ w₁ - dualGrad P hV σ w₂‖ ≤ L * q ^ 3 * ‖w₁ - w₂‖ := by
  have hb (i : Fin hV.dim) (x : Ω) : |hV.basis i.succ x| ≤ q := by
    have hmem : hV.basis i.succ ∈ Submodule.span ℝ (Set.range hV.basis) :=
      Submodule.subset_span ⟨i.succ, rfl⟩
    rw [hV.span_eq] at hmem
    have hsm := hV.smooth _ hmem
    have hnorm : l2NormPMF N (hV.basis i.succ) = 1 := by
      rw [l2NormPMF_eq_sqrt]
      have hii := hV.orthonormal.1 i.succ
      simp only [innerPMF_eq_expectPMF, ← sq] at hii
      rw [hii, Real.sqrt_one]
    rw [hnorm, mul_one] at hsm
    exact (abs_le_lInfNorm _ x).trans hsm
  have hfnorm (x : Ω) : ∑ i : Fin hV.dim, hV.basis i.succ x ^ 2 ≤ q ^ 3 := by
    calc ∑ i : Fin hV.dim, hV.basis i.succ x ^ 2
        ≤ ∑ _i : Fin hV.dim, q ^ 2 := sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2
      _ = (hV.dim : ℝ) * q ^ 2 := by simp
      _ ≤ q * q ^ 2 := mul_le_mul_of_nonneg_right hV.dim_le (sq_nonneg q)
      _ = q ^ 3 := by ring
  have hsample (x : Ω) :
      ‖dualGradSample hV σ w₁ x - dualGradSample hV σ w₂ x‖ ≤ L * q ^ 3 * ‖w₁ - w₂‖ := by
    have hcomb : |basisLinComb hV w₁ x - basisLinComb hV w₂ x| ≤
        Real.sqrt (q ^ 3) * ‖w₁ - w₂‖ := by
      have hdiff : basisLinComb hV w₁ x - basisLinComb hV w₂ x =
          ∑ i : Fin hV.dim, (w₁.ofLp i - w₂.ofLp i) * hV.basis i.succ x := by
        rw [basisLinComb, basisLinComb, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hdiff]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin hV.dim))
        (fun i ↦ w₁.ofLp i - w₂.ofLp i) (fun i ↦ hV.basis i.succ x)
      have hw : ∑ i : Fin hV.dim, (w₁.ofLp i - w₂.ofLp i) ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      rw [hw] at hcs
      have hsq : (∑ i : Fin hV.dim, (w₁.ofLp i - w₂.ofLp i) * hV.basis i.succ x) ^ 2 ≤
          (Real.sqrt (q ^ 3) * ‖w₁ - w₂‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc _ ≤ ‖w₁ - w₂‖ ^ 2 * ∑ i : Fin hV.dim, hV.basis i.succ x ^ 2 := hcs
          _ ≤ ‖w₁ - w₂‖ ^ 2 * q ^ 3 := mul_le_mul_of_nonneg_left (hfnorm x) (sq_nonneg _)
          _ = q ^ 3 * ‖w₁ - w₂‖ ^ 2 := mul_comm _ _
      exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
    have hd : |σ.deriv (1 + basisLinComb hV w₁ x) - σ.deriv (1 + basisLinComb hV w₂ x)| ≤
        L * (Real.sqrt (q ^ 3) * ‖w₁ - w₂‖) := by
      have h1 := σ.deriv_lipschitz (1 + basisLinComb hV w₁ x) (1 + basisLinComb hV w₂ x)
      rw [add_sub_add_left_eq_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcomb hL)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    have hfactor : ∑ i : Fin hV.dim, ‖(dualGradSample hV σ w₁ x -
      dualGradSample hV σ w₂ x).ofLp i‖ ^ 2 =
        (σ.deriv (1 + basisLinComb hV w₁ x) - σ.deriv (1 + basisLinComb hV w₂ x)) ^ 2 *
          ∑ i : Fin hV.dim, hV.basis i.succ x ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, dualGradSample, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfactor]
    calc _ ≤ (L * (Real.sqrt (q ^ 3) * ‖w₁ - w₂‖)) ^ 2 * q ^ 3 :=
          mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2)
            (hfnorm x) (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (L * q ^ 3 * ‖w₁ - w₂‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  -- Average over `x ∼ P` via triangle inequality in `EuclideanSpace`.
  have havg : dualGrad P hV σ w₁ - dualGrad P hV σ w₂ =
      ∑ x : Ω, (P x).toReal • (dualGradSample hV σ w₁ x - dualGradSample hV σ w₂ x) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp only [PiLp.sub_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dualGrad, dualGradSample, innerPMF_eq_expectPMF, expectPMF_eq_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ by ring
  rw [havg]
  calc ‖∑ x : Ω, (P x).toReal • (dualGradSample hV σ w₁ x - dualGradSample hV σ w₂ x)‖
      ≤ ∑ x : Ω, ‖(P x).toReal • (dualGradSample hV σ w₁ x - dualGradSample hV σ w₂ x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : Ω, (P x).toReal * ‖dualGradSample hV σ w₁ x - dualGradSample hV σ w₂ x‖ := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ L * q ^ 3 * ‖w₁ - w₂‖ := expectPMF_le_of_le P hsample

/-- Existence and norm bound of the global minimizer $\hat{w}$ of `dualObj P hV σ`. -/
theorem exists_dualObj_minimizer {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V : Submodule ℝ (Ω → ℝ)} {q c δ L : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (hhyp : ∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f)
    (hadv4 : familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ)) ≤ 1 / (8 * c))
    (hδ_le : δ ≤ familyAdv P N (V : Set (Ω → ℝ))) :
    ∃ wHat : EuclideanSpace ℝ (Fin hV.dim),
      ‖wHat‖ ≤ 4 * c + 1 ∧ ∀ w, dualObj P hV σ wHat ≤ dualObj P hV σ w := by
  have h1V : (1 : Ω → ℝ) ∈ V := by
    rw [← hV.span_eq]
    exact Submodule.subset_span ⟨0, hV.basis_zero⟩
  set ε₁ := familyAdv P N (V : Set (Ω → ℝ))
  have hε₁_pos : 0 < ε₁ := lt_of_lt_of_le hδ hδ_le
  have hV_le : V ≤ pointwisePow V 4 := by
    simpa [pointwisePow_eq_pow] using pointwisePow_mono_of_one_mem h1V (by decide : 1 ≤ 4)
  have hε₁_le : ε₁ ≤ 1 / (8 * c) := (familyAdv_mono hsupp hV_le).trans hadv4
  have hF0 : dualObj P hV σ 0 ≤ 1 + δ := by
    rw [dualObj]
    refine expectPMF_le_of_le P fun x ↦ ?_
    have h0 : basisLinComb hV 0 x = 0 := by simp [basisLinComb]
    rw [dualLoss, h0, add_zero]
    linarith [σ.at_one_le]
  have hcoerc (w : EuclideanSpace ℝ (Fin hV.dim)) :
      1 - 4 * c * ε₁ + ε₁ * ‖w‖ ≤ dualObj P hV σ w := by
    have h := claim_optim_bound hsupp h1V hc σ hhyp hadv4 le_rfl hε₁_le
      (basisLinComb_mem hV w) (expectPMF_basisLinComb hV w)
    rwa [l2NormPMF_basisLinComb hV w] at h
  have hcont : Continuous (dualObj P hV σ) := by
    have hdiff : Differentiable ℝ (dualObj P hV σ) :=
      fun w ↦ (hasFDerivAt_dualObj hV σ w).differentiableAt
    exact hdiff.continuous
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin hV.dim)) (4 * c + 1)
  have hBcomp : IsCompact B := isCompact_closedBall 0 (4 * c + 1)
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨wHat, hwHatB, hwHatMin⟩ := hBcomp.exists_isMinOn hBne hcont.continuousOn
  refine ⟨wHat, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hwHatB, fun w ↦ ?_⟩
  by_cases hwB : w ∈ B
  · exact hwHatMin hwB
  · have hgt : 4 * c + 1 < ‖w‖ := by
      simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hwB
    have hw0_min : dualObj P hV σ wHat ≤ dualObj P hV σ 0 :=
      hwHatMin (Metric.mem_closedBall_self (by linarith))
    have hcoerc_w := hcoerc w
    have hε₁_gt : 4 * c * ε₁ + δ < ε₁ * ‖w‖ := by nlinarith
    linarith

/-- Coordinate-wise rounding to a dyadic grid of mesh `η_r > 0`. -/
@[expose] noncomputable def roundGrid {d : ℕ} (ηr : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (⌊w.ofLp i / ηr⌋ : ℝ) * ηr

/-- Distance between a vector and its coordinate-wise grid rounding is at most
$\sqrt{d} \cdot \eta_r$. -/
theorem norm_roundGrid_sub_le {d : ℕ} {ηr : ℝ} (hηr : 0 < ηr)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖roundGrid ηr w - w‖ ≤ Real.sqrt d * ηr := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, ‖(roundGrid ηr w - w).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin d, ηr ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        simp only [PiLp.sub_apply, roundGrid, Real.norm_eq_abs]
        have hfl1 : (⌊w.ofLp i / ηr⌋ : ℝ) ≤ w.ofLp i / ηr := Int.floor_le _
        have hfl2 : w.ofLp i / ηr - 1 < (⌊w.ofLp i / ηr⌋ : ℝ) := Int.sub_one_lt_floor _
        have h1 : (⌊w.ofLp i / ηr⌋ : ℝ) * ηr ≤ w.ofLp i := (le_div_iff₀ hηr).mp hfl1
        have h2 : w.ofLp i - ηr < (⌊w.ofLp i / ηr⌋ : ℝ) * ηr := by
          have := mul_lt_mul_of_pos_right hfl2 hηr
          rw [sub_mul, div_mul_cancel₀ _ hηr.ne', one_mul] at this
          exact this
        have habs : |(⌊w.ofLp i / ηr⌋ : ℝ) * ηr - w.ofLp i| ≤ ηr := by
          rw [abs_le]; constructor <;> linarith
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (d : ℝ) * ηr ^ 2 := by simp

/-- **SGD + Rounding First-Order Optimality** (`claim:sgd`, `t1.tex:59-63`, `a1.tex`):
with $T = \mathrm{poly}(q, \delta^{-1}, \beta^{-1})$ steps of SGD on `dualLoss hV σ` and
coordinate rounding to precision $\eta_r = \delta^2 / (6 q^4)$ ($O(\log(q/\delta))$ bits),
with probability at least $1 - \beta$ the rounded vector $w^*$ satisfies
$\|\nabla F(w^*)\|_2 \le \delta / 3$. -/
theorem claim_sgd {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V : Submodule ℝ (Ω → ℝ)} {q c δ : ℝ} (hq : 1 ≤ q) (hc : 1 ≤ c) (hδ : 0 < δ)
    (hV : TractableBasis N V q) (σ : SmoothReLU δ (1 / δ))
    (hhyp : ∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f)
    (hadv4 : familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ)) ≤ 1 / (8 * c))
    (hδ_le : δ ≤ familyAdv P N (V : Set (Ω → ℝ)))
    {β : ℝ} (hβ : 0 < β) :
    let B : ℝ := 4 * c + 1
    let K : ℝ := q ^ 3
    let R : ℝ := q ^ 3 / δ
    let δ' : ℝ := δ ^ 2 / (72 * R)
    let T : ℕ := Nat.ceil ((B * K / (β * δ')) ^ 2) + 1
    let η : ℝ := B / (K * Real.sqrt T)
    let ηr : ℝ := δ ^ 2 / (6 * q ^ 4)
    1 - β ≤ ((iidPMF T P).toOuterMeasure
      {S | ‖dualGrad P hV σ (roundGrid ηr (sgdAverage (dualGradSample hV σ) η S))‖ ≤
        δ / 3}).toReal := by
  intro B K R δ' T η ηr
  obtain ⟨wHat, hwHatB, hwHatMin⟩ := exists_dualObj_minimizer hsupp hc hδ hV σ hhyp hadv4 hδ_le
  have hB : 0 < B := by positivity
  have hK : 0 < K := by positivity
  have hR : 0 < R := by positivity
  have hδ' : 0 < δ' := by positivity
  have hηr : 0 < ηr := by positivity
  have hsub (x : Ω) (w u : EuclideanSpace ℝ (Fin hV.dim)) :
      dualLoss hV σ w x + ⟪dualGradSample hV σ w x, u - w⟫ ≤ dualLoss hV σ u x := by
    have h1 := σ.sub_ge_deriv_mul (1 + basisLinComb hV w x) (1 + basisLinComb hV u x)
    have hdiff : (1 + basisLinComb hV u x) - (1 + basisLinComb hV w x) =
        ∑ i : Fin hV.dim, (u.ofLp i - w.ofLp i) * hV.basis i.succ x := by
      rw [add_sub_add_left_eq_sub, basisLinComb, basisLinComb, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    have hinn : ⟪dualGradSample hV σ w x, u - w⟫ =
        σ.deriv (1 + basisLinComb hV w x) *
          ((1 + basisLinComb hV u x) - (1 + basisLinComb hV w x)) := by
      rw [hdiff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, dualGradSample, WithLp.ofLp_toLp]
      ring
    rw [hinn]
    exact h1
  have hsgd := sgd_convergence_finite P hsub hK (fun x w ↦ norm_dualGradSample_le hq hV σ w x)
    hwHatMin hB hwHatB hδ' hβ
  refine hsgd.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  intro S hS
  change ‖dualGrad P hV σ (roundGrid ηr (sgdAverage (dualGradSample hV σ) η S))‖ ≤ δ / 3
  change dualObj P hV σ (sgdAverage (dualGradSample hV σ) η S) ≤ dualObj P hV σ wHat + δ' at hS
  set wBar := sgdAverage (dualGradSample hV σ) η S
  have hlip : ∀ u v, ‖dualGrad P hV σ u - dualGrad P hV σ v‖ ≤ R * ‖u - v‖ := by
    intro u v
    have := norm_dualGrad_sub_le (P := P) hq (by positivity) hV σ u v
    simpa [R, div_eq_inv_mul] using this
  have hgg := smooth_convex_grad_norm_sq_le hR (hasFDerivAt_dualObj hV σ) hlip hwHatMin wBar
  have hgradBar : ‖dualGrad P hV σ wBar‖ ≤ δ / 6 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : ‖dualGrad P hV σ wBar‖ ^ 2 ≤ 2 * R * δ' := by
      rw [div_le_iff₀ (by positivity)] at hgg
      nlinarith
    have h2 : 2 * R * δ' = (δ / 6) ^ 2 := by
      simp only [δ']; field_simp [hR.ne']; ring
    linarith
  have hround_err : ‖dualGrad P hV σ (roundGrid ηr wBar) - dualGrad P hV σ wBar‖ ≤ δ / 6 := by
    have h1 := hlip (roundGrid ηr wBar) wBar
    have h2 := norm_roundGrid_sub_le hηr wBar
    have hsqrt_le : Real.sqrt hV.dim ≤ q := by
      have hdim_le : (hV.dim : ℝ) ≤ q ^ 2 := hV.dim_le.trans (by nlinarith)
      exact (Real.sqrt_le_sqrt hdim_le).trans_eq (Real.sqrt_sq (by linarith))
    calc ‖dualGrad P hV σ (roundGrid ηr wBar) - dualGrad P hV σ wBar‖
        ≤ R * (Real.sqrt hV.dim * ηr) := h1.trans (mul_le_mul_of_nonneg_left h2 hR.le)
      _ ≤ R * (q * ηr) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt_le hηr.le) hR.le
      _ = δ / 6 := by simp only [R, ηr]; field_simp [hδ.ne', (by linarith : (0 : ℝ) < q).ne']
  calc ‖dualGrad P hV σ (roundGrid ηr wBar)‖
      = ‖(dualGrad P hV σ (roundGrid ηr wBar) - dualGrad P hV σ wBar) + dualGrad P hV σ wBar‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖dualGrad P hV σ (roundGrid ηr wBar) - dualGrad P hV σ wBar‖ + ‖dualGrad P hV σ wBar‖ :=
        norm_add_le _ _
    _ ≤ δ / 6 + δ / 6 := add_le_add hround_err hgradBar
    _ = δ / 3 := by ring

/-- Deterministic core of `thm:general-2` (`t1.tex:73-101`): given ANY coefficient vector $w^*$
with $\|\nabla F(w^*)\|_2 \le \delta / 3$, the rejection probabilities $p(x) = \sigma'(1 +
g_{w^*}(x))$
satisfy $\mathbb{E}_P[p] \ge 1 - 5 c \varepsilon_1 \ge 3/8$, and the tilted distribution $P^*$
satisfies $\|dP^*/dP\|_\infty \le 1 + 14 c \varepsilon_1$ and $R^{(P^*, N)}[V] \le \delta$. -/
theorem hardcore_of_small_grad {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V : Submodule ℝ (Ω → ℝ)} {q c δ L : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hV : TractableBasis N V q) (σ : SmoothReLU δ L)
    (hhyp : ∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f)
    (hadv4 : familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ)) ≤ 1 / (8 * c))
    (hδ_le : δ ≤ familyAdv P N (V : Set (Ω → ℝ)))
    {wStar : EuclideanSpace ℝ (Fin hV.dim)}
    (hgrad : ‖dualGrad P hV σ wStar‖ ≤ δ / 3) :
    let p : Ω → ℝ := fun x ↦ σ.deriv (1 + basisLinComb hV wStar x)
    ∃ (hp0 : ∀ x, 0 ≤ p x) (hmean : 0 < expectPMF P p),
      3 / 8 ≤ expectPMF P p ∧
      relDensityLInf (tiltPMF P p hp0 hmean) P ≤ 1 + 14 * c * familyAdv P N (V : Set (Ω → ℝ)) ∧
      familyAdv (tiltPMF P p hp0 hmean) N (V : Set (Ω → ℝ)) ≤ δ := by
  intro p
  have h1V : (1 : Ω → ℝ) ∈ V := by
    rw [← hV.span_eq]
    exact Submodule.subset_span ⟨0, hV.basis_zero⟩
  set ε₁ := familyAdv P N (V : Set (Ω → ℝ))
  have hcpos : 0 < c := by linarith
  have hV_le : V ≤ pointwisePow V 4 := by
    simpa [pointwisePow_eq_pow] using pointwisePow_mono_of_one_mem h1V (by decide : 1 ≤ 4)
  have hε₁_le : ε₁ ≤ 1 / (8 * c) := (familyAdv_mono hsupp hV_le).trans hadv4
  have hcε₁ : c * ε₁ ≤ 1 / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hε₁_le hcpos.le
    have hcancel : c * (1 / (8 * c)) = 1 / 8 := by field_simp [hcpos.ne']
    linarith
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ σ.deriv_nonneg _
  have hp1 : ∀ x, p x ≤ 1 := fun x ↦ σ.deriv_le_one _
  -- Lower bound `E_P[p] ≥ 1 - 5 c ε₁ ≥ 3/8` (`t1.tex:77-85`).
  have hmean_ge : 1 - 5 * c * ε₁ ≤ expectPMF P p := by
    have hpt (x : Ω) :
        σ.fn (1 + basisLinComb hV wStar x) - σ.fn 0 - basisLinComb hV wStar x * p x ≤ p x := by
      have hconv := σ.sub_zero_le_mul_deriv (1 + basisLinComb hV wStar x)
      linarith
    have hE1 := expectPMF_mono P hpt
    rw [expectPMF_sub, expectPMF_sub, expectPMF_const] at hE1
    have hopt := claim_optim_bound hsupp h1V hc σ hhyp hadv4 le_rfl hε₁_le
      (basisLinComb_mem hV wStar) (expectPMF_basisLinComb hV wStar)
    rw [l2NormPMF_basisLinComb hV wStar] at hopt
    have hinner_eq : expectPMF P (fun x ↦ basisLinComb hV wStar x * p x) =
        ⟪wStar, dualGrad P hV σ wStar⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp only [basisLinComb, sum_mul, expectPMF_sum, dualGrad, WithLp.ofLp_toLp,
        innerPMF_eq_expectPMF, p]
      refine sum_congr rfl fun i _ ↦ ?_
      have hpt' : (fun x ↦ wStar.ofLp i * hV.basis i.succ x * p x) =
          fun x ↦ wStar.ofLp i * (hV.basis i.succ x * p x) := funext fun x ↦ by ring
      rw [show (fun x ↦ wStar.ofLp i * hV.basis i.succ x *
          σ.deriv (1 + ∑ x_1, wStar.ofLp x_1 * hV.basis x_1.succ x)) =
          fun x ↦ wStar.ofLp i * (hV.basis i.succ x * p x) from hpt',
        expectPMF_const_mul, mul_comm]
      rfl
    have hcs : expectPMF P (fun x ↦ basisLinComb hV wStar x * p x) ≤
        ‖wStar‖ * ‖dualGrad P hV σ wStar‖ := by
      rw [hinner_eq]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hcs2 : expectPMF P (fun x ↦ basisLinComb hV wStar x * p x) ≤ (δ / 3) * ‖wStar‖ := by
      nlinarith [norm_nonneg wStar]
    have hσ0 : σ.fn 0 ≤ c * ε₁ := by
      have h1 : σ.fn 0 ≤ δ := σ.at_zero_le
      have h2 : δ ≤ c * ε₁ := by nlinarith
      linarith
    have hδ3 : (δ / 3) * ‖wStar‖ ≤ ε₁ * ‖wStar‖ := by nlinarith [norm_nonneg wStar]
    linarith
  have hmean38 : (3 : ℝ) / 8 ≤ expectPMF P p := by linarith
  have hmean : 0 < expectPMF P p := by linarith
  refine ⟨hp0, hmean, hmean38, ?_, ?_⟩
  · -- Closeness: `‖dP*/dP‖_∞ ≤ 1 / E_P[p] ≤ 1 / (1 - 5 c ε₁) ≤ 1 + 14 c ε₁`.
    refine (relDensityLInf_tiltPMF_le hp0 hp1 hmean).trans ?_
    rw [div_le_iff₀ hmean]
    have hε₁_nn : 0 ≤ ε₁ := by linarith
    have hprod : 1 ≤ (1 + 14 * c * ε₁) * (1 - 5 * c * ε₁) := by
      nlinarith [mul_nonneg hcpos.le hε₁_nn]
    exact hprod.trans (mul_le_mul_of_nonneg_left hmean_ge (by positivity))
  · -- Hardness amplified to `δ` (`t1.tex:96-100`).
    rw [familyAdv_eq_sqrt_sum_sq hV.basis_zero hV.orthonormal hV.span_eq]
    have hsum_eq : ∑ i : Fin hV.dim, expectPMF (tiltPMF P p hp0 hmean) (hV.basis i.succ) ^ 2 =
        ‖dualGrad P hV σ wStar‖ ^ 2 / expectPMF P p ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_div]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [expectPMF_tiltPMF hp0 hmean, div_pow]
      simp [dualGrad, Real.norm_eq_abs, sq_abs, p]
    rw [hsum_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq hmean.le, div_le_iff₀ hmean]
    nlinarith

/-- **Moment-Matching Hardcore Lemma** (`thm:general-2`, `t1.tex:6-20`):
under $q$-tractability of $V$, $(4, 8)$-hypercontractivity with constant $c \ge 1$, and
$R^{(P, N)}[V^{\odot 4}] \le 1 / (8c)$, for every $\delta > 0$ and $\beta \in (0, 1)$, either
$\delta > R^{(P, N)}[V]$ (in which case $P^* = P$ suffices trivially) or running SGD for
$T = \mathrm{poly}(q, c, \delta^{-1}, \beta^{-1})$ steps with $O(\log(q/\delta))$-bit rounding
succeeds with probability $\ge 1 - \beta$ in producing acceptance probabilities $p(x) =
\sigma'(1 + g^*(x))$ such that $\mathbb{E}_P[p] \ge 3/8$, $\|dP^*/dP\|_\infty \le 1 + 14 c
R^{(P, N)}[V]$, and $R^{(P^*, N)}[V] \le \delta$. -/
theorem general_2_hardcore {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V : Submodule ℝ (Ω → ℝ)} {q c δ : ℝ} (hq : 1 ≤ q) (hc : 1 ≤ c) (hδ : 0 < δ)
    (hV : TractableBasis N V q) (σ : SmoothReLU δ (1 / δ))
    (hhyp : ∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f)
    (hadv4 : familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ)) ≤ 1 / (8 * c))
    {β : ℝ} (hβ : 0 < β) :
    (familyAdv P N (V : Set (Ω → ℝ)) ≤ δ ∧
      relDensityLInf P P ≤ 1 + 14 * c * familyAdv P N (V : Set (Ω → ℝ))) ∨
    (let B : ℝ := 4 * c + 1
     let K : ℝ := q ^ 3
     let R : ℝ := q ^ 3 / δ
     let δ' : ℝ := δ ^ 2 / (72 * R)
     let T : ℕ := Nat.ceil ((B * K / (β * δ')) ^ 2) + 1
     let η : ℝ := B / (K * Real.sqrt T)
     let ηr : ℝ := δ ^ 2 / (6 * q ^ 4)
     1 - β ≤ ((iidPMF T P).toOuterMeasure {S |
       let wStar := roundGrid ηr (sgdAverage (dualGradSample hV σ) η S)
       let p : Ω → ℝ := fun x ↦ σ.deriv (1 + basisLinComb hV wStar x)
       ∃ (hp0 : ∀ x, 0 ≤ p x) (hmean : 0 < expectPMF P p),
         3 / 8 ≤ expectPMF P p ∧
         relDensityLInf (tiltPMF P p hp0 hmean) P ≤ 1 + 14 * c * familyAdv P N (V : Set (Ω → ℝ)) ∧
         familyAdv (tiltPMF P p hp0 hmean) N (V : Set (Ω → ℝ)) ≤ δ}).toReal) := by
  by_cases htriv : familyAdv P N (V : Set (Ω → ℝ)) ≤ δ
  · left
    refine ⟨htriv, ?_⟩
    have hdens : relDensityLInf P P ≤ 1 :=
      relDensityLInf_le_of_forall zero_le_one fun x ↦ by rw [one_mul]
    have hε₁_nn : 0 ≤ familyAdv P N (V : Set (Ω → ℝ)) := by
      have h0 : testAdv P N 0 = 0 := by simp [testAdv_eq_div]
      exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _) ⟨0, V.zero_mem, rfl⟩
    nlinarith
  · right
    have hδ_le : δ ≤ familyAdv P N (V : Set (Ω → ℝ)) := le_of_not_ge htriv
    have hsgd := claim_sgd hsupp hq hc hδ hV σ hhyp hadv4 hδ_le hβ
    refine hsgd.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
    intro S hS
    exact hardcore_of_small_grad hsupp hc hδ hV σ hhyp hadv4 hδ_le hS

/-- **Exact zero-advantage compactness remark** (`t1.tex:28`): under the conditions of
`thm:general-2`, there exists a distribution $P^*$ with $P^*.\mathrm{support} \subseteq
P.\mathrm{support}$, $\|dP^*/dP\|_\infty \le 1 + 14 c R^{(P, N)}[V]$, and
$R^{(P^*, N)}[V] = 0$. -/
theorem general_2_exact_zero_moment_match {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {V : Submodule ℝ (Ω → ℝ)} {q c : ℝ} (hq : 1 ≤ q) (hc : 1 ≤ c)
    (hV : TractableBasis N V q)
    (hhyp : ∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f)
    (hadv4 : familyAdv P N (pointwisePow V 4 : Set (Ω → ℝ)) ≤ 1 / (8 * c)) :
    ∃ Pstar : PMF Ω,
      Pstar.support ⊆ P.support ∧
      relDensityLInf Pstar P ≤ 1 + 14 * c * familyAdv P N (V : Set (Ω → ℝ)) ∧
      familyAdv Pstar N (V : Set (Ω → ℝ)) = 0 := by
  set C := 1 + 14 * c * familyAdv P N (V : Set (Ω → ℝ))
  have hε₁_nn : 0 ≤ familyAdv P N (V : Set (Ω → ℝ)) := by
    have h0 : testAdv P N 0 = 0 := by simp [testAdv_eq_div]
    exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _) ⟨0, V.zero_mem, rfl⟩
  have hC : 0 ≤ C := by positivity
  -- For every `k : ℕ`, construct a PMF `Pseq k` with advantage `≤ 1 / (k + 1)`.
  have hex_seq (k : ℕ) : ∃ Q : PMF Ω,
      Q.support ⊆ P.support ∧ relDensityLInf Q P ≤ C ∧
        familyAdv Q N (V : Set (Ω → ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
    have hδ : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    rcases general_2_hardcore hsupp hq hc hδ hV (quadSmooth hδ) hhyp hadv4 (β := 1 / 2)
        (by norm_num) with ⟨hadv, hdens⟩ | hprob
    · exact ⟨P, subset_rfl, hdens, hadv⟩
    · -- Since the good event has probability ≥ 1/2 > 0, it is nonempty.
      dsimp only at hprob
      set B : ℝ := 4 * c + 1
      set K : ℝ := q ^ 3
      set R : ℝ := q ^ 3 / (1 / ((k : ℝ) + 1))
      set δ' : ℝ := (1 / ((k : ℝ) + 1)) ^ 2 / (72 * R)
      set T : ℕ := Nat.ceil ((B * K / ((1 / 2 : ℝ) * δ')) ^ 2) + 1
      set η : ℝ := B / (K * Real.sqrt T)
      set ηr : ℝ := (1 / ((k : ℝ) + 1)) ^ 2 / (6 * q ^ 4)
      let E : Set (Fin T → Ω) := {S |
          let wStar := roundGrid ηr (sgdAverage (dualGradSample hV (quadSmooth hδ)) η S)
          let p : Ω → ℝ := fun x ↦ (quadSmooth hδ).deriv (1 + basisLinComb hV wStar x)
          ∃ (hp0 : ∀ x, 0 ≤ p x) (hmean : 0 < expectPMF P p),
            3 / 8 ≤ expectPMF P p ∧
            relDensityLInf (tiltPMF P p hp0 hmean) P ≤ C ∧
            familyAdv (tiltPMF P p hp0 hmean) N (V : Set (Ω → ℝ)) ≤ 1 / ((k : ℝ) + 1)}
      have hpos : (0 : ℝ) < ((iidPMF T P).toOuterMeasure E).toReal := by
        have h1 : (1 : ℝ) - 1 / 2 ≤ ((iidPMF T P).toOuterMeasure E).toReal := hprob
        linarith
      have hne : E.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hpos
        simp at hpos
      obtain ⟨S, hp0, hmean, _, hdens, hadv⟩ := hne
      exact ⟨tiltPMF P _ hp0 hmean, tiltPMF_support_subset, hdens, hadv⟩
  choose Pseq hPseq_supp hPseq_dens hPseq_adv using hex_seq
  -- Helper: finite sum of convergent sequences converges to sum of limits.
  have htend_sum : ∀ (s : Finset Ω) (g : Ω → ℕ → ℝ) (L : Ω → ℝ),
      (∀ x ∈ s, Filter.Tendsto (g x) Filter.atTop (nhds (L x))) →
      Filter.Tendsto (fun k ↦ ∑ x ∈ s, g x k) Filter.atTop (nhds (∑ x ∈ s, L x)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert a s ha ih =>
      intro g L hg
      simp_rw [sum_insert ha]
      exact (hg a (mem_insert_self a s)).add
        (ih g L fun x hx ↦ hg x (mem_insert_of_mem hx))
  -- Embed into the compact box `Ω → [0, 1]`.
  let K : Set (Ω → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let u : ℕ → Ω → ℝ := fun k x ↦ (Pseq k x).toReal
  have huK : ∀ k, u k ∈ K := fun k x _ ↦
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one _ x⟩
  obtain ⟨v, hvK, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact huK
  have hv_nn (x : Ω) : 0 ≤ v x := (hvK x (Set.mem_univ x)).1
  have hv_sum : ∑ x : Ω, v x = 1 := by
    have htend : Filter.Tendsto (fun k ↦ ∑ x : Ω, u (φ k) x) Filter.atTop (nhds (∑ x : Ω, v x)) :=
      htend_sum univ (fun x k ↦ u (φ k) x) v fun x _ ↦ (tendsto_pi_nhds.mp hφ_lim) x
    have hconst : (fun k ↦ ∑ x : Ω, u (φ k) x) = fun _ ↦ 1 := by
      funext k; exact Cslib.Probability.PMF.sum_toReal (Pseq (φ k))
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  let Pstar : PMF Ω := ⟨fun x ↦ ENNReal.ofReal (v x), by
    have hsum : (∑ x : Ω, ENNReal.ofReal (v x)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hv_nn x, hv_sum, ENNReal.ofReal_one]
    rw [← hsum]; exact hasSum_fintype _⟩
  have hPstar_toReal (x : Ω) : (Pstar x).toReal = v x := ENNReal.toReal_ofReal (hv_nn x)
  have hPstar_le (x : Ω) : (Pstar x).toReal ≤ C * (P x).toReal := by
    rw [hPstar_toReal]
    refine le_of_tendsto ((tendsto_pi_nhds.mp hφ_lim) x) (Filter.Eventually.of_forall fun k ↦ ?_)
    by_cases hPx : P x = 0
    · have hQx : Pseq (φ k) x = 0 := by
        by_contra hne
        have hmem := hPseq_supp (φ k) ((PMF.mem_support_iff _ x).mpr hne)
        exact (PMF.mem_support_iff P x).mp hmem hPx
      simp [u, hQx, hPx]
    · have hPx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
      have hrat := (abs_le_lInfNorm (relDensity (Pseq (φ k)) P) x).trans (hPseq_dens (φ k))
      rw [relDensity_eq_div, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hPx_pos.le)] at hrat
      exact (div_le_iff₀ hPx_pos).mp hrat
  have hPstar_supp : Pstar.support ⊆ P.support := by
    intro x hx
    rw [PMF.mem_support_iff] at hx ⊢
    intro hP0
    have hle := hPstar_le x
    rw [hP0, ENNReal.toReal_zero, mul_zero] at hle
    have h0 : (Pstar x).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    have hne_top : Pstar x ≠ ⊤ := Pstar.apply_ne_top x
    exact hx ((ENNReal.toReal_eq_zero_iff (Pstar x)).mp h0 |>.resolve_right hne_top)
  refine ⟨Pstar, hPstar_supp, relDensityLInf_le_of_forall hC hPstar_le, ?_⟩
  rw [familyAdv_eq_sqrt_sum_sq hV.basis_zero hV.orthonormal hV.span_eq]
  have hzero (i : Fin hV.dim) : expectPMF Pstar (hV.basis i.succ) = 0 := by
    have htend : Filter.Tendsto (fun k ↦ expectPMF (Pseq (φ k)) (hV.basis i.succ)) Filter.atTop
        (nhds (expectPMF Pstar (hV.basis i.succ))) := by
      simp only [expectPMF_eq_sum, hPstar_toReal]
      exact htend_sum univ (fun x k ↦ u (φ k) x * hV.basis i.succ x)
        (fun x ↦ v x * hV.basis i.succ x) fun x _ ↦
        ((tendsto_pi_nhds.mp hφ_lim) x).mul_const (hV.basis i.succ x)
    have hbound (k : ℕ) : |expectPMF (Pseq (φ k)) (hV.basis i.succ)| ≤ 1 / ((φ k : ℝ) + 1) := by
      have hadv := hPseq_adv (φ k)
      rw [familyAdv_eq_sqrt_sum_sq hV.basis_zero hV.orthonormal hV.span_eq] at hadv
      have hle : expectPMF (Pseq (φ k)) (hV.basis i.succ) ^ 2 ≤
          ∑ j : Fin hV.dim, expectPMF (Pseq (φ k)) (hV.basis j.succ) ^ 2 :=
        single_le_sum (f := fun j : Fin hV.dim ↦ expectPMF (Pseq (φ k)) (hV.basis j.succ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      have hsq := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_sq_eq_abs] at hsq
      exact hsq.trans hadv
    have htend0 : Filter.Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact hinv.comp hφ_mono.tendsto_atTop
    have habs0 : |expectPMF Pstar (hV.basis i.succ)| ≤ 0 :=
      le_of_tendsto_of_tendsto htend.abs htend0 (Filter.Eventually.of_forall hbound)
    exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
  simp [hzero]

end HardcoreLemma

end Papers.arxiv_2505_01990
