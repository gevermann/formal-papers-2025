module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.PolicyGradient
import Papers.arxiv_2502_09432.GSTD
import Papers.arxiv_2502_09432.Geometry
import Papers.arxiv_2502_09432.RectangularDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis of Robust Policy Gradient (Algorithm 3)

This module formalizes the convergence analysis of Algorithm 3 (`alg:RPG`, `main.tex:561–579,
861–875, 1289–1297`), proving:
1. Unconditional `O(ε⁻⁴)` outer / `O(ε⁻⁸)` total inner convergence to an `ε`-Moreau-stationary
   point for ANY compact valid uncertainty set `U` (including non-rectangular `U_p`), via the
   Davis–Drusvyatskiy Moreau-envelope analysis for weakly concave functions.
2. Exact gradient/Moreau domination and global `O(ε⁻⁴)` outer / `O(ε⁻⁸)` total inner convergence
   to an `ε`-optimal robust policy for `s`-rectangular `L_p` uncertainty sets with `μ > 0` (and
   conditionally for any valid `U` satisfying Moreau domination).
3. Two counterexamples:
   * `nonRect_policyGrad_localMax_counterexample`: for a compact convex valid non-rectangular
     uncertainty set `U = conv {P₁, P₂}` with strictly positive `μ`, projected subgradient ascent
     admits a strict stationary local maximum strictly below `J*_U` (exact fixed point for every
     step size `η ≥ 0`).
   * `rpg_minus_sign_typo_counterexample`: refutation of the minus-sign typo `π_k - η ∇ J` at
     `main.tex:302, 865`.

## Main definitions

* `policyProj`: Euclidean projection onto the policy simplex product `policySet`.
* `moreauEnv`, `moreauProx`: upper Moreau envelope
  `φ_{1/ρ}(π) = max_{z ∈ Π} (J_U(z) - ρ/2 ‖z - π‖²)` and proximal maximizer.
* `algRPGSeq`: iterates of Algorithm 3 (`π_{k+1} = policyProj (π_k + η • ∇ J^{π_k}_{P_k})`).
* `algRPGTotalInnerIters`: cumulative inner Algorithm 1 iterations `∑_{k < T} c (k + 1)`.

## Main results

* `policyProj_var_ineq`, `policyProj_eq_self_of_var_ineq`, `saNormSq_policyProj_ascent_step`:
  Euclidean projection variational inequality and non-expansiveness.
* `moreauEnv_ascent_step`, `algRPG_moreau_stationarity`, `algRPG_total_inner_complexity`:
  unconditional `O(ε⁻⁴)` outer / `O(ε⁻⁸)` total inner Moreau-stationarity convergence of
  Algorithm 3 for any valid `U`.
* `sRect_moreau_global_domination`, `algRPG_global_convergence_of_domination`,
  `algRPG_global_convergence_sRect`: global `O(ε⁻⁴)` outer / `O(ε⁻⁸)` total inner optimality for
  `s`-rectangular `L_p` sets and Moreau-dominated sets.
* `nonRect_policyGrad_localMax_counterexample`, `rpg_minus_sign_typo_counterexample`.
-/

open scoped Matrix ENNReal BigOperators

namespace Papers.arxiv_2502_09432

public section

variable {S A : Type*}

/-! ### Euclidean projection onto the policy space `policySet` -/

/-- Existence of a Euclidean projection of `y : S → A → ℝ` onto the compact nonempty `policySet`. -/
theorem exists_policyProj [Fintype S] [Fintype A] [Nonempty A] (y : S → A → ℝ) :
    ∃ p ∈ policySet (S := S) (A := A),
      ∀ z ∈ policySet (S := S) (A := A), saNormSq (p - y) ≤ saNormSq (z - y) := by
  have hcont : Continuous (fun z : S → A → ℝ ↦ saNormSq (z - y)) := by
    simp only [saNormSq_eq, Pi.sub_apply]
    fun_prop
  obtain ⟨p, hp, hmin⟩ :=
    (isCompact_policySet (S := S) (A := A)).exists_isMinOn
      (nonempty_policySet (S := S) (A := A)) hcont.continuousOn
  exact ⟨p, hp, fun z hz ↦ hmin hz⟩

/-- Euclidean projection `Proj_Π(y)` onto `policySet` minimizing `saNormSq (p - y)`. -/
noncomputable def policyProj [Fintype S] [Fintype A] [Nonempty A] (y : S → A → ℝ) : S → A → ℝ :=
  Classical.choose (exists_policyProj y)

/-- `policyProj y` lies in `policySet`. -/
theorem policyProj_mem [Fintype S] [Fintype A] [Nonempty A] (y : S → A → ℝ) :
    policyProj y ∈ policySet (S := S) (A := A) :=
  (Classical.choose_spec (exists_policyProj y)).1

/-- `policyProj y` is a valid policy. -/
theorem isPolicy_policyProj [Fintype S] [Fintype A] [Nonempty A] (y : S → A → ℝ) :
    IsPolicy (policyProj y) :=
  mem_policySet.mp (policyProj_mem y)

/-- Minimality of `policyProj y`. -/
theorem policyProj_le [Fintype S] [Fintype A] [Nonempty A] (y : S → A → ℝ)
    {z : S → A → ℝ} (hz : z ∈ policySet (S := S) (A := A)) :
    saNormSq (policyProj y - y) ≤ saNormSq (z - y) :=
  (Classical.choose_spec (exists_policyProj y)).2 z hz

/-- Variational inequality characterizing Euclidean projection onto convex `policySet`:
`saInner (y - policyProj y) (z - policyProj y) ≤ 0` for all `z ∈ policySet`. -/
theorem policyProj_var_ineq [Fintype S] [Fintype A] [Nonempty A] (y : S → A → ℝ)
    {z : S → A → ℝ} (hz : z ∈ policySet (S := S) (A := A)) :
    saInner (y - policyProj y) (z - policyProj y) ≤ 0 := by
  set p := policyProj y
  by_contra h
  have hδ : 0 < saInner (y - p) (z - p) := lt_of_not_ge h
  set δ := saInner (y - p) (z - p)
  set N := saNormSq (z - p)
  have hN : 0 ≤ N := saNormSq_nonneg _
  set t := min (1 : ℝ) (δ / (N + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ δ / (N + 1) := min_le_right _ _
  have htN : t * N < 2 * δ := by
    have h1 : t * (N + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp ht_le_div
    nlinarith
  let zt : S → A → ℝ := (1 - t) • p + t • z
  have hzt_mem : zt ∈ policySet (S := S) (A := A) :=
    convex_policySet (policyProj_mem y) hz (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  have hmin := policyProj_le y hzt_mem
  have hdiff : zt - y = (p - y) + t • (z - p) := by
    ext s a; simp only [zt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiff, saNormSq_add, saInner_smul_right, saNormSq_smul] at hmin
  have hsign : saInner (p - y) (z - p) = -δ := by
    have : p - y = -(y - p) := by ext s a; simp
    rw [this]; simp only [δ, saInner_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [hsign] at hmin
  have hneg : 2 * (t * -δ) + t ^ 2 * N < 0 := by
    have : 2 * (t * -δ) + t ^ 2 * N = t * (t * N - 2 * δ) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

/-- Uniqueness via variational inequality: if `p ∈ policySet` satisfies
`∀ z ∈ policySet, saInner (y - p) (z - p) ≤ 0`, then `policyProj y = p`. -/
theorem policyProj_eq_self_of_var_ineq [Fintype S] [Fintype A] [Nonempty A]
    {y p : S → A → ℝ} (hp : p ∈ policySet (S := S) (A := A))
    (hvar : ∀ z ∈ policySet (S := S) (A := A), saInner (y - p) (z - p) ≤ 0) :
    policyProj y = p := by
  have hle : saNormSq (policyProj y - y) ≤ saNormSq (p - y) := policyProj_le y hp
  have hsplit : policyProj y - y = (policyProj y - p) - (y - p) := by
    ext s a; simp only [Pi.sub_apply]; ring
  rw [hsplit, saNormSq_sub, saInner_comm, saNormSq_sub_comm y p] at hle
  have hvi := hvar (policyProj y) (policyProj_mem y)
  have h0 : saNormSq (policyProj y - p) = 0 := by
    linarith [saNormSq_nonneg (policyProj y - p)]
  ext s a
  have hs : ∑ a', (policyProj y - p) s a' ^ 2 = 0 := by
    have hge : 0 ≤ ∑ a', (policyProj y - p) s a' ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle' : ∑ a', (policyProj y - p) s a' ^ 2 ≤ saNormSq (policyProj y - p) := by
      rw [saNormSq_eq]
      exact Finset.single_le_sum (f := fun s' ↦ ∑ a', (policyProj y - p) s' a' ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
    linarith
  have ha : (policyProj y - p) s a ^ 2 = 0 := by
    have hle' : (policyProj y - p) s a ^ 2 ≤ ∑ a', (policyProj y - p) s a' ^ 2 :=
      Finset.single_le_sum (f := fun a' ↦ (policyProj y - p) s a' ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    linarith [sq_nonneg ((policyProj y - p) s a)]
  have hsub0 : policyProj y s a - p s a = 0 := sq_eq_zero_iff.mp ha
  linarith

/-- Non-expansiveness of projection toward any feasible point `z ∈ policySet`:
`saNormSq (policyProj y - z) ≤ saNormSq (y - z) - saNormSq (y - policyProj y)`. -/
theorem saNormSq_policyProj_sub_le [Fintype S] [Fintype A] [Nonempty A]
    (y : S → A → ℝ) {z : S → A → ℝ} (hz : z ∈ policySet (S := S) (A := A)) :
    saNormSq (policyProj y - z) ≤ saNormSq (y - z) - saNormSq (y - policyProj y) := by
  have hsplit : y - z = (y - policyProj y) + (policyProj y - z) := by
    ext s a; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hvi := policyProj_var_ineq y hz
  have hneg : saInner (y - policyProj y) (policyProj y - z) =
      -saInner (y - policyProj y) (z - policyProj y) := by
    simp only [saInner_eq, Pi.sub_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsplit, saNormSq_add, hneg]
  linarith

/-- Standard projected gradient ascent quadratic bound:
`‖Proj_Π(π + η g) - z‖² ≤ ‖π - z‖² - 2 η ⟨g, z - π⟩ + η² ‖g‖²`. -/
theorem saNormSq_policyProj_ascent_step [Fintype S] [Fintype A] [Nonempty A]
    {π z : S → A → ℝ} (hz : z ∈ policySet (S := S) (A := A)) (η : ℝ) (g : S → A → ℝ) :
    saNormSq (policyProj (π + η • g) - z) ≤
      saNormSq (π - z) - 2 * η * saInner g (z - π) + η ^ 2 * saNormSq g := by
  have h1 := saNormSq_policyProj_sub_le (π + η • g) hz
  have h2 : saNormSq ((π + η • g) - z) =
      saNormSq (π - z) - 2 * η * saInner g (z - π) + η ^ 2 * saNormSq g := by
    have hsplit : (π + η • g) - z = (π - z) + η • g := by
      ext s a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, saNormSq_add, saInner_smul_right, saInner_comm (π - z) g, saNormSq_smul]
    have hneg : saInner g (π - z) = -saInner g (z - π) := by
      simp only [saInner_eq, Pi.sub_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hneg]; ring
  linarith [saNormSq_nonneg ((π + η • g) - policyProj (π + η • g))]

/-- Euclidean diameter bound on `policySet`: `saNormSq (π₁ - π₂) ≤ 2 * |S|`. -/
theorem saNormSq_policy_sub_le [Fintype S] [Fintype A]
    {π₁ π₂ : S → A → ℝ} (hπ₁ : IsPolicy π₁) (hπ₂ : IsPolicy π₂) :
    saNormSq (π₁ - π₂) ≤ 2 * Fintype.card S := by
  rw [saNormSq_eq]
  have hrow : ∀ s : S, ∑ a : A, (π₁ s a - π₂ s a) ^ 2 ≤ 2 := fun s ↦ by
    have h1 := isProbDist_iff.mp (isPolicy_iff.mp hπ₁ s)
    have h2 := isProbDist_iff.mp (isPolicy_iff.mp hπ₂ s)
    have hpt : ∀ a, (π₁ s a - π₂ s a) ^ 2 ≤ π₁ s a ^ 2 + π₂ s a ^ 2 := fun a ↦ by
      nlinarith [mul_nonneg (h1.1 a) (h2.1 a)]
    calc ∑ a, (π₁ s a - π₂ s a) ^ 2
        ≤ ∑ a, (π₁ s a ^ 2 + π₂ s a ^ 2) := Finset.sum_le_sum fun a _ ↦ hpt a
      _ = (∑ a, π₁ s a ^ 2) + (∑ a, π₂ s a ^ 2) := Finset.sum_add_distrib
      _ ≤ (∑ a, π₁ s a) ^ 2 + (∑ a, π₂ s a) ^ 2 :=
          add_le_add (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ h1.1 a)
            (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ h2.1 a)
      _ = 2 := by rw [h1.2, h2.2]; norm_num
  calc ∑ s : S, ∑ a : A, (π₁ - π₂) s a ^ 2
      ≤ ∑ _s : S, (2 : ℝ) := Finset.sum_le_sum fun s _ ↦ hrow s
    _ = 2 * Fintype.card S := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Uniform Lipschitzness & continuity of `robustReturn` on `policySet` -/

/-- Uniform bound on `|returnVal P R π γ μ|` when `|R s a| ≤ B_R`. -/
theorem abs_returnVal_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) :
    |returnVal P R π γ μ| ≤ B_R / (1 - γ) := by
  have hμ' := isProbDist_iff.mp hμ
  rw [returnVal_eq_dot]
  calc |μ ⬝ᵥ valueFn P R π γ|
      ≤ ∑ s, μ s * |valueFn P R π γ s| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hμ'.1 s)]
    _ ≤ ∑ s, μ s * (B_R / (1 - γ)) := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (abs_valueFn_le hP hπ hγ0 hγ1 hR s) (hμ'.1 s)
    _ = B_R / (1 - γ) := by rw [← Finset.sum_mul, hμ'.2, one_mul]

/-- Uniform Lipschitz bound for `π ↦ returnVal P R π γ μ`:
`|J^{π'}_P - J^π_P| ≤ (B_R * √|A| / (1 - γ)²) * saNorm (π' - π)`. -/
theorem abs_returnVal_sub_le [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {R : S → A → ℝ} {π π' : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) :
    |returnVal P R π' γ μ - returnVal P R π γ μ| ≤
      B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
  have hμ' := isProbDist_iff.mp hμ
  rw [returnVal_eq_dot, returnVal_eq_dot, ← dotProduct_sub]
  calc |μ ⬝ᵥ (valueFn P R π' γ - valueFn P R π γ)|
      ≤ ∑ s, μ s * |valueFn P R π' γ s - valueFn P R π γ s| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hμ'.1 s)]; rfl
    _ ≤ ∑ s, μ s * (B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π)) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (abs_valueFn_sub_le hP hπ hπ' hγ0 hγ1 hR hBR s) (hμ'.1 s)
    _ = B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
        rw [← Finset.sum_mul, hμ'.2, one_mul]

/-- Uniform bound on `|robustReturn U R π γ μ|` for any nonempty valid uncertainty set `U`. -/
theorem abs_robustReturn_le [Fintype S] [DecidableEq S] [Fintype A]
    {U : Set (S → A → S → ℝ)} {R : S → A → ℝ} {π : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty)
    (hπ : IsPolicy π) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) :
    |robustReturn U R π γ μ| ≤ B_R / (1 - γ) := by
  rw [robustReturn_eq_sInf, abs_le]
  have hlb : ∀ P ∈ U, -(B_R / (1 - γ)) ≤ returnVal P R π γ μ := fun P hP ↦
    (abs_le.mp (abs_returnVal_le (validUncertaintySet_iff.mp hValid P hP) hπ hμ hγ0 hγ1 hR)).1
  have hub : ∀ P ∈ U, returnVal P R π γ μ ≤ B_R / (1 - γ) := fun P hP ↦
    (abs_le.mp (abs_returnVal_le (validUncertaintySet_iff.mp hValid P hP) hπ hμ hγ0 hγ1 hR)).2
  obtain ⟨P0, hP0⟩ := hUne
  refine ⟨le_csInf ⟨_, P0, hP0, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hlb P hP), ?_⟩
  exact le_trans (csInf_le ⟨-(B_R / (1 - γ)), by rintro _ ⟨P, hP, rfl⟩; exact hlb P hP⟩
    ⟨P0, hP0, rfl⟩) (hub P0 hP0)

/-- Uniform Lipschitzness of `π ↦ robustReturn U R π γ μ` on `policySet` for any nonempty valid
uncertainty set `U`. -/
theorem abs_robustReturn_sub_le [Fintype S] [DecidableEq S] [Fintype A]
    {U : Set (S → A → S → ℝ)} {R : S → A → ℝ} {π π' : S → A → ℝ} {γ B_R : ℝ} {μ : S → ℝ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty)
    (hπ : IsPolicy π) (hπ' : IsPolicy π') (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) :
    |robustReturn U R π' γ μ - robustReturn U R π γ μ| ≤
      B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2 * saNorm (π' - π) := by
  let G : ℝ := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
  have h1way : ∀ π₁ π₂, IsPolicy π₁ → IsPolicy π₂ →
      robustReturn U R π₁ γ μ - robustReturn U R π₂ γ μ ≤ G * saNorm (π₁ - π₂) := by
    intro π₁ π₂ h1 h2
    have hbdd1 : BddBelow ((fun P ↦ returnVal P R π₁ γ μ) '' U) :=
      ⟨-(B_R / (1 - γ)), by
        rintro _ ⟨P, hP, rfl⟩
        exact (abs_le.mp (abs_returnVal_le
          (validUncertaintySet_iff.mp hValid P hP) h1 hμ hγ0 hγ1 hR)).1⟩
    rw [robustReturn_eq_sInf, robustReturn_eq_sInf]
    suffices h : sInf ((fun P ↦ returnVal P R π₁ γ μ) '' U) - G * saNorm (π₁ - π₂) ≤
        sInf ((fun P ↦ returnVal P R π₂ γ μ) '' U) by linarith
    refine le_csInf (hUne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle1 : sInf ((fun P' ↦ returnVal P' R π₁ γ μ) '' U) ≤ returnVal P R π₁ γ μ :=
      csInf_le hbdd1 ⟨P, hP, rfl⟩
    have hlip := abs_returnVal_sub_le (validUncertaintySet_iff.mp hValid P hP) h2 h1 hμ hγ0 hγ1
      hR hBR
    linarith [(abs_le.mp hlip).2]
  rw [abs_le]
  refine ⟨?_, h1way π' π hπ' hπ⟩
  have h2 := h1way π π' hπ hπ'
  have hsym : saNorm (π - π') = saNorm (π' - π) := by
    rw [saNorm_eq_sqrt, saNorm_eq_sqrt, saNormSq_sub_comm]
  rw [hsym] at h2
  linarith

/-- Continuity of `π ↦ robustReturn U R π γ μ` on `policySet` for any nonempty valid `U`. -/
theorem continuousOn_robustReturn_policy [Fintype S] [DecidableEq S] [Fintype A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ : ℝ} {μ : S → ℝ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContinuousOn (fun π ↦ robustReturn U R π γ μ) (policySet (S := S) (A := A)) := by
  let B_R : ℝ := ∑ s : S, ∑ a : A, |R s a|
  have hBR : 0 ≤ B_R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR : ∀ s a, |R s a| ≤ B_R := fun s a ↦
    le_trans (Finset.single_le_sum (f := fun a' ↦ |R s a'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a))
      (Finset.single_le_sum (f := fun s' ↦ ∑ a', |R s' a'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
  rw [Metric.continuousOn_iff]
  intro π hπ ε hε
  let G : ℝ := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
  let M : ℝ := G * Real.sqrt ((Fintype.card S : ℝ) * Fintype.card A) + 1
  have hM_pos : 0 < M := by
    have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
    have hG : 0 ≤ G := by positivity
    positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun π' hπ' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hlip := abs_robustReturn_sub_le hValid hUne (mem_policySet.mp hπ) (mem_policySet.mp hπ')
    hμ hγ0 hγ1 hR hBR
  have hsn : saNorm (π' - π) ≤
      Real.sqrt ((Fintype.card S : ℝ) * Fintype.card A) * dist π' π := by
    rw [saNorm_eq_sqrt]
    have hsq : saNormSq (π' - π) ≤ ((Fintype.card S : ℝ) * Fintype.card A) * dist π' π ^ 2 := by
      rw [saNormSq_eq]
      calc ∑ s : S, ∑ a : A, (π' - π) s a ^ 2
          ≤ ∑ _s : S, ∑ _a : A, dist π' π ^ 2 := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
            rw [← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            calc |π' s a - π s a| = ‖(π' - π) s a‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖(π' - π) s‖ := norm_le_pi_norm ((π' - π) s) a
              _ ≤ ‖π' - π‖ := norm_le_pi_norm (π' - π) s
              _ = dist π' π := (dist_eq_norm π' π).symm
        _ = ((Fintype.card S : ℝ) * Fintype.card A) * dist π' π ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc Real.sqrt (saNormSq (π' - π))
        ≤ Real.sqrt (((Fintype.card S : ℝ) * Fintype.card A) * dist π' π ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((Fintype.card S : ℝ) * Fintype.card A) * dist π' π := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hG_nn : 0 ≤ G := by positivity
  calc |robustReturn U R π' γ μ - robustReturn U R π γ μ|
      ≤ G * saNorm (π' - π) := hlip
    _ ≤ G * (Real.sqrt ((Fintype.card S : ℝ) * Fintype.card A) * dist π' π) :=
        mul_le_mul_of_nonneg_left hsn hG_nn
    _ ≤ M * dist π' π := by
        have hGM : G * Real.sqrt ((Fintype.card S : ℝ) * Fintype.card A) ≤ M := by
          dsimp only [M]; linarith
        nlinarith [dist_nonneg (x := π') (y := π)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-! ### Upper Moreau envelope & Davis–Drusvyatskiy convergence of Algorithm 3 (`alg:RPG`) -/

/-- Upper Moreau envelope `φ_{1/ρ}(π) = max_{z ∈ Π} (J^z_U - (ρ / 2) ‖z - π‖₂²)`. -/
noncomputable def moreauEnv [Fintype S] [DecidableEq S] [Fintype A]
    (U : Set (S → A → S → ℝ)) (R : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) (ρ : ℝ)
    (π : S → A → ℝ) : ℝ :=
  sSup ((fun z ↦ robustReturn U R z γ μ - (ρ / 2) * saNormSq (z - π)) ''
    policySet (S := S) (A := A))

/-- Existence of a maximizer attaining `moreauEnv`. -/
theorem exists_moreauProx [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ : ℝ} {μ : S → ℝ} (ρ : ℝ) (π : S → A → ℝ)
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ z ∈ policySet (S := S) (A := A),
      robustReturn U R z γ μ - (ρ / 2) * saNormSq (z - π) = moreauEnv U R γ μ ρ π ∧
      ∀ w ∈ policySet (S := S) (A := A),
        robustReturn U R w γ μ - (ρ / 2) * saNormSq (w - π) ≤
          robustReturn U R z γ μ - (ρ / 2) * saNormSq (z - π) := by
  let f : (S → A → ℝ) → ℝ := fun z ↦ robustReturn U R z γ μ - (ρ / 2) * saNormSq (z - π)
  have hcont : ContinuousOn f (policySet (S := S) (A := A)) := by
    refine (continuousOn_robustReturn_policy R hValid hUne hμ hγ0 hγ1).sub ?_
    refine Continuous.continuousOn ?_
    simp only [saNormSq_eq, Pi.sub_apply]
    fun_prop
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_policySet (S := S) (A := A)).exists_isMaxOn
      (nonempty_policySet (S := S) (A := A)) hcont
  refine ⟨z, hz, le_antisymm ?_ ?_, fun w hw ↦ hmax hw⟩
  · exact le_csSup ((isCompact_policySet (S := S) (A := A)).image_of_continuousOn hcont).bddAbove
      ⟨z, hz, rfl⟩
  · refine csSup_le ((nonempty_policySet (S := S) (A := A)).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hmax hw

/-- Proximal policy `z_π ∈ argmax_{z ∈ Π} (J^z_U - (ρ / 2) ‖z - π‖₂²)`. -/
noncomputable def moreauProx [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ : ℝ} {μ : S → ℝ} (ρ : ℝ) (π : S → A → ℝ)
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : S → A → ℝ :=
  Classical.choose (exists_moreauProx R ρ π hValid hUne hμ hγ0 hγ1)

/-- `moreauProx` lies in `policySet`. -/
theorem moreauProx_mem [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ : ℝ} {μ : S → ℝ} (ρ : ℝ) (π : S → A → ℝ)
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    moreauProx R ρ π hValid hUne hμ hγ0 hγ1 ∈ policySet (S := S) (A := A) :=
  (Classical.choose_spec (exists_moreauProx R ρ π hValid hUne hμ hγ0 hγ1)).1

/-- `moreauProx` attains `moreauEnv`. -/
theorem moreauProx_eq_env [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ : ℝ} {μ : S → ℝ} (ρ : ℝ) (π : S → A → ℝ)
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn U R (moreauProx R ρ π hValid hUne hμ hγ0 hγ1) γ μ -
      (ρ / 2) * saNormSq (moreauProx R ρ π hValid hUne hμ hγ0 hγ1 - π) =
      moreauEnv U R γ μ ρ π :=
  (Classical.choose_spec (exists_moreauProx R ρ π hValid hUne hμ hγ0 hγ1)).2.1

/-- `moreauEnv` dominates every feasible point `w ∈ policySet`. -/
theorem le_moreauEnv [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ : ℝ} {μ : S → ℝ} (ρ : ℝ) (π : S → A → ℝ)
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {w : S → A → ℝ} (hw : w ∈ policySet (S := S) (A := A)) :
    robustReturn U R w γ μ - (ρ / 2) * saNormSq (w - π) ≤ moreauEnv U R γ μ ρ π := by
  rw [← moreauProx_eq_env R ρ π hValid hUne hμ hγ0 hγ1]
  exact (Classical.choose_spec (exists_moreauProx R ρ π hValid hUne hμ hγ0 hγ1)).2.2 w hw

/-- Sandwich bounds: `robustReturn U R π γ μ ≤ moreauEnv U R γ μ ρ π ≤ optRobustReturn U R γ μ`
for `ρ ≥ 0` and `π ∈ policySet`. -/
theorem moreauEnv_bounds [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} (R : S → A → ℝ) {γ B_R ρ : ℝ} {μ : S → ℝ} {π : S → A → ℝ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hπ : IsPolicy π) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hρ : 0 ≤ ρ) :
    robustReturn U R π γ μ ≤ moreauEnv U R γ μ ρ π ∧
      moreauEnv U R γ μ ρ π ≤ optRobustReturn U R γ μ := by
  refine ⟨?_, ?_⟩
  · have h0 := le_moreauEnv R ρ π hValid hUne hμ hγ0 hγ1 (mem_policySet.mpr hπ)
    have hzero : saNormSq (π - π) = 0 := by simp [saNormSq_eq]
    rw [hzero, mul_zero, sub_zero] at h0
    exact h0
  · rw [← moreauProx_eq_env R ρ π hValid hUne hμ hγ0 hγ1, optRobustReturn_eq_sSup]
    have hbdd : BddAbove ((fun π' ↦ robustReturn U R π' γ μ) '' {π' | IsPolicy π'}) := by
      refine ⟨B_R / (1 - γ), ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (abs_le.mp (abs_robustReturn_le hValid hUne hπ' hμ hγ0 hγ1 hR)).2
    have hle : robustReturn U R (moreauProx R ρ π hValid hUne hμ hγ0 hγ1) γ μ ≤
        sSup ((fun π' ↦ robustReturn U R π' γ μ) '' {π' | IsPolicy π'}) :=
      le_csSup hbdd ⟨_, mem_policySet.mp (moreauProx_mem R ρ π hValid hUne hμ hγ0 hγ1), rfl⟩
    have hpen : 0 ≤ (ρ / 2) * saNormSq (moreauProx R ρ π hValid hUne hμ hγ0 hγ1 - π) :=
      mul_nonneg (by linarith) (saNormSq_nonneg _)
    linarith

/-- **One-step Davis–Drusvyatskiy Moreau-envelope ascent lemma** for Algorithm 3:
for `L ≥ 2 γ B_R |A| / (1 - γ)³` (`L > 0`), `ρ = 2 * L`, step size `η ≥ 0`, and any `P ∈ U`
with `returnVal P R π γ μ - robustReturn U R π γ μ ≤ ε`, letting
`π' = policyProj (π + η • policyGrad P R π γ μ)` and `z = moreauProx`, we have:
`(η / 4) * (ρ * saNorm (z - π))² ≤ (moreauEnv π' - moreauEnv π) + 2 L η ε + L η² G²`. -/
theorem moreauEnv_ascent_step [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} {P : S → A → S → ℝ} {R : S → A → ℝ} {π : S → A → ℝ}
    {γ B_R L η ε : ℝ} {μ : S → ℝ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hPU : P ∈ U)
    (hπ : IsPolicy π) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R)
    (hL_pos : 0 < L) (hL_ge : 2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3 ≤ L)
    (hη : 0 ≤ η) (hε : returnVal P R π γ μ - robustReturn U R π γ μ ≤ ε) :
    let ρ := 2 * L
    let G := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
    let z := moreauProx R ρ π hValid hUne hμ hγ0 hγ1
    let π' := policyProj (π + η • policyGrad P R π γ μ)
    (η / 4) * (ρ * saNorm (z - π)) ^ 2 ≤
      (moreauEnv U R γ μ ρ π' - moreauEnv U R γ μ ρ π) + 2 * L * η * ε + L * η ^ 2 * G ^ 2 := by
  intro ρ G z π'
  have hz_mem : z ∈ policySet (S := S) (A := A) := moreauProx_mem R ρ π hValid hUne hμ hγ0 hγ1
  have hz_pol : IsPolicy z := mem_policySet.mp hz_mem
  have hstep_env : robustReturn U R z γ μ - (ρ / 2) * saNormSq (z - π') ≤
      moreauEnv U R γ μ ρ π' := le_moreauEnv R ρ π' hValid hUne hμ hγ0 hγ1 hz_mem
  have hproj := saNormSq_policyProj_ascent_step (π := π) hz_mem η (policyGrad P R π γ μ)
  rw [saNormSq_sub_comm π' z, saNormSq_sub_comm π z] at hproj
  have hwc := robustReturn_weakly_concave_upper hValid hPU hπ hz_pol hμ hγ0 hγ1 hR hBR hε
  have hwc_L : robustReturn U R z γ μ ≤
      robustReturn U R π γ μ + ε + saInner (policyGrad P R π γ μ) (z - π) +
        (L / 2) * saNormSq (z - π) := by
    have hnn := saNormSq_nonneg (z - π)
    nlinarith
  have hπ_le := le_moreauEnv R ρ π hValid hUne hμ hγ0 hγ1 (mem_policySet.mpr hπ)
  have hπ_zero : saNormSq (π - π) = 0 := by simp [saNormSq_eq]
  rw [hπ_zero, mul_zero, sub_zero, ← moreauProx_eq_env R ρ π hValid hUne hμ hγ0 hγ1] at hπ_le
  have hgrad_norm : saNormSq (policyGrad P R π γ μ) ≤ G ^ 2 := by
    rw [← saNorm_sq]
    exact pow_le_pow_left₀ (saNorm_nonneg _)
      (policyGrad_saNorm_le (validUncertaintySet_iff.mp hValid P hPU) hπ hμ hγ0 hγ1 hR hBR) 2
  have hmul_proj : (ρ / 2) * saNormSq (z - π') ≤
      (ρ / 2) * (saNormSq (z - π) - 2 * η * saInner (policyGrad P R π γ μ) (z - π) +
        η ^ 2 * G ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [sq_nonneg η, hgrad_norm]
  have hinner_bound : -saInner (policyGrad P R π γ μ) (z - π) ≤
      -((L / 2) * saNormSq (z - π)) + ε := by
    dsimp only [ρ] at hπ_le
    linarith
  have hcomb : moreauEnv U R γ μ ρ π' - moreauEnv U R γ μ ρ π ≥
      ρ * η * (L / 2) * saNormSq (z - π) - ρ * η * ε - (ρ / 2) * η ^ 2 * G ^ 2 := by
    rw [← moreauProx_eq_env R ρ π hValid hUne hμ hγ0 hγ1]
    have hmul_in : ρ * η * (-saInner (policyGrad P R π γ μ) (z - π)) ≤
        ρ * η * (-((L / 2) * saNormSq (z - π)) + ε) :=
      mul_le_mul_of_nonneg_left hinner_bound (by dsimp only [ρ]; nlinarith)
    dsimp only [ρ] at hstep_env hmul_proj hmul_in ⊢
    linarith
  have hlhs : (η / 4) * (ρ * saNorm (z - π)) ^ 2 = ρ * η * (L / 2) * saNormSq (z - π) := by
    rw [mul_pow, saNorm_sq]; dsimp only [ρ]; ring
  have hrhs1 : ρ * η * ε = 2 * L * η * ε := by dsimp only [ρ]
  have hrhs2 : (ρ / 2) * η ^ 2 * G ^ 2 = L * η ^ 2 * G ^ 2 := by dsimp only [ρ]; ring
  linarith

/-- Iterate sequence of **Algorithm 3 (`alg:RPG`, `main.tex:570–579`)**:
`π_{k+1} = policyProj (π_k + η • policyGrad (Pseq k (π_k)) R π_k γ μ)`. -/
noncomputable def algRPGSeq [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (R : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) (η : ℝ)
    (Poracle : ℕ → (S → A → ℝ) → (S → A → S → ℝ)) (π0 : S → A → ℝ) : ℕ → (S → A → ℝ)
  | 0 => π0
  | k + 1 =>
      let πk := algRPGSeq R γ μ η Poracle π0 k
      policyProj (πk + η • policyGrad (Poracle k πk) R πk γ μ)

/-- Every iterate of `algRPGSeq` is a valid policy when `IsPolicy π0`. -/
theorem isPolicy_algRPGSeq [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (R : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) (η : ℝ)
    (Poracle : ℕ → (S → A → ℝ) → (S → A → S → ℝ)) {π0 : S → A → ℝ} (hπ0 : IsPolicy π0) :
    ∀ k : ℕ, IsPolicy (algRPGSeq R γ μ η Poracle π0 k)
  | 0 => hπ0
  | _ + 1 => isPolicy_policyProj _

/-- **Unconditional Moreau-Stationarity Convergence of Algorithm 3 (`alg:RPG`)** for ANY nonempty
valid uncertainty set `U` (including non-rectangular `U_p`): with `T ≥ 1`, `η = δ / √T` (`δ > 0`),
and geometric oracle tolerance `J^{π_k}_{P_k} - J^{π_k}_U ≤ ε₀ γ^k`, there exists `k < T` with
`(ρ ‖z_k - π_k‖₂)² ≤ (4 / (δ √T)) * (2 B_R / (1 - γ) + L δ² G²) + (8 L / T) * (ε₀ / (1 - γ))`. -/
theorem algRPG_moreau_stationarity [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} {R : S → A → ℝ} {γ B_R L δ ε₀ : ℝ} {μ : S → ℝ}
    {Poracle : ℕ → (S → A → ℝ) → (S → A → S → ℝ)} {π0 : S → A → ℝ} {T : ℕ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hπ0 : IsPolicy π0) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R)
    (hL_pos : 0 < L) (hL_ge : 2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3 ≤ L)
    (hδ : 0 < δ) (hε0 : 0 ≤ ε₀) (hT : 0 < T)
    (hPoracle_mem : ∀ k < T,
      Poracle k (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) ∈ U)
    (hPoracle_err : ∀ k < T,
      returnVal (Poracle k (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k)) R
        (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) γ μ -
        robustReturn U R (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) γ μ ≤ ε₀ * γ ^ k) :
    let η := δ / Real.sqrt T
    let ρ := 2 * L
    let G := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
    let πs := algRPGSeq R γ μ η Poracle π0
    ∃ k < T,
      (ρ * saNorm (moreauProx R ρ (πs k) hValid hUne hμ hγ0 hγ1 - πs k)) ^ 2 ≤
        (4 / (δ * Real.sqrt T)) * (2 * B_R / (1 - γ) + L * δ ^ 2 * G ^ 2) +
          (8 * L / T) * (ε₀ / (1 - γ)) := by
  intro η ρ G πs
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < η := div_pos hδ hsqrtT_pos
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  let gradSq : ℕ → ℝ := fun k ↦
    (ρ * saNorm (moreauProx R ρ (πs k) hValid hUne hμ hγ0 hγ1 - πs k)) ^ 2
  have hstep : ∀ k ∈ Finset.range T,
      (η / 4) * gradSq k ≤
        (moreauEnv U R γ μ ρ (πs (k + 1)) - moreauEnv U R γ μ ρ (πs k)) +
          2 * L * η * (ε₀ * γ ^ k) + L * η ^ 2 * G ^ 2 := fun k hk ↦ by
    have hkT : k < T := Finset.mem_range.mp hk
    exact moreauEnv_ascent_step hValid hUne (hPoracle_mem k hkT)
      (isPolicy_algRPGSeq R γ μ η Poracle hπ0 k) hμ hγ0 hγ1 hR hBR hL_pos hL_ge hη_pos.le
      (hPoracle_err k hkT)
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have htele : ∑ k ∈ Finset.range T,
      (moreauEnv U R γ μ ρ (πs (k + 1)) - moreauEnv U R γ μ ρ (πs k)) =
      moreauEnv U R γ μ ρ (πs T) - moreauEnv U R γ μ ρ (πs 0) :=
    Finset.sum_range_sub (fun k ↦ moreauEnv U R γ μ ρ (πs k)) T
  have hgap : moreauEnv U R γ μ ρ (πs T) - moreauEnv U R γ μ ρ (πs 0) ≤ 2 * B_R / (1 - γ) := by
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith
    have hb0 := moreauEnv_bounds R hValid hUne hπ0 hμ hγ0 hγ1 hR hρ_nn
    have hbT := moreauEnv_bounds R hValid hUne (isPolicy_algRPGSeq R γ μ η Poracle hπ0 T)
      hμ hγ0 hγ1 hR hρ_nn
    have hrob0 := (abs_le.mp (abs_robustReturn_le hValid hUne hπ0 hμ hγ0 hγ1 hR)).1
    have hopt_le : optRobustReturn U R γ μ ≤ B_R / (1 - γ) := by
      rw [optRobustReturn_eq_sSup]
      refine csSup_le ⟨robustReturn U R π0 γ μ, π0, hπ0, rfl⟩ ?_
      rintro _ ⟨π', hπ', rfl⟩
      exact (abs_le.mp (abs_robustReturn_le hValid hUne hπ' hμ hγ0 hγ1 hR)).2
    have h0_eq : πs 0 = π0 := rfl
    have hbT2 : moreauEnv U R γ μ ρ (πs T) ≤ optRobustReturn U R γ μ := hbT.2
    have h2BR : 2 * B_R / (1 - γ) = B_R / (1 - γ) + B_R / (1 - γ) := by ring
    rw [h0_eq]
    linarith [hb0.1, hbT2, hrob0, hopt_le, h2BR]
  have hgeom : ∑ k ∈ Finset.range T, 2 * L * η * (ε₀ * γ ^ k) ≤
      2 * L * η * (ε₀ / (1 - γ)) := by
    have hfactor : ∑ k ∈ Finset.range T, 2 * L * η * (ε₀ * γ ^ k) =
        2 * L * η * ε₀ * ∑ k ∈ Finset.range T, γ ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor, geom_sum_eq hγ1.ne]
    have hfrac : (γ ^ T - 1) / (γ - 1) ≤ (1 - γ)⁻¹ := by
      have heq : (γ ^ T - 1) / (γ - 1) = (1 - γ ^ T) / (1 - γ) := by
        have hne1 : γ - 1 ≠ 0 := by linarith
        have hne2 : 1 - γ ≠ 0 := h1m.ne'
        field_simp [hne1, hne2]; ring
      rw [heq, div_eq_mul_inv]
      have hpow : 0 ≤ γ ^ T := pow_nonneg hγ0 T
      nlinarith [inv_pos.mpr h1m]
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 2 * L * η * ε₀)
    calc 2 * L * η * ε₀ * ((γ ^ T - 1) / (γ - 1))
        ≤ 2 * L * η * ε₀ * (1 - γ)⁻¹ := hmul
      _ = 2 * L * η * (ε₀ / (1 - γ)) := by rw [div_eq_mul_inv]; ring
  have hconst : ∑ _k ∈ Finset.range T, L * η ^ 2 * G ^ 2 = L * δ ^ 2 * G ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [η]
    rw [div_pow, Real.sq_sqrt hT_pos.le]
    field_simp [hT_pos.ne']
  rw [htele, hconst] at hsum
  have htot : (η / 4) * ∑ k ∈ Finset.range T, gradSq k ≤
      2 * B_R / (1 - γ) + 2 * L * η * (ε₀ / (1 - γ)) + L * δ ^ 2 * G ^ 2 := by
    linarith
  have hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range T) gradSq hne
  have hk_sum : (T : ℝ) * gradSq k ≤ ∑ j ∈ Finset.range T, gradSq j := by
    calc (T : ℝ) * gradSq k = ∑ _j ∈ Finset.range T, gradSq k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range T, gradSq j := Finset.sum_le_sum fun j hj ↦ hk_min j hj
  have hηT_pos : 0 < (η / 4) * T := mul_pos (div_pos hη_pos (by norm_num)) hT_pos
  have hmul_k : (η / 4) * T * gradSq k ≤
      2 * B_R / (1 - γ) + 2 * L * η * (ε₀ / (1 - γ)) + L * δ ^ 2 * G ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk_sum (by linarith : 0 ≤ η / 4)
    linarith
  refine ⟨k, Finset.mem_range.mp hk_mem, ?_⟩
  rw [← le_div_iff₀' hηT_pos] at hmul_k
  have halg : (2 * B_R / (1 - γ) + 2 * L * η * (ε₀ / (1 - γ)) + L * δ ^ 2 * G ^ 2) /
      ((η / 4) * T) =
      (4 / (δ * Real.sqrt T)) * (2 * B_R / (1 - γ) + L * δ ^ 2 * G ^ 2) +
        (8 * L / T) * (ε₀ / (1 - γ)) := by
    have hηT_eq : (η / 4) * T = δ * Real.sqrt T / 4 := by
      dsimp only [η]
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
      field_simp [hsqrtT_pos.ne']
      linarith
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hsT_ne : Real.sqrt T ≠ 0 := hsqrtT_pos.ne'
    rw [add_assoc, add_comm (2 * L * η * (ε₀ / (1 - γ))), ← add_assoc, add_div, hηT_eq]
    have h2 : 2 * L * η * (ε₀ / (1 - γ)) / (δ * Real.sqrt T / 4) =
        (8 * L / T) * (ε₀ / (1 - γ)) := by
      dsimp only [η]
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
      field_simp [hδ_ne, hsT_ne, hT_ne]
      nlinarith
    rw [h2]; ring
  rwa [halg] at hmul_k

/-- Cumulative inner Algorithm 1 iterations over `T` outer steps of Algorithm 3 (`main.tex:565`):
if outer step `n` (`n = 1, ..., T`) uses `c * n` bisection iterations (to reach tolerance `γ^n`),
then the total inner iteration count is `c * T * (T + 1) / 2 ≤ c * T²` (hence `O(ε⁻⁸)` when
`T = O(ε⁻⁴)`). -/
theorem algRPG_total_inner_complexity (c T : ℕ) :
    2 * (∑ k ∈ Finset.range T, c * (k + 1)) = c * T * (T + 1) ∧
      ∑ k ∈ Finset.range T, c * (k + 1) ≤ c * T ^ 2 := by
  have hsum : 2 * (∑ k ∈ Finset.range T, (k + 1)) = T * (T + 1) := by
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h1 : 2 * (∑ k ∈ Finset.range T, c * (k + 1)) = c * T * (T + 1) := by
    rw [← Finset.mul_sum, show 2 * (c * ∑ k ∈ Finset.range T, (k + 1)) =
      c * (2 * ∑ k ∈ Finset.range T, (k + 1)) by ring, hsum]; ring
  refine ⟨h1, ?_⟩
  rcases T with _ | m
  · simp
  · have hle : (m + 1) * (m + 2) ≤ 2 * (m + 1) ^ 2 := by nlinarith
    have hmul : c * (m + 1) * (m + 2) ≤ 2 * (c * (m + 1) ^ 2) := by
      have := Nat.mul_le_mul_left c hle
      linarith
    rw [← h1] at hmul
    exact le_of_mul_le_mul_left hmul (by norm_num : 0 < 2)

/-! ### Exact Moreau Domination & Global Convergence for Rectangular `L_p` Sets -/

/-- Concavity of `π ↦ sRobustBellman Phat q β R π γ v s` in `π` for `1 ≤ q`, `γ ≥ 0`, `β ≥ 0`. -/
private theorem sRobustBellman_concave_policy [Fintype S] [Fintype A]
    (Phat : S → A → S → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)] {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s)
    (R : S → A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (v : S → ℝ)
    (π₁ π₂ : S → A → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : S) :
    (1 - t) * sRobustBellman Phat q β R π₁ γ v s + t * sRobustBellman Phat q β R π₂ γ v s ≤
      sRobustBellman Phat q β R ((1 - t) • π₁ + t • π₂) γ v s := by
  simp only [sRobustBellman_apply]
  have havg : policyAvg ((1 - t) • π₁ + t • π₂) R s =
      (1 - t) * policyAvg π₁ R s + t * policyAvg π₂ R s := by
    simp only [policyAvg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hker : (policyKernel Phat ((1 - t) • π₁ + t • π₂) *ᵥ v) s =
      (1 - t) * (policyKernel Phat π₁ *ᵥ v) s + t * (policyKernel Phat π₂ *ᵥ v) s := by
    simp only [Matrix.mulVec, dotProduct, policyKernel_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hnorm : lpNorm q (((1 - t) • π₁ + t • π₂) s) ≤
      (1 - t) * lpNorm q (π₁ s) + t * lpNorm q (π₂ s) := by
    have hs : ((1 - t) • π₁ + t • π₂) s = (1 - t) • π₁ s + t • π₂ s := rfl
    rw [hs]
    calc lpNorm q ((1 - t) • π₁ s + t • π₂ s)
        ≤ lpNorm q ((1 - t) • π₁ s) + lpNorm q (t • π₂ s) := lpNorm_add_le _ _
      _ = (1 - t) * lpNorm q (π₁ s) + t * lpNorm q (π₂ s) := by
          rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
  have hcoeff : 0 ≤ γ * (β s * gstd q v) :=
    mul_nonneg hγ0 (mul_nonneg (hβ s) (gstd_nonneg q v))
  rw [havg, hker]
  nlinarith

/-- Monotonicity of `sRobustBellman` in `v` (via `sRectSet` worst-kernel representation). -/
private theorem sRobustBellman_mono [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {v₁ v₂ : S → ℝ} (hv : ∀ s, v₁ s ≤ v₂ s) (s : S) :
    sRobustBellman Phat q β R π γ v₁ s ≤ sRobustBellman Phat q β R π γ v₂ s := by
  classical
  have : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  obtain ⟨b, hb_mem, hb_avg⟩ := exists_sRect_opt_radius hpq hβ hπ
  obtain ⟨k, hk_mem, _, hk_bell⟩ := saRobustBellman_eq_rankOneKernel hpq b R π γ v₂
  have hP_mem : rankOneKernel Phat b k ∈ sRectSet Phat p β :=
    rankOneKernel_mem_sRectSet hPhat hb_mem hk_mem
  have hP_ker : IsTransitionKernel (rankOneKernel Phat b k) :=
    validUncertaintySet_iff.mp hValid _ hP_mem
  have hle1 := sRobustBellman_le_bellman hpq hPhat hP_mem R hπ hγ0 v₁ s
  have heq2 : sRobustBellman Phat q β R π γ v₂ s =
      policyAvg π R s + γ * (policyKernel (rankOneKernel Phat b k) π *ᵥ v₂) s := by
    rw [sRobustBellman_apply, ← hb_avg s, ← saRobustBellman_apply, hk_bell s]
  have hker_le : (policyKernel (rankOneKernel Phat b k) π *ᵥ v₁) s ≤
      (policyKernel (rankOneKernel Phat b k) π *ᵥ v₂) s := by
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    have hnn : 0 ≤ policyKernel (rankOneKernel Phat b k) π s s' :=
      (Matrix.mem_rowStochastic_iff_sum.mp (policyKernel_mem_rowStochastic hP_ker hπ)).1 s s'
    exact mul_le_mul_of_nonneg_left (hv s') hnn
  rw [heq2]; nlinarith

/-- Helper: `robustReturn (sRectSet Phat p β) R π γ μ = μ ⬝ᵥ sRobustValue ...`. -/
private theorem robustReturn_sRectSet_eq_dot_sRobustValue [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    (R : S → A → ℝ) {π : S → A → ℝ} (hπ : IsPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    robustReturn (sRectSet Phat p β) R π γ μ =
      μ ⬝ᵥ sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1 := by
  obtain ⟨b, _, k, _, _, _, hP_mem, hP_val, hle_all⟩ :=
    sRectSet_exists_rankOne_worstKernel hpq hPhat hβ hValid R hπ hγ0 hγ1
  rw [robustReturn_eq_sInf]
  have hlb : ∀ P ∈ sRectSet Phat p β,
      μ ⬝ᵥ sRobustValue hpq hPhat hβ hValid R hπ hγ0 hγ1 ≤ returnVal P R π γ μ := fun P hP ↦ by
    rw [returnVal_eq_dot]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hle_all P hP s) ((isProbDist_iff.mp hμ).1 s)
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨μ ⬝ᵥ _, by rintro _ ⟨P, hP, rfl⟩; exact hlb P hP⟩
      ⟨rankOneKernel Phat b k, hP_mem, ?_⟩
    dsimp only; rw [returnVal_eq_dot, hP_val]
  · refine le_csInf ⟨_, rankOneKernel Phat b k, hP_mem, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩; exact hlb P hP

/-- **Exact Moreau Domination for `s`-Rectangular `L_p` Uncertainty Sets** (`μ > 0`):
for `U = sRectSet Phat p β` with `∀ s, μ_min ≤ μ s` (`0 < μ_min`), EVERY policy `π ∈ policySet`
and its proximal point `z = moreauProx U R γ μ ρ π` satisfy:
`optRobustReturn U R γ μ - robustReturn U R z γ μ ≤
  (√(2 |S|) / ((1 - γ) μ_min)) * (ρ * saNorm (z - π))`,
and hence `optRobustReturn U R γ μ - robustReturn U R π γ μ ≤
  (√(2 |S|) / ((1 - γ) μ_min) + G / ρ) * (ρ * saNorm (z - π))`. -/
theorem sRect_moreau_global_domination [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    {R : S → A → ℝ} {γ B_R ρ μ_min : ℝ} {μ : S → ℝ} {π : S → A → ℝ}
    (hπ : IsPolicy π) (hμ : IsProbDist μ) (hμ_min_pos : 0 < μ_min) (hμ_lb : ∀ s, μ_min ≤ μ s)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R) (hρ : 0 < ρ) :
    have hUne : (sRectSet Phat p β).Nonempty := by
      have : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
      exact ⟨Phat, self_mem_sRectSet hPhat hβ⟩
    let z := moreauProx R ρ π hValid hUne hμ hγ0 hγ1
    let G := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
    optRobustReturn (sRectSet Phat p β) R γ μ - robustReturn (sRectSet Phat p β) R z γ μ ≤
        Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) * (ρ * saNorm (z - π)) ∧
      optRobustReturn (sRectSet Phat p β) R γ μ - robustReturn (sRectSet Phat p β) R π γ μ ≤
        (Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) + G / ρ) * (ρ * saNorm (z - π)) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  intro hUne z G
  have hz_mem : z ∈ policySet (S := S) (A := A) := moreauProx_mem R ρ π hValid hUne hμ hγ0 hγ1
  have hz_pol : IsPolicy z := mem_policySet.mp hz_mem
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  -- Bound `robustReturn U R π' γ μ - robustReturn U R z γ μ` for EVERY policy `π'`.
  have hbound_all : ∀ π' : S → A → ℝ, IsPolicy π' →
      robustReturn (sRectSet Phat p β) R π' γ μ - robustReturn (sRectSet Phat p β) R z γ μ ≤
        Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) * (ρ * saNorm (z - π)) := by
    intro π' hπ'
    let vz := sRobustValue hpq hPhat hβ hValid R hz_pol hγ0 hγ1
    let v' := sRobustValue hpq hPhat hβ hValid R hπ' hγ0 hγ1
    have hvz_fp : sRobustBellman Phat q β R z γ vz = vz :=
      sRobustValue_eq_bellman hpq hPhat hβ hValid R hz_pol hγ0 hγ1
    have hv'_fp : sRobustBellman Phat q β R π' γ v' = v' :=
      sRobustValue_eq_bellman hpq hPhat hβ hValid R hπ' hγ0 hγ1
    let adv : S → ℝ := fun s ↦ max (sRobustBellman Phat q β R π' γ vz s - vz s) 0
    have hadv_nn : ∀ s, 0 ≤ adv s := fun s ↦ le_max_right _ _
    -- Step 1: `J_U(π') - J_U(z) ≤ (1 - γ)⁻¹ * ∑ s, adv s` via shift-invariance + monotonicity.
    let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ v' s - vz s))
    have hM_ge : ∀ s, v' s ≤ vz s + M := fun s ↦ by
      have hle : v' s - vz s ≤ Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ v' s' - vz s') :=
        Finset.le_sup' (fun s' ↦ v' s' - vz s') (Finset.mem_univ s)
      have := le_max_right (0 : ℝ) (Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ v' s' - vz s'))
      linarith
    have hshift : ∀ s, sRobustBellman Phat q β R π' γ (fun t ↦ vz t + M) s =
        sRobustBellman Phat q β R π' γ vz s + γ * M := fun s ↦ by
      simp only [sRobustBellman_apply]
      have hgstd : gstd q (fun t ↦ vz t + M) = gstd q vz := gstd_add_const q vz M
      have hPhat_ker : IsTransitionKernel Phat :=
        validUncertaintySet_iff.mp hValid Phat (self_mem_sRectSet hPhat hβ)
      have hker : (policyKernel Phat π' *ᵥ fun t ↦ vz t + M) s =
          (policyKernel Phat π' *ᵥ vz) s + M := by
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [(Matrix.mem_rowStochastic_iff_sum.mp
          (policyKernel_mem_rowStochastic hPhat_ker hπ')).2 s, one_mul]
      rw [hgstd, hker]; ring
    have hM_le_step : ∀ s, v' s - vz s ≤ (∑ t, adv t) + γ * M := fun s ↦ by
      have hmono := sRobustBellman_mono hpq hPhat hβ hValid R hπ' hγ0 hM_ge s
      rw [hv'_fp, hshift s] at hmono
      have hadv_le : sRobustBellman Phat q β R π' γ vz s - vz s ≤ ∑ t, adv t :=
        le_trans (le_max_left _ _) (Finset.single_le_sum (fun t _ ↦ hadv_nn t) (Finset.mem_univ s))
      linarith
    have hM_bound : (1 - γ) * M ≤ ∑ t, adv t := by
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s ↦ v' s - vz s) ≤
          (∑ t, adv t) + γ * M :=
        Finset.sup'_le _ _ fun s _ ↦ hM_le_step s
      have h0le : (0 : ℝ) ≤ (∑ t, adv t) + γ * M :=
        add_nonneg (Finset.sum_nonneg fun t _ ↦ hadv_nn t)
          (mul_nonneg hγ0 (le_max_left _ _))
      have hM_le : M ≤ (∑ t, adv t) + γ * M := max_le h0le hsup
      linarith
    have hgap_upper : robustReturn (sRectSet Phat p β) R π' γ μ -
        robustReturn (sRectSet Phat p β) R z γ μ ≤ (1 - γ)⁻¹ * ∑ t, adv t := by
      rw [robustReturn_sRectSet_eq_dot_sRobustValue hpq hPhat hβ hValid R hπ' hμ hγ0 hγ1,
        robustReturn_sRectSet_eq_dot_sRobustValue hpq hPhat hβ hValid R hz_pol hμ hγ0 hγ1,
        ← dotProduct_sub]
      calc μ ⬝ᵥ (v' - vz)
          ≤ ∑ s, μ s * M := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (by simp only [Pi.sub_apply]; linarith [hM_ge s])
              ((isProbDist_iff.mp hμ).1 s)
        _ = M := by rw [← Finset.sum_mul, (isProbDist_iff.mp hμ).2, one_mul]
        _ ≤ (1 - γ)⁻¹ * ∑ t, adv t := by
            rw [← le_div_iff₀' h1m, div_eq_inv_mul] at hM_bound; exact hM_bound
    -- Step 2: Hybrid policy `w` achieving `sRobustBellman w vz - vz = adv` everywhere.
    let w : S → A → ℝ := fun s a ↦
      if vz s ≤ sRobustBellman Phat q β R π' γ vz s then π' s a else z s a
    have hw_pol : IsPolicy w := by
      rw [isPolicy_iff]; intro s
      dsimp only [w]
      split_ifs
      · exact isPolicy_iff.mp hπ' s
      · exact isPolicy_iff.mp hz_pol s
    have hw_bell : ∀ s, sRobustBellman Phat q β R w γ vz s - vz s = adv s := fun s ↦ by
      dsimp only [adv]
      by_cases h : vz s ≤ sRobustBellman Phat q β R π' γ vz s
      · have hws : w s = π' s := by ext a; simp [w, h]
        have heq : sRobustBellman Phat q β R w γ vz s = sRobustBellman Phat q β R π' γ vz s := by
          simp only [sRobustBellman_apply, policyAvg_apply, Matrix.mulVec, dotProduct,
            policyKernel_apply, hws]
        rw [heq, max_eq_left (sub_nonneg.mpr h)]
      · have hws : w s = z s := by ext a; simp [w, h]
        have heq : sRobustBellman Phat q β R w γ vz s = sRobustBellman Phat q β R z γ vz s := by
          simp only [sRobustBellman_apply, policyAvg_apply, Matrix.mulVec, dotProduct,
            policyKernel_apply, hws]
        rw [heq, hvz_fp, sub_self, max_eq_right (by linarith)]
    -- Step 3: For every `t ∈ (0, 1]`, `J_U((1 - t) z + t w) - J_U(z) ≥ t * μ_min * ∑ adv`.
    have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t * μ_min * (∑ s, adv s) ≤
          ρ * t * saInner (z - π) (w - z) + (ρ / 2) * t ^ 2 * saNormSq (w - z) := by
      intro t ht0 ht1
      let zt : S → A → ℝ := (1 - t) • z + t • w
      have hzt_mem : zt ∈ policySet (S := S) (A := A) :=
        convex_policySet hz_mem (mem_policySet.mpr hw_pol) (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hzt_pol : IsPolicy zt := mem_policySet.mp hzt_mem
      -- Lower bound `J_U(zt) - J_U(z) ≥ t * μ_min * ∑ s, adv s`.
      have hlow : t * μ_min * (∑ s, adv s) ≤
          robustReturn (sRectSet Phat p β) R zt γ μ - robustReturn (sRectSet Phat p β) R z γ μ := by
        obtain ⟨b', _, k', _, _, _, hPt_mem, hPt_val, _⟩ :=
          sRectSet_exists_rankOne_worstKernel hpq hPhat hβ hValid R hzt_pol hγ0 hγ1
        let Pt := rankOneKernel Phat b' k'
        have hPt_ker : IsTransitionKernel Pt := validUncertaintySet_iff.mp hValid Pt hPt_mem
        have hPt_bell : ∀ s, t * adv s ≤
            ((1 - γ • policyKernel Pt zt) *ᵥ (valueFn Pt R zt γ - vz)) s := fun s ↦ by
          have hbell_t := valueFn_eq_bellman hPt_ker hzt_pol R hγ0 hγ1
          have hconc : (1 - t) * sRobustBellman Phat q β R z γ vz s +
              t * sRobustBellman Phat q β R w γ vz s ≤
              sRobustBellman Phat q β R zt γ vz s :=
            sRobustBellman_concave_policy Phat (q := q) hβ R hγ0 vz z w ht0.le ht1 s
          have hle_Pt : sRobustBellman Phat q β R zt γ vz s ≤
              policyAvg zt R s + γ * (policyKernel Pt zt *ᵥ vz) s :=
            sRobustBellman_le_bellman hpq hPhat hPt_mem R hzt_pol hγ0 vz s
          have hbell_s := congr_fun hbell_t s
          simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hbell_s ⊢
          have hw_s := hw_bell s
          have hz_s := congr_fun hvz_fp s
          have hcomb : (1 - t) * sRobustBellman Phat q β R z γ vz s +
              t * sRobustBellman Phat q β R w γ vz s = vz s + t * adv s := by
            rw [hz_s, ← hw_s]; ring
          linarith
        have hD_nn := inv_one_sub_smul_nonneg (policyKernel_mem_rowStochastic hPt_ker hzt_pol)
          hγ0 hγ1
        have hu := isUnit_one_sub_smul_of_rowStochastic
          (policyKernel_mem_rowStochastic hPt_ker hzt_pol) hγ0 hγ1
        have hv_diff : ∀ s, (occupancyMatrix Pt zt γ *ᵥ (t • adv)) s ≤
            valueFn Pt R zt γ s - vz s := fun s ↦ by
          have hEq : valueFn Pt R zt γ - vz =
              occupancyMatrix Pt zt γ *ᵥ ((1 - γ • policyKernel Pt zt) *ᵥ
                (valueFn Pt R zt γ - vz)) := by
            rw [occupancyMatrix_eq_inv, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
          conv_rhs => rw [show valueFn Pt R zt γ s - vz s = (valueFn Pt R zt γ - vz) s from rfl,
            hEq]
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          have hnn : 0 ≤ occupancyMatrix Pt zt γ s s' := by
            rw [occupancyMatrix_eq_inv]; exact hD_nn s s'
          exact mul_le_mul_of_nonneg_left (hPt_bell s') hnn
        rw [robustReturn_sRectSet_eq_dot_sRobustValue hpq hPhat hβ hValid R hzt_pol hμ hγ0 hγ1,
          robustReturn_sRectSet_eq_dot_sRobustValue hpq hPhat hβ hValid R hz_pol hμ hγ0 hγ1,
          ← hPt_val, ← dotProduct_sub]
        calc t * μ_min * ∑ s, adv s
            = ∑ s, μ_min * (t * adv s) := by rw [Finset.mul_sum]; congr 1; ext s; ring
          _ ≤ ∑ s, occMeasure Pt zt γ μ s * (t * adv s) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
                (le_trans (hμ_lb s) (init_le_occMeasure hPt_ker hzt_pol hμ hγ0 hγ1 s))
                (mul_nonneg ht0.le (hadv_nn s))
          _ = μ ⬝ᵥ (occupancyMatrix Pt zt γ *ᵥ (t • adv)) := by
              rw [occMeasure_eq_vecMul, Matrix.dotProduct_mulVec]; rfl
          _ ≤ μ ⬝ᵥ (valueFn Pt R zt γ - vz) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hv_diff s)
                ((isProbDist_iff.mp hμ).1 s)
      -- Upper bound from Moreau optimality of `z`:
      have hup : robustReturn (sRectSet Phat p β) R zt γ μ -
          robustReturn (sRectSet Phat p β) R z γ μ ≤
          ρ * t * saInner (z - π) (w - z) + (ρ / 2) * t ^ 2 * saNormSq (w - z) := by
        have hopt_z := le_moreauEnv R ρ π hValid hUne hμ hγ0 hγ1 hzt_mem
        rw [← moreauProx_eq_env R ρ π hValid hUne hμ hγ0 hγ1] at hopt_z
        have hdiff_zt : zt - π = (z - π) + t • (w - z) := by
          ext s a; simp only [zt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hdiff_zt, saNormSq_add, saInner_smul_right, saNormSq_smul] at hopt_z
        linarith
      linarith
    -- Step 4: Divide by `t > 0` and let `t → 0⁺` via elementary real bound.
    have hlim : μ_min * (∑ s, adv s) ≤ ρ * saInner (z - π) (w - z) := by
      by_contra hlt
      have hgap_pos : 0 < μ_min * (∑ s, adv s) - ρ * saInner (z - π) (w - z) :=
        sub_pos.mpr (lt_of_not_ge hlt)
      set Δ := μ_min * (∑ s, adv s) - ρ * saInner (z - π) (w - z)
      set C := (ρ / 2) * saNormSq (w - z) + 1
      have hC_pos : 0 < C := by
        have hnn : 0 ≤ (ρ / 2) * saNormSq (w - z) := mul_nonneg (by linarith) (saNormSq_nonneg _)
        dsimp only [C]; linarith
      set t := min (1 : ℝ) (Δ / (2 * C))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hgap_pos (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      have hd := hdir t ht0 ht1
      have hdiv : μ_min * (∑ s, adv s) ≤
          ρ * saInner (z - π) (w - z) + (ρ / 2) * t * saNormSq (w - z) := by
        have hmul : t * (μ_min * (∑ s, adv s)) ≤
            t * (ρ * saInner (z - π) (w - z) + (ρ / 2) * t * saNormSq (w - z)) := by
          linarith
        exact le_of_mul_le_mul_left hmul ht0
      have htC : t * ((ρ / 2) * saNormSq (w - z)) ≤ Δ / 2 := by
        have ht_le : t ≤ Δ / (2 * C) := min_le_right _ _
        have h1 : t * C ≤ Δ / 2 := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * C)).mp ht_le
          linarith
        have h2 : (ρ / 2) * saNormSq (w - z) ≤ C := by dsimp only [C]; linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 ht0.le]
      linarith
    have hcs : saInner (z - π) (w - z) ≤ saNorm (z - π) * Real.sqrt (2 * Fintype.card S) := by
      have h1 := le_trans (le_abs_self _) (abs_saInner_le_saNorm_mul (z - π) (w - z))
      have h2 : saNorm (w - z) ≤ Real.sqrt (2 * Fintype.card S) := by
        rw [saNorm_eq_sqrt]; exact Real.sqrt_le_sqrt (saNormSq_policy_sub_le hw_pol hz_pol)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (saNorm_nonneg _))
    have hsum_le : ∑ s, adv s ≤
        (Real.sqrt (2 * Fintype.card S) / μ_min) * (ρ * saNorm (z - π)) := by
      have h1 : μ_min * (∑ s, adv s) ≤ Real.sqrt (2 * Fintype.card S) * (ρ * saNorm (z - π)) := by
        nlinarith [mul_le_mul_of_nonneg_left hcs hρ.le]
      rw [← le_div_iff₀' hμ_min_pos] at h1
      calc ∑ s, adv s ≤ Real.sqrt (2 * Fintype.card S) * (ρ * saNorm (z - π)) / μ_min := h1
        _ = Real.sqrt (2 * Fintype.card S) / μ_min * (ρ * saNorm (z - π)) := by ring
    calc robustReturn (sRectSet Phat p β) R π' γ μ - robustReturn (sRectSet Phat p β) R z γ μ
        ≤ (1 - γ)⁻¹ * ∑ s, adv s := hgap_upper
      _ ≤ (1 - γ)⁻¹ * (Real.sqrt (2 * Fintype.card S) / μ_min * (ρ * saNorm (z - π))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1m.le)
      _ = Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) * (ρ * saNorm (z - π)) := by
          field_simp [h1m.ne', hμ_min_pos.ne']
  have hopt_z : optRobustReturn (sRectSet Phat p β) R γ μ -
      robustReturn (sRectSet Phat p β) R z γ μ ≤
      Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) * (ρ * saNorm (z - π)) := by
    rw [optRobustReturn_eq_sSup]
    suffices h : sSup ((fun π' ↦ robustReturn (sRectSet Phat p β) R π' γ μ) '' {π' | IsPolicy π'}) ≤
        robustReturn (sRectSet Phat p β) R z γ μ +
          Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) * (ρ * saNorm (z - π)) by linarith
    refine csSup_le ⟨robustReturn (sRectSet Phat p β) R z γ μ, z, hz_pol, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    linarith [hbound_all π' hπ']
  refine ⟨hopt_z, ?_⟩
  have hlip_zπ := abs_robustReturn_sub_le hValid hUne hπ hz_pol hμ hγ0 hγ1 hR hBR
  have hdiff_zπ : robustReturn (sRectSet Phat p β) R z γ μ -
      robustReturn (sRectSet Phat p β) R π γ μ ≤ (G / ρ) * (ρ * saNorm (z - π)) := by
    have hle := (abs_le.mp hlip_zπ).2
    have heq : (G / ρ) * (ρ * saNorm (z - π)) = G * saNorm (z - π) := by
      field_simp [hρ.ne']
    linarith
  linarith

/-- **Global `O(ε⁻⁴)` outer / `O(ε⁻⁸)` total inner convergence under Moreau Domination**
(covering **Proposition `main.tex:870–874`** and **Theorem `main.tex:561–562`** for any valid `U`
satisfying Moreau domination with constant `C_dom`, including all `s`-rectangular `L_p` sets
`sRectSet Phat p β` by `sRect_moreau_global_domination`). -/
theorem algRPG_global_convergence_of_domination [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {U : Set (S → A → S → ℝ)} {R : S → A → ℝ} {γ B_R L δ ε₀ C_dom : ℝ} {μ : S → ℝ}
    {Poracle : ℕ → (S → A → ℝ) → (S → A → S → ℝ)} {π0 : S → A → ℝ} {T : ℕ}
    (hValid : ValidUncertaintySet U) (hUne : U.Nonempty) (hπ0 : IsPolicy π0) (hμ : IsProbDist μ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R)
    (hL_pos : 0 < L) (hL_ge : 2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3 ≤ L)
    (hδ : 0 < δ) (hε0 : 0 ≤ ε₀) (hT : 0 < T) (hC : 0 ≤ C_dom)
    (hDom : ∀ π : S → A → ℝ, IsPolicy π →
      optRobustReturn U R γ μ - robustReturn U R π γ μ ≤
        C_dom * (2 * L * saNorm (moreauProx R (2 * L) π hValid hUne hμ hγ0 hγ1 - π)))
    (hPoracle_mem : ∀ k < T,
      Poracle k (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) ∈ U)
    (hPoracle_err : ∀ k < T,
      returnVal (Poracle k (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k)) R
        (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) γ μ -
        robustReturn U R (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) γ μ ≤ ε₀ * γ ^ k) :
    let η := δ / Real.sqrt T
    let G := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
    let πs := algRPGSeq R γ μ η Poracle π0
    ∃ k < T,
      optRobustReturn U R γ μ - robustReturn U R (πs k) γ μ ≤
        C_dom * Real.sqrt
          ((4 / (δ * Real.sqrt T)) * (2 * B_R / (1 - γ) + L * δ ^ 2 * G ^ 2) +
            (8 * L / T) * (ε₀ / (1 - γ))) := by
  intro η G πs
  obtain ⟨k, hkT, hstat⟩ := algRPG_moreau_stationarity hValid hUne hπ0 hμ hγ0 hγ1 hR hBR
    hL_pos hL_ge hδ hε0 hT hPoracle_mem hPoracle_err
  refine ⟨k, hkT, ?_⟩
  have hdom_k := hDom (πs k) (isPolicy_algRPGSeq R γ μ η Poracle hπ0 k)
  have hgn_nn : 0 ≤ 2 * L * saNorm (moreauProx R (2 * L) (πs k) hValid hUne hμ hγ0 hγ1 - πs k) :=
    mul_nonneg (by linarith) (saNorm_nonneg _)
  have hsqrt : 2 * L * saNorm (moreauProx R (2 * L) (πs k) hValid hUne hμ hγ0 hγ1 - πs k) ≤
      Real.sqrt ((4 / (δ * Real.sqrt T)) * (2 * B_R / (1 - γ) + L * δ ^ 2 * G ^ 2) +
        (8 * L / T) * (ε₀ / (1 - γ))) := by
    rw [← Real.sqrt_sq hgn_nn]
    exact Real.sqrt_le_sqrt hstat
  exact le_trans hdom_k (mul_le_mul_of_nonneg_left hsqrt hC)

/-- **Unconditional Global Convergence of Algorithm 3 (`alg:RPG`) for `s`-Rectangular `L_p` Sets**
(`μ > 0`): combining `sRect_moreau_global_domination` and `algRPG_global_convergence_of_domination`,
Algorithm 3 achieves `optRobustReturn U R γ μ - robustReturn U R (π_k) γ μ = O(T^{-1/4})` (hence
`≤ ε` in `O(ε⁻⁴)` outer and `O(ε⁻⁸)` total inner iterations). -/
theorem algRPG_global_convergence_sRect [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℝ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {β : S → ℝ}
    (hPhat : HasUnitRowSums Phat) (hβ : ∀ s, 0 ≤ β s)
    (hValid : ValidUncertaintySet (sRectSet Phat p β))
    {R : S → A → ℝ} {γ B_R L δ ε₀ μ_min : ℝ} {μ : S → ℝ}
    {Poracle : ℕ → (S → A → ℝ) → (S → A → S → ℝ)} {π0 : S → A → ℝ} {T : ℕ}
    (hπ0 : IsPolicy π0) (hμ : IsProbDist μ) (hμ_min_pos : 0 < μ_min) (hμ_lb : ∀ s, μ_min ≤ μ s)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : ∀ s a, |R s a| ≤ B_R) (hBR : 0 ≤ B_R)
    (hL_pos : 0 < L) (hL_ge : 2 * γ * B_R * Fintype.card A / (1 - γ) ^ 3 ≤ L)
    (hδ : 0 < δ) (hε0 : 0 ≤ ε₀) (hT : 0 < T)
    (hPoracle_mem : ∀ k < T,
      Poracle k (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) ∈ sRectSet Phat p β)
    (hPoracle_err : ∀ k < T,
      returnVal (Poracle k (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k)) R
        (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) γ μ -
        robustReturn (sRectSet Phat p β) R
          (algRPGSeq R γ μ (δ / Real.sqrt T) Poracle π0 k) γ μ ≤ ε₀ * γ ^ k) :
    let η := δ / Real.sqrt T
    let G := B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2
    let C_dom := Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) + G / (2 * L)
    let πs := algRPGSeq R γ μ η Poracle π0
    ∃ k < T,
      optRobustReturn (sRectSet Phat p β) R γ μ -
        robustReturn (sRectSet Phat p β) R (πs k) γ μ ≤
        C_dom * Real.sqrt
          ((4 / (δ * Real.sqrt T)) * (2 * B_R / (1 - γ) + L * δ ^ 2 * G ^ 2) +
            (8 * L / T) * (ε₀ / (1 - γ))) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hUne : (sRectSet Phat p β).Nonempty := ⟨Phat, self_mem_sRectSet hPhat hβ⟩
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC_nn : 0 ≤ Real.sqrt (2 * Fintype.card S) / ((1 - γ) * μ_min) +
      (B_R * Real.sqrt (Fintype.card A) / (1 - γ) ^ 2) / (2 * L) := by positivity
  exact algRPG_global_convergence_of_domination hValid hUne hπ0 hμ hγ0 hγ1 hR hBR hL_pos hL_ge
    hδ hε0 hT hC_nn
    (fun π hπ ↦ (sRect_moreau_global_domination hpq hPhat hβ hValid hπ hμ hμ_min_pos hμ_lb
      hγ0 hγ1 hR hBR (by linarith)).2)
    hPoracle_mem hPoracle_err

/-! ### Counterexamples: Non-rectangular stationary trap & minus-sign typo -/

/-- **Counterexample showing global convergence fails for general compact convex non-rectangular
uncertainty sets** (showing why Proposition `main.tex:870–874` / Theorem `main.tex:561–562`
requires rectangularity or subgradient domination):
on a 3-state, 2-action MDP with `γ = 4/5`, `μ = (2/5, 2/5, 1/5) > 0`, `R(0, ·) = R(1, ·) = (0, 1/2)`
and `R(2, ·) = (1, 1)`, with compact convex valid non-rectangular `U = conv {P₁, P₂}` where `P₁, P₂`
are deterministic transition kernels related by swapping states `0 ↔ 1`, the policy `π₁` (always
taking action `1`) satisfies:
* `robustReturn U R π₁ (4/5) μ = 3 < 11/3 ≤ optRobustReturn U R (4/5) μ` (strictly suboptimal);
* both `P₁, P₂ ∈ U` attain `returnVal Pᵢ R π₁ (4/5) μ = 3 = robustReturn U R π₁ (4/5) μ`;
* the Clarke subgradient midpoint `g_mid = (1/2) (∇ J_{P₁}(π₁) + ∇ J_{P₂}(π₁))` satisfies
  `saInner g_mid (π' - π₁) ≤ 0` for all `π' ∈ policySet` and `policyProj (π₁ + η • g_mid) = π₁`
  for EVERY step size `η ≥ 0`. -/
theorem nonRect_policyGrad_localMax_counterexample :
    ∃ (U : Set (Fin 3 → Fin 2 → Fin 3 → ℝ))
      (P₁ P₂ : Fin 3 → Fin 2 → Fin 3 → ℝ)
      (R π₁ : Fin 3 → Fin 2 → ℝ) (μ : Fin 3 → ℝ),
      ValidUncertaintySet U ∧ Convex ℝ U ∧ IsCompact U ∧
      IsPolicy π₁ ∧ IsProbDist μ ∧ (∀ s, 0 < μ s) ∧
      P₁ ∈ U ∧ P₂ ∈ U ∧
      returnVal P₁ R π₁ (4 / 5) μ = robustReturn U R π₁ (4 / 5) μ ∧
      returnVal P₂ R π₁ (4 / 5) μ = robustReturn U R π₁ (4 / 5) μ ∧
      robustReturn U R π₁ (4 / 5) μ < optRobustReturn U R (4 / 5) μ ∧
      (∀ π' ∈ policySet (S := Fin 3) (A := Fin 2),
        saInner ((1 / 2 : ℝ) • policyGrad P₁ R π₁ (4 / 5) μ +
          (1 / 2 : ℝ) • policyGrad P₂ R π₁ (4 / 5) μ) (π' - π₁) ≤ 0) ∧
      (∀ η : ℝ, 0 ≤ η →
        policyProj (π₁ + η • ((1 / 2 : ℝ) • policyGrad P₁ R π₁ (4 / 5) μ +
          (1 / 2 : ℝ) • policyGrad P₂ R π₁ (4 / 5) μ)) = π₁) := by
  let P₁ : Fin 3 → Fin 2 → Fin 3 → ℝ := fun s a s' ↦
    match s, a with
    | 0, 0 => if s' = 2 then 1 else 0
    | 0, 1 => if s' = 1 then 1 else 0
    | 1, 0 => if s' = 0 then 1 else 0
    | 1, 1 => if s' = 1 then 1 else 0
    | 2, _ => if s' = 2 then 1 else 0
  let P₂ : Fin 3 → Fin 2 → Fin 3 → ℝ := fun s a s' ↦
    match s, a with
    | 0, 0 => if s' = 1 then 1 else 0
    | 0, 1 => if s' = 0 then 1 else 0
    | 1, 0 => if s' = 2 then 1 else 0
    | 1, 1 => if s' = 0 then 1 else 0
    | 2, _ => if s' = 2 then 1 else 0
  let Pseg : ℝ → Fin 3 → Fin 2 → Fin 3 → ℝ := fun t ↦ t • P₁ + (1 - t) • P₂
  let U : Set (Fin 3 → Fin 2 → Fin 3 → ℝ) := Pseg '' Set.Icc (0 : ℝ) 1
  let R : Fin 3 → Fin 2 → ℝ := fun s a ↦
    match s, a with
    | 2, _ => 1
    | _, 0 => 0
    | _, 1 => 1 / 2
  let π₁ : Fin 3 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0
  let π₀ : Fin 3 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  let μ : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
  have hP₁ : IsTransitionKernel P₁ := by
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    fin_cases s <;> fin_cases a <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> simp [P₁], by simp [P₁]⟩
  have hP₂ : IsTransitionKernel P₂ := by
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    fin_cases s <;> fin_cases a <;>
      refine ⟨fun s' ↦ by fin_cases s' <;> simp [P₂], by simp [P₂]⟩
  have hValid : ValidUncertaintySet U := by
    rw [validUncertaintySet_iff]
    rintro _ ⟨t, ht, rfl⟩
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    have h1 := isProbDist_iff.mp (isTransitionKernel_iff.mp hP₁ s a)
    have h2 := isProbDist_iff.mp (isTransitionKernel_iff.mp hP₂ s a)
    refine ⟨fun s' ↦ add_nonneg (mul_nonneg ht.1 (h1.1 s'))
      (mul_nonneg (sub_nonneg.mpr ht.2) (h2.1 s')), ?_⟩
    simp only [Pseg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1.2, h2.2]
    ring
  have hConv : Convex ℝ U := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    ext s a' s'
    simp only [Pseg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by linarith
    rw [this]; ring
  have hComp : IsCompact U := by
    have hcont : Continuous Pseg := by
      refine continuous_pi fun s ↦ continuous_pi fun a ↦ continuous_pi fun s' ↦ ?_
      simp only [Pseg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact isCompact_Icc.image hcont
  have hπ₁ : IsPolicy π₁ := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    exact ⟨fun a ↦ by fin_cases a <;> simp [π₁], by simp [π₁]⟩
  have hπ₀ : IsPolicy π₀ := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    exact ⟨fun a ↦ by fin_cases a <;> simp [π₀], by simp [π₀]⟩
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff]
    exact ⟨fun s ↦ by fin_cases s <;> simp [μ] <;> norm_num,
      by simp [μ, Fin.sum_univ_three]; norm_num⟩
  have hμ_pos : ∀ s, 0 < μ s := fun s ↦ by fin_cases s <;> simp [μ]
  have hP₁U : P₁ ∈ U := ⟨1, ⟨by norm_num, le_rfl⟩, by ext s a s'; simp [Pseg]⟩
  have hP₂U : P₂ ∈ U := ⟨0, ⟨le_rfl, by norm_num⟩, by ext s a s'; simp [Pseg]⟩
  -- For EVERY `t ∈ [0, 1]`, `valueFn (Pseg t) R π₁ (4/5) = (5/2, 5/2, 5)` and `returnVal = 3`.
  have hv₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      valueFn (Pseg t) R π₁ (4 / 5) = ![(5 : ℝ) / 2, 5 / 2, 5] := fun t ht ↦ by
    have hPt : IsTransitionKernel (Pseg t) := (validUncertaintySet_iff.mp hValid) _ ⟨t, ht, rfl⟩
    symm
    refine valueFn_unique hPt hπ₁ R (by norm_num) (by norm_num) ?_
    ext s; fin_cases s <;>
      simp [Pseg, P₁, P₂, R, π₁, policyAvg_apply, policyKernel_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
  have hJ₁_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, returnVal (Pseg t) R π₁ (4 / 5) μ = 3 := fun t ht ↦ by
    rw [returnVal_eq_dot, hv₁ t ht]
    simp [μ, dotProduct, Fin.sum_univ_three]; norm_num
  have hrob₁ : robustReturn U R π₁ (4 / 5) μ = 3 := by
    rw [robustReturn_eq_sInf]
    have himg : (fun P ↦ returnVal P R π₁ (4 / 5) μ) '' U = {3} := by
      ext y; constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact hJ₁_t t ht
      · rintro rfl; exact ⟨P₁, hP₁U, by
          have := hJ₁_t 1 ⟨by norm_num, le_rfl⟩
          rwa [show Pseg 1 = P₁ by ext s a s'; simp [Pseg]] at this⟩
    rw [himg, csInf_singleton]
  have hJ₁_P₁ : returnVal P₁ R π₁ (4 / 5) μ = 3 := by
    have := hJ₁_t 1 ⟨by norm_num, le_rfl⟩
    rwa [show Pseg 1 = P₁ by ext s a s'; simp [Pseg]] at this
  have hJ₁_P₂ : returnVal P₂ R π₁ (4 / 5) μ = 3 := by
    have := hJ₁_t 0 ⟨le_rfl, by norm_num⟩
    rwa [show Pseg 0 = P₂ by ext s a s'; simp [Pseg]] at this
  -- For EVERY `t ∈ [0, 1]`, `returnVal (Pseg t) R π₀ (4/5) μ ≥ 11/3 > 3`.
  have hJ₀_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (11 : ℝ) / 3 ≤ returnVal (Pseg t) R π₀ (4 / 5) μ := by
    intro t ht
    have hPt : IsTransitionKernel (Pseg t) := (validUncertaintySet_iff.mp hValid) _ ⟨t, ht, rfl⟩
    let α : ℝ := (16 / 25) * t * (1 - t)
    have hα_lt : α < 1 := by
      have : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg _
      dsimp only [α]; nlinarith [ht.1, ht.2]
    have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
    set v0 : ℝ := (4 * t + (16 / 5) * (1 - t) ^ 2) / (1 - α) with hv0_def
    set v1 : ℝ := (4 * (1 - t) + (16 / 5) * t ^ 2) / (1 - α) with hv1_def
    have hv0_bell : v0 = 4 * t + (4 / 5) * (1 - t) * v1 := by
      apply mul_right_cancel₀ h1mα.ne'
      have h0 : v0 * (1 - α) = 4 * t + (16 / 5) * (1 - t) ^ 2 := by
        rw [hv0_def]; exact div_mul_cancel₀ _ h1mα.ne'
      have h1 : v1 * (1 - α) = 4 * (1 - t) + (16 / 5) * t ^ 2 := by
        rw [hv1_def]; exact div_mul_cancel₀ _ h1mα.ne'
      rw [h0, add_mul,
        show (4 / 5) * (1 - t) * v1 * (1 - α) = (4 / 5) * (1 - t) * (v1 * (1 - α)) by ring, h1]
      dsimp only [α]; ring
    have hv1_bell : v1 = 4 * (1 - t) + (4 / 5) * t * v0 := by
      apply mul_right_cancel₀ h1mα.ne'
      have h0 : v0 * (1 - α) = 4 * t + (16 / 5) * (1 - t) ^ 2 := by
        rw [hv0_def]; exact div_mul_cancel₀ _ h1mα.ne'
      have h1 : v1 * (1 - α) = 4 * (1 - t) + (16 / 5) * t ^ 2 := by
        rw [hv1_def]; exact div_mul_cancel₀ _ h1mα.ne'
      rw [h1, add_mul,
        show (4 / 5) * t * v0 * (1 - α) = (4 / 5) * t * (v0 * (1 - α)) by ring, h0]
      dsimp only [α]; ring
    have hv₀ : valueFn (Pseg t) R π₀ (4 / 5) = ![v0, v1, 5] := by
      symm
      refine valueFn_unique hPt hπ₀ R (by norm_num) (by norm_num) ?_
      ext s; fin_cases s
      · simp [Pseg, P₁, P₂, R, π₀, policyAvg_apply, policyKernel_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        linarith [hv0_bell]
      · simp [Pseg, P₁, P₂, R, π₀, policyAvg_apply, policyKernel_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        linarith [hv1_bell]
      · simp [Pseg, P₁, P₂, R, π₀, policyAvg_apply, policyKernel_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; norm_num
    rw [returnVal_eq_dot, hv₀]
    simp only [μ, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    have hsum_ge : (20 : ℝ) / 3 ≤ v0 + v1 := by
      rw [hv0_def, hv1_def, ← add_div, le_div_iff₀ h1mα]
      have hid : 4 * t + (16 / 5) * (1 - t) ^ 2 + (4 * (1 - t) + (16 / 5) * t ^ 2) -
          (20 / 3) * (1 - α) = (8 / 15) * (2 * t - 1) ^ 2 := by dsimp only [α]; ring
      nlinarith [sq_nonneg (2 * t - 1)]
    linarith
  have hrob₀_ge : (11 : ℝ) / 3 ≤ robustReturn U R π₀ (4 / 5) μ := by
    rw [robustReturn_eq_sInf]
    refine le_csInf ⟨_, P₁, hP₁U, rfl⟩ ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact hJ₀_ge t ht
  have hopt_gt : robustReturn U R π₁ (4 / 5) μ < optRobustReturn U R (4 / 5) μ := by
    rw [hrob₁, optRobustReturn_eq_sSup]
    have hbdd : BddAbove ((fun π' ↦ robustReturn U R π' (4 / 5) μ) '' {π' | IsPolicy π'}) := by
      refine ⟨5, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      have hR1 : ∀ s a, |R s a| ≤ 1 := fun s a ↦ by
        fin_cases s <;> fin_cases a <;> simp [R] <;> norm_num
      have := (abs_le.mp (abs_robustReturn_le hValid ⟨P₁, hP₁U⟩ hπ' hμ
        (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1) hR1)).2
      linarith
    have hle : robustReturn U R π₀ (4 / 5) μ ≤
        sSup ((fun π' ↦ robustReturn U R π' (4 / 5) μ) '' {π' | IsPolicy π'}) :=
      le_csSup hbdd ⟨π₀, hπ₀, rfl⟩
    linarith
  -- Compute exact occupation measures and gradients at `π₁` for `P₁` and `P₂`.
  have hd₁ : occMeasure P₁ π₁ (4 / 5) μ = ![(2 : ℝ) / 5, 18 / 5, 1] := by
    have hu := isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP₁ hπ₁)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have hmul : ![(2 : ℝ) / 5, 18 / 5, 1] ᵥ* (1 - (4 / 5 : ℝ) • policyKernel P₁ π₁) = μ := by
      ext s; fin_cases s <;>
        simp [P₁, π₁, μ, Matrix.vecMul, dotProduct, policyKernel_apply, Fin.sum_univ_three] <;>
        norm_num
    rw [occMeasure_eq_vecMul, occupancyMatrix_eq_inv, ← hmul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.vecMul_one]
  have hd₂ : occMeasure P₂ π₁ (4 / 5) μ = ![(18 : ℝ) / 5, 2 / 5, 1] := by
    have hu := isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP₂ hπ₁)
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have hmul : ![(18 : ℝ) / 5, 2 / 5, 1] ᵥ* (1 - (4 / 5 : ℝ) • policyKernel P₂ π₁) = μ := by
      ext s; fin_cases s <;>
        simp [P₂, π₁, μ, Matrix.vecMul, dotProduct, policyKernel_apply, Fin.sum_univ_three] <;>
        norm_num
    rw [occMeasure_eq_vecMul, occupancyMatrix_eq_inv, ← hmul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.vecMul_one]
  have hv₁_P₁ : valueFn P₁ R π₁ (4 / 5) = ![(5 : ℝ) / 2, 5 / 2, 5] := by
    have := hv₁ 1 ⟨by norm_num, le_rfl⟩
    rwa [show Pseg 1 = P₁ by ext s a s'; simp [Pseg]] at this
  have hv₁_P₂ : valueFn P₂ R π₁ (4 / 5) = ![(5 : ℝ) / 2, 5 / 2, 5] := by
    have := hv₁ 0 ⟨le_rfl, by norm_num⟩
    rwa [show Pseg 0 = P₂ by ext s a s'; simp [Pseg]] at this
  let g_mid : Fin 3 → Fin 2 → ℝ :=
    (1 / 2 : ℝ) • policyGrad P₁ R π₁ (4 / 5) μ + (1 / 2 : ℝ) • policyGrad P₂ R π₁ (4 / 5) μ
  have hg_mid_diff : ∀ s : Fin 3,
      g_mid s 0 - g_mid s 1 = if s = 2 then 0 else -(3 / 5 : ℝ) := fun s ↦ by
    dsimp only [g_mid]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, policyGrad_apply, hd₁, hd₂, qFn_eq,
      hv₁_P₁, hv₁_P₂]
    fin_cases s <;> simp [P₁, P₂, R, dotProduct] <;> norm_num
  have hvar : ∀ π' ∈ policySet (S := Fin 3) (A := Fin 2), saInner g_mid (π' - π₁) ≤ 0 := by
    intro π' hπ'
    have hprob := fun s ↦ isProbDist_iff.mp (isPolicy_iff.mp (mem_policySet.mp hπ') s)
    rw [saInner_eq]
    have hterm : ∀ s : Fin 3,
        ∑ a : Fin 2, g_mid s a * (π' - π₁) s a = (g_mid s 0 - g_mid s 1) * π' s 0 := fun s ↦ by
      rw [Fin.sum_univ_two]
      have hsum := (hprob s).2
      rw [Fin.sum_univ_two] at hsum
      have hπ₁0 : π₁ s 0 = 0 := by simp [π₁]
      have hπ₁1 : π₁ s 1 = 1 := by simp [π₁]
      simp only [Pi.sub_apply, hπ₁0, hπ₁1]
      have h1 : π' s 1 - 1 = -π' s 0 := by linarith
      rw [h1]; ring
    simp_rw [hterm, hg_mid_diff]
    rw [Fin.sum_univ_three]
    simp
    linarith [(hprob 0).1 0, (hprob 1).1 0]
  refine ⟨U, P₁, P₂, R, π₁, μ, hValid, hConv, hComp, hπ₁, hμ, hμ_pos, hP₁U, hP₂U,
    by rw [hJ₁_P₁, hrob₁], by rw [hJ₁_P₂, hrob₁], hopt_gt, hvar, fun η hη ↦ ?_⟩
  refine policyProj_eq_self_of_var_ineq (mem_policySet.mpr hπ₁) fun π' hπ' ↦ ?_
  have hsub : π₁ + η • g_mid - π₁ = η • g_mid := by
    ext s a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub, saInner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hη (hvar π' hπ')

/-- **Counterexample to the minus-sign typo `π_{k+1} = Proj(π_k - η ∇ J)`** (`main.tex:302, 865`):
on a 1-state, 2-action bandit (`γ = 0`, `R = (0, 1)`), starting from `π₀ = (1/2, 1/2)`, subtracting
any positive multiple `η > 0` of `∇ J^{π₀}` strictly lowers the return below `J^{π₀} = 1/2 < 1`. -/
theorem rpg_minus_sign_typo_counterexample :
    ∃ (P : Fin 1 → Fin 2 → Fin 1 → ℝ) (R π₀ : Fin 1 → Fin 2 → ℝ) (μ : Fin 1 → ℝ),
      IsTransitionKernel P ∧ IsPolicy π₀ ∧ IsProbDist μ ∧
      ∀ η : ℝ, 0 < η →
        returnVal P R (policyProj (π₀ - η • policyGrad P R π₀ 0 μ)) 0 μ <
          returnVal P R π₀ 0 μ := by
  let P : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let R : Fin 1 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0
  let π₀ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  have hP : IsTransitionKernel P := by
    rw [isTransitionKernel_iff]; intro s a; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [P], by simp [P]⟩
  have hπ₀ : IsPolicy π₀ := by
    rw [isPolicy_iff]; intro s; rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [π₀], by simp [π₀]⟩
  have hμ : IsProbDist μ := by
    rw [isProbDist_iff]; exact ⟨fun _ ↦ by norm_num [μ], by simp [μ]⟩
  refine ⟨P, R, π₀, μ, hP, hπ₀, hμ, fun η hη ↦ ?_⟩
  have hJ_eval : ∀ π : Fin 1 → Fin 2 → ℝ, returnVal P R π 0 μ = π 0 1 := fun π ↦ by
    rw [returnVal_eq_dot, valueFn_eq_mulVec, occupancyMatrix_eq_inv]
    simp [μ, R, policyAvg_apply, Matrix.mulVec, dotProduct]
  have hgrad : policyGrad P R π₀ 0 μ = R := by
    ext s a
    fin_cases s
    rw [policyGrad_apply, occMeasure_eq_vecMul, occupancyMatrix_eq_inv, qFn_eq]
    simp [μ, Matrix.vecMul, dotProduct]
  set p := policyProj (π₀ - η • policyGrad P R π₀ 0 μ) with hp_def
  have hp_mem : p ∈ policySet (S := Fin 1) (A := Fin 2) := policyProj_mem _
  have hp_prob := isProbDist_iff.mp (isPolicy_iff.mp (mem_policySet.mp hp_mem) 0)
  have hsum : p 0 0 + p 0 1 = 1 := by simpa [Fin.sum_univ_two] using hp_prob.2
  let z₀ : Fin 1 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  have hz₀_mem : z₀ ∈ policySet (S := Fin 1) (A := Fin 2) := by
    rw [mem_policySet, isPolicy_iff]; intro s; rw [isProbDist_iff]
    exact ⟨fun a ↦ by fin_cases a <;> simp [z₀], by simp [z₀]⟩
  have hvi : saInner (π₀ - η • R - p) (z₀ - p) ≤ 0 := by
    have h := policyProj_var_ineq (π₀ - η • policyGrad P R π₀ 0 μ) hz₀_mem
    rwa [← hp_def, hgrad] at h
  rw [saInner_eq, Fin.sum_univ_one, Fin.sum_univ_two] at hvi
  have hvi' :
      (1 / 2 - p 0 0) * (1 - p 0 0) + (1 / 2 - η - p 0 1) * (0 - p 0 1) ≤ 0 := by
    simpa [π₀, R, z₀] using hvi
  have hp_lt : p 0 1 < 1 / 2 := by
    have h0 : p 0 0 = 1 - p 0 1 := by linarith
    rw [h0] at hvi'
    nlinarith [hp_prob.1 1]
  rw [hJ_eval p, hJ_eval π₀]
  simpa [π₀] using hp_lt

end

end Papers.arxiv_2502_09432
