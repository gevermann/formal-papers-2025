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

public import Papers.arxiv_2505_01990.Prelims
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Hardness Amplification via Spectral Noise Operators

Formalizes Section 3 (`t2.tex`) and Appendix B (`a2.tex`) of Ansh Nagda and Prasad Raghavendra,
*On optimal distinguishers for Planted Clique* (`arXiv:2505.01990`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `iidPMF`: finite i.i.d. product distribution $\mu^{\otimes k}$.
* `booleanNoiseChain`: Bonami–Beckner noise Markov chain $T_\rho$ on the Boolean hypercube.
* `approxHighDegreeVal`, `reductionSamplePMF`, `reductionTest`: explicit empirical estimator
  $C(x)$ (`a2.tex`) and thresholded distinguisher $B(x)$ (`t2.tex:68-71`).

## Main results

* `example_lowDegree_booleanNoise`: first part of `example:low-degree` (`t2.tex:5-9`) showing
  $\lambda_{|\cdot| > \varepsilon}(T_\rho) \subseteq \mathcal{F}_{\le d}$ for $\rho^{d+1} \le
  \varepsilon$.
* `claim_approx_high_degree_part`: `claim:approx-high-degree-part` (`t2.tex:56-65`, `a2.tex`),
  proving $\mathbb{E}_C[|C(x) - T f_-(x)|] \le \varepsilon$ using $k = O(q^6 / \varepsilon^2)$
  independent samples.
* `general_1_amplification`, `general_1_amplification_of_psd`: repaired `thm:general-1`
  (`t2.tex:33-47`) under $\lambda_{|\cdot| > \varepsilon}(T) \subseteq V$ (and under
  $\lambda_{> \varepsilon}(T) \subseteq V$ for positive semidefinite reversible chains),
  establishing $\mathrm{Adv}^{(P, N)}(B) \ge \frac{8}{5}\gamma \ge \gamma$.
* `general_1_counterexample_negative_eigenvalue`: explicit finite counterexample showing that
  the literal hypothesis $\lambda_{> \varepsilon}(T) \subseteq V$ in `t2.tex:34` is
  insufficient without excluding negative eigenvalues $< -\varepsilon$.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Finite i.i.d. Product Distributions and Empirical Average Concentration -/

section IIDConcentration

/-- Independent $k$-fold product distribution $\mu^{\otimes k}$ on `Fin k → α`. -/
@[expose] noncomputable def iidPMF {α : Type*} [Fintype α] (k : ℕ) (μ : PMF α) : PMF (Fin k → α) :=
  ⟨fun x ↦ ∏ j : Fin k, μ (x j), by
    have hsum : (∑ x : Fin k → α, ∏ j : Fin k, μ (x j)) = 1 := by
      rw [← Fintype.prod_sum]
      refine prod_eq_one fun _ _ ↦ ?_
      simpa [tsum_fintype] using μ.tsum_coe
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Product mass formula for `iidPMF`. -/
theorem iidPMF_apply_eq_prod {α : Type*} [Fintype α] (k : ℕ) (μ : PMF α) (x : Fin k → α) :
    iidPMF k μ x = ∏ j : Fin k, μ (x j) :=
  rfl

/-- Product expectation identity under `iidPMF`. -/
theorem expectPMF_iidPMF_prod {α : Type*} [Fintype α] (k : ℕ) (μ : PMF α)
    (f : Fin k → α → ℝ) :
    expectPMF (iidPMF k μ) (fun x ↦ ∏ j, f j (x j)) = ∏ j, expectPMF μ (f j) := by
  have hval (x : Fin k → α) : (iidPMF k μ x).toReal = ∏ j, (μ (x j)).toReal := by
    change (∏ j, μ (x j)).toReal = _
    exact ENNReal.toReal_prod _ _
  simp only [expectPMF_eq_sum, hval, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun j a ↦ (μ a).toReal * f j a).symm

/-- Single-coordinate expectation under `iidPMF`. -/
theorem expectPMF_iidPMF_coord {α : Type*} [Fintype α] {k : ℕ} (μ : PMF α)
    (g : α → ℝ) (j₀ : Fin k) :
    expectPMF (iidPMF k μ) (fun x ↦ g (x j₀)) = expectPMF μ g := by
  classical
  have hfun : (fun x : Fin k → α ↦ g (x j₀)) =
      fun x ↦ ∏ j : Fin k, if j = j₀ then g (x j) else 1 := by
    funext x
    rw [Finset.prod_ite_eq']
    simp
  rw [hfun, expectPMF_iidPMF_prod (f := fun j a ↦ if j = j₀ then g a else 1)]
  have hprod : ∏ j : Fin k, expectPMF μ (fun a ↦ if j = j₀ then g a else 1) =
      ∏ j : Fin k, if j = j₀ then expectPMF μ g else 1 := by
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases h : j = j₀ <;> simp [h]
  rw [hprod, Finset.prod_ite_eq']
  simp

/-- Pairwise product expectation of distinct coordinates under `iidPMF`. -/
theorem expectPMF_iidPMF_mul_of_ne {α : Type*} [Fintype α] {k : ℕ} (μ : PMF α)
    (g₁ g₂ : α → ℝ) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    expectPMF (iidPMF k μ) (fun x ↦ g₁ (x j₁) * g₂ (x j₂)) =
      expectPMF μ g₁ * expectPMF μ g₂ := by
  classical
  have hfun : (fun x : Fin k → α ↦ g₁ (x j₁) * g₂ (x j₂)) =
      fun x ↦ ∏ j : Fin k, if j = j₁ then g₁ (x j) else if j = j₂ then g₂ (x j) else 1 := by
    funext x
    rw [← mul_prod_erase univ _ (mem_univ j₁)]
    have hj₂ : j₂ ∈ univ.erase j₁ := mem_erase.mpr ⟨hne.symm, mem_univ j₂⟩
    rw [← mul_prod_erase (univ.erase j₁) _ hj₂]
    have hrest : ∏ j ∈ (univ.erase j₁).erase j₂,
        (if j = j₁ then g₁ (x j) else if j = j₂ then g₂ (x j) else 1) = 1 := by
      refine prod_eq_one fun j hj ↦ ?_
      have h2 : j ≠ j₂ := (mem_erase.mp hj).1
      have h1 : j ≠ j₁ := (mem_erase.mp (mem_erase.mp hj).2).1
      simp [h1, h2]
    simp [hne.symm, hrest]
  rw [hfun, expectPMF_iidPMF_prod (f :=
    fun j a ↦ if j = j₁ then g₁ a else if j = j₂ then g₂ a else 1)]
  rw [← mul_prod_erase univ _ (mem_univ j₁)]
  have hj₂ : j₂ ∈ univ.erase j₁ := mem_erase.mpr ⟨hne.symm, mem_univ j₂⟩
  rw [← mul_prod_erase (univ.erase j₁) _ hj₂]
  have hrest : ∏ j ∈ (univ.erase j₁).erase j₂,
      expectPMF μ (fun a ↦ if j = j₁ then g₁ a else if j = j₂ then g₂ a else 1) = 1 := by
    refine prod_eq_one fun j hj ↦ ?_
    have h2 : j ≠ j₂ := (mem_erase.mp hj).1
    have h1 : j ≠ j₁ := (mem_erase.mp (mem_erase.mp hj).2).1
    simp [h1, h2]
  simp [hne.symm, hrest]

/-- Exact variance of the empirical mean of $k$ i.i.d. draws from `μ`. -/
theorem expectPMF_iidAvg_sub_sq {α : Type*} [Fintype α] {k : ℕ} (hk : 0 < k)
    (μ : PMF α) (g : α → ℝ) :
    expectPMF (iidPMF k μ) (fun x ↦ ((∑ j : Fin k, g (x j)) / k - expectPMF μ g) ^ 2) =
      varPMF μ g / k := by
  classical
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set m := expectPMF μ g
  let Y : α → ℝ := fun a ↦ g a - m
  have hY0 : expectPMF μ Y = 0 := by
    simp [Y, expectPMF_sub, m]
  have hrew (x : Fin k → α) :
      ((∑ j : Fin k, g (x j)) / k - m) ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ * ∑ j₁ : Fin k, ∑ j₂ : Fin k, Y (x j₁) * Y (x j₂) := by
    have hsum : (∑ j : Fin k, g (x j)) / k - m = (∑ j : Fin k, Y (x j)) / k := by
      have : ∑ j : Fin k, Y (x j) = (∑ j : Fin k, g (x j)) - (k : ℝ) * m := by
        simp [Y, sum_sub_distrib, nsmul_eq_mul]
      rw [this, sub_div, mul_div_cancel_left₀ _ hkR.ne']
    rw [hsum, div_pow, div_eq_inv_mul, pow_two (∑ j : Fin k, Y (x j)), sum_mul_sum]
  simp_rw [hrew, expectPMF_const_mul, expectPMF_sum]
  have hinner (j₁ : Fin k) :
      ∑ j₂ : Fin k, expectPMF (iidPMF k μ) (fun x ↦ Y (x j₁) * Y (x j₂)) = varPMF μ g := by
    rw [Finset.sum_eq_single j₁]
    · simpa [Y, m, varPMF_eq_expectPMF, sq] using expectPMF_iidPMF_coord (k :=
      k) μ (fun a ↦ Y a * Y a) j₁
    · intro j₂ _ hne
      rw [expectPMF_iidPMF_mul_of_ne μ Y Y hne.symm, hY0, mul_zero]
    · intro h; exact False.elim (h (mem_univ j₁))
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkR.ne']

/-- $L^1$ concentration of an empirical mean of $k$ i.i.d. bounded random variables. -/
theorem expectPMF_abs_iidAvg_sub_le {α : Type*} [Fintype α] {k : ℕ} (hk : 0 < k)
    (μ : PMF α) (g : α → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ a, |g a| ≤ B) :
    expectPMF (iidPMF k μ) (fun x ↦ |(∑ j : Fin k, g (x j)) / k - expectPMF μ g|) ≤
      B / Real.sqrt k := by
  have h1 := l1NormPMF_le_l2NormPMF (iidPMF k μ) (fun x ↦ (∑ j : Fin k, g (x j)) / k -
    expectPMF μ g)
  rw [l1NormPMF_eq_expectPMF, l2NormPMF_eq_sqrt, expectPMF_iidAvg_sub_sq hk μ g] at h1
  refine h1.trans ?_
  have hvar : varPMF μ g ≤ B ^ 2 := by
    refine (varPMF_le_expectPMF_sq μ g).trans (expectPMF_le_of_le μ fun a ↦ ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg a) 2
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc Real.sqrt (varPMF μ g / k)
      ≤ Real.sqrt (B ^ 2 / k) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar hkR.le)
    _ = Real.sqrt (B ^ 2) / Real.sqrt k := Real.sqrt_div (sq_nonneg B) k
    _ = B / Real.sqrt k := by rw [Real.sqrt_sq hB]

/-- Subadditivity of statistical distance for `iidPMF`:
$\mathrm{TV}(P^{\otimes k}, Q^{\otimes k}) \le k \cdot \mathrm{TV}(P, Q)$. -/
theorem dist_iidPMF_le {α : Type*} [Fintype α] (k : ℕ) (P Q : PMF α) :
    dist (iidPMF k P) (iidPMF k Q) ≤ k * dist P Q := by
  induction k with
  | zero =>
    have heq : iidPMF 0 P = iidPMF 0 Q := by
      ext x; simp [iidPMF]
    rw [heq, dist_self]
    simp
  | succ k ih =>
    have hsplit (μ : PMF α) :
        iidPMF (k + 1) μ = μ.bind fun a ↦ (iidPMF k μ).map (Fin.cons a) := by
      classical
      ext x
      rw [PMF.bind_apply]
      have htsum : ∑' a : α, μ a * ((iidPMF k μ).map (Fin.cons a)) x =
          ∑ a : α, μ a * ((iidPMF k μ).map (Fin.cons a)) x := tsum_fintype _
      rw [htsum, Finset.sum_eq_single (x 0)]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.tail x)]
        · simp only [Fin.cons_self_tail, ↓reduceIte]
          change (∏ j : Fin (k + 1), μ (x j)) = μ (x 0) * ∏ j : Fin k, μ (Fin.tail x j)
          rw [Fin.prod_univ_succ]
          rfl
        · intro y _ hy
          have hne : x ≠ Fin.cons (x 0) y := by
            intro heq
            exact hy (by simpa using congrArg Fin.tail heq.symm)
          simp [hne]
        · intro h; exact False.elim (h (mem_univ _))
      · intro a _ ha
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
        intro y _
        have hne : x ≠ Fin.cons a y := by
          intro heq
          exact ha (by simpa using congrArg (· 0) heq.symm)
        simp [hne]
      · intro h; exact False.elim (h (mem_univ _))
    let mid : PMF (Fin (k + 1) → α) := P.bind fun a ↦ (iidPMF k Q).map (Fin.cons a)
    have h1 : dist (iidPMF (k + 1) P) mid ≤ dist (iidPMF k P) (iidPMF k Q) := by
      rw [hsplit P]
      let fP : α → PMF (Fin (k + 1) → α) := fun a ↦ (iidPMF k P).map (Fin.cons a)
      let fQ : α → PMF (Fin (k + 1) → α) := fun a ↦ (iidPMF k Q).map (Fin.cons a)
      have hmapP : (P.bind fun a ↦ (fP a).map (a, ·)).map Prod.snd = P.bind fP := by
        rw [PMF.map_bind]
        exact congrArg (P.bind ·) (funext fun a ↦ (PMF.map_comp _ _ _).trans (PMF.map_id _))
      have hmapQ : (P.bind fun a ↦ (fQ a).map (a, ·)).map Prod.snd = P.bind fQ := by
        rw [PMF.map_bind]
        exact congrArg (P.bind ·) (funext fun a ↦ (PMF.map_comp _ _ _).trans (PMF.map_id _))
      calc dist (P.bind fP) (P.bind fQ)
          = dist ((P.bind fun a ↦ (fP a).map (a, ·)).map Prod.snd)
              ((P.bind fun a ↦ (fQ a).map (a, ·)).map Prod.snd) := by rw [hmapP, hmapQ]
        _ ≤ dist (P.bind fun a ↦ (fP a).map (a, ·)) (P.bind fun a ↦ (fQ a).map (a, ·)) :=
            Cslib.Probability.PMF.dist_map_le _ _ Prod.snd
        _ = ∑ a, (P a).toReal * dist (fP a) (fQ a) := Cslib.Probability.PMF.dist_bind_pair P fP fQ
        _ ≤ ∑ a, (P a).toReal * dist (iidPMF k P) (iidPMF k Q) := by
            refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            let consA : (Fin k → α) → (Fin (k + 1) → α) := fun y ↦ Fin.cons a y
            exact Cslib.Probability.PMF.dist_map_le (iidPMF k P) (iidPMF k Q) consA
        _ = dist (iidPMF k P) (iidPMF k Q) := by
            simpa [expectPMF_eq_sum] using expectPMF_const P (dist (iidPMF k P) (iidPMF k Q))
    have h2 : dist mid (iidPMF (k + 1) Q) ≤ dist P Q := by
      rw [hsplit Q]
      exact Cslib.Probability.PMF.dist_bind_le P Q _
    have htri := dist_triangle (iidPMF (k + 1) P) mid (iidPMF (k + 1) Q)
    push_cast
    linarith

/-- Statistical distance between randomized tests bounds their difference in `algAdv`. -/
theorem abs_algAdv_sub_le_of_dist {Ω : Type*} [Fintype Ω] (P N : PMF Ω)
    (A B : Ω → PMF Bool) {η : ℝ} (hη : ∀ x, dist (A x) (B x) ≤ η) :
    |algAdv P N A - algAdv P N B| ≤ 4 * η := by
  have hE (μ : PMF Ω) :
      |expectPMF μ (testExpectation A) - expectPMF μ (testExpectation B)| ≤ 2 * η := by
    rw [← expectPMF_sub]
    refine (abs_expectPMF_le μ _).trans ?_
    refine expectPMF_le_of_le μ fun x ↦ ?_
    have hdiff := abs_expectPMF_sub_le_dist (A x) (B x) signOfBool (B := 1)
      (fun b ↦ by simp)
    have h2 : 2 * 1 * dist (A x) (B x) ≤ 2 * η := by linarith [hη x]
    exact hdiff.trans h2
  rw [algAdv_eq_abs, algAdv_eq_abs]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have hrew : (expectPMF P (testExpectation A) - expectPMF N (testExpectation A)) -
      (expectPMF P (testExpectation B) - expectPMF N (testExpectation B)) =
      (expectPMF P (testExpectation A) - expectPMF P (testExpectation B)) -
      (expectPMF N (testExpectation A) - expectPMF N (testExpectation B)) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith [hE P, hE N])

end IIDConcentration

/-! ### Example 1: Standard Boolean Hypercube Noise Operator (`example:low-degree`) -/

section BooleanNoiseExample

/-- Standard Bonami–Beckner noise Markov chain $T_\rho$ on `Fin m → Bool` (`t2.tex:6`):
independently preserves each coordinate with probability $\frac{1 + \rho}{2}$ and flips it with
probability $\frac{1 - \rho}{2}$. -/
@[expose] noncomputable def booleanNoiseChain (m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    MarkovChain (Fin m → Bool) where
  step x :=
    ⟨fun y ↦ ∏ i : Fin m, ENNReal.ofReal (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2), by
      have hsum : (∑ y : Fin m → Bool,
          ∏ i : Fin m, ENNReal.ofReal (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2)) = 1 := by
        rw [← Fintype.prod_sum (fun i b ↦
          ENNReal.ofReal (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2))]
        refine prod_eq_one fun i _ ↦ ?_
        rw [Fintype.sum_bool]
        cases x i <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false,
            ← ENNReal.ofReal_add (by linarith : 0 ≤ (1 + ρ) / 2) (by linarith : 0 ≤ (1 - ρ) / 2),
            ← ENNReal.ofReal_add (by linarith : 0 ≤ (1 - ρ) / 2) (by linarith : 0 ≤
              (1 + ρ) / 2)]
        · rw [show (1 - ρ) / 2 + (1 + ρ) / 2 = 1 by ring, ENNReal.ofReal_one]
        · rw [show (1 + ρ) / 2 + (1 - ρ) / 2 = 1 by ring, ENNReal.ofReal_one]
      rw [← hsum]
      exact hasSum_fintype _⟩

/-- Every Fourier character $\chi_S$ is an eigenvector of $T_\rho$ with eigenvalue $\rho^{|S|}$. -/
theorem noiseOp_booleanNoiseChain_chi (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (S : Finset (Fin m)) :
    noiseOp (booleanNoiseChain m ρ hρ0 hρ1) (Cslib.BitString.chi ℝ S) =
      ρ ^ S.card • Cslib.BitString.chi ℝ S := by
  funext x
  rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (y : Fin m → Bool) :
      ((booleanNoiseChain m ρ hρ0 hρ1).step x y).toReal * Cslib.BitString.chi ℝ S y =
        ∏ i : Fin m, (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2) *
          (if i ∈ S then Cslib.BitString.signVal (y i) else 1) := by
    have hstep : ((booleanNoiseChain m ρ hρ0 hρ1).step x y).toReal =
        ∏ i : Fin m, (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2) := by
      change (∏ i : Fin m, ENNReal.ofReal _).toReal = _
      rw [ENNReal.toReal_prod]
      exact prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (by split_ifs <;> linarith)
    have hchi : Cslib.BitString.chi ℝ S y =
        ∏ i : Fin m, if i ∈ S then Cslib.BitString.signVal (y i) else 1 := by
      rw [Cslib.BitString.chi_eq_prod_signVal, prod_ite_mem, univ_inter]
    rw [hstep, hchi, ← prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b ↦ (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then Cslib.BitString.signVal b else 1))]
  have hbit (i : Fin m) :
      ∑ b : Bool, (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2) *
          (if i ∈ S then Cslib.BitString.signVal b else 1) =
        (if i ∈ S then ρ else 1) * (if i ∈ S then Cslib.BitString.signVal (x i) else 1) := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · cases x i <;> simp [hi, Cslib.BitString.signVal] <;> ring
    · cases x i <;> simp [hi] <;> ring
  simp_rw [hbit, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const,
    ← Cslib.BitString.chi_eq_prod_signVal]

/-- `booleanNoiseChain` is reversible with respect to the uniform distribution. -/
theorem booleanNoiseChain_isReversible (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (booleanNoiseChain m ρ hρ0 hρ1).IsReversible (PMF.uniformOfFintype (Fin m → Bool)) := by
  intro x y
  simp only [PMF.uniformOfFintype_apply]
  congr 1
  change (∏ i : Fin m, ENNReal.ofReal (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
    ∏ i : Fin m, ENNReal.ofReal (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2)
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : y i = x i
  · simp [h]
  · have h' : x i ≠ y i := fun heq ↦ h heq.symm
    simp [h, h']

/-- **First half of `example:low-degree` (`t2.tex:5-9`)**: for the standard Boolean hypercube
noise operator $T_\rho$ ($0 < \rho < 1$) and $d \in \mathbb{N}$ satisfying $\rho^{d + 1} \le
\varepsilon$, the top eigenspace $\lambda_{|\cdot| > \varepsilon}(T_\rho)$ is contained in the
space $\mathcal{F}_{\le d}$ of degree $\le d$ functions. -/
theorem example_lowDegree_booleanNoise (m d : ℕ) {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hd : ρ ^ (d + 1) ≤ ε) :
    eigenspaceAbsGt (booleanNoiseChain m ρ hρ0.le hρ1.le) ε ≤
      Cslib.BitString.lowDegree ℝ (Fin m) d := by
  rw [eigenspaceAbsGt_eq_span, Submodule.span_le]
  rintro f ⟨μ, hμ, hf⟩
  have hcoeff (S : Finset (Fin m)) :
      ρ ^ S.card * Cslib.BitString.fourierCoeff f S = μ * Cslib.BitString.fourierCoeff f S := by
    have hrev := booleanNoiseChain_isReversible m hρ0.le hρ1.le
    have hcomm := hrev.sum_mul_stepOp_comm f (Cslib.BitString.chi ℝ S)
    have hstepL : ∑ x, (PMF.uniformOfFintype (Fin m → Bool) x).toReal *
        (booleanNoiseChain m ρ hρ0.le hρ1.le).stepOp f x * Cslib.BitString.chi ℝ S x =
        μ * Cslib.BitString.fourierCoeff f S := by
      have h1 : ∀ x, (booleanNoiseChain m ρ hρ0.le hρ1.le).stepOp f x = μ * f x :=
        fun x ↦ congrFun hf x
      simp_rw [h1]
      have h2 : ∑ x : Fin m → Bool, (PMF.uniformOfFintype (Fin m → Bool) x).toReal *
          (μ * f x) * Cslib.BitString.chi ℝ S x =
          μ * expectPMF (PMF.uniformOfFintype (Fin m → Bool))
            (fun x ↦ f x * Cslib.BitString.chi ℝ S x) := by
        rw [expectPMF_eq_sum, mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
      rw [h2, expectPMF_uniformOfFintype, Cslib.BitString.fourierCoeff]
    have hstepR : ∑ x, (PMF.uniformOfFintype (Fin m → Bool) x).toReal * f x *
        (booleanNoiseChain m ρ hρ0.le hρ1.le).stepOp (Cslib.BitString.chi ℝ S) x =
        ρ ^ S.card * Cslib.BitString.fourierCoeff f S := by
      have h1 := noiseOp_booleanNoiseChain_chi m hρ0.le hρ1.le S
      have h1' : ∀ x, (booleanNoiseChain m ρ hρ0.le hρ1.le).stepOp (Cslib.BitString.chi ℝ S) x =
          ρ ^ S.card * Cslib.BitString.chi ℝ S x := fun x ↦ congrFun h1 x
      simp_rw [h1']
      have h2 : ∑ x : Fin m → Bool, (PMF.uniformOfFintype (Fin m → Bool) x).toReal * f x *
          (ρ ^ S.card * Cslib.BitString.chi ℝ S x) =
          ρ ^ S.card * expectPMF (PMF.uniformOfFintype (Fin m → Bool))
            (fun x ↦ f x * Cslib.BitString.chi ℝ S x) := by
        rw [expectPMF_eq_sum, mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
      rw [h2, expectPMF_uniformOfFintype, Cslib.BitString.fourierCoeff]
    linarith
  have hvanish : ∀ S : Finset (Fin m), d < S.card → Cslib.BitString.fourierCoeff f S = 0 := by
    intro S hS
    have hle : ρ ^ S.card ≤ ε :=
      (pow_le_pow_of_le_one hρ0.le hρ1.le hS).trans hd
    have hne : ρ ^ S.card ≠ μ := by
      intro heq
      have habs : |μ| = ρ ^ S.card := by
        rw [← heq, abs_of_nonneg (pow_nonneg hρ0.le _)]
      linarith
    have hmul := hcoeff S
    by_contra hnz
    exact hne (mul_right_cancel₀ hnz hmul)
  have hexp : f = ∑ S ∈ univ.filter (fun S : Finset (Fin m) ↦ S.card ≤ d),
      Cslib.BitString.fourierCoeff f S • Cslib.BitString.chi ℝ S := by
    funext x
    rw [← Cslib.BitString.sum_fourierCoeff_mul_chi f x, Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.card ≤ d
    · simp [hS]
    · simp [hS, hvanish S (not_le.mp hS)]
  rw [hexp]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  have hchi_eq : Cslib.BitString.chi ℝ S =
      ∏ i ∈ S, (fun x : Fin m → Bool ↦ 1 - 2 * Cslib.BitString.bitVal ℝ (x i)) := by
    funext x
    simp only [Cslib.BitString.chi_eq_prod_signVal, Finset.prod_apply]
    refine prod_congr rfl fun i _ ↦ ?_
    cases x i <;> norm_num [Cslib.BitString.signVal, Cslib.BitString.bitVal]
  rw [hchi_eq]
  have hfac : ∀ i ∈ S, (fun x : Fin m → Bool ↦ 1 - 2 * Cslib.BitString.bitVal ℝ (x i)) ∈
      Cslib.BitString.lowDegree ℝ (Fin m) 1 := fun i _ ↦
    Submodule.sub_mem _ (Cslib.BitString.one_mem_lowDegree 1)
      (by
        have h2 : (fun x : Fin m → Bool ↦ 2 * Cslib.BitString.bitVal ℝ (x i)) =
            (2 : ℝ) • fun x ↦ Cslib.BitString.bitVal ℝ (x i) := funext fun _ ↦ rfl
        rw [h2]
        exact Submodule.smul_mem _ 2 (Cslib.BitString.bitVal_mem_lowDegree i))
  exact Cslib.BitString.lowDegree_mono (by simpa using (mem_filter.mp hS).2)
    (Cslib.BitString.prod_mem_lowDegree S hfac)

end BooleanNoiseExample

/-! ### Empirical Approximation of $T f_-$ (`claim:approx-high-degree-part`, `a2.tex`) -/

section ApproxHighDegree

variable {Ω : Type*} [Fintype Ω]

/-- Joint draw `(x, a)` with `x ∼ μ` and `a ∼ A(x)`. -/
@[expose] noncomputable def samplePair (μ : PMF Ω) (A : Ω → PMF Bool) : PMF (Ω × Bool) :=
  μ.bind fun x ↦ (A x).map (x, ·)

omit [Fintype Ω] in
/-- Bind characterization of `samplePair`. -/
theorem samplePair_eq_bind (μ : PMF Ω) (A : Ω → PMF Bool) :
    samplePair μ A = μ.bind fun x ↦ (A x).map (x, ·) :=
  rfl

/-- Expectation of `g (x, a)` under `samplePair μ A`. -/
theorem expectPMF_samplePair (μ : PMF Ω) (A : Ω → PMF Bool) (g : Ω × Bool → ℝ) :
    expectPMF (samplePair μ A) g =
      expectPMF μ (fun x ↦ expectPMF (A x) (fun a ↦ g (x, a))) := by
  rw [samplePair, expectPMF_bind]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [expectPMF_map]

/-- Empirical value $C^{\mathbf{z}, \mathbf{y}}(x)$ from `a2.tex:6-16`:
estimates $c_i = \langle b_i, f \rangle_N$ from `k₁` draws `(z_j, a_j)` and averages
$A(y_j) - \sum_i \hat{c}_i b_i(y_j)$ over `k₂` draws `(y_j, r_j)` from `M(x)`. -/
@[expose] noncomputable def approxHighDegreeVal {ℓ k₁ k₂ : ℕ} (b : Fin (ℓ + 1) → Ω → ℝ)
    (z : Fin k₁ → Ω × Bool) (y : Fin k₂ → Ω × Bool) : ℝ :=
  let hatC : Fin (ℓ + 1) → ℝ := fun i ↦
    (∑ j : Fin k₁, b i (z j).1 * signOfBool (z j).2) / k₁
  (∑ j : Fin k₂, (signOfBool (y j).2 - ∑ i : Fin (ℓ + 1), b i (y j).1 * hatC i)) / k₂

omit [Fintype Ω] in
/-- Explicit empirical-average formula for `approxHighDegreeVal`. -/
theorem approxHighDegreeVal_eq {ℓ k₁ k₂ : ℕ} (b : Fin (ℓ + 1) → Ω → ℝ)
    (z : Fin k₁ → Ω × Bool) (y : Fin k₂ → Ω × Bool) :
    approxHighDegreeVal b z y =
      let hatC : Fin (ℓ + 1) → ℝ := fun i ↦
        (∑ j : Fin k₁, b i (z j).1 * signOfBool (z j).2) / k₁
      (∑ j : Fin k₂, (signOfBool (y j).2 - ∑ i : Fin (ℓ + 1), b i (y j).1 * hatC i)) / k₂ :=
  rfl

/-- Joint distribution over the independent sample batches `z` (from `N`) and `y` (from `M(x)`). -/
@[expose] noncomputable def reductionSamplePMF (M : MarkovChain Ω) (N : PMF Ω) (A : Ω → PMF Bool)
    (k₁ k₂ : ℕ) (x : Ω) : PMF ((Fin k₁ → Ω × Bool) × (Fin k₂ → Ω × Bool)) :=
  (iidPMF k₁ (samplePair N A)).bind fun z ↦ (iidPMF k₂ (samplePair (M x) A)).map (z, ·)

/-- Thresholded randomized distinguisher $B(x)$ from `t2.tex:68-71`: outputs `true` ($+1$) iff
$|C(x)| \ge \tau$. -/
@[expose] noncomputable def reductionTest (M : MarkovChain Ω) (N : PMF Ω) {ℓ : ℕ}
    (b : Fin (ℓ + 1) → Ω → ℝ) (A : Ω → PMF Bool) (k₁ k₂ : ℕ) (τ : ℝ) (x : Ω) : PMF Bool :=
  (reductionSamplePMF M N A k₁ k₂ x).map fun zy ↦ by
    classical
    exact decide (τ ≤ |approxHighDegreeVal b zy.1 zy.2|)

/-- Quantitative $L^1$ error bound for `approxHighDegreeVal` (`a2.tex:7-24`). -/
theorem approxHighDegree_l1_error {M : MarkovChain Ω} {N : PMF Ω} {V : Submodule ℝ (Ω → ℝ)}
    {q : ℝ} (hq : 1 ≤ q) (hV : TractableBasis N V q) (A : Ω → PMF Bool)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x : Ω) :
    let f := testExpectation A
    let fMinus := fun y ↦ f y - projOntoBasis N hV.basis f y
    expectPMF (reductionSamplePMF M N A k₁ k₂ x)
        (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) ≤
      2 * q ^ 3 / Real.sqrt k₁ + 3 * q ^ 3 / Real.sqrt k₂ := by
  intro f fMinus
  have hb_bound (i : Fin (hV.dim + 1)) (w : Ω) : |hV.basis i w| ≤ q := by
    have hmem : hV.basis i ∈ V :=
      hV.span_eq.le (Submodule.subset_span ⟨i, rfl⟩)
    have hsm := hV.smooth (hV.basis i) hmem
    have hnorm : l2NormPMF N (hV.basis i) = 1 := by
      rw [l2NormPMF_eq_sqrt]
      have hii := hV.orthonormal.1 i
      simp only [innerPMF_eq_expectPMF, ← sq] at hii
      rw [hii, Real.sqrt_one]
    rw [hnorm, mul_one] at hsm
    exact (abs_le_lInfNorm _ w).trans hsm
  have hℓ : ((hV.dim + 1 : ℕ) : ℝ) ≤ 2 * q := by
    push_cast
    linarith [hV.dim_le]
  let hatC : (Fin k₁ → Ω × Bool) → Fin (hV.dim + 1) → ℝ := fun z i ↦
    (∑ j : Fin k₁, hV.basis i (z j).1 * signOfBool (z j).2) / k₁
  let gHat : (Fin k₁ → Ω × Bool) → Ω → ℝ := fun z w ↦
    f w - ∑ i : Fin (hV.dim + 1), hV.basis i w * hatC z i
  -- Step 1: Bound `E_y [ |C(x) - (T gHat(z))(x)| ] ≤ 3 q^3 / √k₂` for every fixed `z`.
  have hinner (z : Fin k₁ → Ω × Bool) :
      expectPMF (iidPMF k₂ (samplePair (M x) A))
        (fun y ↦ |approxHighDegreeVal hV.basis z y - noiseOp M (gHat z) x|) ≤
      3 * q ^ 3 / Real.sqrt k₂ := by
    let W : Ω × Bool → ℝ := fun p ↦
      signOfBool p.2 - ∑ i : Fin (hV.dim + 1), hV.basis i p.1 * hatC z i
    have hEW : expectPMF (samplePair (M x) A) W = noiseOp M (gHat z) x := by
      rw [expectPMF_samplePair]
      have hpt (w : Ω) : expectPMF (A w) (fun a ↦ W (w, a)) = gHat z w := by
        simp only [W, gHat, expectPMF_sub, expectPMF_const, testExpectation_eq_expectPMF, f]
      simp_rw [hpt]
      rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, expectPMF_eq_sum]
    have hhatC (i : Fin (hV.dim + 1)) : |hatC z i| ≤ q := by
      rw [abs_div, abs_of_pos (a := (k₁ : ℝ)) (Nat.cast_pos.mpr hk₁)]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk₁)]
      calc |∑ j : Fin k₁, hV.basis i (z j).1 * signOfBool (z j).2|
          ≤ ∑ j : Fin k₁, |hV.basis i (z j).1 * signOfBool (z j).2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k₁, q := sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_signOfBool, mul_one]; exact hb_bound i _
        _ = q * k₁ := by simp [mul_comm]
    have hW_bound (p : Ω × Bool) : |W p| ≤ 3 * q ^ 3 := by
      calc |W p|
          ≤ |signOfBool p.2| + |∑ i : Fin (hV.dim + 1), hV.basis i p.1 * hatC z i| :=
            abs_sub _ _
        _ ≤ 1 + ∑ i : Fin (hV.dim + 1), |hV.basis i p.1 * hatC z i| := by
            rw [abs_signOfBool]
            gcongr
            exact abs_sum_le_sum_abs _ _
        _ ≤ 1 + ∑ _i : Fin (hV.dim + 1), q * q := by
            gcongr with i _
            rw [abs_mul]
            exact mul_le_mul (hb_bound i _) (hhatC i) (abs_nonneg _) (by linarith)
        _ = 1 + ((hV.dim + 1 : ℕ) : ℝ) * q ^ 2 := by
            simp [nsmul_eq_mul, sq]
        _ ≤ 1 + (2 * q) * q ^ 2 := by nlinarith [sq_nonneg q]
        _ ≤ 3 * q ^ 3 := by nlinarith [sq_nonneg (q - 1), hq]
    have hCeq (y : Fin k₂ → Ω × Bool) :
        approxHighDegreeVal hV.basis z y = (∑ j : Fin k₂, W (y j)) / k₂ := rfl
    simp_rw [hCeq, ← hEW]
    exact expectPMF_abs_iidAvg_sub_le hk₂ (samplePair (M x) A) W (by positivity) hW_bound
  -- Step 2: Bound `E_z [ |gHat(z)(w) - fMinus(w)| ] ≤ 2 q^3 / √k₁` for every `w`.
  have hcoeff_err (i : Fin (hV.dim + 1)) :
      expectPMF (iidPMF k₁ (samplePair N A))
        (fun z ↦ |hatC z i - innerPMF N f (hV.basis i)|) ≤ q / Real.sqrt k₁ := by
    let U : Ω × Bool → ℝ := fun p ↦ hV.basis i p.1 * signOfBool p.2
    have hEU : expectPMF (samplePair N A) U = innerPMF N f (hV.basis i) := by
      rw [expectPMF_samplePair, innerPMF_eq_expectPMF]
      have hpt (w : Ω) : expectPMF (A w) (fun a ↦ U (w, a)) = f w * hV.basis i w := by
        simp only [U, expectPMF_const_mul, testExpectation_eq_expectPMF, f]
        ring
      simp_rw [hpt]
    have hU_bound (p : Ω × Bool) : |U p| ≤ q := by
      rw [abs_mul, abs_signOfBool, mul_one]
      exact hb_bound i p.1
    simpa only [hatC, ← hEU] using
      expectPMF_abs_iidAvg_sub_le hk₁ (samplePair N A) U (by linarith) hU_bound
  have houter (w : Ω) :
      expectPMF (iidPMF k₁ (samplePair N A)) (fun z ↦ |gHat z w - fMinus w|) ≤
        2 * q ^ 3 / Real.sqrt k₁ := by
    have hpt (z : Fin k₁ → Ω × Bool) :
        |gHat z w - fMinus w| ≤
          ∑ i : Fin (hV.dim + 1), q * |hatC z i - innerPMF N f (hV.basis i)| := by
      have hdiff : gHat z w - fMinus w =
          ∑ i : Fin (hV.dim + 1), hV.basis i w * (innerPMF N f (hV.basis i) - hatC z i) := by
        simp only [gHat, fMinus, projOntoBasis_eq_sum]
        rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hdiff]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hb_bound i w) (abs_nonneg _)
    calc expectPMF (iidPMF k₁ (samplePair N A)) (fun z ↦ |gHat z w - fMinus w|)
        ≤ expectPMF (iidPMF k₁ (samplePair N A))
            (fun z ↦ ∑ i : Fin (hV.dim + 1), q * |hatC z i - innerPMF N f (hV.basis i)|) :=
          expectPMF_mono _ hpt
      _ = ∑ i : Fin (hV.dim + 1),
            q * expectPMF (iidPMF k₁ (samplePair N A))
              (fun z ↦ |hatC z i - innerPMF N f (hV.basis i)|) := by
          rw [expectPMF_sum]
          exact sum_congr rfl fun i _ ↦ expectPMF_const_mul _ _ _
      _ ≤ ∑ _i : Fin (hV.dim + 1), q * (q / Real.sqrt k₁) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoeff_err i) (by linarith)
      _ = ((hV.dim + 1 : ℕ) : ℝ) * (q ^ 2 / Real.sqrt k₁) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', sq]
      _ ≤ (2 * q) * (q ^ 2 / Real.sqrt k₁) :=
          mul_le_mul_of_nonneg_right hℓ (by positivity)
      _ = 2 * q ^ 3 / Real.sqrt k₁ := by ring
  -- Step 3: Combine via triangle inequality.
  have hTdiff (z : Fin k₁ → Ω × Bool) :
      |noiseOp M (gHat z) x - noiseOp M fMinus x| ≤
        expectPMF (M x) (fun w ↦ |gHat z w - fMinus w|) := by
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, MarkovChain.stepOp_apply]
    have hsub : (∑ w, ((M x) w).toReal * gHat z w) - (∑ w, ((M x) w).toReal * fMinus w) =
        expectPMF (M x) (fun w ↦ gHat z w - fMinus w) := by
      rw [expectPMF_sub]; rfl
    rw [hsub]
    exact abs_expectPMF_le (M x) _
  rw [reductionSamplePMF, expectPMF_bind]
  have hstep (z : Fin k₁ → Ω × Bool) :
      expectPMF ((iidPMF k₂ (samplePair (M x) A)).map (z, ·))
        (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) ≤
      3 * q ^ 3 / Real.sqrt k₂ + expectPMF (M x) (fun w ↦ |gHat z w - fMinus w|) := by
    rw [expectPMF_map]
    have htri (y : Fin k₂ → Ω × Bool) :
        |approxHighDegreeVal hV.basis z y - noiseOp M fMinus x| ≤
          |approxHighDegreeVal hV.basis z y - noiseOp M (gHat z) x| +
          |noiseOp M (gHat z) x - noiseOp M fMinus x| := abs_sub_le _ _ _
    calc expectPMF (iidPMF k₂ (samplePair (M x) A))
          (fun y ↦ |approxHighDegreeVal hV.basis z y - noiseOp M fMinus x|)
        ≤ expectPMF (iidPMF k₂ (samplePair (M x) A))
            (fun y ↦ |approxHighDegreeVal hV.basis z y - noiseOp M (gHat z) x| +
              |noiseOp M (gHat z) x - noiseOp M fMinus x|) := expectPMF_mono _ htri
      _ = expectPMF (iidPMF k₂ (samplePair (M x) A))
            (fun y ↦ |approxHighDegreeVal hV.basis z y - noiseOp M (gHat z) x|) +
          |noiseOp M (gHat z) x - noiseOp M fMinus x| := by
          rw [expectPMF_add, expectPMF_const]
      _ ≤ 3 * q ^ 3 / Real.sqrt k₂ + expectPMF (M x) (fun w ↦ |gHat z w - fMinus w|) :=
          add_le_add (hinner z) (hTdiff z)
  calc expectPMF (iidPMF k₁ (samplePair N A))
        (fun z ↦ expectPMF ((iidPMF k₂ (samplePair (M x) A)).map (z, ·))
          (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|))
      ≤ expectPMF (iidPMF k₁ (samplePair N A))
          (fun z ↦ 3 * q ^ 3 / Real.sqrt k₂ +
            expectPMF (M x) (fun w ↦ |gHat z w - fMinus w|)) := expectPMF_mono _ hstep
    _ = 3 * q ^ 3 / Real.sqrt k₂ +
          expectPMF (M x) (fun w ↦ expectPMF (iidPMF k₁ (samplePair N A))
            (fun z ↦ |gHat z w - fMinus w|)) := by
        rw [expectPMF_add, expectPMF_const]
        congr 1
        simp only [expectPMF_eq_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun w _ ↦ ?_
        refine sum_congr rfl fun z _ ↦ ?_
        ring
    _ ≤ 3 * q ^ 3 / Real.sqrt k₂ + 2 * q ^ 3 / Real.sqrt k₁ := by
        gcongr
        exact expectPMF_le_of_le (M x) houter
    _ = 2 * q ^ 3 / Real.sqrt k₁ + 3 * q ^ 3 / Real.sqrt k₂ := add_comm _ _

/-- **Empirical approximation of $T f_-$** (`claim:approx-high-degree-part`, `t2.tex:56-65`,
`a2.tex`): setting $k = \lceil 36 q^6 / \varepsilon^2 \rceil + 1$ gives
$\mathbb{E}_C[|C(x) - T f_-(x)|] \le \varepsilon$ for every $x \in \Omega$. -/
theorem claim_approx_high_degree_part {M : MarkovChain Ω} {N : PMF Ω}
    {V : Submodule ℝ (Ω → ℝ)} {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (hV : TractableBasis N V q) (A : Ω → PMF Bool) (x : Ω) :
    let k := Nat.ceil (36 * q ^ 6 / ε ^ 2) + 1
    let f := testExpectation A
    let fMinus := fun y ↦ f y - projOntoBasis N hV.basis f y
    expectPMF (reductionSamplePMF M N A k k x)
      (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) ≤ ε := by
  intro k f fMinus
  have hk : 0 < k := Nat.succ_pos _
  have h1 := approxHighDegree_l1_error (M := M) hq hV A hk hk x
  refine h1.trans ?_
  have hge : 36 * q ^ 6 / ε ^ 2 ≤ (k : ℝ) := by
    have hceil : 36 * q ^ 6 / ε ^ 2 ≤ (Nat.ceil (36 * q ^ 6 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (36 * q ^ 6 / ε ^ 2) : ℝ) ≤ (k : ℝ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
    exact hceil.trans this
  have hsqrt : 6 * q ^ 3 / ε ≤ Real.sqrt k := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * q ^ 3 / ε)]
    refine Real.sqrt_le_sqrt ?_
    have : (6 * q ^ 3 / ε) ^ 2 = 36 * q ^ 6 / ε ^ 2 := by ring
    rwa [this]
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hinv : q ^ 3 / Real.sqrt k ≤ ε / 6 := by
    rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 6)]
    have hmul := (div_le_iff₀ hε).mp hsqrt
    linarith
  have : 2 * q ^ 3 / Real.sqrt k + 3 * q ^ 3 / Real.sqrt k = 5 * (q ^ 3 / Real.sqrt k) := by ring
  rw [this]
  linarith

end ApproxHighDegree

/-! ### General Hardness Amplification Theorem (`thm:general-1`) -/

section GeneralAmplification

variable {Ω : Type*} [Fintype Ω]

/-- Core advantage bound for `reductionTest` (`t2.tex:67-121`), yielding the explicit margin
$\mathrm{Adv}^{(P, N)}(B) \ge \frac{8}{5}\gamma \ge \gamma$ under the sharp spectral
condition $\lambda_{|\cdot| > \varepsilon}(T) \subseteq V$. -/
theorem reductionTest_advantage_ge {P N P' : PMF Ω} {M : MarkovChain Ω}
    (hrev : M.IsReversible N) (hN : ∀ x, N x ≠ 0)
    {q ε γ : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {V : Submodule ℝ (Ω → ℝ)} (hV : TractableBasis N V q)
    (hspec : eigenspaceAbsGt M ε ≤ V)
    (hanti : ∀ g : Ω → ℝ,
      ε / q * l2NormPMF (markovPushforward M P) g ≤ l2NormPMF P (noiseOp M g) →
      IsAnticoncentrated P (noiseOp M g) γ (1 / 10))
    (hsupp : P'.support ⊆ P.support)
    (A : Ω → PMF Bool)
    (hA : Real.sqrt (varPMF N (projOntoBasis N hV.basis (testExpectation A))) *
        familyAdv (markovPushforward M P') N (V : Set (Ω → ℝ)) +
        (400 * γ⁻¹ * ε) * relDensityLInf P' P ≤
      algAdv (markovPushforward M P') N A)
    {k₁ k₂ : ℕ}
    (hC : ∀ x : Ω, expectPMF (reductionSamplePMF M N A k₁ k₂ x)
      (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 -
        noiseOp M (fun y ↦ testExpectation A y -
          projOntoBasis N hV.basis (testExpectation A) y) x|) ≤ ε) :
    8 / 5 * γ ≤
      algAdv P N (reductionTest M N hV.basis A k₁ k₂ (400 * γ⁻¹ * ε / 20)) := by
  classical
  set δ := 400 * γ⁻¹ * ε
  have hδpos : 0 < δ := by positivity
  have hδge : 400 * ε ≤ δ := by
    have h1 : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
    have : 400 * 1 * ε ≤ 400 * γ⁻¹ * ε := by nlinarith
    linarith
  set Pstar := markovPushforward M P'
  set f := testExpectation A
  set fPlus := projOntoBasis N hV.basis f
  set fMinus : Ω → ℝ := fun y ↦ f y - fPlus y
  set B := reductionTest M N hV.basis A k₁ k₂ (δ / 20)
  -- Step 1: Bound `Pr_{x ∼ N}[B(x) = true] ≤ γ / 10`.
  have hNull : ((N.bind B) true).toReal ≤ γ / 10 := by
    have hprob (x : Ω) : (B x true).toReal =
        ((reductionSamplePMF M N A k₁ k₂ x).toOuterMeasure
          {zy | δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2|}).toReal := by
      rw [← expectPMF_indicator_one]
      have hB : (B x true).toReal = expectPMF (B x) (fun b ↦ if b then (1 : ℝ) else 0) := by
        rw [expectPMF_eq_sum, Fintype.sum_bool]
        simp
      rw [hB]
      dsimp only [B]
      rw [reductionTest, expectPMF_map]
      refine sum_congr rfl fun zy _ ↦ ?_
      congr 1
      by_cases h : δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2| <;> simp [h]
    have hmarkov (x : Ω) : (B x true).toReal ≤
        expectPMF (reductionSamplePMF M N A k₁ k₂ x)
          (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2|) / (δ / 20) := by
      rw [hprob x]
      exact markov_pmf _ (fun _ ↦ abs_nonneg _) (by positivity)
    have hEC (x : Ω) :
        expectPMF (reductionSamplePMF M N A k₁ k₂ x)
          (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2|) ≤
        |noiseOp M fMinus x| + ε := by
      have htri (zy : (Fin k₁ → Ω × Bool) × (Fin k₂ → Ω × Bool)) :
          |approxHighDegreeVal hV.basis zy.1 zy.2| ≤
            |noiseOp M fMinus x| +
              |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x| := by
        have := abs_add_le (noiseOp M fMinus x)
          (approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x)
        simpa using this
      calc expectPMF (reductionSamplePMF M N A k₁ k₂ x)
            (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2|)
          ≤ expectPMF (reductionSamplePMF M N A k₁ k₂ x)
              (fun zy ↦ |noiseOp M fMinus x| +
                |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) :=
            expectPMF_mono _ htri
        _ = |noiseOp M fMinus x| +
              expectPMF (reductionSamplePMF M N A k₁ k₂ x)
                (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) := by
            rw [expectPMF_add, expectPMF_const]
        _ ≤ |noiseOp M fMinus x| + ε := by gcongr; exact hC x
    have horth : ∀ v ∈ V, innerPMF N fMinus v = 0 := by
      intro v hv
      rw [← hV.span_eq] at hv
      induction hv using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        rw [innerPMF_sub_projOntoBasis_eq_zero hV.orthonormal f i]
      | zero => simp [innerPMF_eq_expectPMF]
      | add g₁ g₂ _ _ hg₁ hg₂ =>
        have hadd : innerPMF N fMinus (g₁ + g₂) = innerPMF N fMinus g₁ + innerPMF N fMinus g₂ :=
          innerPMF_add_right N fMinus g₁ g₂
        linarith
      | smul c g _ hg =>
        have : innerPMF N fMinus (c • g) = c * innerPMF N fMinus g :=
          innerPMF_const_mul_right N c fMinus g
        rw [this, hg, mul_zero]
    have hTf_l2 : l2NormPMF N (noiseOp M fMinus) ≤ ε := by
      have hcontr := l2NormPMF_noiseOp_le_of_orthogonal_eigenspaceAbsGt hrev hN hε0.le hspec horth
      have hf_l2 : l2NormPMF N fMinus ≤ 1 := by
        refine (l2NormPMF_sub_projOntoBasis_le hV.orthonormal f).trans ?_
        refine (l2NormPMF_le_lInfNorm N f).trans ?_
        exact (lInfNorm_le_iff zero_le_one).mpr (abs_testExpectation_le_one A)
      exact hcontr.trans (mul_le_of_le_one_right hε0.le hf_l2)
    have hTf_l1 : l1NormPMF N (noiseOp M fMinus) ≤ ε :=
      (l1NormPMF_le_l2NormPMF N _).trans hTf_l2
    have hbind : ((N.bind B) true).toReal = expectPMF N (fun x ↦ (B x true).toReal) := by
      rw [Cslib.Probability.PMF.bind_apply_toReal, expectPMF_eq_sum]
    rw [hbind]
    calc expectPMF N (fun x ↦ (B x true).toReal)
        ≤ expectPMF N (fun x ↦ (|noiseOp M fMinus x| + ε) / (δ / 20)) :=
          expectPMF_mono N fun x ↦ (hmarkov x).trans
            (div_le_div_of_nonneg_right (hEC x) (by positivity))
      _ = (l1NormPMF N (noiseOp M fMinus) + ε) / (δ / 20) := by
          simp_rw [div_eq_mul_inv]
          rw [expectPMF_mul_const, expectPMF_add, expectPMF_const, l1NormPMF_eq_expectPMF]
      _ ≤ (ε + ε) / (δ / 20) := by gcongr
      _ = γ / 10 := by
          simp only [δ]
          field_simp [hε0.ne', hγ0.ne']
          ring
  -- Step 2: Lower bound `‖T fMinus‖_{2, P} ≥ δ`.
  have hTf_ge_δ : δ ≤ l2NormPMF P (noiseOp M fMinus) := by
    have hdens1 : 1 ≤ relDensityLInf P' P := one_le_relDensityLInf hsupp
    have hdens_pos : 0 < relDensityLInf P' P := by linarith
    have hlinf_l1 : l1NormPMF P' (noiseOp M fMinus) ≤
        relDensityLInf P' P * l1NormPMF P (noiseOp M fMinus) :=
      expectPMF_le_relDensityLInf_mul hsupp fun _ ↦ abs_nonneg _
    have hE_abs : |expectPMF Pstar fMinus| ≤ l1NormPMF P' (noiseOp M fMinus) := by
      rw [expectPMF_markovPushforward]
      exact abs_expectPMF_le P' _
    have hE_ge : δ * relDensityLInf P' P ≤ |expectPMF Pstar fMinus| := by
      have hfPlus_mem : fPlus ∈ V := by
        rw [← hV.span_eq]; exact projOntoBasis_mem_span N hV.basis f
      have h1_mem : (fun _ : Ω ↦ (1 : ℝ)) ∈ V := by
        rw [← hV.span_eq, ← hV.basis_zero]
        exact Submodule.subset_span ⟨0, rfl⟩
      have hconst_mem : (fun _ : Ω ↦ expectPMF N fPlus) ∈ V := by
        have : (fun _ : Ω ↦ expectPMF N fPlus) = expectPMF N fPlus • (fun _ ↦ (1 : ℝ)) := by
          funext _; simp
        rw [this]
        exact Submodule.smul_mem _ _ h1_mem
      let gPos : Ω → ℝ := fun x ↦ fPlus x - expectPMF N fPlus
      let gNeg : Ω → ℝ := fun x ↦ expectPMF N fPlus - fPlus x
      have hgPos_mem : gPos ∈ V := Submodule.sub_mem _ hfPlus_mem hconst_mem
      have hgNeg_mem : gNeg ∈ V := Submodule.sub_mem _ hconst_mem hfPlus_mem
      have hgPos_norm : l2NormPMF N gPos = Real.sqrt (varPMF N fPlus) := rfl
      have hgNeg_norm : l2NormPMF N gNeg = Real.sqrt (varPMF N fPlus) := by
        rw [l2NormPMF_eq_sqrt, varPMF_eq_expectPMF]
        congr 1
        refine sum_congr rfl fun x _ ↦ ?_
        congr 1
        dsimp only [gNeg]; ring
      have hbound_pos : expectPMF Pstar fPlus - expectPMF N fPlus ≤
          familyAdv Pstar N (V : Set (Ω → ℝ)) * Real.sqrt (varPMF N fPlus) := by
        have h := expectPMF_sub_le_familyAdv_mul (P := Pstar) hV hgPos_mem
        rw [hgPos_norm] at h
        have hL : expectPMF Pstar gPos - expectPMF N gPos =
            expectPMF Pstar fPlus - expectPMF N fPlus := by
          simp [gPos, expectPMF_sub]
        rwa [hL] at h
      have hbound_neg : expectPMF N fPlus - expectPMF Pstar fPlus ≤
          familyAdv Pstar N (V : Set (Ω → ℝ)) * Real.sqrt (varPMF N fPlus) := by
        have h := expectPMF_sub_le_familyAdv_mul (P := Pstar) hV hgNeg_mem
        rw [hgNeg_norm] at h
        have hL : expectPMF Pstar gNeg - expectPMF N gNeg =
            expectPMF N fPlus - expectPMF Pstar fPlus := by
          simp [gNeg, expectPMF_sub]
        rwa [hL] at h
      have hNfMinus : expectPMF N fMinus = 0 := by
        have h0 := innerPMF_sub_projOntoBasis_eq_zero hV.orthonormal f 0
        simpa [innerPMF_eq_expectPMF, hV.basis_zero, fMinus, fPlus] using h0
      have hNf : expectPMF N f = expectPMF N fPlus := by
        have : expectPMF N f - expectPMF N fPlus = expectPMF N fMinus :=
          (expectPMF_sub N f fPlus).symm
        linarith
      have hPstar_split : expectPMF Pstar fMinus = expectPMF Pstar f - expectPMF Pstar fPlus :=
        expectPMF_sub Pstar f fPlus
      rw [algAdv_eq_abs] at hA
      rcases le_total (expectPMF N f) (expectPMF Pstar f) with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hA
        have hpos : δ * relDensityLInf P' P ≤ expectPMF Pstar fMinus := by
          linarith
        exact hpos.trans (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hA
        have hneg : δ * relDensityLInf P' P ≤ -expectPMF Pstar fMinus := by
          linarith
        exact hneg.trans (neg_le_abs _)
    have hl1_ge : δ ≤ l1NormPMF P (noiseOp M fMinus) := by
      have : δ * relDensityLInf P' P ≤ relDensityLInf P' P * l1NormPMF P (noiseOp M fMinus) :=
        hE_ge.trans (hE_abs.trans hlinf_l1)
      nlinarith
    exact hl1_ge.trans (l1NormPMF_le_l2NormPMF P _)
  -- Step 3: Verify anticoncentration hypothesis and lower bound `Pr_{x ∼ P}[B(x) = true] ≥ 9γ/10`.
  have hPlanted : 9 / 10 * γ ≤ ((P.bind B) true).toReal := by
    have hfMinus_l2_MP : l2NormPMF (markovPushforward M P) fMinus ≤ 2 * q := by
      have hsub : fMinus = fun y ↦ f y + (-fPlus y) := funext fun y ↦ sub_eq_add_neg _ _
      have htri : l2NormPMF (markovPushforward M P) fMinus ≤
          l2NormPMF (markovPushforward M P) f + l2NormPMF (markovPushforward M P) fPlus := by
        have hneg : l2NormPMF (markovPushforward M P) (fun y ↦ -fPlus y) =
            l2NormPMF (markovPushforward M P) fPlus := by
          simp only [l2NormPMF_eq_sqrt, neg_sq]
        rw [hsub, ← hneg]
        exact l2NormPMF_add_le _ _ _
      have hf_inf : l2NormPMF (markovPushforward M P) f ≤ 1 :=
        (l2NormPMF_le_lInfNorm _ f).trans
          ((lInfNorm_le_iff zero_le_one).mpr (abs_testExpectation_le_one A))
      have hfPlus_mem : fPlus ∈ V := by
        rw [← hV.span_eq]; exact projOntoBasis_mem_span N hV.basis f
      have hfPlus_inf : l2NormPMF (markovPushforward M P) fPlus ≤ q := by
        refine (l2NormPMF_le_lInfNorm _ fPlus).trans ((hV.smooth fPlus hfPlus_mem).trans ?_)
        have hfPlus_l2 : l2NormPMF N fPlus ≤ 1 := by
          refine (l2NormPMF_projOntoBasis_le hV.orthonormal f).trans ?_
          exact (l2NormPMF_le_lInfNorm N f).trans
            ((lInfNorm_le_iff zero_le_one).mpr (abs_testExpectation_le_one A))
        exact mul_le_of_le_one_right (by linarith) hfPlus_l2
      linarith
    have hcond : ε / q * l2NormPMF (markovPushforward M P) fMinus ≤
        l2NormPMF P (noiseOp M fMinus) := by
      have h1 : ε / q * l2NormPMF (markovPushforward M P) fMinus ≤ ε / q * (2 * q) :=
        mul_le_mul_of_nonneg_left hfMinus_l2_MP (by positivity)
      have h2 : ε / q * (2 * q) = 2 * ε := by field_simp [(by linarith : (0 : ℝ) < q).ne']
      linarith
    have hAC := hanti fMinus hcond
    rw [isAnticoncentrated_iff] at hAC
    have hsub_ev : {x | (1 / 10 : ℝ) * l2NormPMF P (noiseOp M fMinus) ≤ |noiseOp M fMinus x|} ⊆
        {x | δ / 10 ≤ |noiseOp M fMinus x|} := fun x hx ↦ by
      change δ / 10 ≤ |noiseOp M fMinus x|
      change (1 / 10 : ℝ) * l2NormPMF P (noiseOp M fMinus) ≤ |noiseOp M fMinus x| at hx
      linarith
    have hbig : γ ≤ (P.toOuterMeasure {x | δ / 10 ≤ |noiseOp M fMinus x|}).toReal :=
      hAC.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub_ev)
    -- Pointwise lower bound on `(B x true).toReal` using Markov on `|C(x) - T fMinus(x)|`.
    have hpt (x : Ω) :
        (if δ / 10 ≤ |noiseOp M fMinus x| then (1 : ℝ) else 0) -
          expectPMF (reductionSamplePMF M N A k₁ k₂ x)
            (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) / (δ / 20) ≤
        (B x true).toReal := by
      by_cases hx : δ / 10 ≤ |noiseOp M fMinus x|
      · simp only [hx, ↓reduceIte]
        have hprob : (B x true).toReal =
            ((reductionSamplePMF M N A k₁ k₂ x).toOuterMeasure
              {zy | δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2|}).toReal := by
          rw [← expectPMF_indicator_one]
          have hB : (B x true).toReal = expectPMF (B x) (fun b ↦ if b then (1 : ℝ) else 0) := by
            rw [expectPMF_eq_sum, Fintype.sum_bool]; simp
          rw [hB]
          dsimp only [B]
          rw [reductionTest, expectPMF_map]
          refine sum_congr rfl fun zy _ ↦ ?_
          congr 1
          by_cases h : δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2| <;> simp [h]
        have hbad_le := markov_pmf (reductionSamplePMF M N A k₁ k₂ x)
          (f := fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|)
          (fun _ ↦ abs_nonneg _) (by positivity : 0 < δ / 20)
        have hcomp : (1 : ℝ) -
            ((reductionSamplePMF M N A k₁ k₂ x).toOuterMeasure
              {zy | δ / 20 ≤
                |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|}).toReal ≤
            (B x true).toReal := by
          rw [hprob, ← expectPMF_indicator_one, ← expectPMF_indicator_one]
          have h1 : (1 : ℝ) = expectPMF (reductionSamplePMF M N A k₁ k₂ x) (fun _ ↦ 1) := by simp
          rw [h1, ← expectPMF_sub]
          refine expectPMF_mono _ fun zy ↦ ?_
          by_cases hok : δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2|
          · by_cases hbad : δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|
            · simp [hok, hbad]
            · simp [hok, hbad]
          · have hbad : δ / 20 ≤ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x| := by
              have htri := abs_sub_abs_le_abs_sub (noiseOp M fMinus x)
                (approxHighDegreeVal hV.basis zy.1 zy.2)
              rw [abs_sub_comm] at htri
              linarith
            simp [hok, hbad]
        linarith
      · simp only [hx, ↓reduceIte]
        have hnn1 : 0 ≤ (B x true).toReal := ENNReal.toReal_nonneg
        have hnn2 : 0 ≤ expectPMF (reductionSamplePMF M N A k₁ k₂ x)
            (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) / (δ / 20) :=
          div_nonneg (expectPMF_nonneg _ fun _ ↦ abs_nonneg _) (by positivity)
        linarith
    have hbind : ((P.bind B) true).toReal = expectPMF P (fun x ↦ (B x true).toReal) := by
      rw [Cslib.Probability.PMF.bind_apply_toReal, expectPMF_eq_sum]
    rw [hbind]
    have havg := expectPMF_mono P hpt
    have hind : expectPMF P (fun x ↦ if δ / 10 ≤ |noiseOp M fMinus x| then (1 : ℝ) else 0) =
        (P.toOuterMeasure {x | δ / 10 ≤ |noiseOp M fMinus x|}).toReal :=
      expectPMF_indicator_one P {x | δ / 10 ≤ |noiseOp M fMinus x|}
    rw [expectPMF_sub, hind] at havg
    have herr : expectPMF P (fun x ↦
        expectPMF (reductionSamplePMF M N A k₁ k₂ x)
          (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) / (δ / 20)) ≤
        γ / 10 := by
      refine expectPMF_le_of_le P fun x ↦ ?_
      have h1 : expectPMF (reductionSamplePMF M N A k₁ k₂ x)
          (fun zy ↦ |approxHighDegreeVal hV.basis zy.1 zy.2 - noiseOp M fMinus x|) / (δ / 20) ≤
          ε / (δ / 20) := div_le_div_of_nonneg_right (hC x) (by positivity)
      have h2 : ε / (δ / 20) = γ / 20 := by
        simp only [δ]; field_simp [hε0.ne', hγ0.ne']; ring
      linarith
    linarith
  -- Step 4: Combine both bounds into `algAdv P N B ≥ 8 / 5 * γ`.
  rw [algAdv_eq_two_mul_abs_sub]
  have hdiff : 4 / 5 * γ ≤ ((P.bind B) true).toReal - ((N.bind B) true).toReal := by linarith
  have habs : 4 / 5 * γ ≤ |((P.bind B) true).toReal - ((N.bind B) true).toReal| :=
    hdiff.trans (le_abs_self _)
  linarith

/-- **General Hardness Amplification Theorem** (`thm:general-1`, `t2.tex:33-47`, repaired with
$\lambda_{|\cdot| > \varepsilon}(T) \subseteq V$): under sampleability, $q$-tractability of $V$,
spectral containment $\lambda_{|\cdot| > \varepsilon}(T) \subseteq V$, and anticoncentration of
noise-resistant functions, any test $A$ beating the $V$-advantage by $\delta \|dP'/dP\|_\infty$
(where $\delta = 400 \gamma^{-1} \varepsilon$) yields an explicit randomized test $B$ achieving
$\mathrm{Adv}^{(P, N)}(B) \ge \gamma$ using $k = \lceil 36 q^6 / \varepsilon^2 \rceil + 1$
samples per call. -/
theorem general_1_amplification {P N P' : PMF Ω} {M : MarkovChain Ω}
    (hrev : M.IsReversible N) (hN : ∀ x, N x ≠ 0)
    {q ε γ : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {V : Submodule ℝ (Ω → ℝ)} (hV : TractableBasis N V q)
    (hspec : eigenspaceAbsGt M ε ≤ V)
    (hanti : ∀ g : Ω → ℝ,
      ε / q * l2NormPMF (markovPushforward M P) g ≤ l2NormPMF P (noiseOp M g) →
      IsAnticoncentrated P (noiseOp M g) γ (1 / 10))
    (hsupp : P'.support ⊆ P.support)
    (A : Ω → PMF Bool)
    (hA : Real.sqrt (varPMF N (projOntoBasis N hV.basis (testExpectation A))) *
        familyAdv (markovPushforward M P') N (V : Set (Ω → ℝ)) +
        (400 * γ⁻¹ * ε) * relDensityLInf P' P ≤
      algAdv (markovPushforward M P') N A) :
    let k := Nat.ceil (36 * q ^ 6 / ε ^ 2) + 1
    γ ≤ algAdv P N (reductionTest M N hV.basis A k k (400 * γ⁻¹ * ε / 20)) := by
  intro k
  have h := reductionTest_advantage_ge hrev hN hq hε0 hγ0 hγ1 hV hspec hanti hsupp A hA
    (k₁ := k) (k₂ := k) (claim_approx_high_degree_part hq hε0 hV A)
  linarith

/-- Specialization of `thm:general-1` (`t2.tex:33-47`) to positive semidefinite reversible Markov
chains, where the literal condition $\lambda_{> \varepsilon}(T) \subseteq V$ suffices. -/
theorem general_1_amplification_of_psd {P N P' : PMF Ω} {M : MarkovChain Ω}
    (hrev : M.IsReversible N) (hN : ∀ x, N x ≠ 0)
    (hpsd : ∀ f : Ω → ℝ, 0 ≤ innerPMF N f (noiseOp M f))
    {q ε γ : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {V : Submodule ℝ (Ω → ℝ)} (hV : TractableBasis N V q)
    (hspec : eigenspaceGt M ε ≤ V)
    (hanti : ∀ g : Ω → ℝ,
      ε / q * l2NormPMF (markovPushforward M P) g ≤ l2NormPMF P (noiseOp M g) →
      IsAnticoncentrated P (noiseOp M g) γ (1 / 10))
    (hsupp : P'.support ⊆ P.support)
    (A : Ω → PMF Bool)
    (hA : Real.sqrt (varPMF N (projOntoBasis N hV.basis (testExpectation A))) *
        familyAdv (markovPushforward M P') N (V : Set (Ω → ℝ)) +
        (400 * γ⁻¹ * ε) * relDensityLInf P' P ≤
      algAdv (markovPushforward M P') N A) :
    let k := Nat.ceil (36 * q ^ 6 / ε ^ 2) + 1
    γ ≤ algAdv P N (reductionTest M N hV.basis A k k (400 * γ⁻¹ * ε / 20)) := by
  rw [← eigenspaceAbsGt_eq_eigenspaceGt_of_psd hN hpsd ε] at hspec
  exact general_1_amplification hrev hN hq hε0 hγ0 hγ1 hV hspec hanti hsupp A hA

/-- **Counterexample to literal `thm:general-1` (`t2.tex:33-47`) with $\lambda_{> \varepsilon}(T)
\subseteq V$**: on $\Omega = \mathrm{Bool}$ with $P = N = \mathrm{Unif}(\mathrm{Bool})$,
swap chain $M(b) = \delta_{\neg b}$ (eigenvalues $+1, -1$), $P' = \delta_{\mathrm{false}}$,
$P^* = \delta_{\mathrm{true}}$, $V = \mathrm{Span}\{\mathbf{1}\}$, $q = 1$, $\varepsilon = 10^{-4}$,
$\gamma = 1/10$, and $A(b) = \delta_b$, every literal hypothesis of `thm:general-1` holds,
yet $\mathrm{Adv}^{(P, N)}(B) = 0 < \gamma$ for every test $B$. -/
theorem general_1_counterexample_negative_eigenvalue :
    ∃ (P N P' : PMF Bool) (M : MarkovChain Bool) (V : Submodule ℝ (Bool → ℝ))
      (q ε γ : ℝ) (hV : TractableBasis N V q) (A : Bool → PMF Bool),
      M.IsReversible N ∧
      (∀ x, N x ≠ 0) ∧
      1 ≤ q ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      eigenspaceGt M ε ≤ V ∧
      (∀ g : Bool → ℝ,
        ε / q * l2NormPMF (markovPushforward M P) g ≤ l2NormPMF P (noiseOp M g) →
        IsAnticoncentrated P (noiseOp M g) γ (1 / 10)) ∧
      P'.support ⊆ P.support ∧
      Real.sqrt (varPMF N (projOntoBasis N hV.basis (testExpectation A))) *
          familyAdv (markovPushforward M P') N (V : Set (Bool → ℝ)) +
          (400 * γ⁻¹ * ε) * relDensityLInf P' P ≤
        algAdv (markovPushforward M P') N A ∧
      ∀ B : Bool → PMF Bool, algAdv P N B < γ := by
  let N : PMF Bool := PMF.uniformOfFintype Bool
  let P : PMF Bool := N
  let P' : PMF Bool := PMF.pure false
  let M : MarkovChain Bool := ⟨fun b ↦ PMF.pure (!b)⟩
  let V : Submodule ℝ (Bool → ℝ) := Submodule.span ℝ {fun _ ↦ (1 : ℝ)}
  let b : Fin 1 → Bool → ℝ := fun _ _ ↦ 1
  have hb_orth : IsOrthonormalPMF N b := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
    simp [innerPMF_eq_expectPMF, b]
  have hspan : Submodule.span ℝ (Set.range b) = V := by
    congr 1; ext f; simp [b]
  let hV : TractableBasis N V 1 :=
    { dim := 0
      dim_le := by norm_num
      basis := b
      basis_zero := rfl
      orthonormal := hb_orth
      span_eq := hspan
      smooth := fun f hf ↦ by
        rw [Submodule.mem_span_singleton] at hf
        obtain ⟨c, rfl⟩ := hf
        have hinf : lInfNorm (c • fun _ : Bool ↦ (1 : ℝ)) = |c| := by
          refine le_antisymm ((lInfNorm_le_iff (abs_nonneg c)).mpr fun _ ↦ by simp) ?_
          simpa using abs_le_lInfNorm (c • fun _ : Bool ↦ (1 : ℝ)) true
        have hl2 : l2NormPMF N (c • fun _ : Bool ↦ (1 : ℝ)) = |c| := by
          rw [l2NormPMF_eq_sqrt]
          have : expectPMF N (fun x ↦ (c • (fun _ : Bool ↦ (1 : ℝ))) x ^ 2) = c ^ 2 := by
            simp [Pi.smul_apply, smul_eq_mul, mul_one]
          rw [this, Real.sqrt_sq_eq_abs]
        rw [hinf, hl2, one_mul] }
  let A : Bool → PMF Bool := fun x ↦ PMF.pure x
  refine ⟨P, N, P', M, V, 1, 1 / 10000, 1 / 10, hV, A, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : y = !x
    · subst h; simp [N, M]
    · have h' : x ≠ !y := fun heq ↦ h (by rw [heq]; simp)
      simp [N, M, PMF.pure_apply_of_ne _ _ h, PMF.pure_apply_of_ne _ _ h']
  · intro x; simp [N]
  · rw [eigenspaceGt_eq_span, Submodule.span_le]
    rintro f ⟨μ, hμ, hf⟩
    have hT (x : Bool) : noiseOp M f x = f (!x) := by
      rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
      exact expectPMF_pure (!x) f
    have h0 : f true = μ * f false := by simpa [hT] using congrFun hf false
    have h1 : f false = μ * f true := by simpa [hT] using congrFun hf true
    have hconst : f true = f false := by
      by_cases hft : f true = 0
      · rw [hft, mul_zero] at h1; linarith
      · have hsq : μ ^ 2 = 1 := by
          have hmul : μ ^ 2 * f true = 1 * f true := by linear_combination -h0 - μ * h1
          exact mul_right_cancel₀ hft hmul
        have hμ1 : μ = 1 := by nlinarith
        rw [hμ1, one_mul] at h0
        exact h0
    change f ∈ Submodule.span ℝ {fun _ : Bool ↦ (1 : ℝ)}
    rw [Submodule.mem_span_singleton]
    refine ⟨f false, funext fun x ↦ ?_⟩
    cases x <;> simp [hconst]
  · intro g _
    rw [isAnticoncentrated_iff]
    set h := noiseOp M g
    have hmax : l2NormPMF N h ≤ max |h false| |h true| := by
      rw [l2NormPMF_eq_sqrt]
      refine Real.sqrt_le_iff.mpr ⟨le_trans (abs_nonneg _) (le_max_left _ _), ?_⟩
      refine expectPMF_le_of_le N fun x ↦ ?_
      rw [← sq_abs]
      cases x
      · exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      · exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have hex : ∃ x₀ : Bool, (1 / 10 : ℝ) * l2NormPMF N h ≤ |h x₀| := by
      rcases le_total |h false| |h true| with hle | hge
      · refine ⟨true, ?_⟩
        rw [max_eq_right hle] at hmax
        linarith [l2NormPMF_nonneg N h]
      · refine ⟨false, ?_⟩
        rw [max_eq_left hge] at hmax
        linarith [l2NormPMF_nonneg N h]
    obtain ⟨x₀, hx₀⟩ := hex
    have hsub : ({x₀} : Set Bool) ⊆ {x | (1 / 10 : ℝ) * l2NormPMF N h ≤ |h x|} := by
      intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hx₀
    have hsingle : (N.toOuterMeasure ({x₀} : Set Bool)).toReal = 1 / 2 := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simp [N]
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono N hsub
    linarith
  · intro x _; simp [P, N]
  · have hPstar : markovPushforward M P' = PMF.pure true := by
      ext b
      simp [markovPushforward_eq_bind, P', M, PMF.pure_bind]
    have hdens : relDensityLInf P' P ≤ 2 := by
      refine relDensityLInf_le_of_forall (by norm_num) fun x ↦ ?_
      cases x <;> simp [P', P, N]
    have hvar0 : varPMF N (projOntoBasis N hV.basis (testExpectation A)) = 0 := by
      have hconst : projOntoBasis N hV.basis (testExpectation A) =
          fun _ ↦ innerPMF N (testExpectation A) (hV.basis 0) := by
        funext x
        rw [projOntoBasis_eq_sum]
        change ∑ i : Fin 1, innerPMF N (testExpectation A) (b i) * b i x = _
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, b, mul_one]
        rfl
      rw [hconst, varPMF_eq_expectPMF, expectPMF_const]
      simp
    have hadv : algAdv (markovPushforward M P') N A = 1 := by
      rw [hPstar, algAdv_eq_abs]
      have hEA (x : Bool) : testExpectation A x = signOfBool x := by
        rw [testExpectation_eq_expectPMF]; exact expectPMF_pure x signOfBool
      have hfun : testExpectation A = signOfBool := funext hEA
      rw [hfun, expectPMF_pure, expectPMF_eq_sum, Fintype.sum_bool]
      simp only [N, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, signOfBool_eq_ite]
      norm_num
    rw [hvar0, Real.sqrt_zero, zero_mul, zero_add, hadv]
    nlinarith
  · intro B
    simp only [P, algAdv_eq_abs, sub_self, abs_zero]
    norm_num

end GeneralAmplification

end Papers.arxiv_2505_01990
