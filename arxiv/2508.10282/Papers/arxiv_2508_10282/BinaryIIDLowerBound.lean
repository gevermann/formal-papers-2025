module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Michael Gastpar, "The
   Conditional Regret-Capacity Theorem for Batch Universal Prediction", arXiv:2508.10282 (v1),
   https://arxiv.org/abs/2508.10282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_10282.BinaryIIDDefs
/-!
# Section IV (Part 2): Lower Bound on the Batch Regret for Binary IID Sources (Theorem 2)
This module formalizes Section IV (lines 188–237) of Marco Bondaschi and Michael Gastpar, *"The
Conditional Regret-Capacity Theorem for Batch Universal Prediction"* (`arXiv:2508.10282v1`):
stepwise chain-rule decomposition of $R(\hat{p}_w, \theta)$, cubic KL lower bound, binomial central
moments, pointwise lower bound Eq. (33), integral bounds Eqs. (29)–(31) and (34)–(43), **Theorem 2**
on $\Theta = [0, 1]$ over all conditional predictors (non-asymptotic and asymptotic
$\ell = \Theta(n^\gamma)$ forms), and its direct corollary for the conditional add-$\beta$
predictor $\hat{p}_\beta$.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set intervalIntegral Asymptotics
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2508_10282
/-! ### Binary KL divergence and cubic Taylor lower bound -/
/-- **Cubic Taylor upper bound**: $\log(1 + u) \le u - u^2/2 + u^3/3$ for $u > -1$. -/
theorem log_one_add_le_cubic {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  let g' : ℝ → ℝ := fun t ↦ t ^ 3 / (1 + t)
  have hpos : ∀ t ∈ Set.uIcc 0 u, 0 < 1 + t := fun t ht ↦ by
    have hmin : -1 < min 0 u := lt_min (by norm_num) hu; linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc 0 u, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < 1 + t := hpos t ht
    have hd1 := hasDerivAt_id' t; have hd2 := (hasDerivAt_pow 2 t).div_const 2
    have hd3 := (hasDerivAt_pow 3 t).div_const 3
    have hd4 := ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht_pos.ne'
    convert ((hd1.sub hd2).add hd3).sub hd4 using 1; dsimp [g']; field_simp [ht_pos.ne']; ring
  have hcont : ContinuousOn g' (Set.uIcc 0 u) :=
    (continuousOn_pow 3).div (continuousOn_const.add continuousOn_id) fun t ht ↦ (hpos t ht).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hg0 : g 0 = 0 := (by simp [g]); rw [hg0, sub_zero] at hftc; have hgu_nn : 0 ≤ g u := by
    rw [← hftc]; rcases le_total 0 u with h0u | hu0
    · refine intervalIntegral.integral_nonneg h0u fun t ht ↦ ?_
      have ht_u : t ∈ Set.uIcc 0 u := by rwa [Set.uIcc_of_le h0u]
      exact div_nonneg (pow_nonneg ht.1 3) (hpos t ht_u).le
    · rw [intervalIntegral.integral_symm u 0, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hu0 fun t ht ↦ ?_
      have ht_u : t ∈ Set.uIcc 0 u := by rwa [Set.uIcc_of_ge hu0]
      have ht3 : t ^ 3 ≤ 0 := by
        rw [show t ^ 3 = t * t ^ 2 by ring]
        exact mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg t)
      exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg ht3 (hpos t ht_u).le)
  dsimp [g] at hgu_nn; linarith
/-- Numerical lower bound $\log 2 \ge \frac{2}{3}$, from `log_one_add_le_cubic` at $u = -1/2$. -/
theorem two_div_three_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := log_one_add_le_cubic (u := -1 / 2) (by norm_num)
  have h1 : (1 : ℝ) + (-1 / 2) = 2⁻¹ := (by norm_num); rw [h1, Real.log_inv] at h; linarith
/-- **Third-order lower bound on binary Kullback–Leibler divergence** for $\theta, q \in (0, 1)$. -/
theorem binaryKLDiv_ge_quadratic_sub_cubic {θ q : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (q - θ) ^ 2 / (2 * θ * (1 - θ)) -
        (1 - 2 * θ) / (3 * θ ^ 2 * (1 - θ) ^ 2) * (q - θ) ^ 3 ≤ binaryKLDiv θ q := by
  have hθ0 : 0 < θ := hθ.1; have hθ1 : 0 < 1 - θ := sub_pos.2 hθ.2; let Δ : ℝ := q - θ
  have hu1_eq : 1 + Δ / θ = q / θ := by dsimp [Δ]; field_simp [hθ0.ne']; ring
  have hu0_eq : 1 + (-Δ / (1 - θ)) = (1 - q) / (1 - θ) := by dsimp [Δ]; field_simp [hθ1.ne']; ring
  have hu1 : -1 < Δ / θ := by
    have : 0 < 1 + Δ / θ := (by rw [hu1_eq]; exact div_pos hq.1 hθ0); linarith
  have hu0 : -1 < -Δ / (1 - θ) := by
    have : 0 < 1 + (-Δ / (1 - θ)) := (by rw [hu0_eq]; exact div_pos (sub_pos.2 hq.2) hθ1); linarith
  have hm1 := mul_le_mul_of_nonneg_left (log_one_add_le_cubic hu1) hθ0.le
  have hm0 := mul_le_mul_of_nonneg_left (log_one_add_le_cubic hu0) hθ1.le
  have hrev1 : Real.log (θ / q) = -Real.log (1 + Δ / θ) := by rw [hu1_eq, ← Real.log_inv, inv_div]
  have hrev0 : Real.log ((1 - θ) / (1 - q)) = -Real.log (1 + (-Δ / (1 - θ))) := by
    rw [hu0_eq, ← Real.log_inv, inv_div]
  rw [binaryKLDiv_def, hrev1, hrev0]; have halg :
      -(θ * (Δ / θ - (Δ / θ) ^ 2 / 2 + (Δ / θ) ^ 3 / 3)) -
        (1 - θ) * (-Δ / (1 - θ) - (-Δ / (1 - θ)) ^ 2 / 2 + (-Δ / (1 - θ)) ^ 3 / 3) =
      Δ ^ 2 / (2 * θ * (1 - θ)) - (1 - 2 * θ) / (3 * θ ^ 2 * (1 - θ) ^ 2) * Δ ^ 3 := by
    field_simp [hθ0.ne', hθ1.ne']; ring
  linarith
/-! ### Binomial expectation operator, Pascal recurrence, central moments, and convolution -/
/-- Expectation of $f : \mathbb{N} \to \mathbb{R}$ under $\mathrm{Binomial}(m, \theta)$. -/
def binomExpect (m : ℕ) (θ : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * θ ^ k * (1 - θ) ^ (m - k) * f k
@[simp] theorem binomExpect_zero (θ : ℝ) (f : ℕ → ℝ) : binomExpect 0 θ f = f 0 := by
  simp [binomExpect]
theorem sum_pow_onesCount_eq_binomExpect (m : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    (∑ z : Fin m → Bool, θ ^ onesCount z * (1 - θ) ^ zerosCount z * f (onesCount z)) =
      binomExpect m θ f := by
  simp_rw [zerosCount_def]
  rw [sum_by_onesCount (fun k ↦ θ ^ k * (1 - θ) ^ (m - k) * f k), binomExpect]
  refine Finset.sum_congr rfl fun k _ ↦ by ring
theorem sum_binaryBatchPMF_onesCount_eq_binomExpect {m : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    (∑ z : Fin m → Bool, (binaryBatchPMF m θ z).toReal * f (onesCount z)) = binomExpect m θ f := by
  simp_rw [binaryBatchPMF_toReal_eq_pow hθ]; exact sum_pow_onesCount_eq_binomExpect m θ f
theorem sum_iidBatchPMF_batchOnesCount_eq_binomExpect {n ℓ : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    (∑ x : Fin n → (Fin ℓ → Bool),
        (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal * f (batchOnesCount x)) =
      binomExpect (n * ℓ) θ f := by
  simp_rw [iidBatchPMF_binaryBatchPMF_toReal_eq_pow hθ, batchZerosCount_def]
  rw [sum_by_batchOnesCount (fun k ↦ θ ^ k * (1 - θ) ^ (n * ℓ - k) * f k), binomExpect]
  refine Finset.sum_congr rfl fun k _ ↦ by ring
/-- Equivalence splitting `Fin (m + 1) → Bool` into prefix and last bit via `Fin.snoc`. -/
def snocBoolEquiv (m : ℕ) : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (fun j ↦ z j.castSucc, z (Fin.last m))
  left_inv := fun ⟨z₀, b⟩ ↦ by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv z := by ext j; cases j using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
/-- **Pascal / one-step Bernoulli recurrence for `binomExpect`**. -/
theorem binomExpect_succ (m : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    binomExpect (m + 1) θ f =
      (1 - θ) * binomExpect m θ f + θ * binomExpect m θ (fun k ↦ f (k + 1)) := by
  rw [← sum_pow_onesCount_eq_binomExpect (m + 1), ← sum_pow_onesCount_eq_binomExpect m,
    ← sum_pow_onesCount_eq_binomExpect m, ← (snocBoolEquiv m).sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [Fintype.sum_bool]; dsimp [snocBoolEquiv]
  rw [onesCount_snoc, zerosCount_snoc, onesCount_snoc, zerosCount_snoc]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero, pow_succ]; ring
theorem binomExpect_add (m : ℕ) (θ : ℝ) (f g : ℕ → ℝ) :
    binomExpect m θ (fun k ↦ f k + g k) = binomExpect m θ f + binomExpect m θ g := by
  dsimp [binomExpect]; simp_rw [mul_add]; exact Finset.sum_add_distrib
theorem binomExpect_sub (m : ℕ) (θ : ℝ) (f g : ℕ → ℝ) :
    binomExpect m θ (fun k ↦ f k - g k) = binomExpect m θ f - binomExpect m θ g := by
  dsimp [binomExpect]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
theorem binomExpect_const_mul (m : ℕ) (θ c : ℝ) (f : ℕ → ℝ) :
    binomExpect m θ (fun k ↦ c * f k) = c * binomExpect m θ f := by
  dsimp [binomExpect]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
theorem binomExpect_linear_comb (m : ℕ) (θ a b : ℝ) (f g : ℕ → ℝ) :
    a * binomExpect m θ f + b * binomExpect m θ g =
      binomExpect m θ (fun k ↦ a * f k + b * g k) := by
  rw [binomExpect_add, binomExpect_const_mul, binomExpect_const_mul]
theorem binomExpect_mono {m : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {f g : ℕ → ℝ} (hfg : ∀ k ≤ m, f k ≤ g k) : binomExpect m θ f ≤ binomExpect m θ g := by
  dsimp [binomExpect]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2; have : 0 ≤ θ := hθ.1
  exact mul_le_mul_of_nonneg_left
    (hfg k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))) (by positivity)
@[simp] theorem binomExpect_one (m : ℕ) (θ : ℝ) : binomExpect m θ (fun _ ↦ 1) = 1 := by
  induction m with | zero => simp | succ m ih => rw [binomExpect_succ, ih]; ring
@[simp] theorem binomExpect_const (m : ℕ) (θ c : ℝ) : binomExpect m θ (fun _ ↦ c) = c := by
  simpa using binomExpect_const_mul m θ c (fun _ ↦ 1)
/-- **First central moment of $\mathrm{Binomial}(m, \theta)$**: $\mathbb{E}[k - m\theta] = 0$. -/
theorem binomExpect_sub_mean (m : ℕ) (θ : ℝ) :
    binomExpect m θ (fun k ↦ (k : ℝ) - (m : ℝ) * θ) = 0 := by
  induction m with | zero => simp | succ m ih =>
    rw [binomExpect_succ, binomExpect_linear_comb, ← ih]
    refine congrArg (binomExpect m θ) (funext fun k ↦ by push_cast; ring)
/-- **Second central moment**: $\mathbb{E}[(k - m\theta)^2] = m\theta(1 - \theta)$. -/
theorem binomExpect_sq_sub_mean (m : ℕ) (θ : ℝ) :
    binomExpect m θ (fun k ↦ ((k : ℝ) - (m : ℝ) * θ) ^ 2) = (m : ℝ) * θ * (1 - θ) := by
  induction m with | zero => simp | succ m ih =>
    rw [binomExpect_succ, binomExpect_linear_comb]
    trans binomExpect m θ (fun k ↦ ((k : ℝ) - (m : ℝ) * θ) ^ 2 + θ * (1 - θ))
    · refine congrArg (binomExpect m θ) (funext fun k ↦ by push_cast; ring)
    · rw [binomExpect_add, ih, binomExpect_const]; push_cast; ring
/-- **Third central moment**: $\mathbb{E}[(k - m\theta)^3] = m\theta(1 - \theta)(1 - 2\theta)$. -/
theorem binomExpect_cube_sub_mean (m : ℕ) (θ : ℝ) :
    binomExpect m θ (fun k ↦ ((k : ℝ) - (m : ℝ) * θ) ^ 3) =
      (m : ℝ) * θ * (1 - θ) * (1 - 2 * θ) := by
  induction m with | zero => simp | succ m ih =>
    rw [binomExpect_succ, binomExpect_linear_comb]
    trans binomExpect m θ (fun k ↦ ((k : ℝ) - (m : ℝ) * θ) ^ 3 +
      (3 * θ * (1 - θ)) * ((k : ℝ) - (m : ℝ) * θ) + θ * (1 - θ) * (1 - 2 * θ))
    · refine congrArg (binomExpect m θ) (funext fun k ↦ by push_cast; ring)
    · rw [binomExpect_add, binomExpect_add, ih, binomExpect_const_mul,
        binomExpect_sub_mean, binomExpect_const]; push_cast; ring
/-- **Binomial convolution identity**: $\mathrm{Binomial}(a, \theta) * \mathrm{Binomial}(b, \theta)
= \mathrm{Binomial}(a + b, \theta)$. -/
theorem binomExpect_binomExpect_add (a b : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    binomExpect a θ (fun t₁ ↦ binomExpect b θ (fun ℓ₁ ↦ g (t₁ + ℓ₁))) =
      binomExpect (a + b) θ g := by
  induction b generalizing g with | zero => simp | succ b ih =>
    simp_rw [binomExpect_succ b θ]
    rw [binomExpect_add, binomExpect_const_mul, binomExpect_const_mul, ih g]
    have hshift : (fun t₁ : ℕ ↦ binomExpect b θ (fun ℓ₁ ↦ g (t₁ + (ℓ₁ + 1)))) =
        (fun t₁ : ℕ ↦ binomExpect b θ (fun ℓ₁ ↦ (fun k ↦ g (k + 1)) (t₁ + ℓ₁))) := by
      ext t₁; refine congrArg (binomExpect b θ) (funext fun ℓ₁ ↦ by dsimp; rw [Nat.add_assoc])
    rw [hshift, ih (fun k ↦ g (k + 1)), ← Nat.add_assoc, ← binomExpect_succ (a + b) θ g]
/-! ### Stepwise chain-rule decomposition of the conditional add-$\beta$ and Laplace batch regret -/
/-- Closed-form Pochhammer mass assigned to $y \in \{0, 1\}^m$ by the add-$\beta$ rule. -/
def addBetaSeqMass (t₁ t₀ β : ℝ) (m : ℕ) (y : Fin m → Bool) : ℝ :=
  ((∏ k ∈ Finset.range (onesCount y), (t₁ + (k : ℝ) + β)) *
    (∏ k ∈ Finset.range (zerosCount y), (t₀ + (k : ℝ) + β))) /
  (∏ j ∈ Finset.range m, (t₁ + t₀ + (j : ℝ) + 2 * β))
theorem addBetaSeqMass_pos {t₁ t₀ β : ℝ} (ht₁ : 0 ≤ t₁) (ht₀ : 0 ≤ t₀) (hβ : 0 < β)
    (m : ℕ) (y : Fin m → Bool) : 0 < addBetaSeqMass t₁ t₀ β m y :=
  div_pos (mul_pos (Finset.prod_pos fun _ _ ↦ by positivity)
    (Finset.prod_pos fun _ _ ↦ by positivity)) (Finset.prod_pos fun _ _ ↦ by positivity)
theorem addBetaSeqMass_snoc (t₁ t₀ β : ℝ) (m : ℕ) (y₀ : Fin m → Bool) (b : Bool) :
    addBetaSeqMass t₁ t₀ β (m + 1) (Fin.snoc y₀ b) =
      addBetaSeqMass t₁ t₀ β m y₀ *
        ((if b then t₁ + (onesCount y₀ : ℝ) + β else t₀ + (zerosCount y₀ : ℝ) + β) /
          (t₁ + t₀ + (m : ℝ) + 2 * β)) := by
  dsimp [addBetaSeqMass]; rw [onesCount_snoc, zerosCount_snoc,
    Finset.prod_range_succ (f := fun j ↦ t₁ + t₀ + (j : ℝ) + 2 * β), div_mul_div_comm]
  cases b <;> simp [Finset.prod_range_succ] <;> ring
theorem binaryBatchPMF_snoc_toReal {m : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (y₀ : Fin m → Bool) (b : Bool) :
    (binaryBatchPMF (m + 1) θ (Fin.snoc y₀ b)).toReal =
      (binaryBatchPMF m θ y₀).toReal * (if b then θ else 1 - θ) := by
  rw [binaryBatchPMF_toReal_eq_pow hθ, binaryBatchPMF_toReal_eq_pow hθ,
    onesCount_snoc, zerosCount_snoc]
  cases b <;> simp [pow_succ] <;> ring
/-- Stepwise KL-divergence decomposition of the $m$-step add-$\beta$ sequential log-loss regret. -/
theorem sum_binaryBatchPMF_log_div_addBetaSeqMass {t₁ t₀ β θ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₀ : 0 ≤ t₀) (hβ : 0 < β) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    (∑ y : Fin m → Bool, (binaryBatchPMF m θ y).toReal *
        Real.log ((binaryBatchPMF m θ y).toReal / addBetaSeqMass t₁ t₀ β m y)) =
      ∑ j ∈ Finset.range m, binomExpect j θ (fun ℓ₁ ↦
        binaryKLDiv θ ((t₁ + (ℓ₁ : ℝ) + β) / (t₁ + t₀ + (j : ℝ) + 2 * β))) := by
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩; induction m with
  | zero => simp [binaryBatchPMF_toReal_eq_pow hθ_icc, addBetaSeqMass]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ← (snocBoolEquiv m).sum_comp, Fintype.sum_prod_type,
      ← sum_binaryBatchPMF_onesCount_eq_binomExpect hθ_icc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    rw [Fintype.sum_bool]; dsimp [snocBoolEquiv]
    have hp₀ : 0 < (binaryBatchPMF m θ y₀).toReal := binaryBatchPMF_toReal_pos hθ y₀
    have hq₀ : 0 < addBetaSeqMass t₁ t₀ β m y₀ := addBetaSeqMass_pos ht₁ ht₀ hβ m y₀
    have hθ0 : 0 < θ := hθ.1; have hθ1 : 0 < 1 - θ := sub_pos.2 hθ.2
    let q₁ : ℝ := (t₁ + (onesCount y₀ : ℝ) + β) / (t₁ + t₀ + (m : ℝ) + 2 * β)
    let q₀ : ℝ := (t₀ + (zerosCount y₀ : ℝ) + β) / (t₁ + t₀ + (m : ℝ) + 2 * β)
    have hden : 0 < t₁ + t₀ + (m : ℝ) + 2 * β := by positivity
    have hq₁_pos : 0 < q₁ := div_pos (by positivity) hden
    have hq₀_pos : 0 < q₀ := div_pos (by positivity) hden; have hq₁_add_q₀ : 1 - q₁ = q₀ := by
      have hm : (onesCount y₀ : ℝ) + (zerosCount y₀ : ℝ) = (m : ℝ) := by
        exact_mod_cast onesCount_add_zerosCount y₀
      dsimp [q₁, q₀]; rw [one_sub_div hden.ne']; congr 1; linarith
    rw [binaryBatchPMF_snoc_toReal hθ_icc y₀ true, binaryBatchPMF_snoc_toReal hθ_icc y₀ false,
      addBetaSeqMass_snoc t₁ t₀ β m y₀ true, addBetaSeqMass_snoc t₁ t₀ β m y₀ false]
    simp only [↓reduceIte, Bool.false_eq_true, mul_div_mul_comm]
    rw [Real.log_mul (div_pos hp₀ hq₀).ne' (div_pos hθ0 hq₁_pos).ne',
      Real.log_mul (div_pos hp₀ hq₀).ne' (div_pos hθ1 hq₀_pos).ne']
    rw [binaryKLDiv_def]; dsimp [q₁, q₀] at hq₁_add_q₀ ⊢; rw [hq₁_add_q₀]; ring
/-- **Stepwise chain-rule decomposition of the conditional add-$\beta$ batch regret**. -/
theorem batchRegret_condAddBetaPredictor_eq_sum_binomExpect (n ℓ : ℕ) {β : ℝ} (hβ : 0 < β)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    batchRegret (binaryBatchPMF ℓ) (condAddBetaPredictor n ℓ β hβ) θ =
      ∑ j ∈ Finset.range ℓ, binomExpect (n * ℓ + j) θ (fun k ↦
        binaryKLDiv θ (((k : ℝ) + β) / ((n * ℓ + j : ℕ) + 2 * β))) := by
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  let g : ℕ → ℕ → ℝ := fun j k ↦
    binaryKLDiv θ (((k : ℝ) + β) / ((n * ℓ + j : ℕ) + 2 * β))
  rw [batchRegret_def]; have hinner : ∀ x : Fin n → (Fin ℓ → Bool),
      (∑ y : Fin ℓ → Bool, (binaryBatchPMF ℓ θ y).toReal *
        Real.log ((binaryBatchPMF ℓ θ y).toReal /
          (condAddBetaPredictor n ℓ β hβ x y).toReal)) =
      ∑ j ∈ Finset.range ℓ, binomExpect j θ (fun ℓ₁ ↦ g j (batchOnesCount x + ℓ₁)) := by
    intro x; have ht : (batchOnesCount x : ℝ) + (batchZerosCount x : ℝ) = (n * ℓ : ℝ) := by
      exact_mod_cast batchOnesCount_add_batchZerosCount x
    have hmass : ∀ y : Fin ℓ → Bool, (condAddBetaPredictor n ℓ β hβ x y).toReal =
        addBetaSeqMass (batchOnesCount x) (batchZerosCount x) β ℓ y := fun y ↦ by
      rw [condAddBetaPredictor_toReal_eq_prod_range]; dsimp [addBetaSeqMass]; simp_rw [ht]
    simp_rw [hmass]
    rw [sum_binaryBatchPMF_log_div_addBetaSeqMass (Nat.cast_nonneg _) (Nat.cast_nonneg _) hβ hθ ℓ]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (binomExpect j θ) (funext fun ℓ₁ ↦ ?_)
    dsimp [g]; rw [ht]; push_cast; ring_nf
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_iidBatchPMF_batchOnesCount_eq_binomExpect hθ_icc
    (fun t₁ ↦ binomExpect j θ (fun ℓ₁ ↦ g j (t₁ + ℓ₁))),
    binomExpect_binomExpect_add (n * ℓ) j θ (g j)]
/-- **Stepwise chain-rule decomposition of the uniform mixture batch regret** $R(\hat{p}_w, \theta)$
($\beta = 1$). -/
theorem batchRegret_condMixturePredictor_uniformUnitPrior_eq_sum_binomExpect
    (n ℓ : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    batchRegret (binaryBatchPMF ℓ)
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ =
      ∑ j ∈ Finset.range ℓ, binomExpect (n * ℓ + j) θ (fun k ↦
        binaryKLDiv θ (((k : ℝ) + 1) / ((n * ℓ + j : ℕ) + 2))) := by
  rw [condMixturePredictor_uniformUnitPrior_eq_condAddBetaPredictor,
    batchRegret_condAddBetaPredictor_eq_sum_binomExpect n ℓ zero_lt_one hθ]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (binomExpect (n * ℓ + j) θ) (funext fun k ↦ ?_)
  ring_nf
/-! ### Section IV, Eq. (33): Per-step KL bound, telescoping sums, and pointwise lower bound -/
theorem binomExpect_sq_sub_mean_add (m : ℕ) (θ c : ℝ) :
    binomExpect m θ (fun k ↦ (((k : ℝ) - (m : ℝ) * θ) + c) ^ 2) =
      (m : ℝ) * θ * (1 - θ) + c ^ 2 := by
  trans binomExpect m θ (fun k ↦ ((k : ℝ) - (m : ℝ) * θ) ^ 2 +
    (2 * c) * ((k : ℝ) - (m : ℝ) * θ) + c ^ 2)
  · refine congrArg (binomExpect m θ) (funext fun k ↦ by ring)
  · rw [binomExpect_add, binomExpect_add, binomExpect_sq_sub_mean,
      binomExpect_const_mul, binomExpect_sub_mean, binomExpect_const]; ring
theorem binomExpect_cube_sub_mean_add_one_sub_two_mul (m : ℕ) (θ : ℝ) :
    binomExpect m θ (fun k ↦ (((k : ℝ) - (m : ℝ) * θ) + (1 - 2 * θ)) ^ 3) =
      4 * (m : ℝ) * θ * (1 - θ) * (1 - 2 * θ) + (1 - 2 * θ) ^ 3 := by
  let c : ℝ := 1 - 2 * θ
  trans binomExpect m θ (fun k ↦ ((k : ℝ) - (m : ℝ) * θ) ^ 3 +
    (3 * c) * ((k : ℝ) - (m : ℝ) * θ) ^ 2 + (3 * c ^ 2) * ((k : ℝ) - (m : ℝ) * θ) + c ^ 3)
  · refine congrArg (binomExpect m θ) (funext fun k ↦ by dsimp [c]; ring)
  · rw [binomExpect_add, binomExpect_add, binomExpect_add,
      binomExpect_cube_sub_mean, binomExpect_const_mul, binomExpect_sq_sub_mean,
      binomExpect_const_mul, binomExpect_sub_mean, binomExpect_const]; dsimp [c]; ring
theorem one_le_mul_one_sub_mul_add_two {t m : ℕ} (ht : 2 ≤ t) (htm : t ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Icc ((t : ℝ)⁻¹) (1 - (t : ℝ)⁻¹)) : 1 ≤ θ * (1 - θ) * ((m : ℝ) + 2) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := (by exact_mod_cast ht)
  have htmR : (t : ℝ) ≤ (m : ℝ) := (by exact_mod_cast htm)
  have ht_pos : (0 : ℝ) < (t : ℝ) := (by linarith); have hid : θ * (1 - θ) * ((m : ℝ) + 2) - 1 =
      (θ - (t : ℝ)⁻¹) * (1 - (t : ℝ)⁻¹ - θ) * ((m : ℝ) + 2) +
        (((t : ℝ) - 1) * ((m : ℝ) - (t : ℝ)) + ((t : ℝ) - 2)) / (t : ℝ) ^ 2 := by
    field_simp [ht_pos.ne']; ring
  have hnn1 : 0 ≤ (θ - (t : ℝ)⁻¹) * (1 - (t : ℝ)⁻¹ - θ) * ((m : ℝ) + 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hθ.1) (sub_nonneg.2 hθ.2)) (by linarith)
  have hnn2 : 0 ≤ (((t : ℝ) - 1) * ((m : ℝ) - (t : ℝ)) + ((t : ℝ) - 2)) / (t : ℝ) ^ 2 :=
    div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (sq_nonneg _)
  linarith
/-- **Single-step expected binary KL lower bound** for $2 \le t \le m$ and
$\theta \in [\frac{1}{t}, 1 - \frac{1}{t}]$. -/
theorem binomExpect_binaryKLDiv_laplace_ge {t m : ℕ} (ht : 2 ≤ t) (htm : t ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Icc ((t : ℝ)⁻¹) (1 - (t : ℝ)⁻¹)) :
    (1 / 2 : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ)) - 2 / ((m : ℝ) * ((m : ℝ) + 1)) -
        2 / (θ * (1 - θ) * (m : ℝ) * ((m : ℝ) + 1)) ≤
      binomExpect m θ (fun k ↦ binaryKLDiv θ (((k : ℝ) + 1) / ((m : ℝ) + 2))) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := (by exact_mod_cast ht)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast ht.trans htm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := (by linarith)
  have ht_pos : (0 : ℝ) < (t : ℝ) := (by linarith)
  have hθ0 : 0 < θ := (inv_pos.2 ht_pos).trans_le hθ.1
  have hθ1_lt : θ < 1 := by linarith [hθ.2, inv_pos.2 ht_pos]
  have hθ1 : 0 < 1 - θ := sub_pos.2 hθ1_lt; let c : ℝ := 1 - 2 * θ
  let E : ℝ := ((m : ℝ) * θ * (1 - θ) + c ^ 2) / (2 * θ * (1 - θ) * ((m : ℝ) + 2) ^ 2) -
    c * (4 * (m : ℝ) * θ * (1 - θ) * c + c ^ 3) / (3 * θ ^ 2 * (1 - θ) ^ 2 * ((m : ℝ) + 2) ^ 3)
  let L : ℝ := 1 / (2 * (m : ℝ)) - 2 / ((m : ℝ) * ((m : ℝ) + 1)) -
    2 / (θ * (1 - θ) * (m : ℝ) * ((m : ℝ) + 1))
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := (by linarith); have hstep_le :
      E ≤ binomExpect m θ (fun k ↦ binaryKLDiv θ (((k : ℝ) + 1) / ((m : ℝ) + 2))) := by
    have hexp : binomExpect m θ (fun k ↦
        (1 / (2 * θ * (1 - θ) * ((m : ℝ) + 2) ^ 2)) * (((k : ℝ) - (m : ℝ) * θ) + c) ^ 2 -
        (c / (3 * θ ^ 2 * (1 - θ) ^ 2 * ((m : ℝ) + 2) ^ 3)) *
          (((k : ℝ) - (m : ℝ) * θ) + c) ^ 3) = E := by
      rw [binomExpect_sub, binomExpect_const_mul, binomExpect_const_mul,
        binomExpect_sq_sub_mean_add, binomExpect_cube_sub_mean_add_one_sub_two_mul]
      dsimp [E, c]; ring
    rw [← hexp]; refine binomExpect_mono ⟨hθ0.le, hθ1_lt.le⟩ fun k hk ↦ ?_
    have hkR : (k : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hk)
    have hq_mem : ((k : ℝ) + 1) / ((m : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by positivity) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    refine le_trans ?_ (binaryKLDiv_ge_quadratic_sub_cubic ⟨hθ0, hθ1_lt⟩ hq_mem)
    dsimp [c]; field_simp [hm2_ne, hθ0.ne', hθ1.ne']; ring_nf; exact le_rfl
  have h1_le : 1 ≤ θ * (1 - θ) * ((m : ℝ) + 2) := one_le_mul_one_sub_mul_add_two ht htm hθ
  have hc2 : 1 - c ^ 2 = 4 * θ * (1 - θ) := (by dsimp [c]; ring)
  have h1mc2_nn : 0 ≤ 1 - c ^ 2 := (by rw [hc2]; positivity); have halg_diff : E - L =
      (2 * (2 * (m : ℝ) + 3)) / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2) +
        (4 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) * (1 - c ^ 2) +
          (2 * (m : ℝ) ^ 3 + 32 * (m : ℝ) ^ 2 + 72 * (m : ℝ) + 48)) /
          (3 * θ * (1 - θ) * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 3) +
        (c ^ 2 * (3 * (θ * (1 - θ) * ((m : ℝ) + 2) - 1) + (1 + 2 * (1 - c ^ 2)))) /
          (6 * θ ^ 2 * (1 - θ) ^ 2 * ((m : ℝ) + 2) ^ 3) := by
    have hm1 : (m : ℝ) + 1 ≠ 0 := (by linarith)
    dsimp [E, L]; field_simp [hm_pos.ne', hm1, hm2_ne, hθ0.ne', hθ1.ne']; ring
  have hdiff_nn : 0 ≤ E - L := by
    rw [halg_diff]; have hsub_nn : 0 ≤ θ * (1 - θ) * ((m : ℝ) + 2) - 1 := sub_nonneg.2 h1_le
    positivity
  have hlog_le : (1 / 2 : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := (by linarith)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := (by field_simp [hm_pos.ne']; ring)
    have h3 : (1 / 2 : ℝ) * (1 / (m : ℝ)) = 1 / (2 * (m : ℝ)) := (by ring); linarith
  dsimp [L] at hdiff_nn; linarith
/-- Telescoping sum $\sum_{j=0}^{\ell - 1} \log\frac{t + j + 1}{t + j} = \log\frac{t + \ell}{t}$. -/
theorem sum_range_log_succ_div (t ℓ : ℕ) (ht : 1 ≤ t) :
    (∑ j ∈ Finset.range ℓ, Real.log (((t + j + 1 : ℕ) : ℝ) / ((t + j : ℕ) : ℝ))) =
      Real.log (((t + ℓ : ℕ) : ℝ) / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  induction ℓ with
  | zero => simp [div_self ht_pos.ne']
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih]; have htl_pos : (0 : ℝ) < ((t + ℓ : ℕ) : ℝ) := (by positivity)
    have htl1_pos : (0 : ℝ) < ((t + ℓ + 1 : ℕ) : ℝ) := (by positivity)
    rw [← Real.log_mul (div_pos htl_pos ht_pos).ne' (div_pos htl1_pos htl_pos).ne']
    congr 1; field_simp [ht_pos.ne', htl_pos.ne']; push_cast; ring
/-- Telescoping sum $\sum_{j=0}^{\ell - 1} \frac{1}{(t + j)(t + j + 1)} = \frac{1}{t} -
\frac{1}{t + \ell}$. -/
theorem sum_range_inv_mul_succ (t ℓ : ℕ) (ht : 1 ≤ t) :
    (∑ j ∈ Finset.range ℓ, (1 : ℝ) / (((t + j : ℕ) : ℝ) * ((t + j + 1 : ℕ) : ℝ))) =
      1 / (t : ℝ) - 1 / ((t + ℓ : ℕ) : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih]; have htl_pos : (0 : ℝ) < ((t + ℓ : ℕ) : ℝ) := (by positivity)
    have htl1_pos : (0 : ℝ) < ((t + ℓ + 1 : ℕ) : ℝ) := (by positivity)
    have hstep : (1 : ℝ) / (((t + ℓ : ℕ) : ℝ) * ((t + ℓ + 1 : ℕ) : ℝ)) =
        1 / ((t + ℓ : ℕ) : ℝ) - 1 / ((t + ℓ + 1 : ℕ) : ℝ) := by
      field_simp [htl_pos.ne', htl1_pos.ne']; push_cast; ring
    rw [hstep, Nat.add_assoc]; ring
/-- **Sharp constant-$2$ pointwise lower bound on $R(\hat{p}_w, \theta)$** (strengthened form of
Equation (33)). -/
theorem batchRegret_condMixturePredictor_uniformUnitPrior_ge_two {n ℓ : ℕ}
    (hnl : 2 ≤ n * ℓ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (((n * ℓ : ℕ) : ℝ)⁻¹) (1 - ((n * ℓ : ℕ) : ℝ)⁻¹)) :
    (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) - 2 / ((n * ℓ : ℕ) : ℝ) -
        (2 / ((n * ℓ : ℕ) : ℝ)) * (1 / (θ * (1 - θ))) ≤
      batchRegret (binaryBatchPMF ℓ)
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hnl
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun hℓ0 ↦ by simp [hℓ0] at hnl
  have hnl_pos : (0 : ℝ) < ((n * ℓ : ℕ) : ℝ) := (by positivity)
  have hθ0 : 0 < θ := (inv_pos.2 hnl_pos).trans_le hθ.1
  have hθ1_lt : θ < 1 := by linarith [hθ.2, inv_pos.2 hnl_pos]
  have hθ1 : 0 < 1 - θ := sub_pos.2 hθ1_lt
  rw [batchRegret_condMixturePredictor_uniformUnitPrior_eq_sum_binomExpect n ℓ ⟨hθ0, hθ1_lt⟩]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦
    (show (1 / 2 : ℝ) * Real.log ((((n * ℓ + j + 1 : ℕ) : ℝ)) / (((n * ℓ + j : ℕ) : ℝ))) -
          2 * ((1 : ℝ) / (((n * ℓ + j : ℕ) : ℝ) * ((n * ℓ + j + 1 : ℕ) : ℝ))) -
          (2 / (θ * (1 - θ))) *
            ((1 : ℝ) / (((n * ℓ + j : ℕ) : ℝ) * ((n * ℓ + j + 1 : ℕ) : ℝ))) ≤
        binomExpect (n * ℓ + j) θ (fun k ↦
          binaryKLDiv θ (((k : ℝ) + 1) / ((n * ℓ + j : ℕ) + 2))) by
      have hstep := binomExpect_binaryKLDiv_laplace_ge hnl (Nat.le_add_right (n * ℓ) j) hθ
      have hcast1 : (((n * ℓ + j + 1 : ℕ) : ℝ)) = ((n * ℓ + j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast1]; refine le_trans ?_ hstep; field_simp [hθ0.ne', hθ1.ne']; ring_nf; exact le_rfl))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_log_succ_div (n * ℓ) ℓ (by omega), sum_range_inv_mul_succ (n * ℓ) ℓ (by omega)]
  have hlog_eq : (((n * ℓ + ℓ : ℕ) : ℝ) / ((n * ℓ : ℕ) : ℝ)) = 1 + 1 / (n : ℝ) := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
    have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ_pos.ne'; push_cast; field_simp [hnR, hℓR]
  rw [hlog_eq]; have hinv_nn : (0 : ℝ) ≤ 1 / ((n * ℓ + ℓ : ℕ) : ℝ) := (by positivity)
  have hprod_nn : (0 : ℝ) ≤ (2 / (θ * (1 - θ))) * (1 / ((n * ℓ + ℓ : ℕ) : ℝ)) :=
    mul_nonneg (by positivity) hinv_nn
  have hexpand :
      (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) -
        2 * (1 / ((n * ℓ : ℕ) : ℝ) - 1 / ((n * ℓ + ℓ : ℕ) : ℝ)) -
        (2 / (θ * (1 - θ))) * (1 / ((n * ℓ : ℕ) : ℝ) - 1 / ((n * ℓ + ℓ : ℕ) : ℝ)) =
      ((1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) - 2 / ((n * ℓ : ℕ) : ℝ) -
        (2 / ((n * ℓ : ℕ) : ℝ)) * (1 / (θ * (1 - θ)))) +
        2 * (1 / ((n * ℓ + ℓ : ℕ) : ℝ)) +
        (2 / (θ * (1 - θ))) * (1 / ((n * ℓ + ℓ : ℕ) : ℝ)) := (by ring)
  linarith
/-- **Equation (33): Pointwise lower bound on the uniform mixture batch regret
$R(\hat{p}_w, \theta)$** (Section IV, proof of Theorem 2). -/
theorem batchRegret_condMixturePredictor_uniformUnitPrior_ge {n ℓ : ℕ}
    (hnl : 2 ≤ n * ℓ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (((n * ℓ : ℕ) : ℝ)⁻¹) (1 - ((n * ℓ : ℕ) : ℝ)⁻¹)) :
    (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) - 5 / ((n * ℓ : ℕ) : ℝ) -
        (5 / ((n * ℓ : ℕ) : ℝ)) * (1 / (θ * (1 - θ))) ≤
      batchRegret (binaryBatchPMF ℓ)
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ := by
  have h2 := batchRegret_condMixturePredictor_uniformUnitPrior_ge_two hnl hθ
  have hnl_pos : (0 : ℝ) < ((n * ℓ : ℕ) : ℝ) := (by positivity)
  have hθ0 : 0 < θ := (inv_pos.2 hnl_pos).trans_le hθ.1
  have hθ1 : 0 < 1 - θ := sub_pos.2 (by linarith [hθ.2, inv_pos.2 hnl_pos])
  have h1 : 2 / ((n * ℓ : ℕ) : ℝ) ≤ 5 / ((n * ℓ : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hnl_pos.le
  have h3 : (2 / ((n * ℓ : ℕ) : ℝ)) * (1 / (θ * (1 - θ))) ≤
      (5 / ((n * ℓ : ℕ) : ℝ)) * (1 / (θ * (1 - θ))) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith
/-! ### Section IV, Eqs. (29)–(31), (34)–(43), and Theorem 2 -/
/-- **Equation (31)**: under $w = \mathrm{uniformUnitPrior}$,
$I_w(\theta; Y \mid X^n) = \int_0^1 R(\hat{p}_w, \theta)\,d\theta$. -/
theorem condMutualInfo_binaryBatchPMF_uniformUnitPrior_eq_intervalIntegral (n ℓ : ℕ) :
    condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior =
      ∫ θ in (0 : ℝ)..1, batchRegret (binaryBatchPMF ℓ)
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ := by
  rw [condMutualInfo_def, integral_uniformUnitPrior_eq_intervalIntegral]
/-- **Equations (29)–(31)**: for any positive conditional predictor
$\hat{p}$, $\sup_{\theta \in [0, 1]} R(\hat{p}, \theta) \ge
\int_0^1 R(\hat{p}_w, \theta)\,d\theta$. -/
theorem intervalIntegral_batchRegret_uniformUnitPrior_le_sSup_Icc (n ℓ : ℕ)
    (pHat : (Fin n → (Fin ℓ → Bool)) → PMF (Fin ℓ → Bool))
    (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    (∫ θ in (0 : ℝ)..1, batchRegret (binaryBatchPMF ℓ)
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ) ≤
      sSup (batchRegret (binaryBatchPMF ℓ) pHat '' Set.Icc (0 : ℝ) 1) := by
  rw [← condMutualInfo_binaryBatchPMF_uniformUnitPrior_eq_intervalIntegral]
  have hjoint_pos : ∀ x y, 0 < priorJointProb n (binaryBatchPMF ℓ) uniformUnitPrior x y := by
    intro x y; rw [priorJointProb_binaryBatchPMF_uniformUnitPrior]
    exact laplaceMarginalProb_pos _ _
  refine (condMutualInfo_le_integral_batchRegret (measurable_binaryBatchPMF_toReal ℓ)
    uniformUnitPrior hjoint_pos pHat hpHat).trans ?_
  have hbdd : BddAbove (batchRegret (binaryBatchPMF ℓ) pHat '' Set.Icc (0 : ℝ) 1) :=
    (bddAbove_range_batchRegret (binaryBatchPMF ℓ) pHat hpHat).mono (Set.image_subset_range _ _)
  have hae : ∀ᵐ θ ∂uniformUnitPrior, batchRegret (binaryBatchPMF ℓ) pHat θ ≤
      sSup (batchRegret (binaryBatchPMF ℓ) pHat '' Set.Icc (0 : ℝ) 1) := by
    rw [uniformUnitPrior_def]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact le_csSup hbdd (Set.mem_image_of_mem _ hθ)
  calc (∫ θ, batchRegret (binaryBatchPMF ℓ) pHat θ ∂uniformUnitPrior)
      ≤ ∫ _, sSup (batchRegret (binaryBatchPMF ℓ) pHat '' Set.Icc (0 : ℝ) 1) ∂uniformUnitPrior :=
        integral_mono_ae
          (integrable_batchRegret (measurable_binaryBatchPMF_toReal ℓ) pHat hpHat uniformUnitPrior)
          (integrable_const _) hae
    _ = sSup (batchRegret (binaryBatchPMF ℓ) pHat '' Set.Icc (0 : ℝ) 1) := by
        rw [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
/-- Antiderivative formula $\int_a^b \frac{1}{\theta(1 - \theta)}\,d\theta =
(\log b - \log(1 - b)) - (\log a - \log(1 - a))$ for $0 < a \le b < 1$. -/
private theorem intervalIntegral_inv_mul_one_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ θ in a..b, (1 : ℝ) / (θ * (1 - θ))) =
      (Real.log b - Real.log (1 - b)) - (Real.log a - Real.log (1 - a)) := by
  let F : ℝ → ℝ := fun θ ↦ Real.log θ - Real.log (1 - θ)
  have hmem : ∀ θ ∈ Set.uIcc a b, 0 < θ ∧ 0 < 1 - θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hab] at hθ; exact ⟨ha.trans_le hθ.1, sub_pos.2 (hθ.2.trans_lt hb)⟩
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt F ((1 : ℝ) / (θ * (1 - θ))) θ := fun θ hθ ↦ by
    rcases hmem θ hθ with ⟨hθ0, hθ1⟩
    have hd1 := Real.hasDerivAt_log hθ0.ne'
    have hd2 := ((hasDerivAt_id' θ).const_sub (1 : ℝ)).log hθ1.ne'
    convert hd1.sub hd2 using 1; field_simp [hθ0.ne', hθ1.ne']; ring
  have hcont : ContinuousOn (fun θ : ℝ ↦ (1 : ℝ) / (θ * (1 - θ))) (Set.uIcc a b) :=
    continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun θ hθ ↦ mul_ne_zero (hmem θ hθ).1.ne' (hmem θ hθ).2.ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
/-- Formula $\int_a^b \frac{1}{\theta}\,d\theta = \log b - \log a$ ($0 < a \le b$). -/
private theorem intervalIntegral_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ θ in a..b, (1 : ℝ) / θ) = Real.log b - Real.log a := by
  have hmem : ∀ θ ∈ Set.uIcc a b, 0 < θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hab] at hθ; exact ha.trans_le hθ.1
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / θ) θ := fun θ hθ ↦ by
    simpa [one_div] using Real.hasDerivAt_log (hmem θ hθ).ne'
  have hcont : ContinuousOn (fun θ : ℝ ↦ (1 : ℝ) / θ) (Set.uIcc a b) :=
    continuousOn_const.div continuousOn_id fun θ hθ ↦ (hmem θ hθ).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
/-- **Equations (39)–(41)** for $n\ell \ge 2$ and $a = \frac{1}{n\ell}$. -/
theorem intervalIntegral_inv_mul_one_sub_bounds {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ) :
    (∫ θ in (((n * ℓ : ℕ) : ℝ)⁻¹)..(1 - ((n * ℓ : ℕ) : ℝ)⁻¹), (1 : ℝ) / (θ * (1 - θ))) =
        2 * (∫ θ in (((n * ℓ : ℕ) : ℝ)⁻¹)..(1 / 2 : ℝ), (1 : ℝ) / (θ * (1 - θ))) ∧
      2 * (∫ θ in (((n * ℓ : ℕ) : ℝ)⁻¹)..(1 / 2 : ℝ), (1 : ℝ) / (θ * (1 - θ))) ≤
        4 * (∫ θ in (((n * ℓ : ℕ) : ℝ)⁻¹)..(1 / 2 : ℝ), (1 : ℝ) / θ) ∧
      4 * (∫ θ in (((n * ℓ : ℕ) : ℝ)⁻¹)..(1 / 2 : ℝ), (1 : ℝ) / θ) =
        4 * Real.log ((n * ℓ : ℕ) : ℝ) - 4 * Real.log 2 := by
  let a : ℝ := ((n * ℓ : ℕ) : ℝ)⁻¹
  have hnl2 : (2 : ℝ) ≤ ((n * ℓ : ℕ) : ℝ) := (by exact_mod_cast hnl)
  have hnl_pos : (0 : ℝ) < ((n * ℓ : ℕ) : ℝ) := (by linarith)
  have ha_pos : 0 < a := inv_pos.2 hnl_pos
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]; rw [one_div, inv_le_inv₀ hnl_pos zero_lt_two]; exact hnl2
  have ha_1ma : a ≤ 1 - a := (by linarith); have h1ma_pos : 0 < 1 - a := (by linarith)
  have h1 := intervalIntegral_inv_mul_one_sub ha_pos ha_1ma (by linarith)
  have h2 := intervalIntegral_inv_mul_one_sub ha_pos ha_half (by norm_num)
  have h3 := intervalIntegral_inv_of_pos ha_pos ha_half
  have h1ma_eq : 1 - (1 - a) = a := (by ring)
  have hhalf_eq : (1 : ℝ) - 1 / 2 = 1 / 2 := (by norm_num)
  have hlog_a : Real.log a = -Real.log ((n * ℓ : ℕ) : ℝ) := Real.log_inv _
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := (by rw [one_div, Real.log_inv])
  refine ⟨?_, ?_, ?_⟩
  · change (∫ θ in a..(1 - a), (1 : ℝ) / (θ * (1 - θ))) =
      2 * (∫ θ in a..(1 / 2 : ℝ), (1 : ℝ) / (θ * (1 - θ)))
    rw [h1, h2, h1ma_eq, hhalf_eq]; ring
  · change 2 * (∫ θ in a..(1 / 2 : ℝ), (1 : ℝ) / (θ * (1 - θ))) ≤
      4 * (∫ θ in a..(1 / 2 : ℝ), (1 : ℝ) / θ)
    rw [h2, h3, hhalf_eq, hlog_half]; have h4a : 4 * a * (1 - a) ≤ 1 := by
      have : 1 - 4 * a * (1 - a) = (1 - 2 * a) ^ 2 := (by ring); linarith [sq_nonneg (1 - 2 * a)]
    have hlog4 : Real.log 4 + Real.log a + Real.log (1 - a) ≤ 0 := by
      have hmul1 : Real.log (4 * a * (1 - a)) ≤ 0 := Real.log_nonpos (by positivity) h4a
      rw [Real.log_mul (by positivity) h1ma_pos.ne',
        Real.log_mul (by norm_num) ha_pos.ne'] at hmul1; exact hmul1
    have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  · change 4 * (∫ θ in a..(1 / 2 : ℝ), (1 : ℝ) / θ) =
      4 * Real.log ((n * ℓ : ℕ) : ℝ) - 4 * Real.log 2
    rw [h3, hlog_half, hlog_a]; ring
theorem intervalIntegrable_batchRegret_uniformUnitPrior (n ℓ : ℕ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (batchRegret (binaryBatchPMF ℓ)
      (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior)) volume u v := by
  rw [intervalIntegrable_iff]; have hIcc : IntegrableOn (batchRegret (binaryBatchPMF ℓ)
      (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior)) (Set.Icc 0 1) volume := by
    rw [IntegrableOn, ← uniformUnitPrior_def]
    exact integrable_batchRegret (measurable_binaryBatchPMF_toReal ℓ) _
      (fun x y ↦ condMixturePredictor_uniformUnitPrior_toReal_pos x y) uniformUnitPrior
  refine hIcc.mono_set (Set.uIoc_subset_uIcc.trans fun θ hθ ↦ ?_)
  exact ⟨le_trans (le_min hu.1 hv.1) hθ.1, le_trans hθ.2 (max_le hu.2 hv.2)⟩
/-- **Equations (34)–(35): Subinterval restriction of expected uniform mixture batch regret**. -/
theorem intervalIntegral_subinterval_le_batchRegret_uniformUnitPrior {n ℓ : ℕ}
    (hnl : 2 ≤ n * ℓ) :
    (∫ θ in (((n * ℓ : ℕ) : ℝ)⁻¹)..(1 - ((n * ℓ : ℕ) : ℝ)⁻¹),
        batchRegret (binaryBatchPMF ℓ)
          (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ) ≤
      ∫ θ in (0 : ℝ)..1, batchRegret (binaryBatchPMF ℓ)
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior) θ := by
  let a : ℝ := ((n * ℓ : ℕ) : ℝ)⁻¹; let R : ℝ → ℝ := batchRegret (binaryBatchPMF ℓ)
    (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior)
  have hnl2 : (2 : ℝ) ≤ ((n * ℓ : ℕ) : ℝ) := (by exact_mod_cast hnl)
  have ha_pos : 0 < a := inv_pos.2 (by linarith); have ha_half : a ≤ 1 / 2 := by
    dsimp [a]; rw [one_div, inv_le_inv₀ (by linarith) zero_lt_two]; exact hnl2
  have hR_nn : ∀ θ : ℝ, 0 ≤ R θ := fun θ ↦
    batchRegret_nonneg (binaryBatchPMF ℓ) _ θ fun x y _ _ ↦
      condMixturePredictor_uniformUnitPrior_toReal_pos x y
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_pos.le, by linarith⟩
  have h1ma_mem : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_batchRegret_uniformUnitPrior n ℓ h0_mem ha_mem)
    (intervalIntegrable_batchRegret_uniformUnitPrior n ℓ ha_mem h1ma_mem)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_batchRegret_uniformUnitPrior n ℓ h0_mem h1ma_mem)
    (intervalIntegrable_batchRegret_uniformUnitPrior n ℓ h1ma_mem h1_mem)
  have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..a, R θ :=
    intervalIntegral.integral_nonneg ha_pos.le fun θ _ ↦ hR_nn θ
  have hnn2 : 0 ≤ ∫ θ in (1 - a)..1, R θ :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ hR_nn θ
  change (∫ θ in a..(1 - a), R θ) ≤ ∫ θ in (0 : ℝ)..1, R θ; linarith
/-- **Equations (36)–(38) and Equations (42)–(43)**:
$I_w(\theta; Y \mid X^n) - \frac{1}{2}\log\left(1 + \frac{1}{n}\right)
  \ge -\frac{20\log(n\ell)}{n\ell} + \frac{9}{n\ell} - \frac{1}{n^2\ell}$ for $n\ell \ge 2$. -/
theorem condMutualInfo_binaryBatchPMF_uniformUnitPrior_sub_ge {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ) :
    -(20 * Real.log ((n * ℓ : ℕ) : ℝ)) / ((n * ℓ : ℕ) : ℝ) +
        9 / ((n * ℓ : ℕ) : ℝ) - 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ)) ≤
      condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior -
        (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hnl
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun hℓ0 ↦ by simp [hℓ0] at hnl
  have hnl2 : (2 : ℝ) ≤ ((n * ℓ : ℕ) : ℝ) := (by exact_mod_cast hnl)
  have hnl_pos : (0 : ℝ) < ((n * ℓ : ℕ) : ℝ) := (by linarith)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn_pos)
  let a : ℝ := ((n * ℓ : ℕ) : ℝ)⁻¹; have ha_pos : 0 < a := inv_pos.2 hnl_pos
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]; rw [one_div, inv_le_inv₀ hnl_pos zero_lt_two]; exact hnl2
  have ha_1ma : a ≤ 1 - a := (by linarith); let R : ℝ → ℝ := batchRegret (binaryBatchPMF ℓ)
    (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior)
  let c₀ : ℝ := (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) - 2 / ((n * ℓ : ℕ) : ℝ)
  let c₁ : ℝ := 5 / ((n * ℓ : ℕ) : ℝ); let L : ℝ → ℝ := fun θ ↦ c₀ - c₁ * ((1 : ℝ) / (θ * (1 - θ)))
  let Φ : ℝ → ℝ := fun θ ↦ c₀ * θ - c₁ * (Real.log θ - Real.log (1 - θ))
  have hmem : ∀ θ ∈ Set.uIcc a (1 - a), 0 < θ ∧ 0 < 1 - θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le ha_1ma] at hθ
    exact ⟨ha_pos.trans_le hθ.1, sub_pos.2 (hθ.2.trans_lt (by linarith))⟩
  have hderiv : ∀ θ ∈ Set.uIcc a (1 - a), HasDerivAt Φ (L θ) θ := fun θ hθ ↦ by
    rcases hmem θ hθ with ⟨hθ0, hθ1⟩
    have hd0 : HasDerivAt (fun t : ℝ ↦ c₀ * t) c₀ θ := by
      simpa using (hasDerivAt_id' θ).const_mul c₀
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log t) (θ⁻¹) θ := Real.hasDerivAt_log hθ0.ne'
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - θ)) θ :=
      ((hasDerivAt_id' θ).const_sub (1 : ℝ)).log hθ1.ne'
    convert hd0.sub ((hd1.sub hd2).const_mul c₁) using 1
    dsimp [L]; field_simp [hθ0.ne', hθ1.ne']; ring
  have hL_cont : ContinuousOn L (Set.uIcc a (1 - a)) :=
    continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun θ hθ ↦ mul_ne_zero (hmem θ hθ).1.ne' (hmem θ hθ).2.ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hL_cont.intervalIntegrable
  have hR_int : IntervalIntegrable R volume a (1 - a) :=
    intervalIntegrable_batchRegret_uniformUnitPrior n ℓ
      ⟨ha_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩
  have hL_le_R : ∀ θ ∈ Set.Icc a (1 - a), L θ ≤ R θ := fun θ hθ ↦ by
    have h2 := batchRegret_condMixturePredictor_uniformUnitPrior_ge_two hnl hθ
    rcases hmem θ (by rwa [Set.uIcc_of_le ha_1ma]) with ⟨hθ0, hθ1⟩
    have h25 : (2 / ((n * ℓ : ℕ) : ℝ)) * (1 / (θ * (1 - θ))) ≤ c₁ * (1 / (θ * (1 - θ))) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hnl_pos.le) (by positivity)
    dsimp [L, c₀, c₁] at h25 ⊢; linarith
  have hint_le := intervalIntegral.integral_mono_on ha_1ma hL_cont.intervalIntegrable hR_int hL_le_R
  rw [hftc] at hint_le; have hsub_int : (∫ θ in a..(1 - a), R θ) ≤
      condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior := by
    rw [condMutualInfo_binaryBatchPMF_uniformUnitPrior_eq_intervalIntegral]
    exact intervalIntegral_subinterval_le_batchRegret_uniformUnitPrior hnl
  have hinv_int := intervalIntegral_inv_mul_one_sub ha_pos ha_1ma (by linarith)
  rcases intervalIntegral_inv_mul_one_sub_bounds hnl with ⟨hb1, hb2, hb3⟩
  have hΦ_eq : Φ (1 - a) - Φ a =
      c₀ * (1 - 2 * a) - c₁ * (∫ θ in a..(1 - a), (1 : ℝ) / (θ * (1 - θ))) := by
    rw [hinv_int]; dsimp [Φ]; ring
  have hint_bound : c₁ * (∫ θ in a..(1 - a), (1 : ℝ) / (θ * (1 - θ))) ≤
      c₁ * (4 * Real.log ((n * ℓ : ℕ) : ℝ) - 4 * Real.log 2) := by
    have h_a_bound : (∫ θ in a..(1 - a), (1 : ℝ) / (θ * (1 - θ))) ≤
        4 * Real.log ((n * ℓ : ℕ) : ℝ) - 4 * Real.log 2 := by dsimp [a]; linarith [hb1, hb2, hb3]
    exact mul_le_mul_of_nonneg_left h_a_bound (by dsimp [c₁]; positivity)
  have hlog_1n_le : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ)); linarith
  have hlog2 := two_div_three_le_log_two; have hc0_expand :
      c₀ * (1 - 2 * a) - (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) =
        -Real.log (1 + 1 / (n : ℝ)) * a - 2 / ((n * ℓ : ℕ) : ℝ) +
          4 / ((n * ℓ : ℕ) : ℝ) * a := by dsimp [c₀]; ring
  have ha_mul_le : Real.log (1 + 1 / (n : ℝ)) * a ≤ 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ)) := by
    have h1 : (1 / (n : ℝ)) * a = 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ)) := by
      dsimp [a]; push_cast; have hn0 : (n : ℝ) ≠ 0 := hnR_pos.ne'
      have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ_pos.ne'; field_simp [hn0, hℓ0]
    rw [← h1]; exact mul_le_mul_of_nonneg_right hlog_1n_le ha_pos.le
  have h4a_nn : 0 ≤ 4 / ((n * ℓ : ℕ) : ℝ) * a := (by positivity); have hc1_expand :
      -c₁ * (4 * Real.log ((n * ℓ : ℕ) : ℝ) - 4 * Real.log 2) =
        -(20 * Real.log ((n * ℓ : ℕ) : ℝ)) / ((n * ℓ : ℕ) : ℝ) +
          (20 * Real.log 2) / ((n * ℓ : ℕ) : ℝ) := (by dsimp [c₁]; ring)
  have h9_le : 9 / ((n * ℓ : ℕ) : ℝ) ≤
      (20 * Real.log 2) / ((n * ℓ : ℕ) : ℝ) - 2 / ((n * ℓ : ℕ) : ℝ) := by
    rw [← sub_div]; refine div_le_div_of_nonneg_right (by linarith) hnl_pos.le
  linarith
/-- **Equations (42)–(43): Explicit lower bound on maximal batch regret** for positive conditional
predictor $\hat{p}$ on $[0, 1]$. -/
theorem sSup_Icc_batchRegret_sub_ge {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ)
    (pHat : (Fin n → (Fin ℓ → Bool)) → PMF (Fin ℓ → Bool))
    (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    -(20 * Real.log ((n * ℓ : ℕ) : ℝ)) / ((n * ℓ : ℕ) : ℝ) +
        9 / ((n * ℓ : ℕ) : ℝ) - 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ)) ≤
      sSup (batchRegret (binaryBatchPMF ℓ) pHat '' Set.Icc (0 : ℝ) 1) -
        (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) := by
  have h1 := condMutualInfo_binaryBatchPMF_uniformUnitPrior_sub_ge hnl
  have h2 := intervalIntegral_batchRegret_uniformUnitPrior_le_sSup_Icc n ℓ pHat hpHat
  rw [← condMutualInfo_binaryBatchPMF_uniformUnitPrior_eq_intervalIntegral] at h2; linarith
/-- Non-asymptotic remainder term from Equations (42)–(43):
$E(n, \ell) = -\frac{20\log(n\ell)}{n\ell} + \frac{9}{n\ell} - \frac{1}{n^2\ell}$. -/
def binaryIIDLowerBoundError (n ℓ : ℕ) : ℝ :=
  -(20 * Real.log ((n * ℓ : ℕ) : ℝ)) / ((n * ℓ : ℕ) : ℝ) +
    9 / ((n * ℓ : ℕ) : ℝ) - 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ))
theorem abs_binaryIIDLowerBoundError_le {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ) :
    |binaryIIDLowerBoundError n ℓ| ≤
      35 * (Real.log ((n * ℓ : ℕ) : ℝ) / ((n * ℓ : ℕ) : ℝ)) := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hnl
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun hℓ0 ↦ by simp [hℓ0] at hnl
  have hnl2 : (2 : ℝ) ≤ ((n * ℓ : ℕ) : ℝ) := (by exact_mod_cast hnl)
  have hnl_pos : (0 : ℝ) < ((n * ℓ : ℕ) : ℝ) := (by linarith)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn_pos)
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := (by exact_mod_cast hℓ_pos)
  have hlog_ge : (2 : ℝ) / 3 ≤ Real.log ((n * ℓ : ℕ) : ℝ) :=
    two_div_three_le_log_two.trans (Real.log_le_log zero_lt_two hnl2)
  have h1_le_n2l : ((n * ℓ : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (ℓ : ℝ) := by
    push_cast; have hdiff : (n : ℝ) ^ 2 * (ℓ : ℝ) - (n : ℝ) * (ℓ : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * (ℓ : ℝ) := (by ring)
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (ℓ : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv_le : 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ)) ≤ 1 / ((n * ℓ : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hnl_pos h1_le_n2l
  have hinv_nn : 0 ≤ 1 / ((n : ℝ) ^ 2 * (ℓ : ℝ)) := (by positivity)
  have h9_nn : 0 ≤ 9 / ((n * ℓ : ℕ) : ℝ) := (by positivity)
  have h1_le : 1 / ((n * ℓ : ℕ) : ℝ) ≤
      15 * (Real.log ((n * ℓ : ℕ) : ℝ) / ((n * ℓ : ℕ) : ℝ)) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hnl_pos.le
  have h9_le : 9 / ((n * ℓ : ℕ) : ℝ) ≤
      55 * (Real.log ((n * ℓ : ℕ) : ℝ) / ((n * ℓ : ℕ) : ℝ)) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hnl_pos.le
  have h20_eq : -(20 * Real.log ((n * ℓ : ℕ) : ℝ)) / ((n * ℓ : ℕ) : ℝ) =
      -20 * (Real.log ((n * ℓ : ℕ) : ℝ) / ((n * ℓ : ℕ) : ℝ)) := (by ring)
  dsimp [binaryIIDLowerBoundError]; rw [abs_le]; constructor <;> linarith
/-- **Equations (42)–(43) over all conditional predictors**: for every conditional predictor
$\hat{p} : (\{0, 1\}^\ell)^n \to \mathrm{PMF}(\{0, 1\}^\ell)$ (without positivity restrictions)
and $n\ell \ge 2$, the maximal `ℝ≥0∞`-valued batch regret over $\Theta = [0, 1]$ satisfies
$$\sup_{\theta \in [0, 1]} R(\hat{p}, \theta) \ge \frac{1}{2}\log\left(1 + \frac{1}{n}\right)
  + E(n, \ell).$$ -/
theorem maxBatchRegretENN_binaryIID_ge {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ)
    (pHat : (Fin n → (Fin ℓ → Bool)) → PMF (Fin ℓ → Bool)) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) +
        binaryIIDLowerBoundError n ℓ) ≤
      maxBatchRegretENN (binaryIIDFamily ℓ) pHat := by
  have hI := condMutualInfo_binaryBatchPMF_uniformUnitPrior_sub_ge hnl
  have hle : (1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) + binaryIIDLowerBoundError n ℓ ≤
      condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior := by
    dsimp [binaryIIDLowerBoundError]; linarith
  calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) + binaryIIDLowerBoundError n ℓ)
      ≤ ENNReal.ofReal (condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior) :=
        ENNReal.ofReal_le_ofReal hle
    _ = condMutualInfoENN n (binaryIIDFamily ℓ) uniformIccPrior :=
        (condMutualInfoENN_binaryIIDFamily_uniformIccPrior n ℓ).symm
    _ ≤ maxBatchRegretENN (binaryIIDFamily ℓ) pHat :=
        condMutualInfoENN_le_maxBatchRegretENN (measurable_binaryIIDFamily_toReal ℓ)
          uniformIccPrior pHat
/-- **Theorem 2 (Non-asymptotic minimax lower bound for binary i.i.d. sources, Eqs. (42)–(43))**:
Over **all** conditional predictors $\hat{p} : (\{0, 1\}^\ell)^n \to \mathrm{PMF}(\{0, 1\}^\ell)$
on $\Theta = [0, 1]$,
$$\inf_{\hat{p}} \sup_{\theta \in [0, 1]} R(\hat{p}, \theta) \ge
  \frac{1}{2}\log\left(1 + \frac{1}{n}\right) - \frac{20\log(n\ell)}{n\ell}
  + \frac{9}{n\ell} - \frac{1}{n^2\ell}.$$ -/
theorem minimaxBatchRegret_binaryIID_lower_bound {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) +
        binaryIIDLowerBoundError n ℓ) ≤
      minimaxBatchRegret n (binaryIIDFamily ℓ) := by
  rw [minimaxBatchRegret_def]
  exact le_iInf (maxBatchRegretENN_binaryIID_ge hnl)
/-- **Theorem 2 (Asymptotic minimax lower bound for binary i.i.d. sources, Eq. (28))**. -/
theorem minimaxBatchRegret_binaryIID_asymptotic_lower_bound
    (ℓ : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hℓ : IsTheta atTop (fun n : ℕ ↦ (ℓ n : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ γ)) :
    IsBigO atTop (fun n : ℕ ↦ binaryIIDLowerBoundError n (ℓ n))
        (fun n : ℕ ↦ Real.log ((n * ℓ n : ℕ) : ℝ) / ((n * ℓ n : ℕ) : ℝ)) ∧
      ∀ᶠ (n : ℕ) in atTop,
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) +
            binaryIIDLowerBoundError n (ℓ n)) ≤
          minimaxBatchRegret n (binaryIIDFamily (ℓ n)) := by
  rcases hℓ.2.exists_pos with ⟨C, hC_pos, hC⟩
  rw [isBigOWith_iff, eventually_atTop] at hC; rcases hC with ⟨N, hN⟩
  have hev_nl : ∀ᶠ (n : ℕ) in atTop, 2 ≤ n * ℓ n := by
    rw [eventually_atTop]; refine ⟨max N 2, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left N 2).trans hn; have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast (show 1 ≤ n by omega))
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ γ :=
      lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hnR1 hγ.le)
    have hbound := hN n hnN; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpow_pos,
      abs_of_nonneg (Nat.cast_nonneg (ℓ n))] at hbound
    have hℓ_pos_R : (0 : ℝ) < (ℓ n : ℝ) := by
      by_contra hle
      have h0 : (ℓ n : ℝ) = 0 := le_antisymm (not_lt.1 hle) (Nat.cast_nonneg _)
      rw [h0, mul_zero] at hbound; linarith
    have hℓ_pos : 1 ≤ ℓ n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hℓ_pos_R
    nlinarith
  refine ⟨IsBigO.of_bound 35 ?_, hev_nl.mono fun n hnl ↦
    minimaxBatchRegret_binaryIID_lower_bound hnl⟩
  refine hev_nl.mono fun n hnl ↦ ?_
  have hnl2 : (2 : ℝ) ≤ ((n * ℓ n : ℕ) : ℝ) := (by exact_mod_cast hnl)
  have hquot_nn : 0 ≤ Real.log ((n * ℓ n : ℕ) : ℝ) / ((n * ℓ n : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hquot_nn]
  exact abs_binaryIIDLowerBoundError_le hnl
/-- **Corollary (Section IV, Theorem 2 for the conditional add-$\beta$ predictor)**:
For every $\beta > 0$ and $n\ell \ge 2$, the maximal `ℝ≥0∞`-valued batch regret of the conditional
add-$\beta$ predictor $\hat{p}_\beta$ over $\Theta = [0, 1]$ satisfies the Theorem 2 lower
bound. -/
theorem condAddBetaPredictor_maxBatchRegretENN_ge {n ℓ : ℕ} (hnl : 2 ≤ n * ℓ)
    {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + 1 / (n : ℝ)) +
        binaryIIDLowerBoundError n ℓ) ≤
      maxBatchRegretENN (binaryIIDFamily ℓ) (condAddBetaPredictor n ℓ β hβ) :=
  maxBatchRegretENN_binaryIID_ge hnl (condAddBetaPredictor n ℓ β hβ)
end Papers.arxiv_2508_10282
