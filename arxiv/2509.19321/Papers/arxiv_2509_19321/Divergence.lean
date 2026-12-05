module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Tutberidze, "Maximal operators of $T$
   means with respect to the Vilenkin system", arXiv:2509.19321 (v1),
   https://arxiv.org/abs/2509.19321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19321.Defs
public import Papers.arxiv_2509_19321.Prelims

/-!
# Sharpness and Divergence of $T$-Summability Means on Vilenkin Hardy Spaces $H_p(G_m)$

Sharpness and divergence results (Theorem 1 b), Theorem 2 b), and the divergence parts of
Corollaries 0 and 4) of Giorgi Tutberidze,
*Maximal operators of $T$ means with respect to the Vilenkin system* (`arXiv:2509.19321v1`),
including the vacuity of literal `(6)` for $c \ge 1$ (`theorem1b_cond1_vacuous_of_one_le`),
the sharp repair (`theorem1_part_b`, `divergence_of_radix_ratio_lower`), the lacunary atomic
martingale construction `(8)`–`(16)`, and concrete weight bounds for Corollaries 0 and 4.
-/

public section

open Filter MeasureTheory Set PaperLib.Vilenkin
open Vilenkin hiding eWeakLpNorm
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_19321

/-! ### Section 1: Vacuity of literal condition `(6)` for `c ≥ 1` -/

/-- For any `Antitone` non-negative `q : ℕ → ℝ` with `0 < q 0` and `1 ≤ n`,
`q (n + 1) / Q_{n + 2} ≤ 1 / (n + 2) < c / n` for all `c ≥ 1`, so literal `(6)` (`\label{cond1}`,
`G.Tuttberidze.tex:397`) is vacuous for `c ≥ 1` and requires `0 < c` (with `c < 1`). -/
theorem theorem1b_cond1_vacuous_of_one_le {q : ℕ → ℝ} (hq_anti : Antitone q)
    (hq_nonneg : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0) {n : ℕ} (hn : 1 ≤ n) :
    q (n + 1) / sumWeight q (n + 2) ≤ 1 / ((n : ℝ) + 2) ∧
      ∀ c : ℝ, 1 ≤ c → q (n + 1) / sumWeight q (n + 2) < c / (n : ℝ) := by
  have hQ_pos := sumWeight_pos_of_pos_zero hq_nonneg hq0 (by omega : 0 < n + 2)
  have hQ_ge : ((n : ℝ) + 2) * q (n + 1) ≤ sumWeight q (n + 2) := by
    rw [sumWeight_def]
    refine (show ((n : ℝ) + 2) * q (n + 1) = ∑ _ ∈ Finset.range (n + 2), q (n + 1) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring).trans_le
      (Finset.sum_le_sum fun k hk ↦ hq_anti (Nat.le_of_lt_succ (Finset.mem_range.1 hk)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hle : q (n + 1) / sumWeight q (n + 2) ≤ 1 / ((n : ℝ) + 2) := by
    rw [div_le_div_iff₀ hQ_pos (by positivity)]; linarith
  exact ⟨hle, fun c hc ↦ hle.trans_lt ((one_div_lt_one_div_of_lt hn_pos (by linarith)).trans_le
    (div_le_div_of_nonneg_right hc hn_pos.le))⟩

/-! ### Section 2: Construction of the lacunary sequence `\alpha_k` (`\label{2}`–`\label{4}`) -/

private lemma lacunary_radix_step_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    (hp0 : 0 < p) (hp2 : p < 1 / 2) {K r : ℕ} (hK1 : 1 ≤ K)
    (hKδ : 5 ≤ (K : ℝ) * (1 / p - 2)) (hrK : K ≤ r) :
    (r : ℝ) ≤ ((radix m (K * r) : ℝ) ^ (1 / p - 2)) /
      (((K * r : ℕ) : ℝ) * (((K * r : ℕ) : ℝ) + 1)) := by
  have hδ_pos : 0 < 1 / p - 2 := by have : 2 < 1 / p := (lt_div_iff₀ hp0).2 (by linarith); linarith
  set N := K * r; have hr_pow : r + 1 ≤ 2 ^ r := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hN1_le : N + 1 ≤ 2 ^ (2 * r) := by
    have : N + 1 ≤ (r + 1) * (r + 1) := by dsimp only [N]; nlinarith [Nat.mul_le_mul_right r hrK]
    exact this.trans ((Nat.mul_le_mul hr_pow hr_pow).trans_eq (by rw [← pow_add, two_mul]))
  have hprod_nat : r * (N * (N + 1)) ≤ 2 ^ (5 * r) :=
    (Nat.mul_le_mul ((Nat.le_succ r).trans hr_pow)
      (Nat.mul_le_mul ((Nat.le_succ N).trans hN1_le) hN1_le)).trans_eq
      (by rw [← pow_add, ← pow_add]; congr 1; omega)
  have hprod_real :
      (r : ℝ) * (((N : ℕ) : ℝ) * (((N : ℕ) : ℝ) + 1)) ≤ (2 : ℝ) ^ ((5 * r : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hprod_nat
  have hexp_le : ((5 * r : ℕ) : ℝ) ≤ (N : ℝ) * (1 / p - 2) := by
    dsimp only [N]; push_cast
    exact (mul_le_mul_of_nonneg_right hKδ (Nat.cast_nonneg r)).trans_eq (by ring)
  have hpow_le : (2 : ℝ) ^ ((5 * r : ℕ) : ℝ) ≤ (radix m N : ℝ) ^ (1 / p - 2) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
      ((Real.rpow_mul (by norm_num) (N : ℝ) (1 / p - 2)).trans_le (Real.rpow_le_rpow (by positivity)
        (by rw [Real.rpow_natCast]; exact_mod_cast two_pow_le_radix hm N) hδ_pos.le))
  have hN_pos : 1 ≤ N := Nat.mul_le_mul hK1 (hK1.trans hrK)
  rw [le_div_iff₀ (by positivity)]; exact hprod_real.trans hpow_le

private lemma lacunary_sub_two_le_inv_p {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ((radix m N : ℝ) ^ (1 / p - 2)) / (((N : ℕ) : ℝ) * (((N : ℕ) : ℝ) + 1)) ≤
        ((radix m N : ℝ) ^ (1 / p - 2)) / (N : ℝ) ∧
      ((radix m N : ℝ) ^ (1 / p - 2)) / (N : ℝ) ≤ ((radix m N : ℝ) ^ (1 / p)) / (N : ℝ) := by
  have hrad1 : (1 : ℝ) ≤ (radix m N : ℝ) := by
    exact_mod_cast radix_pos (fun k ↦ lt_of_lt_of_le (by omega) (hm k)) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  exact ⟨div_le_div_of_nonneg_left (by positivity) hN_pos (by nlinarith),
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hrad1 (by linarith)) hN_pos.le⟩

private noncomputable def lacunaryR (m : ℕ → ℕ) (p c : ℝ) (K M : ℕ) : ℕ → ℕ
  | 0 => max K (2 ^ M)
  | s + 1 =>
    let prev := lacunaryR m p c K M s
    let Tprev := ((radix m (K * prev) : ℝ) ^ (1 / p)) / ((K * prev : ℕ) : ℝ)
    max (prev + 1)
      (max (2 ^ (M * (s + 2))) (Nat.floor (32 * (supBound m : ℝ) * Tprev / min c 1) + 1))

/-- Existence of a strictly increasing positive sequence `\alpha : ℕ → ℕ` satisfying `(8)`–`(10)`
(`\label{2}`, `G.Tuttberidze.tex:506-517, 653`) for
`0 < p < 1 / 2` and `0 < c` on a bounded Vilenkin group. -/
theorem exists_lacunaryAlpha {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {c : ℝ} (hc : 0 < c) :
    ∃ α : ℕ → ℕ,
      StrictMono α ∧ (∀ k, 1 ≤ α k) ∧ Summable (fun k : ℕ ↦ 1 / ((α k : ℝ) ^ p)) ∧
      (∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p < ⊤) ∧
      (∀ k : ℕ, 1 ≤ k →
        (supBound m : ℝ) * (∑ η ∈ Finset.range k, ((radix m (α η) : ℝ) ^ (1 / p)) / (α η : ℝ)) <
          ((radix m (α k) : ℝ) ^ (1 / p)) / (α k : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (supBound m : ℝ) * (∑ η ∈ Finset.range k, ((radix m (α η) : ℝ) ^ (1 / p)) / (α η : ℝ)) ≤
          2 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k →
        32 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (c * (α (k - 1) : ℝ)) <
          ((radix m (α k) : ℝ) ^ (1 / p - 2)) / ((α k : ℝ) * ((α k : ℝ) + 1))) ∧
      (∀ k : ℕ, 1 ≤ k →
        32 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) <
          ((radix m (α k) : ℝ) ^ (1 / p - 2)) / (α k : ℝ)) ∧
      (∀ k : ℕ, (k : ℝ) ≤ ((radix m (α k) : ℝ) ^ (1 / p - 2)) / ((α k : ℝ) * ((α k : ℝ) + 1))) := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
  have hsup2 : 2 ≤ supBound m := two_le_supBound hm hbdd
  have hsup_pos : (0 : ℝ) < (supBound m : ℝ) := by exact_mod_cast (by omega : 0 < supBound m)
  have hδ_pos : 0 < 1 / p - 2 := by have : 2 < 1 / p := (lt_div_iff₀ hp0).2 (by linarith); linarith
  let K : ℕ := max 1 (Nat.ceil (5 / (1 / p - 2))); have hK1 : 1 ≤ K := le_max_left _ _
  have hKδ : 5 ≤ (K : ℝ) * (1 / p - 2) :=
    (div_le_iff₀ hδ_pos).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  let M : ℕ := max 1 (Nat.ceil (1 / p))
  have hMp : 1 ≤ (M : ℝ) * p :=
    (div_le_iff₀ hp0).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  let r : ℕ → ℕ := lacunaryR m p c K M; let α : ℕ → ℕ := fun k ↦ K * r k
  have hr_mono : StrictMono r :=
    strictMono_nat_of_lt_succ fun s ↦ Nat.lt_of_succ_le (le_max_left (r s + 1) _)
  have hα_mono : StrictMono α := fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left (hr_mono hab) (by omega)
  have hrK : ∀ k, K ≤ r k := fun k ↦ (le_max_left K _).trans (hr_mono.monotone (Nat.zero_le k))
  have hα1 : ∀ k, 1 ≤ α k := fun k ↦ Nat.mul_pos hK1 (hK1.trans (hrK k))
  have hr_pow : ∀ k, 2 ^ (M * (k + 1)) ≤ r k := fun k ↦ by
    cases k with
    | zero => simp [r, lacunaryR]
    | succ s => exact (le_max_left _ _).trans (le_max_right (r s + 1) _)
  have hα_pow_p : ∀ k, (2 : ℝ) ^ (k + 1) ≤ (α k : ℝ) ^ p := fun k ↦ by
    rw [← Real.rpow_natCast, ← mul_one ((k + 1 : ℕ) : ℝ)]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hMp (Nat.cast_nonneg _))).trans ?_
    rw [← mul_assoc, mul_comm ((k + 1 : ℕ) : ℝ) (M : ℝ), Real.rpow_mul (by norm_num),
      ← Nat.cast_mul, Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (hr_pow k).trans (Nat.le_mul_of_pos_left _ hK1)) hp0.le
  have hsum_inv : Summable (fun k : ℕ ↦ 1 / ((α k : ℝ) ^ p)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      (one_div_le_one_div_of_le (by positivity) (hα_pow_p k)).trans_eq
        (by rw [← one_div_pow, pow_succ])) (summable_geometric_two.mul_right (1 / 2 : ℝ))
  have htsum_lt : (∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p) < ⊤ := by
    have hterm : (fun k : ℕ ↦ ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p) =
        fun k : ℕ ↦ ENNReal.ofReal ((supBound m : ℝ) ^ p * (1 / ((α k : ℝ) ^ p))) := by
      ext k; have hnn : 0 ≤ (supBound m : ℝ) / (α k : ℝ) := by positivity
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn,
        ENNReal.ofReal_rpow_of_nonneg hnn hp0.le, Real.div_rpow (by positivity) (by positivity),
        div_eq_mul_one_div]
    rw [hterm]; exact (hsum_inv.mul_left ((supBound m : ℝ) ^ p)).tsum_ofReal_lt_top
  let T : ℕ → ℝ := fun k ↦ ((radix m (α k) : ℝ) ^ (1 / p)) / (α k : ℝ)
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by
    dsimp only [T]; have := radix_pos hmpos (α k); have := hα1 k; positivity
  have hmc_pos : 0 < min c 1 := lt_min hc zero_lt_one
  have hstep_r : ∀ s, 32 * (supBound m : ℝ) * T s / min c 1 < (r (s + 1) : ℝ) := fun s ↦
    (Nat.lt_floor_add_one _).trans_le (by
      exact_mod_cast (show
        Nat.floor (32 * (supBound m : ℝ) * T s / min c 1) + 1 ≤ lacunaryR m p c K M (s + 1) from
          (le_max_right _ _).trans (le_max_right (lacunaryR m p c K M s + 1) _)))
  have hstep_rad : ∀ k, (r k : ℝ) ≤
      ((radix m (α k) : ℝ) ^ (1 / p - 2)) / ((α k : ℝ) * ((α k : ℝ) + 1)) :=
    fun k ↦ lacunary_radix_step_bound hm hp0 hp2 hK1 hKδ (hrK k)
  have hstep_T : ∀ s, 2 * (supBound m : ℝ) * T s < T (s + 1) := fun s ↦ by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * (supBound m : ℝ) * T s)
      hmc_pos (min_le_right c 1)
    have h1 : 2 * (supBound m : ℝ) * T s ≤ 32 * (supBound m : ℝ) * T s / min c 1 := by
      have := mul_pos hsup_pos (hT_pos s); linarith
    have h2 := lacunary_sub_two_le_inv_p hm p (hα1 (s + 1))
    exact (h1.trans_lt (hstep_r s)).trans_le ((hstep_rad (s + 1)).trans (h2.1.trans h2.2))
  have hsum_T_le : ∀ s : ℕ, ∑ η ∈ Finset.range (s + 1), T η ≤ 2 * T s := fun s ↦ by
    induction s with
    | zero => rw [Finset.sum_range_one]; linarith [hT_pos 0]
    | succ s ih =>
      have : (2 : ℝ) ≤ (supBound m : ℝ) := by exact_mod_cast hsup2
      have : 2 * T s ≤ (supBound m : ℝ) * (2 * T s) := by nlinarith [hT_pos s]
      rw [Finset.sum_range_succ]; linarith [hstep_T s]
  refine ⟨α, hα_mono, hα1, hsum_inv, htsum_lt, ?_, ?_, ?_, ?_,
    fun k ↦ (Nat.cast_le.2 (hr_mono.id_le k)).trans (hstep_rad k)⟩
  · intro k hk; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (mul_le_mul_of_nonneg_left (hsum_T_le s) hsup_pos.le).trans_lt
      (by convert hstep_T s using 1; ring)
  · intro k hk; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left (hsum_T_le s) hsup_pos.le).trans_eq (by dsimp only [T]; ring)
  · intro k hk; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
    have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * (supBound m : ℝ) * T s)
      hmc_pos (min_le_left c 1)
    exact (((show 32 * (supBound m : ℝ) * ((radix m (α s) : ℝ) ^ (1 / p)) / (c * (α s : ℝ)) =
      32 * (supBound m : ℝ) * T s / c by dsimp only [T]; ring).trans_le hle).trans_lt
        (hstep_r s)).trans_le (hstep_rad (s + 1))
  · intro k hk; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
    have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ 32 * (supBound m : ℝ) * T s)
      hmc_pos (min_le_right c 1)
    exact (((show 32 * (supBound m : ℝ) * ((radix m (α s) : ℝ) ^ (1 / p)) / (α s : ℝ) =
      32 * (supBound m : ℝ) * T s / 1 by dsimp only [T]; ring).trans_le hle).trans_lt
        (hstep_r s)).trans_le ((hstep_rad (s + 1)).trans (lacunary_sub_two_le_inv_p hm p (hα1 _)).1)

/-! ### Section 3: Atomic divergence martingale `(11)` and Fourier coefficients `(12)` -/

/-- Coefficient `\lambda_k = \lambda / \alpha_k` in `\label{77}` (`G.Tuttberidze.tex:535`). -/
noncomputable def divergenceCoeff (m : ℕ → ℕ) (α : ℕ → ℕ) (k : ℕ) : ℝ :=
  (supBound m : ℝ) / (α k : ℝ)

/-- Definitional unfolding of `divergenceCoeff`. -/
theorem divergenceCoeff_def (m : ℕ → ℕ) (α : ℕ → ℕ) (k : ℕ) :
    divergenceCoeff m α k = (supBound m : ℝ) / (α k : ℝ) := by rfl

/-- Atom `a_k = (M_{\alpha_k}^{1 / p - 1} / \lambda)(D_{M_{\alpha_k + 1}} - D_{M_{\alpha_k}})`
in `\label{77}` (`G.Tuttberidze.tex:536`). -/
noncomputable def divergenceAtom (m : ℕ → ℕ) (p : ℝ) (α : ℕ → ℕ) (k : ℕ) (x : Group m) : ℂ :=
  (((radix m (α k) : ℝ) ^ (1 / p - 1) / (supBound m : ℝ) : ℝ) : ℂ) *
    (dirichletKernel m (radix m (α k + 1)) x - dirichletKernel m (radix m (α k)) x)

/-- Definitional unfolding of `divergenceAtom`. -/
theorem divergenceAtom_def (m : ℕ → ℕ) (p : ℝ) (α : ℕ → ℕ) (k : ℕ) (x : Group m) :
    divergenceAtom m p α k x =
      (((radix m (α k) : ℝ) ^ (1 / p - 1) / (supBound m : ℝ) : ℝ) : ℂ) *
        (dirichletKernel m (radix m (α k + 1)) x - dirichletKernel m (radix m (α k)) x) := by rfl

private lemma partialSum_divergenceAtom {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (α : ℕ → ℕ) (k j : ℕ) (x : Group m) :
    partialSum m hm j (divergenceAtom m p α k) x =
      (((radix m (α k) : ℝ) ^ (1 / p - 1) / (supBound m : ℝ) : ℝ) : ℂ) *
        (dirichletKernel m (min j (radix m (α k + 1))) x -
          dirichletKernel m (min j (radix m (α k))) x) := by
  change partialSum m hm j ((((radix m (α k) : ℝ) ^ (1 / p - 1) / (supBound m : ℝ) : ℝ) : ℂ) •
    (dirichletKernel m (radix m (α k + 1)) - dirichletKernel m (radix m (α k)))) x = _
  rw [partialSum_smul, partialSum_sub hm j (integrable_dirichletKernel m hm (radix m (α k + 1)))
    (integrable_dirichletKernel m hm (radix m (α k))) x,
    partialSum_dirichletKernel, partialSum_dirichletKernel]

private lemma norm_partialSum_divergenceAtom_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) (p : ℝ) (α : ℕ → ℕ) (k j : ℕ) (x : Group m) :
    ‖partialSum m hm j (divergenceAtom m p α k) x‖ ≤ (radix m (α k) : ℝ) ^ (1 / p) := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hsup2 : 2 ≤ supBound m := two_le_supBound hm hbdd
  have hsup_pos : (0 : ℝ) < (supBound m : ℝ) := by exact_mod_cast (by omega : 0 < supBound m)
  have hrad_pos : (0 : ℝ) < (radix m (α k) : ℝ) := Nat.cast_pos.2 (radix_pos hmpos (α k))
  have hdiff_le : min j (radix m (α k + 1)) - min j (radix m (α k)) ≤ supBound m * radix m (α k) :=
    (Nat.sub_le _ _).trans ((min_le_right _ _).trans
      ((radix_succ m (α k)).trans_le (Nat.mul_le_mul_right _ (le_supBound hbdd (α k)))))
  have hnorm_sub : ‖dirichletKernel m (min j (radix m (α k + 1))) x -
        dirichletKernel m (min j (radix m (α k))) x‖ ≤ (supBound m : ℝ) * (radix m (α k) : ℝ) := by
    rw [dirichletKernel_def, dirichletKernel_def,
      ← Finset.sum_Ico_eq_sub _ (min_le_min_left j (radix_le_radix hmpos (Nat.le_succ (α k))))]
    have hsum : ‖∑ r ∈ Finset.Ico (min j (radix m (α k))) (min j (radix m (α k + 1))),
        vilenkinFun m r x‖ ≤ ((min j (radix m (α k + 1)) - min j (radix m (α k)) : ℕ) : ℝ) :=
      (norm_sum_le _ _).trans_eq (by
        simp only [norm_vilenkinFun, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one])
    exact hsum.trans (by exact_mod_cast hdiff_le)
  rw [partialSum_divergenceAtom hm p α k j x, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hnorm_sub (by positivity)).trans_eq ?_
  field_simp [hsup_pos.ne']; rw [← Real.rpow_add_one hrad_pos.ne', sub_add_cancel]

/-- Each `divergenceAtom m p α k` is a mean-zero Vilenkin `p`-atom on `zeroCylinder m (α k)`. -/
theorem isMeanZeroPAtom_divergenceAtom {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp : 0 < p) (α : ℕ → ℕ) (k : ℕ) :
    IsMeanZeroPAtom m hm p (divergenceAtom m p α k) := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hint : Integrable (divergenceAtom m p α k) (haarMeasure m hm) :=
    ((integrable_dirichletKernel m hm (radix m (α k + 1))).sub
      (integrable_dirichletKernel m hm (radix m (α k)))).const_mul _
  have hsupp : ∀ x ∉ zeroCylinder m (α k), divergenceAtom m p α k x = 0 := fun x hx ↦ by
    have hx1 : x ∉ zeroCylinder m (α k + 1) := fun h ↦
      hx (mem_zeroCylinder_iff.2 fun j hj ↦ mem_zeroCylinder_iff.1 h j (Nat.lt_succ_of_lt hj))
    rw [divergenceAtom_def, dirichletKernel_radix_of_notMem hm hx1,
      dirichletKernel_radix_of_notMem hm hx, sub_self, mul_zero]
  have hint_dir : ∀ N : ℕ, ∫ x, dirichletKernel m (radix m N) x ∂haarMeasure m hm = 1 := fun N ↦ by
    have h0 := fourierCoeff_dirichletKernel hm (radix m N) 0
    rw [ite_eq_left (radix_pos hmpos N)] at h0; simpa [fourierCoeff_def, vilenkinFun_zero] using h0
  have hsetInt : ∫ x in zeroCylinder m (α k), divergenceAtom m p α k x ∂haarMeasure m hm = 0 := by
    rw [← integral_indicator (measurableSet_zeroCylinder m (α k)),
      Set.indicator_eq_self.2 fun x hx ↦ by_contra fun hnot ↦ hx (hsupp x hnot)]
    change ∫ x, (((radix m (α k) : ℝ) ^ (1 / p - 1) / (supBound m : ℝ) : ℝ) : ℂ) *
      (dirichletKernel m (radix m (α k + 1)) x - dirichletKernel m (radix m (α k)) x)
      ∂haarMeasure m hm = 0
    rw [integral_const_mul, integral_sub (integrable_dirichletKernel m hm (radix m (α k + 1)))
      (integrable_dirichletKernel m hm (radix m (α k))), hint_dir _, hint_dir _, sub_self, mul_zero]
  have hpt : ∀ x, ‖divergenceAtom m p α k x‖ ≤ (radix m (α k) : ℝ) ^ (1 / p) := fun x ↦ by
    rw [← show partialSum m hm (radix m (α k + 1)) (divergenceAtom m p α k) x =
        divergenceAtom m p α k x by rw [partialSum_divergenceAtom hm p α k _ x, min_self,
          min_eq_right (radix_le_radix hmpos (Nat.le_succ (α k))), divergenceAtom_def]]
    exact norm_partialSum_divergenceAtom_le hm hbdd p α k _ x
  refine ⟨hp, hint, ⟨zeroCylinder m (α k), isVilenkinInterval_zeroCylinder hm (α k),
    hsupp, hsetInt, ?_⟩⟩
  rw [haarMeasure_zeroCylinder hm (α k), ENNReal.rpow_neg, ← ENNReal.inv_rpow, inv_inv,
    ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.2 hp.le)]
  simpa using eLpNorm_le_of_ae_bound (p := ∞) hint.aestronglyMeasurable (ae_of_all _ hpt)

/-- Divergence martingale `\sum_{k=0}^\infty \lambda_k S_{M_n} a_k` (`\label{55}`, line 529). -/
noncomputable def divergenceMartingale (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (α : ℕ → ℕ) (n : ℕ) (x : Group m) : ℂ :=
  ∑' k : ℕ, (divergenceCoeff m α k : ℂ) *
    partialSum m hm (radix m n) (divergenceAtom m p α k) x

/-- Definitional unfolding of `divergenceMartingale`. -/
theorem divergenceMartingale_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (α : ℕ → ℕ) (n : ℕ) (x : Group m) :
    divergenceMartingale m hm p α n x = ∑' k : ℕ, (divergenceCoeff m α k : ℂ) *
      partialSum m hm (radix m n) (divergenceAtom m p α k) x := by rfl

/-- Finite-sum representation `(11)` (`\label{55}`, `G.Tuttberidze.tex:529`). -/
theorem divergenceMartingale_eq_sum_filter {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    {α : ℕ → ℕ} (hα_mono : StrictMono α) (n : ℕ) (x : Group m) :
    divergenceMartingale m hm p α n x =
      ∑ k ∈ (Finset.range n).filter (fun k ↦ α k < n),
        (divergenceCoeff m α k : ℂ) * divergenceAtom m p α k x := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  rw [divergenceMartingale_def]
  have hterm : ∀ k : ℕ, partialSum m hm (radix m n) (divergenceAtom m p α k) x =
      if α k < n then divergenceAtom m p α k x else 0 := fun k ↦ by
    rw [partialSum_divergenceAtom hm p α k (radix m n) x]
    by_cases hkn : α k < n
    · have h1 := radix_le_radix hmpos hkn
      rw [ite_eq_left hkn, min_eq_right h1,
        min_eq_right ((radix_le_radix hmpos (Nat.le_succ (α k))).trans h1), divergenceAtom_def]
    · have h1 := radix_le_radix hmpos (not_lt.1 hkn)
      rw [ite_eq_right hkn, min_eq_left (h1.trans (radix_le_radix hmpos (Nat.le_succ (α k)))),
        min_eq_left h1, sub_self, mul_zero]
  rw [tsum_eq_sum (s := (Finset.range n).filter (fun k ↦ α k < n))]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [hterm k, ite_eq_left (Finset.mem_filter.1 hk).2]
  · intro k hk
    have hnot : ¬ α k < n := fun hlt ↦
      hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_lt (hα_mono.id_le k) hlt), hlt⟩)
    rw [hterm k, ite_eq_right hnot, mul_zero]

/-- By Proposition 1, `divergenceMartingale` lies in `H_p(G_m)` (`0 < p ≤ 1`). -/
theorem memMartingaleHardy_divergenceMartingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (α : ℕ → ℕ)
    (hμ : ∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p < ⊤) :
    MemMartingaleHardy m hm p (divergenceMartingale m hm p α) :=
  (memMartingaleHardy_of_meanZeroAtomic hm hp0 hp1
    (fun k ↦ isMeanZeroPAtom_divergenceAtom hm hbdd hp0 α k) hμ).1

private lemma fourierCoeff_finsetSum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {ι : Type*} (s : Finset ι)
    {g : ι → Group m → ℂ} (hg : ∀ i ∈ s, Integrable (g i) (haarMeasure m hm)) (j : ℕ) :
    fourierCoeff m hm (fun x ↦ ∑ i ∈ s, g i x) j = ∑ i ∈ s, fourierCoeff m hm (g i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierCoeff_def]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; change fourierCoeff m hm (g a + fun x ↦ ∑ i ∈ s, g i x) j = _
    rw [fourierCoeff_add hm (hg a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) j,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma partialSum_finsetSum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {ι : Type*} (s : Finset ι)
    {g : ι → Group m → ℂ} (hg : ∀ i ∈ s, Integrable (g i) (haarMeasure m hm)) (n : ℕ)
    (x : Group m) :
    partialSum m hm n (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, partialSum m hm n (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialSum_def, fourierCoeff_def]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; change partialSum m hm n (g a + fun y ↦ ∑ i ∈ s, g i y) x = _
    rw [partialSum_add hm n (hg a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) x,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma fourierCoeff_coeff_mul_divergenceAtom {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) (p : ℝ) (α : ℕ → ℕ) (k j : ℕ) :
    fourierCoeff m hm (fun x ↦ (divergenceCoeff m α k : ℂ) * divergenceAtom m p α k x) j =
      if radix m (α k) ≤ j ∧ j < radix m (α k + 1) then
        (((radix m (α k) : ℝ) ^ (1 / p - 1) / (α k : ℝ) : ℝ) : ℂ) else 0 := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hsup2 : 2 ≤ supBound m := two_le_supBound hm hbdd
  have hsup_ne : (supBound m : ℝ) ≠ 0 := by exact_mod_cast (by omega : supBound m ≠ 0)
  let c : ℂ := (((radix m (α k) : ℝ) ^ (1 / p - 1) / (α k : ℝ) : ℝ) : ℂ)
  have hfun : (fun x ↦ (divergenceCoeff m α k : ℂ) * divergenceAtom m p α k x) =
      c • (dirichletKernel m (radix m (α k + 1)) - dirichletKernel m (radix m (α k))) := by
    ext x; simp only [divergenceCoeff_def, divergenceAtom_def, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, c, ← mul_assoc]
    congr 1; rw [← Complex.ofReal_mul]; congr 1; field_simp [hsup_ne]
  rw [hfun, fourierCoeff_smul,
    fourierCoeff_sub hm (integrable_dirichletKernel m hm (radix m (α k + 1)))
      (integrable_dirichletKernel m hm (radix m (α k))) j,
    fourierCoeff_dirichletKernel, fourierCoeff_dirichletKernel]
  by_cases hj1 : j < radix m (α k)
  · rw [ite_eq_left (lt_of_lt_of_le hj1 (radix_le_radix hmpos (Nat.le_succ (α k)))),
      ite_eq_left hj1, sub_self, mul_zero, ite_eq_right (fun h ↦ (not_le.2 hj1) h.1)]
  · by_cases hj2 : j < radix m (α k + 1)
    · rw [ite_eq_left hj2, ite_eq_right hj1, sub_zero, mul_one, ite_eq_left ⟨not_lt.1 hj1, hj2⟩]
    · rw [ite_eq_right hj2, ite_eq_right hj1, sub_self, mul_zero, ite_eq_right (fun h ↦ hj2 h.2)]

/-- Equation `(12)` (`\label{6}`, `G.Tuttberidze.tex:544`): exact martingale Fourier
coefficients. -/
theorem martingaleFourierCoeff_divergenceMartingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {α : ℕ → ℕ}
    (hα_mono : StrictMono α)
    (hμ : ∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p < ⊤) (j : ℕ) :
    (∀ k, radix m (α k) ≤ j → j < radix m (α k + 1) →
      martingaleFourierCoeff m hm (divergenceMartingale m hm p α) j =
        (((radix m (α k) : ℝ) ^ (1 / p - 1) / (α k : ℝ) : ℝ) : ℂ)) ∧
    ((∀ k, ¬ (radix m (α k) ≤ j ∧ j < radix m (α k + 1))) →
      martingaleFourierCoeff m hm (divergenceMartingale m hm p α) j = 0) := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hmart := (memMartingaleHardy_divergenceMartingale hm hbdd hp0 hp1 α hμ).2.1
  have hj_lt : j < radix m (j + 1) :=
    lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_pow_self (by norm_num : 1 < 2)))
      (two_pow_le_radix hm (j + 1))
  rw [← martingaleFourierCoeff_eq_of_lt_radix hm hmart hj_lt]
  let S := (Finset.range (j + 1)).filter (fun k ↦ α k < j + 1)
  have hsum_eq : divergenceMartingale m hm p α (j + 1) =
      fun x ↦ ∑ k ∈ S, (divergenceCoeff m α k : ℂ) * divergenceAtom m p α k x :=
    funext fun x ↦ divergenceMartingale_eq_sum_filter hm p hα_mono (j + 1) x
  rw [hsum_eq, fourierCoeff_finsetSum hm S
    (fun k _ ↦ (isMeanZeroPAtom_divergenceAtom hm hbdd hp0 α k).2.1.const_mul _) j]
  refine ⟨fun k hk1 hk2 ↦ ?_, fun hnone ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [fourierCoeff_coeff_mul_divergenceAtom hm hbdd p α k j, ite_eq_right (hnone k)]⟩
  have hαk_lt : α k < j + 1 := by
    by_contra hnot; have := radix_le_radix hmpos (not_lt.1 hnot); omega
  have hk_mem : k ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_lt (hα_mono.id_le k) hαk_lt), hαk_lt⟩
  rw [Finset.sum_eq_single k]
  · rw [fourierCoeff_coeff_mul_divergenceAtom hm hbdd p α k j, ite_eq_left ⟨hk1, hk2⟩]
  · intro r _ hrk; rw [fourierCoeff_coeff_mul_divergenceAtom hm hbdd p α r j]
    refine ite_eq_right fun ⟨hr1, hr2⟩ ↦ ?_
    rcases lt_trichotomy r k with hlt | rfl | hgt
    · have : radix m (α r + 1) ≤ radix m (α k) := radix_le_radix hmpos (hα_mono hlt); omega
    · exact hrk rfl
    · have : radix m (α k + 1) ≤ radix m (α r) := radix_le_radix hmpos (hα_mono hgt); omega
  · exact fun hnot ↦ absurd hk_mem hnot

/-! ### Section 4: Partial sum and $T$-mean estimates `(13)`–`(16)` and divergence theorems -/

/-- Equation `(13)` (`\label{8}`, `G.Tuttberidze.tex:578-608`): uniform upper bound on `S_j f(x)`
for `1 ≤ k` and `j ≤ radix m (α k)`. -/
theorem norm_martingalePartialSum_divergenceMartingale_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {α : ℕ → ℕ}
    (hα_mono : StrictMono α) (hα1 : ∀ k, 1 ≤ α k)
    (hμ : ∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p < ⊤)
    (hsum_le : ∀ k : ℕ, 1 ≤ k →
      (supBound m : ℝ) * (∑ η ∈ Finset.range k, ((radix m (α η) : ℝ) ^ (1 / p)) / (α η : ℝ)) ≤
        2 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ))
    {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ radix m (α k)) (x : Group m) :
    ‖martingalePartialSum m hm j (divergenceMartingale m hm p α) x‖ ≤
      4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hmart := (memMartingaleHardy_divergenceMartingale hm hbdd hp0 hp1 α hμ).2.1
  rw [martingalePartialSum_eq_partialSum hm hmart hj x]
  have hfilter : (Finset.range (α k)).filter (fun η ↦ α η < α k) = Finset.range k := by
    ext η; simp only [Finset.mem_filter, Finset.mem_range, hα_mono.lt_iff_lt, and_iff_right_iff_imp]
    exact fun hη ↦ lt_of_lt_of_le hη (hα_mono.id_le k)
  let g : ℕ → Group m → ℂ := fun η y ↦ (divergenceCoeff m α η : ℂ) * divergenceAtom m p α η y
  have hfk_eq : divergenceMartingale m hm p α (α k) = fun y ↦ ∑ η ∈ Finset.range k, g η y :=
    funext fun y ↦ by rw [divergenceMartingale_eq_sum_filter hm p hα_mono (α k) y, hfilter]
  rw [hfk_eq, partialSum_finsetSum hm (Finset.range k)
    (fun η _ ↦ (isMeanZeroPAtom_divergenceAtom hm hbdd hp0 α η).2.1.const_mul _) j x]
  have hterm_le : ∀ η ∈ Finset.range k, ‖partialSum m hm j (g η) x‖ ≤
      (supBound m : ℝ) * (((radix m (α η) : ℝ) ^ (1 / p)) / (α η : ℝ)) := fun η _ ↦ by
    have hα_pos : 0 < (α η : ℝ) := Nat.cast_pos.2 (hα1 η)
    change ‖partialSum m hm j ((divergenceCoeff m α η : ℂ) • divergenceAtom m p α η) x‖ ≤ _
    rw [partialSum_smul, norm_mul, divergenceCoeff_def, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_partialSum_divergenceAtom_le hm hbdd p α η j x)
      (by positivity)).trans_eq (by ring)
  have hu_nn : 0 ≤ (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) := by
    have := radix_pos hmpos (α (k - 1)); have := hα1 (k - 1); positivity
  refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans_eq
    (Finset.mul_sum ..).symm)).trans ((hsum_le k hk).trans ?_)
  have : 2 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) +
      2 * ((supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ)) =
      4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) := by ring
  linarith

/-- Lower bound `(15)` (`\label{100}`, `G.Tuttberidze.tex:618-631`) for `‖S_{M_{\alpha_k}+1} f‖`. -/
theorem norm_martingalePartialSum_divergenceMartingale_succ_ge {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {α : ℕ → ℕ} (hα_mono : StrictMono α) (hα1 : ∀ k, 1 ≤ α k)
    (hμ : ∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p < ⊤)
    (hsum_le : ∀ k : ℕ, 1 ≤ k →
      (supBound m : ℝ) * (∑ η ∈ Finset.range k, ((radix m (α η) : ℝ) ^ (1 / p)) / (α η : ℝ)) ≤
        2 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ))
    (hgap : ∀ k : ℕ, 1 ≤ k →
      32 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) <
        ((radix m (α k) : ℝ) ^ (1 / p - 2)) / (α k : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (x : Group m) :
    ((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ)) ≤
      ‖martingalePartialSum m hm (radix m (α k) + 1) (divergenceMartingale m hm p α) x‖ := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  let f := divergenceMartingale m hm p α
  have hsplit : martingalePartialSum m hm (radix m (α k) + 1) f x =
      martingalePartialSum m hm (radix m (α k)) f x +
        martingaleFourierCoeff m hm f (radix m (α k)) * vilenkinFun m (radix m (α k)) x := by
    rw [martingalePartialSum_def, Finset.sum_range_succ, ← martingalePartialSum_def]
  have hfc := (martingaleFourierCoeff_divergenceMartingale hm hbdd hp0 hp1 hα_mono hμ
    (radix m (α k))).1 k le_rfl (radix_strictMono hm (Nat.lt_succ_self (α k)))
  have hαk_pos : (0 : ℝ) < (α k : ℝ) := Nat.cast_pos.2 (hα1 k)
  have hrad_pos : (0 : ℝ) < (radix m (α k) : ℝ) := Nat.cast_pos.2 (radix_pos hmpos (α k))
  have hrad1 : (1 : ℝ) ≤ (radix m (α k) : ℝ) := by exact_mod_cast radix_pos hmpos (α k)
  have hterm_norm :
      ‖martingaleFourierCoeff m hm f (radix m (α k)) * vilenkinFun m (radix m (α k)) x‖ =
        ((radix m (α k) : ℝ) ^ (1 / p - 1)) / (α k : ℝ) := by
    rw [hfc, norm_mul, norm_vilenkinFun, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hprev_le := norm_martingalePartialSum_divergenceMartingale_le hm hbdd hp0 hp1 hα_mono hα1 hμ
    hsum_le hk le_rfl x
  have h12 := (hgap k hk).le.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hrad1 (by linarith : 1 / p - 2 ≤ 1 / p - 1)) hαk_pos.le)
  have htri : ((radix m (α k) : ℝ) ^ (1 / p - 1)) / (α k : ℝ) ≤
      ‖martingalePartialSum m hm (radix m (α k) + 1) f x‖ +
        ‖martingalePartialSum m hm (radix m (α k)) f x‖ := by
    rw [← hterm_norm, eq_sub_of_add_eq' hsplit.symm]; exact norm_sub_le _ _
  have hpos_term : 0 ≤ ((radix m (α k) : ℝ) ^ (1 / p - 1)) / (α k : ℝ) := by positivity
  have h3 : 4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) =
      (1 / 8 : ℝ) * (32 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) /
        (α (k - 1) : ℝ)) := by ring
  have hq : ((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ)) =
      (1 / 4 : ℝ) * (((radix m (α k) : ℝ) ^ (1 / p - 1)) / (α k : ℝ)) := by ring
  linarith

/-- Pointwise lower bound `(16)` (`\label{155aba}`,
`G.Tuttberidze.tex:559-638`) for `T_{M_{\alpha_k} + 2} f(x)`. -/
theorem norm_martingaleTMean_divergenceMartingale_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {q : ℕ → ℝ}
    (hq_nonneg : ∀ j, 0 ≤ q j) {α : ℕ → ℕ} (hα_mono : StrictMono α) (hα1 : ∀ k, 1 ≤ α k)
    (hμ : ∑' k : ℕ, ‖(((supBound m : ℝ) / (α k : ℝ) : ℝ) : ℂ)‖ₑ ^ p < ⊤)
    (hsum_le : ∀ k : ℕ, 1 ≤ k →
      (supBound m : ℝ) * (∑ η ∈ Finset.range k, ((radix m (α η) : ℝ) ^ (1 / p)) / (α η : ℝ)) ≤
        2 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ))
    (hgap : ∀ k : ℕ, 1 ≤ k →
      32 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) <
        ((radix m (α k) : ℝ) ^ (1 / p - 2)) / (α k : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (hQ_pos : 0 < sumWeight q (radix m (α k) + 2)) (x : Group m) :
    (q (radix m (α k) + 1) / sumWeight q (radix m (α k) + 2)) *
        (((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ))) -
      4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) ≤
      ‖martingaleTMean m hm q (radix m (α k) + 2) (divergenceMartingale m hm p α) x‖ := by
  let f := divergenceMartingale m hm p α; let M := radix m (α k); let Q := sumWeight q (M + 2)
  let I : ℂ := ((Q : ℝ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (M + 1),
    (q j : ℂ) * martingalePartialSum m hm j f x
  let II : ℂ := ((Q : ℝ) : ℂ)⁻¹ * ((q (M + 1) : ℂ) * martingalePartialSum m hm (M + 1) f x)
  have hdecomp : martingaleTMean m hm q (M + 2) f x = I + II := by
    rw [martingaleTMean_def, Finset.sum_range_succ, mul_add]
  let B : ℝ := 4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; have := radix_pos (fun r ↦ lt_of_lt_of_le (by omega) (hm r)) (α (k - 1))
    have := hα1 (k - 1); positivity
  have hI_le : ‖I‖ ≤ B := by
    dsimp only [I]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le]
    have hsum_norm : ‖∑ j ∈ Finset.range (M + 1), (q j : ℂ) * martingalePartialSum m hm j f x‖ ≤
        sumWeight q (M + 1) * B :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ q j * B) fun j hj ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq_nonneg j)]
        exact mul_le_mul_of_nonneg_left (norm_martingalePartialSum_divergenceMartingale_le hm hbdd
          hp0 hp1 hα_mono hα1 hμ hsum_le hk (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) x)
          (hq_nonneg j)).trans_eq (by rw [← Finset.sum_mul, sumWeight_def]))
    exact ((mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (sumWeight_mono hq_nonneg (Nat.le_succ (M + 1))) hB_nn) (by positivity))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hQ_pos.ne', one_mul])
  have hII_ge :
      (q (M + 1) / Q) * (((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ))) ≤ ‖II‖ := by
    dsimp only [II]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (hq_nonneg (M + 1)), ← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (norm_martingalePartialSum_divergenceMartingale_succ_ge hm hbdd
      hp0 hp1 hα_mono hα1 hμ hsum_le hgap hk x) (div_nonneg (hq_nonneg (M + 1)) hQ_pos.le)
  have htri : ‖II‖ ≤ ‖I + II‖ + ‖I‖ := by
    have h := norm_add_le (-I) (I + II); rwa [neg_add_cancel_left, norm_neg, add_comm] at h
  rw [hdecomp]; linarith

/-- Radix-scale ratio divergence criterion on `H_p(G_m)` for `0 < p < 1 / 2`: if `q ≥ 0`,
`0 < Q_{M_N + 2}`, and `q (M_N + 1) / Q_{M_N + 2} ≥ c / ((N + 1) * M_N)` for `N ≥ max 1 N₀`, then
`∃ f ∈ H_p(G_m)` with `\sup_n \|T_n f\|_{\mathrm{weak}\text{-}L_p} = \infty`. -/
theorem divergence_of_radix_ratio_lower {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {q : ℕ → ℝ}
    (hq_nonneg : ∀ k, 0 ≤ q k) {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hQ_pos : ∀ N : ℕ, max 1 N₀ ≤ N → 0 < sumWeight q (radix m N + 2))
    (hratio : ∀ N : ℕ, max 1 N₀ ≤ N →
      c / (((N : ℝ) + 1) * (radix m N : ℝ)) ≤ q (radix m N + 1) / sumWeight q (radix m N + 2)) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)) = ⊤ := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨α, hα_mono, hα1, _, hμ, _, hsum_le, hgap_c, hgap_1, hgrow⟩ :=
    exists_lacunaryAlpha hm hbdd hp0 hp2 hc
  let f := divergenceMartingale m hm p α
  refine ⟨f, memMartingaleHardy_divergenceMartingale hm hbdd hp0 hp1 α hμ, ?_⟩
  by_contra hne
  let S := ⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)
  let ε : ℝ := S.toReal + 1; let k : ℕ := max 1 (max N₀ (Nat.ceil ((16 / c) * ε)))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hkN : max 1 N₀ ≤ α k :=
    (max_le hk1 ((le_max_left _ _).trans (le_max_right 1 _))).trans (hα_mono.id_le k)
  have hk_ge_ε : ε ≤ (c / 16) * (k : ℝ) := by
    have hceil : (16 / c) * ε ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_right 1 _)))
    have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ c / 16)
    rwa [show (c / 16) * ((16 / c) * ε) = ε by field_simp [hc.ne']] at hmul
  have hpt : ∀ x : Group m,
      (c / 8) * (k : ℝ) ≤ ‖martingaleTMean m hm q (radix m (α k) + 2) f x‖ := fun x ↦ by
    have hT_ge := norm_martingaleTMean_divergenceMartingale_ge hm hbdd hp0 hp1 hq_nonneg hα_mono
      hα1 hμ hsum_le hgap_1 hk1 (hQ_pos (α k) hkN) x
    have hαk_pos : (0 : ℝ) < (α k : ℝ) := Nat.cast_pos.2 (hα1 k)
    have hrad_pos : (0 : ℝ) < (radix m (α k) : ℝ) := Nat.cast_pos.2 (radix_pos hmpos (α k))
    have hterm1 : (c / 4) * (((radix m (α k) : ℝ) ^ (1 / p - 2)) /
          ((α k : ℝ) * ((α k : ℝ) + 1))) ≤
        (q (radix m (α k) + 1) / sumWeight q (radix m (α k) + 2)) *
          (((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right (hratio (α k) hkN)
        (by positivity : 0 ≤ ((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ)))
      have hpow : (radix m (α k) : ℝ) ^ (1 / p - 1) =
          (radix m (α k) : ℝ) ^ (1 / p - 2) * (radix m (α k) : ℝ) := by
        rw [← Real.rpow_add_one hrad_pos.ne']; congr 1; ring
      rwa [show (c / (((α k : ℝ) + 1) * (radix m (α k) : ℝ))) *
          (((radix m (α k) : ℝ) ^ (1 / p - 1)) / (4 * (α k : ℝ))) =
        (c / 4) * (((radix m (α k) : ℝ) ^ (1 / p - 2)) / ((α k : ℝ) * ((α k : ℝ) + 1))) by
          rw [hpow]; field_simp [hrad_pos.ne', hαk_pos.ne']] at hmul
    have hterm2 : 4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) ≤
        (c / 8) * (((radix m (α k) : ℝ) ^ (1 / p - 2)) / ((α k : ℝ) * ((α k : ℝ) + 1))) := by
      have hmul := mul_le_mul_of_nonneg_left (hgap_c k hk1).le (by positivity : 0 ≤ c / 8)
      rwa [show (c / 8) * (32 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) /
          (c * (α (k - 1) : ℝ))) =
        4 * (supBound m : ℝ) * ((radix m (α (k - 1)) : ℝ) ^ (1 / p)) / (α (k - 1) : ℝ) by
          field_simp [hc.ne']; ring] at hmul
    have hterm3 := mul_le_mul_of_nonneg_left (hgrow k) (by positivity : 0 ≤ c / 8)
    linarith
  have hle_S : ENNReal.ofReal ε ≤ ENNReal.ofReal S.toReal := by
    rw [ENNReal.ofReal_toReal hne]
    exact ((ENNReal.ofReal_le_ofReal (by linarith)).trans
      (ofReal_half_le_eWeakLpNorm_of_forall_ge hm p (by positivity) hpt)).trans
      (le_iSup (fun n : ℕ ↦ eWeakLpNorm m hm p (martingaleTMean m hm q n f)) (radix m (α k) + 2))
  have hreal_le : ε ≤ S.toReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle_S
  dsimp only [ε] at hreal_le; linarith

/-- Theorem 1 b) (`\label{theorem1}`, `G.Tuttberidze.tex:395-403`), sharp repair `0 < c` for `(6)`:
if `0 < p < 1 / 2` and `q ≥ 0` is non-increasing with `q (n + 1) / Q_{n + 2} ≥ c / n` (`n ≥ 1`),
then `∃ f ∈ H_p(G_m)` with `\sup_n \|T_n f\|_{\mathrm{weak}\text{-}L_p} = \infty`. -/
theorem theorem1_part_b {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {q : ℕ → ℝ} (hq_anti : Antitone q)
    (hq_nonneg : ∀ k, 0 ≤ q k) {c : ℝ} (hc : 0 < c)
    (hcond : ∀ n : ℕ, 1 ≤ n → c / (n : ℝ) ≤ q (n + 1) / sumWeight q (n + 2)) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)) = ⊤ := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hq0 : 0 < q 0 := by
    have h1 := hcond 1 le_rfl
    have hq2 : 0 < q 2 := lt_of_le_of_ne (hq_nonneg 2) fun h0 ↦ by
      rw [← h0, zero_div] at h1; norm_num at h1; linarith
    exact hq2.trans_le (hq_anti (Nat.zero_le 2))
  refine divergence_of_radix_ratio_lower hm hbdd hp0 hp2 hq_nonneg hc (N₀ := 1)
    (fun N _ ↦ sumWeight_pos_of_pos_zero hq_nonneg hq0 (by omega)) (fun N _ ↦ ?_)
  have hM1 : 1 ≤ radix m N := radix_pos hmpos N
  have hM_pos : (0 : ℝ) < (radix m N : ℝ) := Nat.cast_pos.2 hM1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  exact ((div_le_div_of_nonneg_left hc.le (by positivity)
    (mul_le_mul_of_nonneg_right hN1 hM_pos.le)).trans_eq (by rw [one_mul])).trans
      (hcond (radix m N) hM1)

/-- Theorem 2 b) (`\label{theorem2}`, `G.Tuttberidze.tex:440-445, 694-709`): for `0 < p < 1 / 2`
and any non-decreasing non-negative `q` with `∃ k₀, 0 < q k₀`, `∃ f ∈ H_p(G_m)` with
`\sup_n \|T_n f\|_{\mathrm{weak}\text{-}L_p} = \infty`. -/
theorem theorem2_part_b {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {q : ℕ → ℝ} (hq_mono : Monotone q)
    (hq_nonneg : ∀ k, 0 ≤ q k) (hq_pos : ∃ k₀, 0 < q k₀) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)) = ⊤ := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  obtain ⟨k₀, hk₀⟩ := hq_pos
  have hq_pos_rad : ∀ N : ℕ, max 1 k₀ ≤ N → 0 < q (radix m N + 1) := fun N hN ↦
    hk₀.trans_le (hq_mono (((le_max_right 1 k₀).trans hN).trans
      (((Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))).trans (two_pow_le_radix hm N)).trans
        (Nat.le_succ _))))
  have hQ_pos : ∀ N : ℕ, max 1 k₀ ≤ N → 0 < sumWeight q (radix m N + 2) := fun N hN ↦ by
    rw [sumWeight_succ, sumWeight_def]
    linarith [hq_pos_rad N hN, Finset.sum_nonneg (s := Finset.range (radix m N + 1)) fun j _ ↦
      hq_nonneg j]
  refine divergence_of_radix_ratio_lower hm hbdd hp0 hp2 hq_nonneg
    (c := 1 / 3) (by norm_num) (N₀ := k₀) hQ_pos (fun N hN ↦ ?_)
  set M := radix m N; have hM1 : 1 ≤ M := radix_pos hmpos N
  have hM1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM1
  have hq_pos_M : 0 < q (M + 1) := hq_pos_rad N hN
  have hQ_le : sumWeight q (M + 2) ≤ ((M : ℝ) + 2) * q (M + 1) := by
    rw [sumWeight_def]
    exact (Finset.sum_le_sum (g := fun _ ↦ q (M + 1)) fun j hj ↦
      hq_mono (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  calc (1 / 3 : ℝ) / (((N : ℝ) + 1) * (M : ℝ))
      ≤ (1 / 3 : ℝ) / (1 * (M : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hN1 hM_pos.le)
    _ = 1 / (3 * (M : ℝ)) := by ring
    _ ≤ 1 / ((M : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = q (M + 1) / (((M : ℝ) + 2) * q (M + 1)) := by field_simp [hq_pos_M.ne']
    _ ≤ q (M + 1) / sumWeight q (M + 2) := div_le_div_of_nonneg_left hq_pos_M.le (hQ_pos N hN) hQ_le

/-! ### Section 5: Concrete weight ratio lower bounds and Corollaries 0 and 4 -/

/-- Exact ratio and lower bound for `invCesaroWeight α` (`0 < α ≤ 1`, `n ≥ 1`). -/
theorem invCesaroWeight_div_sumWeight_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (α / 3) / (n : ℝ) ≤ invCesaroWeight α (n + 1) / sumWeight (invCesaroWeight α) (n + 2) := by
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbinom_pos : 0 < cesaroBinom α n := cesaroBinom_pos (by linarith) n
  have hratio_eq : invCesaroWeight α (n + 1) / sumWeight (invCesaroWeight α) (n + 2) =
      α / (α + ((n + 1 : ℕ) : ℝ)) := by
    rw [invCesaroWeight_def, sumWeight_invCesaroWeight_succ α (n + 1), cesaroBinom_succ α n]
    have hpos1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : α + ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos1; rw [mul_div_assoc', natCast_succ_mul_cesaroBinom_sub_one α n]
    field_simp [hbinom_pos.ne', hpos1, hpos2]
  rw [hratio_eq]
  exact (show (α / 3) / (n : ℝ) = α / (3 * (n : ℝ)) by ring).trans_le
    (div_le_div_of_nonneg_left hα0.le (by positivity) (by push_cast; linarith))

private lemma rpow_step_diff_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (α - 1) ≤ (1 / α) * (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun x hx ↦
    (Real.continuousAt_rpow_const x α (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ α) (α * x ^ (α - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α) _ hlt hcont hderiv
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hle := Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith : α - 1 ≤ 0)
  have hmul := mul_le_mul_of_nonneg_left (hslope ▸ mul_le_mul_of_nonneg_left hle hα0.le)
    (by positivity : 0 ≤ 1 / α)
  rwa [show (1 / α) * (α * ((k + 1 : ℕ) : ℝ) ^ (α - 1)) = ((k + 1 : ℕ) : ℝ) ^ (α - 1) by
    field_simp [hα0.ne']] at hmul

private lemma sumWeight_powerTWeight_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    sumWeight (powerTWeight α) (n + 2) ≤ (4 / α) * (((n + 1 : ℕ) : ℝ) ^ α) := by
  have htele : ∀ m : ℕ,
      sumWeight (powerTWeight α) (m + 2) ≤ 2 + (1 / α) * (((m + 1 : ℕ) : ℝ) ^ α - 1) := fun m ↦ by
    induction m with
    | zero => rw [sumWeight_succ, sumWeight_one]; norm_num
    | succ m ih =>
      rw [sumWeight_succ (powerTWeight α) (m + 2), powerTWeight_succ]
      linarith [rpow_step_diff_ge hα0 hα1 (Nat.succ_pos m)]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ α :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) hα0.le
  have h2α : (1 : ℝ) ≤ 1 / α := one_le_one_div hα0 hα1
  have h2 : (2 : ℝ) ≤ (2 / α) * (((n + 1 : ℕ) : ℝ) ^ α) := by
    have := mul_le_mul (by linarith : (2 : ℝ) ≤ 2 * (1 / α)) h1 zero_le_one (by positivity)
    rw [← div_eq_mul_one_div] at this; linarith
  have h3 : (1 / α) * (((n + 1 : ℕ) : ℝ) ^ α - 1) ≤ (2 / α) * (((n + 1 : ℕ) : ℝ) ^ α) := by
    nlinarith [one_div_pos.2 hα0, (show (2 / α) = 2 * (1 / α) by ring)]
  linarith [htele n, show (2 / α) * (((n + 1 : ℕ) : ℝ) ^ α) + (2 / α) * (((n + 1 : ℕ) : ℝ) ^ α) =
    (4 / α) * (((n + 1 : ℕ) : ℝ) ^ α) by ring]

/-- Ratio lower bound for `powerTWeight α` (`0 < α ≤ 1`, `n ≥ 1`). -/
theorem powerTWeight_div_sumWeight_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (α / 8) / (n : ℝ) ≤ powerTWeight α (n + 1) / sumWeight (powerTWeight α) (n + 2) := by
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hQ_pos : 0 < sumWeight (powerTWeight α) (n + 2) :=
    sumWeight_pos_of_pos_zero (fun k ↦ (powerTWeight_pos α k).le) (by simp) (by omega)
  have hpow : ((n + 1 : ℕ) : ℝ) ^ α = ((n + 1 : ℕ) : ℝ) ^ (α - 1) * ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_add_one hn1_pos.ne', sub_add_cancel]
  calc (α / 8) / (n : ℝ) = (α / 4) / (2 * (n : ℝ)) := by ring
    _ ≤ (α / 4) / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn1_pos (by push_cast; linarith)
    _ = ((n + 1 : ℕ) : ℝ) ^ (α - 1) / ((4 / α) * (((n + 1 : ℕ) : ℝ) ^ α)) := by
        rw [hpow]; have : ((n + 1 : ℕ) : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
        field_simp [hα0.ne', hn1_pos.ne', this]
    _ ≤ powerTWeight α (n + 1) / sumWeight (powerTWeight α) (n + 2) := by
        rw [powerTWeight_succ]
        exact div_le_div_of_nonneg_left (by positivity) hQ_pos (sumWeight_powerTWeight_le hα0 hα1 n)

private lemma sumWeight_rieszLogWeight_le (n : ℕ) :
    sumWeight rieszLogWeight (n + 2) ≤ 2 + Real.log ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => rw [sumWeight_succ, sumWeight_one]; norm_num
  | succ n ih =>
    rw [sumWeight_succ rieszLogWeight (n + 2), rieszLogWeight_succ]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
    set t : ℝ := ((n + 1 + 1 : ℕ) : ℝ)⁻¹
    have h1t : 1 - t = ((n + 1 : ℕ) : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) := by
      dsimp only [t]; push_cast; field_simp [hn2_pos.ne']; ring
    have hlog := (Real.log_le_iff_le_exp (div_pos hn1_pos hn2_pos)).2
      (by rw [← h1t]; linarith [Real.add_one_le_exp (-t)])
    rw [Real.log_div hn1_pos.ne' hn2_pos.ne'] at hlog; linarith

/-- Radix-scale ratio lower bound for `rieszLogWeight` on a bounded Vilenkin group (`N ≥ 1`). -/
theorem rieszLogWeight_radix_div_sumWeight_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (4 * (1 + Real.log (supBound m : ℝ)))) / (((N : ℝ) + 1) * (radix m N : ℝ)) ≤
      rieszLogWeight (radix m N + 1) / sumWeight rieszLogWeight (radix m N + 2) := by
  have hmpos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le (by omega) (hm r)
  have hsup2 : 2 ≤ supBound m := two_le_supBound hm hbdd
  have hlog_sup_nn : 0 ≤ Real.log (supBound m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ supBound m))
  have hrad_le_pow : ∀ k : ℕ, radix m k ≤ supBound m ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [radix_succ, pow_succ']; exact Nat.mul_le_mul (le_supBound hbdd k) ih
  set M := radix m N; have hM1 : 1 ≤ M := radix_pos hmpos N
  have hM1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM1
  have hM1_le : M + 1 ≤ supBound m ^ (N + 1) :=
    (by omega : M + 1 ≤ 2 * M).trans ((Nat.mul_le_mul_right M hsup2).trans
      ((Nat.mul_le_mul_left _ (hrad_le_pow N)).trans_eq (pow_succ' (supBound m) N).symm))
  have hlog_le : Real.log ((M + 1 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * Real.log (supBound m : ℝ) :=
    (Real.log_le_log (by positivity) (Nat.cast_le.2 hM1_le)).trans_eq
      (by push_cast; rw [Real.log_pow]; push_cast; rfl)
  have hQ_pos : 0 < sumWeight rieszLogWeight (M + 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_sumWeight_rieszLogWeight (by omega))
  have hQ_le : sumWeight rieszLogWeight (M + 2) ≤
      2 * (1 + Real.log (supBound m : ℝ)) * ((N : ℝ) + 1) := by
    have h1 := sumWeight_rieszLogWeight_le M; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hq_ge : (2 * (M : ℝ))⁻¹ ≤ rieszLogWeight (M + 1) := by
    rw [rieszLogWeight_succ]; refine inv_anti₀ (by positivity) ?_; push_cast; linarith
  exact (show (1 / (4 * (1 + Real.log (supBound m : ℝ)))) / (((N : ℝ) + 1) * (M : ℝ)) =
    (2 * (M : ℝ))⁻¹ / (2 * (1 + Real.log (supBound m : ℝ)) * ((N : ℝ) + 1)) by
      field_simp [hM_pos.ne']; ring).trans_le
    (div_le_div₀ (rieszLogWeight_succ_pos M).le hq_ge hQ_pos hQ_le)

/-- Any operator `T` mapping some `f ∈ H_p(G_m)` to `Vilenkin.eWeakLpNorm m hm p (T f) = ⊤`
is not bounded from `H_p(G_m)` to `\mathrm{weak}\text{-}L_p(G_m)`. -/
theorem not_bounded_of_eWeakLpNorm_eq_top {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {T : (ℕ → Group m → ℂ) → Group m → ℝ≥0∞}
    (hex : ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      Vilenkin.eWeakLpNorm m hm p (T f) = ⊤) :
    ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm p f →
        Vilenkin.eWeakLpNorm m hm p (T f) ≤ C * eMartingaleHardyNorm m hm p f := by
  rintro ⟨C, hC, hbdd⟩
  obtain ⟨f, hf, htop⟩ := hex
  have hnorm_lt : eMartingaleHardyNorm m hm p f < ⊤ := by
    rw [eMartingaleHardyNorm_def]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hf.1.le) hf.2.2.ne
  have hle := hbdd hf
  rw [htop, top_le_iff] at hle
  exact (ENNReal.mul_lt_top hC hnorm_lt).ne hle

private lemma unbounded_of_tMean_unbounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp0 : 0 < p)
    {q : ℕ → ℝ} {mean : ℕ → (ℕ → Group m → ℂ) → Group m → ℂ}
    {maxOp : (ℕ → Group m → ℂ) → Group m → ℝ≥0∞}
    (hmean : ∀ n f x, mean n f x = martingaleTMean m hm q n f x)
    (hmax : ∀ f x, maxOp f x = tMaximal m hm q f x)
    (hex : ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleTMean m hm q n f)) = ⊤) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (mean n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (maxOp f) = ⊤ := by
  obtain ⟨f, hf, hsup⟩ := hex
  refine ⟨f, hf, by simpa only [funext (hmean _ f)] using hsup, ?_⟩
  rw [show maxOp f = tMaximal m hm q f from funext (hmax f), eq_top_iff, ← hsup]
  refine iSup_le fun n ↦ ?_; rw [eWeakLpNorm_def]
  exact Vilenkin.eWeakLpNorm_mono hm hp0 fun x ↦ by
    rw [tMaximal_def]; exact le_iSup (fun k : ℕ ↦ ‖martingaleTMean m hm q k f x‖ₑ) n

/-- Divergence part of Corollary 0 (`\label{cor0}`, lines 408–412) for `U_n^\alpha`
(`0 < α ≤ 1`). -/
theorem corollary0_unbounded_invCesaro {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMean m hm α n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (invCesaroMaximal m hm α f) = ⊤ :=
  unbounded_of_tMean_unbounded hm hp0 (martingaleInvCesaroMean_def m hm α)
    (invCesaroMaximal_def m hm α) (theorem1_part_b hm hbdd hp0 hp2
      (antitone_invCesaroWeight hα0 hα1) (fun k ↦ (invCesaroWeight_pos hα0 k).le)
      (c := α / 3) (by positivity) (fun _ hn ↦ invCesaroWeight_div_sumWeight_ge hα0 hα1 hn))

/-- Divergence of the inverse `(C, α)`-means with literal `1 / A_n^α` denominator and their
maximal operator on `H_p(G_m)` for `0 < p < 1 / 2` and `0 < α ≤ 1`. -/
theorem corollary0_unbounded_invCesaroPaper {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMeanPaper m hm α n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (invCesaroMaximalPaper m hm α f) = ⊤ := by
  obtain ⟨f, hf, hsup, _⟩ := corollary0_unbounded_invCesaro hm hbdd hp0 hp2 hα0 hα1
  have hle_n : ∀ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMean m hm α n f) ≤
      ((2 : ℝ≥0) : ℝ≥0∞) * eWeakLpNorm m hm p (martingaleInvCesaroMeanPaper m hm α n f) := by
    intro n
    rw [eWeakLpNorm_def, eWeakLpNorm_def]
    refine (Vilenkin.eWeakLpNorm_mono hm hp0 fun x ↦ ?_).trans
      (Vilenkin.eWeakLpNorm_const_mul_le hm hp0 (c := 2) (by norm_num) _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [martingaleInvCesaroMean_def]
    · have hmul := martingaleInvCesaroMeanPaper_eq_mul m hm hα0 hn f x
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden_pos : 0 < α + (n : ℝ) := by positivity
      have hratio : (1 / 2 : ℝ) ≤ (n : ℝ) / (α + (n : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
      have hnorm : ‖martingaleInvCesaroMean m hm α n f x‖ ≤
          2 * ‖martingaleInvCesaroMeanPaper m hm α n f x‖ := by
        rw [hmul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) hden_pos.le)]
        have := mul_le_mul_of_nonneg_right hratio
          (norm_nonneg (martingaleInvCesaroMean m hm α n f x))
        linarith
      rw [← ofReal_norm, ← ofReal_norm, show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hnorm
  have hsup_paper :
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMeanPaper m hm α n f)) = ⊤ := by
    by_contra hne
    have hle : (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMean m hm α n f)) ≤
        ((2 : ℝ≥0) : ℝ≥0∞) *
          ⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMeanPaper m hm α n f) :=
      iSup_le fun n ↦ (hle_n n).trans (mul_le_mul_right
        (le_iSup (fun k : ℕ ↦ eWeakLpNorm m hm p (martingaleInvCesaroMeanPaper m hm α k f)) n) _)
    rw [hsup, top_le_iff] at hle
    exact (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 hne)).ne hle
  refine ⟨f, hf, hsup_paper, ?_⟩
  rw [eq_top_iff, ← hsup_paper]
  refine iSup_le fun n ↦ ?_
  rw [eWeakLpNorm_def]
  exact Vilenkin.eWeakLpNorm_mono hm hp0 fun x ↦ by
    rw [invCesaroMaximalPaper_def]
    exact le_iSup (fun k : ℕ ↦ ‖martingaleInvCesaroMeanPaper m hm α k f x‖ₑ) n

/-- Divergence part of Corollary 0 (`\label{cor0}`, lines 408–412) for `V_n^\alpha`
(`0 < α ≤ 1`). -/
theorem corollary0_unbounded_powerT {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingalePowerTMean m hm α n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (powerTMaximal m hm α f) = ⊤ :=
  unbounded_of_tMean_unbounded hm hp0 (martingalePowerTMean_def m hm α)
    (powerTMaximal_def m hm α) (theorem1_part_b hm hbdd hp0 hp2 (antitone_powerTWeight hα1)
      (fun k ↦ (powerTWeight_pos α k).le) (c := α / 8) (by positivity)
      (fun _ hn ↦ powerTWeight_div_sumWeight_ge hα0 hα1 hn))

/-- Divergence part of Corollary 0 (`\label{cor0}`, lines 408–412) for Riesz means `R_n`. -/
theorem corollary0_unbounded_rieszLog {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleRieszLogMean m hm n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (rieszLogMaximal m hm f) = ⊤ := by
  have hsup2 : 2 ≤ supBound m := two_le_supBound hm hbdd
  have hlog_nn : 0 ≤ Real.log (supBound m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ supBound m))
  exact unbounded_of_tMean_unbounded hm hp0 (martingaleRieszLogMean_def m hm)
    (rieszLogMaximal_def m hm) (divergence_of_radix_ratio_lower hm hbdd hp0 hp2
      rieszLogWeight_nonneg
      (c := 1 / (4 * (1 + Real.log (supBound m : ℝ)))) (by positivity) (N₀ := 1)
      (fun _ _ ↦ lt_of_lt_of_le zero_lt_one (one_le_sumWeight_rieszLogWeight (by omega)))
      (fun _ hN ↦ rieszLogWeight_radix_div_sumWeight_ge hm hbdd ((le_max_left 1 1).trans hN)))

/-- Combined divergence part of Corollary 0 (`\label{cor0}`, lines 408–412) (`0 < p < 1 / 2`). -/
theorem corollary0_unbounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleInvCesaroMean m hm α n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (invCesaroMaximal m hm α f) = ⊤) ∧
    (∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingalePowerTMean m hm α n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (powerTMaximal m hm α f) = ⊤) ∧
    (∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleRieszLogMean m hm n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (rieszLogMaximal m hm f) = ⊤) :=
  ⟨corollary0_unbounded_invCesaro hm hbdd hp0 hp2 hα0 hα1,
    corollary0_unbounded_powerT hm hbdd hp0 hp2 hα0 hα1,
    corollary0_unbounded_rieszLog hm hbdd hp0 hp2⟩

/-- Divergence part of Corollary 4 (`\label{cor4}`, lines 455–459) (`0 < p < 1 / 2`). -/
theorem corollary4_unbounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {α : ℝ} (hα : 0 ≤ α) (β : ℕ) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleIterLogTMean m hm α β n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (iterLogTMaximal m hm α β f) = ⊤ :=
  unbounded_of_tMean_unbounded hm hp0 (martingaleIterLogTMean_def m hm α β)
    (iterLogTMaximal_def m hm α β) (theorem2_part_b hm hbdd hp0 hp2 (monotone_iterLogTWeight hα β)
      (iterLogTWeight_nonneg α β) ⟨1, iterLogTWeight_succ_pos α β 0⟩)

/-- Divergence of the clamped iterated natural logarithm $T$-means and their maximal operator on
`H_p(G_m)` for `0 < p < 1 / 2`, `0 < α`, and `1 ≤ β`. -/
theorem corollary4_unbounded_clamped {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) {α : ℝ} (hα : 0 < α) {β : ℕ} (hβ : 1 ≤ β) :
    ∃ f : ℕ → Group m → ℂ, MemMartingaleHardy m hm p f ∧
      (⨆ n : ℕ, eWeakLpNorm m hm p (martingaleClampedIterLogTMean m hm α β n f)) = ⊤ ∧
      Vilenkin.eWeakLpNorm m hm p (clampedIterLogTMaximal m hm α β f) = ⊤ :=
  unbounded_of_tMean_unbounded hm hp0 (martingaleClampedIterLogTMean_def m hm α β)
    (clampedIterLogTMaximal_def m hm α β)
    (theorem2_part_b hm hbdd hp0 hp2 (monotone_clampedIterLogTWeight hα.le β)
      (clampedIterLogTWeight_nonneg α β) (clampedIterLogTWeight_growth hα hβ).1)

end Papers.arxiv_2509_19321
