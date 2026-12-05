module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_04510.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inner and Outer Iterative Refinement (`arXiv:2512.04510`, Lemma 4, Section 4, Theorem 6)

Formalizes:
1. **Lemma 4** (`lem: qta iteration`, `main.tex:692-695`): geometric error contraction and `O(L)`
   iteration complexity for iterative refinement of linear systems (Algorithm 2, `alg:QLSA`),
   together with a compiling counterexample (`qlsa_literal_update_counterexample`) to the literal
   `z^{k+1} ← z^k + p^k / ‖r^k‖` update formula printed at `main.tex:675`.
2. **Dual projection** (`main.tex:716-737`): equivalence of `min_y ‖Aᵀ y + s_k - c‖₂` with the
   normal equations `A Aᵀ y = A (c - s_k)` and exact restoration of dual equality feasibility.
3. **Theorem 6** (`theo: IR iter`, `main.tex:770-773`, Lemma 13 of Wu et al. 2024): correctness,
   geometric duality-gap reduction, and `O(log(ζ) / log(ζ̃))` (`O(L)` for `ζ = 2^{-tL}`)
   termination bound for outer iterative refinement (Algorithm 3, `alg:IR-AE-QIPM`).
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset StandardLP

/-! ### Part 1: Inner Linear-System Iterative Refinement (Algorithm 2 & Lemma 4) -/

/-- Exact geometric error contraction of iterative refinement for a linear system `M z* = σ`:
if `z 0 = 0` and each step `z (k + 1) = z k + p k` satisfies
`‖p k - (z* - z k)‖₂ ≤ ε ‖z* - z k‖₂`, then `‖z k - z*‖₂ ≤ ε^k ‖z*‖₂`. -/
theorem qlsa_error_contraction {d : ℕ} {zStar : Fin d → ℝ} {z : ℕ → Fin d → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hz0 : z 0 = 0)
    (hstep : ∀ k, euclidNorm ((z (k + 1) - z k) - (zStar - z k)) ≤
      ε * euclidNorm (zStar - z k)) (k : ℕ) :
    euclidNorm (zStar - z k) ≤ ε ^ k * euclidNorm zStar := by
  induction k with
  | zero =>
    simp [hz0]
  | succ k ih =>
    have hdiff : zStar - z (k + 1) = -((z (k + 1) - z k) - (zStar - z k)) := by
      funext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    calc euclidNorm (zStar - z (k + 1))
        = euclidNorm ((z (k + 1) - z k) - (zStar - z k)) := by rw [hdiff, euclidNorm_neg]
      _ ≤ ε * euclidNorm (zStar - z k) := hstep k
      _ ≤ ε * (ε ^ k * euclidNorm zStar) := mul_le_mul_of_nonneg_left ih hε0
      _ = ε ^ (k + 1) * euclidNorm zStar := by rw [pow_succ']; ring

/-- Consecutive iterate difference bound:
`‖z (k + 1) - z k‖₂ ≤ (1 + ε) * ε^k * ‖z*‖₂`. -/
theorem qlsa_step_norm_le {d : ℕ} {zStar : Fin d → ℝ} {z : ℕ → Fin d → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hz0 : z 0 = 0)
    (hstep : ∀ k, euclidNorm ((z (k + 1) - z k) - (zStar - z k)) ≤
      ε * euclidNorm (zStar - z k)) (k : ℕ) :
    euclidNorm (z (k + 1) - z k) ≤ (1 + ε) * ε ^ k * euclidNorm zStar := by
  have hsplit : z (k + 1) - z k = ((z (k + 1) - z k) - (zStar - z k)) + (zStar - z k) := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have htri : euclidNorm (z (k + 1) - z k) ≤
      euclidNorm ((z (k + 1) - z k) - (zStar - z k)) + euclidNorm (zStar - z k) := by
    calc euclidNorm (z (k + 1) - z k)
        = euclidNorm (((z (k + 1) - z k) - (zStar - z k)) + (zStar - z k)) :=
          congrArg euclidNorm hsplit
      _ ≤ euclidNorm ((z (k + 1) - z k) - (zStar - z k)) + euclidNorm (zStar - z k) :=
          euclidNorm_add_le _ _
  have herr := qlsa_error_contraction hε0 hz0 hstep k
  have h1 : euclidNorm (z (k + 1) - z k) ≤ (1 + ε) * euclidNorm (zStar - z k) := by
    linarith [hstep k]
  calc euclidNorm (z (k + 1) - z k)
      ≤ (1 + ε) * euclidNorm (zStar - z k) := h1
    _ ≤ (1 + ε) * (ε ^ k * euclidNorm zStar) :=
        mul_le_mul_of_nonneg_left herr (by linarith)
    _ = (1 + ε) * ε ^ k * euclidNorm zStar := by ring

/-- Stopping criterion soundness for Algorithm 2: when `‖z (k + 1) - z k‖₂ ≤ τ`, the true
solution error satisfies `‖z* - z (k + 1)‖₂ ≤ (ε / (1 - ε)) * τ`. -/
theorem qlsa_stopping_error_le {d : ℕ} {zStar : Fin d → ℝ} {z : ℕ → Fin d → ℝ} {ε τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hstep : ∀ k, euclidNorm ((z (k + 1) - z k) - (zStar - z k)) ≤
      ε * euclidNorm (zStar - z k))
    {k : ℕ} (hstop : euclidNorm (z (k + 1) - z k) ≤ τ) :
    euclidNorm (zStar - z (k + 1)) ≤ (ε / (1 - ε)) * τ := by
  have hdiff : zStar - z (k + 1) = -((z (k + 1) - z k) - (zStar - z k)) := by
    funext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  have h1 : euclidNorm (zStar - z (k + 1)) ≤ ε * euclidNorm (zStar - z k) := by
    rw [hdiff, euclidNorm_neg]; exact hstep k
  have hsplit : zStar - z k = (z (k + 1) - z k) + (zStar - z (k + 1)) := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have htri : euclidNorm (zStar - z k) ≤
      euclidNorm (z (k + 1) - z k) + euclidNorm (zStar - z (k + 1)) := by
    rw [hsplit]; exact euclidNorm_add_le _ _
  have h1m : 0 < 1 - ε := by linarith
  have hineq : (1 - ε) * euclidNorm (zStar - z (k + 1)) ≤ ε * τ := by
    nlinarith [euclidNorm_nonneg (zStar - z (k + 1))]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  linarith

/-- **Lemma 4** (`lem: qta iteration`, `main.tex:692-695`):
Under relative step tolerance `0 < ε < 1` (e.g. `ε = 10⁻²` as in Algorithm 2), for any target
accuracy `2^{-p}` (such as `p = 4 L` or `p = t L`), Algorithm 2 achieves both
`‖z* - z K‖₂ ≤ 2^{-p}` and `‖z (K + 1) - z K‖₂ ≤ 2^{-p}` within
`K = ⌈(p * log 2 + max 0 (log ((1 + ε) * ‖z*‖₂))) / log (1 / ε)⌉₊` iterations
(in particular `O(L)` when `p = O(L)` and `‖z*‖₂ ≤ 2^{O(L)}`). -/
theorem lemma_qta_iteration_bound {d : ℕ} {zStar : Fin d → ℝ} {z : ℕ → Fin d → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hz0 : z 0 = 0)
    (hstep : ∀ k, euclidNorm ((z (k + 1) - z k) - (zStar - z k)) ≤
      ε * euclidNorm (zStar - z k)) (p : ℕ) :
    let K : ℕ :=
      ⌈((p : ℝ) * Real.log 2 + max 0 (Real.log ((1 + ε) * euclidNorm zStar))) /
        Real.log (1 / ε)⌉₊
    euclidNorm (zStar - z K) ≤ (2 : ℝ) ^ (-(p : ℤ)) ∧
    euclidNorm (z (K + 1) - z K) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
  intro K
  have hlog_inv_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  have hK_ge : ((p : ℝ) * Real.log 2 + max 0 (Real.log ((1 + ε) * euclidNorm zStar))) /
      Real.log (1 / ε) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_mul : (p : ℝ) * Real.log 2 + max 0 (Real.log ((1 + ε) * euclidNorm zStar)) ≤
      (K : ℝ) * Real.log (1 / ε) := (div_le_iff₀ hlog_inv_pos).mp hK_ge
  have hstepK := qlsa_step_norm_le hε0.le hz0 hstep K
  have herrK := qlsa_error_contraction hε0.le hz0 hstep K
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ)) := by positivity
  by_cases hzStar0 : euclidNorm zStar = 0
  · rw [hzStar0, mul_zero] at herrK hstepK
    exact ⟨herrK.trans h2pos.le, hstepK.trans h2pos.le⟩
  · have hzStar_pos : 0 < euclidNorm zStar :=
      lt_of_le_of_ne (euclidNorm_nonneg zStar) (Ne.symm hzStar0)
    have h1e_pos : 0 < (1 + ε) * euclidNorm zStar := by positivity
    have hbound : (1 + ε) * ε ^ K * euclidNorm zStar ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
      have hlog_lhs : Real.log ((1 + ε) * ε ^ K * euclidNorm zStar) ≤
          Real.log ((2 : ℝ) ^ (-(p : ℤ))) := by
        have hrew : (1 + ε) * ε ^ K * euclidNorm zStar =
            ((1 + ε) * euclidNorm zStar) * ε ^ K := by ring
        rw [hrew, Real.log_mul h1e_pos.ne' (pow_pos hε0 K).ne', Real.log_pow, Real.log_zpow,
          Int.cast_neg, Int.cast_natCast]
        have hlog_eps : Real.log ε = -Real.log (1 / ε) := by
          rw [one_div, Real.log_inv, neg_neg]
        rw [hlog_eps]
        have hmax : Real.log ((1 + ε) * euclidNorm zStar) ≤
            max 0 (Real.log ((1 + ε) * euclidNorm zStar)) := le_max_right _ _
        linarith
      exact (Real.log_le_log_iff (by positivity) h2pos).mp hlog_lhs
    have herr_le : ε ^ K * euclidNorm zStar ≤ (1 + ε) * ε ^ K * euclidNorm zStar := by
      have hnn : 0 ≤ ε ^ K * euclidNorm zStar := by positivity
      nlinarith
    exact ⟨herrK.trans (herr_le.trans hbound), hstepK.trans hbound⟩

/-- **Counterexample to the literal update rule at `main.tex:675`**:
Algorithm 2 prints `z^{k+1} ← z^k + p^k / ‖r^k‖` (where `p^k = M⁻¹ r^k`) instead of
`z^{k+1} ← z^k + p^k`. Even for the exact 1×1 system `1 * z = 1/2` starting from `z^0 = 0`,
the literal update oscillates permanently between `0` and `1` with constant error `1/2` and
step size `1`, never terminating. -/
theorem qlsa_literal_update_counterexample :
    let σ : ℝ := 1 / 2
    let z : ℕ → ℝ := Nat.rec 0 (fun _ prev ↦ prev + (σ - prev) / |σ - prev|)
    ∀ k : ℕ, z (2 * k) = 0 ∧ z (2 * k + 1) = 1 ∧ |σ - z k| = 1 / 2 ∧ |z (k + 1) - z k| = 1 := by
  intro σ z
  have hpair : ∀ k : ℕ, z (2 * k) = 0 ∧ z (2 * k + 1) = 1 := by
    intro k
    induction k with
    | zero =>
      constructor
      · rfl
      · change (0 : ℝ) + ((1 / 2 : ℝ) - 0) / |(1 / 2 : ℝ) - 0| = 1
        norm_num
    | succ k ih =>
      have h2 : z (2 * (k + 1)) = 0 := by
        have hrew : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hrew]
        change z (2 * k + 1) + (σ - z (2 * k + 1)) / |σ - z (2 * k + 1)| = 0
        rw [ih.2]
        norm_num [σ]
      have h2p1 : z (2 * (k + 1) + 1) = 1 := by
        change z (2 * (k + 1)) + (σ - z (2 * (k + 1))) / |σ - z (2 * (k + 1))| = 1
        rw [h2]
        norm_num [σ]
      exact ⟨h2, h2p1⟩
  intro k
  have hk_div : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  refine ⟨(hpair k).1, (hpair k).2, ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk : k = 2 * (k / 2) := by omega
      rw [hk, (hpair (k / 2)).1]; norm_num [σ]
    · have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk, (hpair (k / 2)).2]; norm_num [σ]
  · rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · set q := k / 2
      have hk : k = 2 * q := by omega
      rw [hk, (hpair q).1, (hpair q).2]; norm_num
    · set q := k / 2
      have hk : k = 2 * q + 1 := by omega
      have hk1 : k + 1 = 2 * (q + 1) := by omega
      rw [hk1, hk, (hpair (q + 1)).1, (hpair q).2]; norm_num

/-! ### Part 2: Dual Projection Step (Section 4, `main.tex:716-737`) -/

/-- **Projection normal equations (`main.tex:717-728`)**:
`y` minimizes `‖Aᵀ y + s_k - c‖₂` over all `y' ∈ ℝ^m` if and only if
`(A Aᵀ) y = A (c - s_k)`. -/
theorem dualProjection_iff_normalEq {m n : ℕ} (lp : StandardLP m n)
    (s_k : Fin n → ℝ) (y : Fin m → ℝ) :
    (∀ y' : Fin m → ℝ,
        euclidNorm (lp.Aᵀ *ᵥ y + s_k - lp.c) ≤ euclidNorm (lp.Aᵀ *ᵥ y' + s_k - lp.c)) ↔
      (lp.A * lp.Aᵀ) *ᵥ y = lp.A *ᵥ (lp.c - s_k) := by
  set r : Fin n → ℝ := lp.Aᵀ *ᵥ y + s_k - lp.c
  have hident (d : Fin m → ℝ) :
      euclidNorm (lp.Aᵀ *ᵥ (y + d) + s_k - lp.c) ^ 2 =
        euclidNorm r ^ 2 + 2 * (d ⬝ᵥ (lp.A *ᵥ r)) + euclidNorm (lp.Aᵀ *ᵥ d) ^ 2 := by
    have hvec : lp.Aᵀ *ᵥ (y + d) + s_k - lp.c = r + lp.Aᵀ *ᵥ d := by
      rw [Matrix.mulVec_add]; funext j; simp only [r, Pi.add_apply, Pi.sub_apply]; ring
    rw [hvec, euclidNorm_sq, euclidNorm_sq, euclidNorm_sq]
    have hdot : d ⬝ᵥ (lp.A *ᵥ r) = r ⬝ᵥ (lp.Aᵀ *ᵥ d) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [hdot, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have hAr : lp.A *ᵥ r = (lp.A * lp.Aᵀ) *ᵥ y - lp.A *ᵥ (lp.c - s_k) := by
    have hr : r = lp.Aᵀ *ᵥ y - (lp.c - s_k) := by
      funext j; simp only [r, Pi.add_apply, Pi.sub_apply]; ring
    rw [hr, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  constructor
  · intro hmin
    have horth : lp.A *ᵥ r = 0 := by
      by_contra hne
      set d : Fin m → ℝ := lp.A *ᵥ r
      have hd_pos : 0 < d ⬝ᵥ d := by
        have hd0 : euclidNorm d ≠ 0 := fun h0 ↦ hne (euclidNorm_eq_zero.mp h0)
        have hsq : 0 < euclidNorm d ^ 2 := sq_pos_of_ne_zero hd0
        have hdot_eq : d ⬝ᵥ d = euclidNorm d ^ 2 := by
          rw [euclidNorm_sq, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ (sq (d i)).symm
        rw [hdot_eq]
        exact hsq
      set α : ℝ := euclidNorm (lp.Aᵀ *ᵥ d) ^ 2
      set t : ℝ := -(d ⬝ᵥ d) / (α + 1)
      have hstep := hmin (y + t • d)
      have hsq_le : euclidNorm r ^ 2 ≤ euclidNorm (lp.Aᵀ *ᵥ (y + t • d) + s_k - lp.c) ^ 2 :=
        pow_le_pow_left₀ (euclidNorm_nonneg _) hstep 2
      rw [hident (t • d), smul_dotProduct, smul_eq_mul, Matrix.mulVec_smul, euclidNorm_smul,
        mul_pow, sq_abs] at hsq_le
      have hα_nn : 0 ≤ α := sq_nonneg _
      have hα1 : 0 < α + 1 := by linarith
      have hneg : 2 * (t * (d ⬝ᵥ d)) + t ^ 2 * α < 0 := by
        have hcalc : 2 * (t * (d ⬝ᵥ d)) + t ^ 2 * α =
            -(d ⬝ᵥ d) ^ 2 * (α + 2) / (α + 1) ^ 2 := by
          simp only [t]
          field_simp [hα1.ne']
          ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hd_pos]) (sq_pos_of_pos hα1)
      linarith
    exact sub_eq_zero.mp (hAr.symm.trans horth)
  · intro hnorm y'
    have hAr0 : lp.A *ᵥ r = 0 := by rw [hAr, hnorm, sub_self]
    have hsq : euclidNorm r ^ 2 ≤ euclidNorm (lp.Aᵀ *ᵥ y' + s_k - lp.c) ^ 2 := by
      have hy' : y' = y + (y' - y) := by funext i; simp
      rw [hy', hident (y' - y), hAr0, dotProduct_zero, mul_zero, add_zero]
      linarith [sq_nonneg (euclidNorm (lp.Aᵀ *ᵥ (y' - y)))]
    nlinarith [euclidNorm_nonneg r, euclidNorm_nonneg (lp.Aᵀ *ᵥ y' + s_k - lp.c)]

/-- Dual feasibility and error bound of the projected slack `s = c - Aᵀ y` (`main.tex:730-737`):
exact equality `Aᵀ y + s = c` holds, and `‖s - s_k‖₂ ≤ ‖Aᵀ y_k + s_k - c‖₂` for any `y_k`. -/
theorem dualProjection_exact_and_dist {m n : ℕ} (lp : StandardLP m n)
    {s_k : Fin n → ℝ} {y : Fin m → ℝ}
    (hnorm : (lp.A * lp.Aᵀ) *ᵥ y = lp.A *ᵥ (lp.c - s_k)) :
    let s : Fin n → ℝ := lp.c - lp.Aᵀ *ᵥ y
    lp.Aᵀ *ᵥ y + s = lp.c ∧
      ∀ y_k : Fin m → ℝ, euclidNorm (s - s_k) ≤ euclidNorm (lp.Aᵀ *ᵥ y_k + s_k - lp.c) := by
  intro s
  refine ⟨by funext j; simp [s], fun y_k ↦ ?_⟩
  have hmin := (dualProjection_iff_normalEq lp s_k y).mpr hnorm y_k
  have hneg : s - s_k = -(lp.Aᵀ *ᵥ y + s_k - lp.c) := by
    funext j; simp only [s, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
  rw [hneg, euclidNorm_neg]
  exact hmin

/-! ### Part 3: Outer Iterative Refinement for LP (Algorithm 3 & Theorem 6) -/

/-- One outer iterative refinement update (`main.tex:760-764`, Algorithm 3, with `y^{(k+1)}`
in place of the index typo `y^{(k)}` on `main.tex:764`):
given dual feasible `(y, s)` for `lp`, scaling `∇ > 0`, and a `ζ̃`-optimal solution `(x̂, ŷ, ŝ)`
of `lp.refiningLP ∇ s`, the updated pair `y' = y + ∇⁻¹ • ŷ`, `s' = c - Aᵀ y'` satisfies
`s' = ∇⁻¹ • ŝ`, is dual feasible for `lp`, and reduces the duality gap to `x̂ ⬝ᵥ s' ≤ ζ̃ / ∇`. -/
theorem irStep_feasible_and_gap {m n : ℕ} (lp : StandardLP m n)
    {y : Fin m → ℝ} {s : Fin n → ℝ} (hys : lp.IsDualFeasible y s)
    {scale : ℝ} (hscale : 0 < scale)
    {xHat : Fin n → ℝ} {yHat : Fin m → ℝ} {sHat : Fin n → ℝ} {ζTilde : ℝ}
    (hxHat : lp.IsPrimalFeasible xHat)
    (hysHat : (lp.refiningLP scale s).IsDualFeasible yHat sHat)
    (hgapHat : xHat ⬝ᵥ sHat ≤ ζTilde) :
    let y' : Fin m → ℝ := y + scale⁻¹ • yHat
    let s' : Fin n → ℝ := lp.c - lp.Aᵀ *ᵥ y'
    s' = scale⁻¹ • sHat ∧ lp.IsDualFeasible y' s' ∧ lp.IsPrimalFeasible xHat ∧
      xHat ⬝ᵥ s' ≤ ζTilde / scale := by
  intro y' s'
  rw [StandardLP.isDualFeasible_iff] at hys hysHat
  have hs'_eq : s' = scale⁻¹ • sHat := by
    funext j
    have h1 := congrFun hys.1 j
    have h2 := congrFun hysHat.1 j
    simp only [StandardLP.refiningLP_A, StandardLP.refiningLP_c, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2
    simp only [s', y', Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hne : scale ≠ 0 := hscale.ne'
    field_simp [hne]
    nlinarith
  have hfeas' : lp.IsDualFeasible y' s' := by
    rw [StandardLP.isDualFeasible_iff]
    refine ⟨by funext j; simp [s'], ?_⟩
    rw [hs'_eq]
    intro j
    exact mul_nonneg (inv_nonneg.mpr hscale.le) (hysHat.2 j)
  have hgap' : xHat ⬝ᵥ s' ≤ ζTilde / scale := by
    rw [hs'_eq, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hgapHat hscale.le
  exact ⟨hs'_eq, hfeas', hxHat, hgap'⟩

/-- **Theorem 6** (`theo: IR iter`, `main.tex:770-773`, Lemma 13 of Wu et al. 2024):
With scaling progression `∇^{(k)} = (1 / ζ̃)^k` (`0 < ζ < ζ̃ < 1`), Algorithm 3 terminates after
at most `K = ⌈Real.log ζ / Real.log ζ̃⌉₊` outer iterations (so `∇^{(K)} ≥ 1 / ζ`), and the
resulting duality gap bound `ζ̃ / ∇^{(K)}` is at most `ζ̃ * ζ < ζ`.
When `ζ = 2^{-tL}` and `ζ̃` is fixed, `K = O(L)`. -/
theorem theorem_IR_iteration_bound {ζ ζTilde : ℝ}
    (hζ0 : 0 < ζ) (hζ_lt : ζ < ζTilde) (hζTilde1 : ζTilde < 1) :
    let K : ℕ := ⌈Real.log ζ / Real.log ζTilde⌉₊
    (1 / ζ ≤ (1 / ζTilde) ^ K) ∧
      (∀ k : ℕ, k + 1 < K → (1 / ζTilde) ^ k < 1 / ζ) ∧
      ζTilde / (1 / ζTilde) ^ K ≤ ζ := by
  intro K
  have hζTilde0 : 0 < ζTilde := hζ0.trans hζ_lt
  have hlogT_neg : Real.log ζTilde < 0 := Real.log_neg hζTilde0 hζTilde1
  have hlog_inv_pos : 0 < Real.log (1 / ζTilde) := Real.log_pos (one_lt_one_div hζTilde0 hζTilde1)
  have hratio_eq : Real.log ζ / Real.log ζTilde = Real.log (1 / ζ) / Real.log (1 / ζTilde) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  have hK_ge : Real.log (1 / ζ) / Real.log (1 / ζTilde) ≤ (K : ℝ) := by
    rw [← hratio_eq]; exact Nat.le_ceil _
  have hreach : 1 / ζ ≤ (1 / ζTilde) ^ K := by
    have hlog_le : Real.log (1 / ζ) ≤ Real.log ((1 / ζTilde) ^ K) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog_inv_pos).mp hK_ge
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hstrict : ∀ k : ℕ, k + 1 < K → (1 / ζTilde) ^ k < 1 / ζ := by
    intro k hk
    have hk_lt : (k : ℝ) < Real.log (1 / ζ) / Real.log (1 / ζTilde) := by
      rw [← hratio_eq]
      have hceil_gt : (k + 1 : ℕ) < ⌈Real.log ζ / Real.log ζTilde⌉₊ := hk
      have h1 : (k : ℝ) < ⌈Real.log ζ / Real.log ζTilde⌉₊ - 1 := by
        have hcast : ((k + 1 : ℕ) : ℝ) < (⌈Real.log ζ / Real.log ζTilde⌉₊ : ℝ) := by
          exact_mod_cast hceil_gt
        push_cast at hcast
        linarith
      have h2 : (⌈Real.log ζ / Real.log ζTilde⌉₊ : ℝ) - 1 < Real.log ζ / Real.log ζTilde := by
        have hpos_ratio : 0 ≤ Real.log ζ / Real.log ζTilde := by
          rw [hratio_eq]
          exact div_nonneg (Real.log_nonneg (by rw [one_le_div hζ0]; linarith)) hlog_inv_pos.le
        have := Nat.ceil_lt_add_one hpos_ratio
        linarith
      linarith
    have hlog_lt : Real.log ((1 / ζTilde) ^ k) < Real.log (1 / ζ) := by
      rw [Real.log_pow]
      exact (lt_div_iff₀ hlog_inv_pos).mp hk_lt
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  have hgap : ζTilde / (1 / ζTilde) ^ K ≤ ζ := by
    calc ζTilde / (1 / ζTilde) ^ K
        ≤ ζTilde / (1 / ζ) := div_le_div_of_nonneg_left hζTilde0.le (by positivity) hreach
      _ = ζTilde * ζ := by field_simp [hζ0.ne']
      _ ≤ 1 * ζ := mul_le_mul_of_nonneg_right hζTilde1.le hζ0.le
      _ = ζ := one_mul ζ
  exact ⟨hreach, hstrict, hgap⟩

/-- Specialization of Theorem 6 to `ζ = 2^{-tL}` and fixed constant `ζ̃ ∈ (0, 1)`
(`main.tex:773`): the outer iteration count `⌈log(2^{-tL}) / log(ζ̃)⌉₊` is bounded linearly
in `L`: `K ≤ (t * log 2 / log(1 / ζ̃)) * L + 1 = O(L)`. -/
theorem theorem_IR_iteration_bound_two_pow {t L : ℕ} {ζTilde : ℝ}
    (hζ_lt : (2 : ℝ) ^ (-((t * L : ℕ) : ℤ)) < ζTilde) (hζTilde1 : ζTilde < 1) :
    ((⌈Real.log ((2 : ℝ) ^ (-((t * L : ℕ) : ℤ))) / Real.log ζTilde⌉₊ : ℕ) : ℝ) <
      ((t : ℝ) * Real.log 2 / Real.log (1 / ζTilde)) * (L : ℝ) + 1 := by
  have hζ0 : (0 : ℝ) < (2 : ℝ) ^ (-((t * L : ℕ) : ℤ)) := by positivity
  have hζTilde0 : 0 < ζTilde := hζ0.trans hζ_lt
  have hlog_inv_pos : 0 < Real.log (1 / ζTilde) := Real.log_pos (one_lt_one_div hζTilde0 hζTilde1)
  have hratio : Real.log ((2 : ℝ) ^ (-((t * L : ℕ) : ℤ))) / Real.log ζTilde =
      ((t : ℝ) * Real.log 2 / Real.log (1 / ζTilde)) * (L : ℝ) := by
    rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
    have hlogT : Real.log ζTilde = -Real.log (1 / ζTilde) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlogT]
    field_simp [hlog_inv_pos.ne']
  rw [hratio]
  have hnn : 0 ≤ ((t : ℝ) * Real.log 2 / Real.log (1 / ζTilde)) * (L : ℝ) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  exact Nat.ceil_lt_add_one hnn

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 4 and Theorem 6. -/
theorem iterativeRefinement_nonvacuity :
    ∃ (ζ ζTilde : ℝ), 0 < ζ ∧ ζ < ζTilde ∧ ζTilde < 1 ∧
      (1 / ζ ≤ (1 / ζTilde) ^ ⌈Real.log ζ / Real.log ζTilde⌉₊) := by
  refine ⟨(1 / 16 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  exact (theorem_IR_iteration_bound (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).1

end Papers.arxiv_2512_04510
