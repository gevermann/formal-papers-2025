module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2506_16253.HermiteRoots

import Mathlib.Tactic.IntervalCases

/-!
# Asymptotic Scaling and Krasikov–Szegő Airy Bounds on the Largest Hermite Root

Explicit Krasikov–Szegő bounds $A_K \le \beta_K \le B_K$ and asymptotic scaling
$\beta_K = 2\sqrt{K} + o(\sqrt{K})$ for the largest real root $\beta_K$ of $\mathrm{He}_K$.

## Main declarations

- `Papers.arxiv_2506_16253.hermiteNormVal`, `Papers.arxiv_2506_16253.airyFirstPositiveZero`,
  `Papers.arxiv_2506_16253.hermiteLowerBound`, `Papers.arxiv_2506_16253.hermiteUpperBound`.
- `Papers.arxiv_2506_16253.jacobi_rayleigh_le_hermiteLargestRoot`,
  `Papers.arxiv_2506_16253.hermiteLargestRoot_bounds`,
  `Papers.arxiv_2506_16253.tendsto_hermiteLargestRoot_div_sqrt`,
  `Papers.arxiv_2506_16253.isLittleO_hermiteLargestRoot_sub_two_mul_sqrt`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.16253v1`), Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Polynomial Finset Filter
open scoped Topology Asymptotics ContDiff

/-! ### 1. Normalized Recurrence and Symmetric Jacobi Rayleigh Bounds -/

/-- Normalized probabilists' Hermite evaluation $v_k(x) = \mathrm{He}_k(x) / \sqrt{k!}$. -/
noncomputable def hermiteNormVal (x : ℝ) (k : ℕ) : ℝ :=
  (TauCeti.hermiteℝ k).eval x / Real.sqrt (k.factorial : ℝ)

/-- Unapplied definitional unfolding of `hermiteNormVal`. -/
theorem hermiteNormVal_def :
    hermiteNormVal = fun x k ↦ (TauCeti.hermiteℝ k).eval x / Real.sqrt (k.factorial : ℝ) := by rfl

/-- Pointwise evaluation formula for `hermiteNormVal`. -/
@[simp, grind =] theorem hermiteNormVal_apply (x : ℝ) (k : ℕ) :
    hermiteNormVal x k = (TauCeti.hermiteℝ k).eval x / Real.sqrt (k.factorial : ℝ) := by rfl

/-- Three-term recurrence $x v_k(x) = \sqrt{k + 1}\, v_{k + 1}(x) + \sqrt{k}\, v_{k - 1}(x)$. -/
theorem hermiteNormVal_recurrence (x : ℝ) (k : ℕ) :
    x * hermiteNormVal x k = Real.sqrt ((k + 1 : ℕ) : ℝ) * hermiteNormVal x (k + 1) +
      Real.sqrt (k : ℝ) * hermiteNormVal x (k - 1) := by
  rcases k with _ | k
  · simp [hermiteℝ_zero, hermiteℝ_one]
  · have hs (m : ℕ) : Real.sqrt (((m + 1).factorial : ℕ) : ℝ) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have : Real.sqrt ((k + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (by positivity)
    have : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (by positivity)
    have : Real.sqrt (k.factorial : ℝ) ≠ 0 := ne_of_gt (by positivity)
    simp only [hermiteNormVal_apply, Nat.add_sub_cancel]; rw [show k + 1 + 1 = k + 2 by omega,
      hs (k + 1), hs k]; field_simp; rw [Real.sq_sqrt (by positivity)]
    linarith [hermiteℝ_eval_add_two k x]

private theorem hermiteNormVal_quad_eq {m : ℕ} {x : ℝ}
    (hx : (TauCeti.hermiteℝ (m + 1)).eval x = 0) (b : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) *
        (hermiteNormVal x i.castSucc * b i.succ + hermiteNormVal x i.succ * b i.castSucc) =
      x * ∑ k : Fin (m + 1), hermiteNormVal x k * b k := by
  rw [Finset.mul_sum, show ∑ k : Fin (m + 1), x * (hermiteNormVal x k * b k) =
      (∑ k : Fin (m + 1),
        Real.sqrt (((k : ℕ) + 1 : ℕ) : ℝ) * hermiteNormVal x ((k : ℕ) + 1) * b k) +
      ∑ k : Fin (m + 1), Real.sqrt ((k : ℕ) : ℝ) * hermiteNormVal x ((k : ℕ) - 1) * b k by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
      linear_combination b k * hermiteNormVal_recurrence x k,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  rw [show Real.sqrt (((Fin.last m : ℕ) + 1 : ℕ) : ℝ) *
      hermiteNormVal x ((Fin.last m : ℕ) + 1) * b (Fin.last m) = 0 by
      simp [hermiteNormVal_apply, hx], add_zero,
    show Real.sqrt (((0 : Fin (m + 1)) : ℕ) : ℝ) *
      hermiteNormVal x (((0 : Fin (m + 1)) : ℕ) - 1) * b 0 = 0 by simp, zero_add,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp; ring

/-- Spectral Rayleigh quotient bound for the $K \times K$ symmetric Hermite Jacobi matrix. -/
theorem jacobi_rayleigh_le_hermiteLargestRoot {K : ℕ} (hK : 1 ≤ K) (u : Fin K → ℝ) :
    2 * ∑ i : Fin (K - 1),
        Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) * u ⟨i, by omega⟩ * u ⟨(i : ℕ) + 1, by omega⟩ ≤
      hermiteLargestRoot K * ∑ k : Fin K, u k ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
  let dot : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ := fun a b ↦ ∑ k : Fin (m + 1), a k * b k
  let B : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ := fun a b ↦ ∑ i : Fin m,
    Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) * (a i.castSucc * b i.succ + a i.succ * b i.castSucc)
  obtain ⟨r, hr, heval⟩ := exists_strictMono_roots_hermiteℝ (m + 1)
  let φ : Fin (m + 1) → Fin (m + 1) → ℝ := fun i k ↦ hermiteNormVal (r i) k
  have hBφ : ∀ p b, B (φ p) b = r p * dot (φ p) b := fun p b ↦ hermiteNormVal_quad_eq (heval p) b
  have hortho : ∀ i j : Fin (m + 1), i ≠ j → dot (φ i) (φ j) = 0 := fun i j hij ↦ by
    have h1 := hBφ i (φ j); have h2 := hBφ j (φ i)
    have hsymm : B (φ i) (φ j) = B (φ j) (φ i) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show dot (φ j) (φ i) = dot (φ i) (φ j) from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _] at h2
    exact (mul_eq_zero.mp (by linarith : (r i - r j) * dot (φ i) (φ j) = 0)).resolve_left
      (sub_ne_zero.mpr (hr.injective.ne hij))
  have hpos : ∀ i : Fin (m + 1), 0 < dot (φ i) (φ i) := fun i ↦ by
    dsimp only [dot]; linarith [show φ i 0 * φ i 0 = 1 by simp [φ],
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (φ i k)) (Finset.mem_univ (0 : Fin (m + 1)))]
  have hdot_lin : ∀ c v : Fin (m + 1) → ℝ,
      dot (∑ i, c i • φ i) v = ∑ i, c i * dot (φ i) v := fun c v ↦ by
    dsimp only [dot]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB_lin : ∀ c v : Fin (m + 1) → ℝ,
      B (∑ p, c p • φ p) v = ∑ p, c p * B (φ p) v := fun c v ↦ by
    dsimp only [B]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hli : LinearIndependent ℝ φ := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hgi : dot (∑ j, g j • φ j) (φ i) = 0 := by rw [hg]; simp [dot]
    rw [hdot_lin, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hortho j i hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hgi
    exact (mul_eq_zero.mp hgi).resolve_right (hpos i).ne'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((hli.span_eq_top_of_card_eq_finrank (by simp)).symm ▸ Submodule.mem_top : u ∈ _)
  have hu_dot : ∀ i, dot (φ i) u = c i * dot (φ i) (φ i) := fun i ↦ by
    rw [show dot (φ i) u = dot u (φ i) from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, ← hc,
      hdot_lin, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hortho j i hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  rw [show 2 * ∑ i : Fin (m + 1 - 1),
      Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) * u ⟨i, by omega⟩ * u ⟨(i : ℕ) + 1, by omega⟩ = B u u by
      dsimp only [B]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        change 2 * (Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) * u i.castSucc * u i.succ) = _; ring,
    show ∑ k : Fin (m + 1), u k ^ 2 = dot u u from Finset.sum_congr rfl fun k _ ↦ sq (u k),
    show B u u = ∑ i, r i * (c i ^ 2 * dot (φ i) (φ i)) by
      nth_rw 1 [← hc]; rw [hB_lin]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hBφ i u, hu_dot i]; ring,
    show dot u u = ∑ i, c i ^ 2 * dot (φ i) (φ i) by
      nth_rw 1 [← hc]; rw [hdot_lin]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_dot i]; ring,
    Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (le_hermiteLargestRoot_of_eval_eq_zero (heval i)) (mul_nonneg (sq_nonneg _) (hpos i).le)

private theorem tail_jacobi_rayleigh {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) (f : ℕ → ℝ) :
    2 * ∑ j ∈ Finset.range (L - 1), Real.sqrt ((K - L + j + 1 : ℕ) : ℝ) * (f j * f (j + 1)) ≤
      hermiteLargestRoot K * ∑ j ∈ Finset.range L, f j ^ 2 := by
  let M : ℕ := K - L; have hML : M + L = K := Nat.sub_add_cancel hLK
  let u : Fin K → ℝ := fun k ↦ if (k : ℕ) < M then 0 else f ((k : ℕ) - M)
  have hray := jacobi_rayleigh_le_hermiteLargestRoot (hL.trans hLK) u
  rwa [show ∑ k : Fin K, u k ^ 2 = ∑ j ∈ Finset.range L, f j ^ 2 by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k < M then (0 : ℝ) else f (k - M)) ^ 2), ← hML,
        Finset.sum_range_add, Finset.sum_eq_zero (fun k hk ↦ by simp [Finset.mem_range.mp hk]),
        zero_add]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
    show ∑ i : Fin (K - 1),
        Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) * u ⟨i, by omega⟩ * u ⟨(i : ℕ) + 1, by omega⟩ =
        ∑ j ∈ Finset.range (L - 1), Real.sqrt ((M + j + 1 : ℕ) : ℝ) * (f j * f (j + 1)) by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (if k < M then (0 : ℝ) else f (k - M)) * (if k + 1 < M then (0 : ℝ) else f (k + 1 - M))),
        show K - 1 = M + (L - 1) by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun k hk ↦ by simp [Finset.mem_range.mp hk]), zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [show ¬ (M + j < M) by omega, show ¬ (M + j + 1 < M) by omega, ↓reduceIte,
        show M + j - M = j by omega, show M + j + 1 - M = j + 1 by omega]; ring] at hray

/-- Rayleigh–Jacobi upper bound $\beta_K \le 2\sqrt{K - 1}$ for all $K \ge 1$. -/
theorem hermiteLargestRoot_le_two_mul_sqrt_sub_one {K : ℕ} (hK : 1 ≤ K) :
    hermiteLargestRoot K ≤ 2 * Real.sqrt ((K - 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
  let r : ℝ := hermiteLargestRoot (m + 1); let v : Fin (m + 1) → ℝ := fun k ↦ hermiteNormVal r k
  have hquad := hermiteNormVal_quad_eq (hermiteℝ_eval_hermiteLargestRoot hK) v
  have hle1 : ∑ i : Fin m, Real.sqrt (((i : ℕ) + 1 : ℕ) : ℝ) *
      (v i.castSucc * v i.succ + v i.succ * v i.castSucc) ≤
      Real.sqrt (m : ℝ) * ∑ i : Fin m, (v i.castSucc ^ 2 + v i.succ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hab : v i.castSucc * v i.succ + v i.succ * v i.castSucc ≤
        v i.castSucc ^ 2 + v i.succ ^ 2 := by nlinarith [sq_nonneg (v i.castSucc - v i.succ)]
    exact (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
        (by positivity))
  have hle2 : ∑ i : Fin m, (v i.castSucc ^ 2 + v i.succ ^ 2) ≤ 2 * ∑ k : Fin (m + 1), v k ^ 2 := by
    rw [Finset.sum_add_distrib]; linarith [Fin.sum_univ_castSucc (f := (v · ^ 2)),
      Fin.sum_univ_succ (f := (v · ^ 2)), sq_nonneg (v (Fin.last m)), sq_nonneg (v 0)]
  rw [show ∑ k : Fin (m + 1), hermiteNormVal r k * v k = ∑ k : Fin (m + 1), v k ^ 2 from
    Finset.sum_congr rfl fun k _ ↦ (sq (v k)).symm] at hquad
  rw [Nat.add_sub_cancel]; refine le_of_mul_le_mul_right ?_ (show 0 < ∑ k : Fin (m + 1), v k ^ 2 by
    linarith [show v 0 ^ 2 = 1 by simp [v],
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ (0 : Fin (m + 1)))])
  linarith [mul_le_mul_of_nonneg_left hle2 (Real.sqrt_nonneg (m : ℝ))]

/-- Upper bound $\beta_K \le 2\sqrt{K}$ on the largest root of $\mathrm{He}_K$. -/
theorem hermiteLargestRoot_le_two_mul_sqrt (K : ℕ) :
    hermiteLargestRoot K ≤ 2 * Real.sqrt (K : ℝ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : realRoots (TauCeti.hermiteℝ 0) = ∅ := by
      ext x; simp [mem_realRoots_iff, hermiteℝ_zero]
    rw [hermiteLargestRoot_def, largestRealRoot_def, h0, Real.sSup_empty]; positivity
  · exact (hermiteLargestRoot_le_two_mul_sqrt_sub_one hK).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le K 1)) zero_le_two)

/-- Trigonometric Jacobi lower bound $2\sqrt{K - L}\cos(\pi / (L + 1)) \le \beta_K$. -/
theorem two_mul_sqrt_sub_mul_cos_le_hermiteLargestRoot {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    2 * Real.sqrt ((K - L : ℕ) : ℝ) * Real.cos (Real.pi / ((L : ℝ) + 1)) ≤
      hermiteLargestRoot K := by
  let θ : ℝ := Real.pi / ((L : ℝ) + 1); let w : ℕ → ℝ := fun j ↦ Real.sin ((j : ℝ) * θ)
  have hwL1 : w (L + 1) = 0 := by
    dsimp only [w, θ]; rw [show ((L + 1 : ℕ) : ℝ) * (Real.pi / ((L : ℝ) + 1)) = Real.pi by
      push_cast; exact mul_div_cancel₀ Real.pi (by positivity), Real.sin_pi]
  have hw_pos : ∀ j ∈ Finset.range L, 0 < w (j + 1) := fun j hj ↦ by
    dsimp only [w, θ]; refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right
      (by exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hj)) Real.pi_pos
  have hw_add : ∀ j : ℕ, w (j + 2) + w j = 2 * Real.cos θ * w (j + 1) := fun j ↦ by
    dsimp only [w]; rw [show ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      show (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring
  have hray := tail_jacobi_rayleigh hL hLK (fun j ↦ w (j + 1))
  have hoff_ge : Real.sqrt ((K - L : ℕ) : ℝ) * ∑ j ∈ Finset.range (L - 1), w (j + 1) * w (j + 2) ≤
      ∑ j ∈ Finset.range (L - 1),
        Real.sqrt ((K - L + j + 1 : ℕ) : ℝ) * (w (j + 1) * w (j + 2)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj; exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : K - L ≤ K - L + j + 1)))
      (mul_nonneg (hw_pos j (by simp; omega)).le (hw_pos (j + 1) (by simp; omega)).le)
  have hshift : 2 * ∑ j ∈ Finset.range (L - 1), w (j + 1) * w (j + 2) =
      2 * Real.cos θ * ∑ j ∈ Finset.range L, w (j + 1) ^ 2 := by
    have htop : ∑ j ∈ Finset.range L, w (j + 1) * w (j + 2) =
        ∑ j ∈ Finset.range (L - 1), w (j + 1) * w (j + 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hL, Finset.sum_range_succ]
      simp [Nat.sub_add_cancel hL, show L - 1 + 2 = L + 1 by omega, hwL1]
    have htel := Finset.sum_range_sub (fun j ↦ w j * w (j + 1)) L
    rw [hwL1, mul_zero, show w 0 = 0 by simp [w], zero_mul, sub_self, Finset.sum_sub_distrib]
      at htel; linarith [show 2 * Real.cos θ * ∑ j ∈ Finset.range L, w (j + 1) ^ 2 =
        (∑ j ∈ Finset.range L, w (j + 1) * w (j + 2)) + ∑ j ∈ Finset.range L, w j * w (j + 1) by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by linear_combination w (j + 1) * (hw_add j).symm]
  refine le_of_mul_le_mul_right ?_ (Finset.sum_pos (fun j hj ↦ sq_pos_of_pos (hw_pos j hj))
    (Finset.nonempty_range_iff.mpr (by omega)))
  linarith [(mul_le_mul_of_nonneg_left hoff_ge zero_le_two).trans hray,
    show 2 * (Real.sqrt ((K - L : ℕ) : ℝ) * ∑ j ∈ Finset.range (L - 1), w (j + 1) * w (j + 2)) =
      (2 * Real.sqrt ((K - L : ℕ) : ℝ) * Real.cos θ) * ∑ j ∈ Finset.range L, w (j + 1) ^ 2 by
      linear_combination Real.sqrt ((K - L : ℕ) : ℝ) * hshift]

/-! ### 2. Krasikov–Szegő Airy Upper Bound $\beta_K \le B_K$ -/

/-- Smallest positive root $i_1 = 3^{1/3} a_1$ of Szegő's Airy function. -/
noncomputable def airyFirstPositiveZero : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAiNegZero 1

/-- Definitional unfolding of `airyFirstPositiveZero`. -/
theorem airyFirstPositiveZero_def :
    airyFirstPositiveZero = (3 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAiNegZero 1 := by rfl

/-- `airyFirstPositiveZero` is the least positive root of $x \mapsto \mathrm{Ai}(-3^{-1/3} x)$. -/
theorem isLeast_airyFirstPositiveZero :
    IsLeast {x : ℝ | 0 < x ∧ Real.airyAi (-(3 : ℝ) ^ (-(1 : ℝ) / 3) * x) = 0}
      airyFirstPositiveZero := by
  have h3inv : (3 : ℝ) ^ (-(1 : ℝ) / 3) * (3 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  refine ⟨⟨airyFirstPositiveZero_def ▸ mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.airyAiNegZero_pos le_rfl), ?_⟩, fun x hx ↦ ?_⟩
  · rw [airyFirstPositiveZero_def,
      show -(3 : ℝ) ^ (-(1 : ℝ) / 3) * ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.airyAiNegZero 1) =
        -((3 : ℝ) ^ (-(1 : ℝ) / 3) * (3 : ℝ) ^ (1 / 3 : ℝ)) * Real.airyAiNegZero 1 by ring,
      h3inv, neg_one_mul]; exact Real.airyAi_neg_airyAiNegZero (m := 1) le_rfl
  · obtain ⟨m, hm, hm_eq⟩ := (Real.airyAi_neg_eq_zero_iff ((3 : ℝ) ^ (-(1 : ℝ) / 3) * x)).mp
      (by simpa [neg_mul] using hx.2); rw [airyFirstPositiveZero_def]
    exact (mul_le_mul_of_nonneg_left (hm_eq ▸ Real.strictMono_airyAiNegZero.monotone hm)
      (Real.rpow_nonneg (by norm_num) _)).trans_eq (by linear_combination x * h3inv)

/-- Rescaling identity $6^{-1/3} i_1 = 2^{-1/3} a_1$. -/
theorem six_rpow_neg_one_third_mul_airyFirstPositiveZero :
    (6 : ℝ) ^ (-(1 : ℝ) / 3) * airyFirstPositiveZero =
      (2 : ℝ) ^ (-(1 : ℝ) / 3) * Real.airyAiNegZero 1 := by
  rw [airyFirstPositiveZero_def, show (6 : ℝ) = 2 * 3 by norm_num,
    Real.mul_rpow (by norm_num) (by norm_num)]
  have h3 : (3 : ℝ) ^ (-(1 : ℝ) / 3) * (3 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  linear_combination (2 : ℝ) ^ (-(1 : ℝ) / 3) * Real.airyAiNegZero 1 * h3

/-- Krasikov's lower bound $A_K = 2\sqrt{K} - 9 \cdot 2^{-5/3} \cdot K^{-1/6}$. -/
noncomputable def hermiteLowerBound (K : ℕ) : ℝ :=
  2 * Real.sqrt (K : ℝ) - 9 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6)

/-- Unapplied definitional unfolding of `hermiteLowerBound`. -/
theorem hermiteLowerBound_def : hermiteLowerBound = fun K : ℕ ↦
    2 * Real.sqrt (K : ℝ) - 9 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6) := by rfl

/-- Pointwise evaluation formula for `hermiteLowerBound`. -/
@[simp, grind =] theorem hermiteLowerBound_apply (K : ℕ) : hermiteLowerBound K =
    2 * Real.sqrt (K : ℝ) - 9 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6) := by rfl

/-- Krasikov–Szegő Airy upper bound $B_K$. -/
noncomputable def hermiteUpperBound (K : ℕ) : ℝ := Real.sqrt (4 * (K : ℝ) + 2) -
  Real.sqrt 2 * ((6 : ℝ) ^ (-(1 : ℝ) / 3) * airyFirstPositiveZero) *
    (2 * (K : ℝ) + 1) ^ (-(1 : ℝ) / 6)

/-- Unapplied definitional unfolding of `hermiteUpperBound`. -/
theorem hermiteUpperBound_def : hermiteUpperBound = fun K : ℕ ↦ Real.sqrt (4 * (K : ℝ) + 2) -
    Real.sqrt 2 * ((6 : ℝ) ^ (-(1 : ℝ) / 3) * airyFirstPositiveZero) *
      (2 * (K : ℝ) + 1) ^ (-(1 : ℝ) / 6) := by rfl

/-- Pointwise evaluation formula for `hermiteUpperBound`. -/
@[simp, grind =] theorem hermiteUpperBound_apply (K : ℕ) : hermiteUpperBound K =
    Real.sqrt (4 * (K : ℝ) + 2) -
      Real.sqrt 2 * ((6 : ℝ) ^ (-(1 : ℝ) / 3) * airyFirstPositiveZero) *
        (2 * (K : ℝ) + 1) ^ (-(1 : ℝ) / 6) := by rfl

/-- Strict positivity $\mathrm{Ai}(t) > 0$ for all $t > -\mathrm{airyAiNegZero}\ 1$. -/
theorem airyAi_pos_of_gt_neg_airyAiNegZero_one {t : ℝ} (ht : -Real.airyAiNegZero 1 < t) :
    0 < Real.airyAi t := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact Real.airyAi_pos_of_nonneg ht0
  · by_contra! hle
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc ht0.le Real.continuous_airyAi.continuousOn
      ⟨hle, (Real.airyAi_pos_of_nonneg le_rfl).le⟩
    obtain ⟨m, hm, hm_eq⟩ := (Real.airyAi_neg_eq_zero_iff (-z)).mp (by simpa using hz0)
    linarith [hz.1, hm_eq ▸ Real.strictMono_airyAiNegZero.monotone hm]

private theorem derivative_hermiteℝ_succ (n : ℕ) :
    (TauCeti.hermiteℝ (n + 1)).derivative = C ((n + 1 : ℕ) : ℝ) * TauCeti.hermiteℝ n := by
  rw [hermiteℝ_eq_map, hermiteℝ_eq_map, Polynomial.derivative_map,
    Polynomial.derivative_hermite_succ, nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast,
    Polynomial.C_eq_natCast]

private theorem derivative_derivative_hermiteℝ (K : ℕ) :
    (TauCeti.hermiteℝ K).derivative.derivative =
      X * (TauCeti.hermiteℝ K).derivative - C (K : ℝ) * TauCeti.hermiteℝ K := by
  rcases K with _ | _ | n
  · simp [hermiteℝ_zero]
  · simp [hermiteℝ_one]
  · rw [derivative_hermiteℝ_succ (n + 1), Polynomial.derivative_C_mul, derivative_hermiteℝ_succ n,
      hermiteℝ_add_two n]; push_cast; ring

private theorem tendsto_exp_neg_quarter_sq_mul_eval_atTop (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4)) * p.eval x) atTop (𝓝 0) := by
  have hpow : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4)) * x ^ n) atTop (𝓝 0) := by
    intro n; set B : ℝ := (4 * ((n : ℝ) + 1)) ^ (n + 1)
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (B / ·) _ _)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    set u : ℝ := x ^ 2 / (4 * ((n : ℝ) + 1))
    have hexp_u : u ^ (n + 1) ≤ Real.exp (x ^ 2 / 4) := by
      refine (pow_le_pow_left₀ (a := u) (b := Real.exp u) (by dsimp [u]; positivity)
        (by linarith [Real.add_one_le_exp u]) (n + 1)).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [u]; push_cast
      have : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity); field_simp
    have hpow_le : x ^ n * x ≤ x ^ (2 * n + 2) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hx (by omega)
    have hu_eq : x ^ (2 * n + 2) = B * u ^ (n + 1) := by
      dsimp only [B, u]; rw [div_pow, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
      have : (4 * ((n : ℝ) + 1)) ^ (n + 1) ≠ 0 := ne_of_gt (by positivity); field_simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ (zero_lt_one.trans_le hx)]
    have h1 : (Real.exp (-(x ^ 2 / 4)) * x ^ n) * x ≤
        B * (Real.exp (-(x ^ 2 / 4)) * u ^ (n + 1)) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans_eq (by rw [hu_eq]; ring)
    refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_u
      (Real.exp_pos _).le) (by dsimp [B]; positivity)).trans_eq ?_)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  suffices hsum : ∀ s : Finset ℕ,
      Tendsto (fun x : ℝ ↦ ∑ m ∈ s, p.coeff m * (Real.exp (-(x ^ 2 / 4)) * x ^ m)) atTop (𝓝 0) by
    refine (hsum (Finset.range (p.natDegree + 1))).congr fun x ↦ ?_
    rw [p.eval_eq_sum_range, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  intro s; induction s using Finset.cons_induction with
  | empty => simp
  | cons m s _ ih => simp_rw [Finset.sum_cons]; simpa using ((hpow m).const_mul (p.coeff m)).add ih

private theorem hermiteUpperBound_eq_sub_inv_mul (K : ℕ) :
    let M : ℝ := Real.sqrt (4 * (K : ℝ) + 2); let α : ℝ := (M / 2) ^ (1 / 3 : ℝ)
    hermiteUpperBound K = M - α⁻¹ * Real.airyAiNegZero 1 := by
  intro M α; set u : ℝ := 2 * (K : ℝ) + 1; have hu : 0 < u := by dsimp [u]; positivity
  have hα : 0 < α := Real.rpow_pos_of_pos (by dsimp [M]; positivity) _
  set c : ℝ := Real.sqrt 2 * (2 : ℝ) ^ (-(1 : ℝ) / 3) * u ^ (-(1 : ℝ) / 6)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcube : (α * c) ^ 3 = 1 := by
    have hM_eq : M = Real.sqrt 2 * Real.sqrt u := by
      dsimp only [M, u]; rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hα3 : α ^ 3 = M / 2 := by
      dsimp only [α]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
    have h2_3 : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show -(1 : ℝ) / 3 * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hu_3 : (u ^ (-(1 : ℝ) / 6)) ^ 3 = (Real.sqrt u)⁻¹ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hu.le,
        show -(1 : ℝ) / 6 * (3 : ℕ) = -(1 / 2) by norm_num,
        Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    dsimp only [c]; rw [mul_pow, mul_pow, mul_pow, hα3, h2_3, hu_3, hM_eq,
      show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by
        rw [pow_succ', sq, Real.mul_self_sqrt (by norm_num), mul_comm]]
    field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    exact Real.sq_sqrt (by norm_num)
  have hαc : α * c = 1 := by
    by_contra hne
    rcases mul_eq_zero.mp (by linarith [hcube] : (α * c - 1) * ((α * c) ^ 2 + α * c + 1) = 0)
      with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · nlinarith [sq_nonneg (α * c), mul_pos hα hc]
  rw [hermiteUpperBound_apply, six_rpow_neg_one_third_mul_airyFirstPositiveZero]
  change M - Real.sqrt 2 * ((2 : ℝ) ^ (-(1 : ℝ) / 3) * Real.airyAiNegZero 1) *
    u ^ (-(1 : ℝ) / 6) = M - α⁻¹ * Real.airyAiNegZero 1
  rw [show Real.sqrt 2 * ((2 : ℝ) ^ (-(1 : ℝ) / 3) * Real.airyAiNegZero 1) *
      u ^ (-(1 : ℝ) / 6) = c * Real.airyAiNegZero 1 by dsimp [c]; ring,
    eq_inv_of_mul_eq_one_right hαc]

/-- Strict Krasikov–Szegő Airy upper bound $\beta_K < B_K$ for every $K \ge 1$. -/
theorem hermiteLargestRoot_lt_hermiteUpperBound {K : ℕ} (hK : 1 ≤ K) :
    hermiteLargestRoot K < hermiteUpperBound K := by
  by_contra! hge; set r : ℝ := hermiteLargestRoot K; set M : ℝ := Real.sqrt (4 * (K : ℝ) + 2)
  have hM_sq : M ^ 2 = 4 * (K : ℝ) + 2 := Real.sq_sqrt (by positivity)
  set α : ℝ := (M / 2) ^ (1 / 3 : ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos (by dsimp [M]; positivity) _
  have hα3 : α ^ 3 = M / 2 := by
    dsimp only [α]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  have harg_ge : -Real.airyAiNegZero 1 ≤ α * (r - M) := by
    have h1 : M - α⁻¹ * Real.airyAiNegZero 1 ≤ r := hermiteUpperBound_eq_sub_inv_mul K ▸ hge
    have h2 := mul_le_mul_of_nonneg_left (by linarith : -(α⁻¹ * Real.airyAiNegZero 1) ≤ r - M) hα.le
    rwa [mul_neg, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at h2
  let P : Polynomial ℝ := TauCeti.hermiteℝ K; let w : ℝ → ℝ := fun x ↦ Real.airyAi (α * (x - M))
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 4)) * P.eval x
  let ψ₁ : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 4)) * (P.derivative.eval x - (x / 2) * P.eval x)
  let w₁ : ℝ → ℝ := fun x ↦ α * deriv Real.airyAi (α * (x - M))
  let W : ℝ → ℝ := fun x ↦ ψ₁ x * w x - ψ x * w₁ x
  have hexp_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 4)))
      (Real.exp (-(x ^ 2 / 4)) * (-(x / 2))) x := fun x ↦
    ((((hasDerivAt_pow 2 x).div_const 4).neg).congr_deriv (by ring)).exp
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ (ψ₁ x) x := fun x ↦
    ((hexp_d x).mul (P.hasDerivAt x)).congr_deriv (by dsimp [ψ₁]; ring)
  have hψ₁_d : ∀ x : ℝ, HasDerivAt ψ₁ (((x ^ 2 - M ^ 2) / 4) * ψ x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y / 2) * P.eval y)
        ((1 / 2) * P.eval x + (x / 2) * P.derivative.eval x) x :=
      ((by simpa using (hasDerivAt_id x).div_const 2 : HasDerivAt (· / 2) (1 / 2) x)).mul
        (P.hasDerivAt x)
    have hode : P.derivative.derivative.eval x = x * P.derivative.eval x - (K : ℝ) * P.eval x := by
      dsimp only [P]; rw [derivative_derivative_hermiteℝ K]; simp
    refine ((hexp_d x).mul ((P.derivative.hasDerivAt x).sub hlin)).congr_deriv ?_
    dsimp only [ψ, Pi.sub_apply]; rw [hode, hM_sq]; ring
  have hdiff_dAi : Differentiable ℝ (deriv Real.airyAi) := by
    simpa only [iteratedDeriv_one] using Real.contDiff_airyAi.differentiable_iteratedDeriv 1
      (by simp)
  have hw_d : ∀ x : ℝ, HasDerivAt w (w₁ x) x := fun x ↦
    ((Real.differentiable_airyAi _).hasDerivAt.comp x
      (by simpa using ((hasDerivAt_id x).sub_const M).const_mul α)).congr_deriv
      (by dsimp [w₁]; ring)
  have hw₁_d : ∀ x : ℝ, HasDerivAt w₁ ((M / 2) * (x - M) * w x) x := fun x ↦ by
    refine (((hdiff_dAi _).hasDerivAt.comp x
      (by simpa using ((hasDerivAt_id x).sub_const M).const_mul α)).const_mul α).congr_deriv ?_
    rw [Real.deriv_deriv_airyAi]; dsimp only [w]
    linear_combination (x - M) * Real.airyAi (α * (x - M)) * hα3
  have hW_d : ∀ x : ℝ, HasDerivAt W (((x - M) ^ 2 / 4) * ψ x * w x) x := fun x ↦
    (((hψ₁_d x).mul (hw_d x)).sub ((hψ_d x).mul (hw₁_d x))).congr_deriv (by ring)
  have hPr_zero : P.eval r = 0 := hermiteℝ_eval_hermiteLargestRoot hK
  have hdPr_nonneg : 0 ≤ P.derivative.eval r := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt r)).mono_left
      (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt hy) : Tendsto _ (𝓝[>] r) _) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : r < y)
    rw [slope_def_field, hPr_zero, sub_zero]
    exact div_nonneg (hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK hy).le (sub_nonneg.mpr hy.le)
  have hWr_nonneg : 0 ≤ W r := by
    have hwr : 0 ≤ w r := harg_ge.eq_or_lt.elim
      (fun heq ↦ by dsimp [w]; rw [← heq, Real.airyAi_neg_airyAiNegZero (m := 1) le_rfl])
      (fun hlt ↦ (airyAi_pos_of_gt_neg_airyAiNegZero_one hlt).le)
    dsimp only [W, ψ, ψ₁]; simp only [hPr_zero, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hdPr_nonneg) hwr
  have hW_mono : MonotoneOn W (Set.Ici r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici r)
      (fun x _ ↦ (hW_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hW_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hW_d x).deriv]; exact mul_nonneg (mul_nonneg (by positivity)
      (mul_pos (Real.exp_pos _) (hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK hx)).le)
      (airyAi_pos_of_gt_neg_airyAiNegZero_one
        (harg_ge.trans_lt (mul_lt_mul_of_pos_left (by linarith [Set.mem_Ioi.mp hx]) hα))).le
  set x₁ : ℝ := max r M + 1; set x₂ : ℝ := x₁ + 1
  have hx₁_ge_r : r ≤ x₁ := (le_max_left r M).trans (by dsimp [x₁]; linarith)
  have hWx₁ : 0 ≤ W x₁ := hWr_nonneg.trans (hW_mono (Set.mem_Ici.mpr le_rfl) hx₁_ge_r hx₁_ge_r)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope W _ (by dsimp [x₂]; linarith : x₁ < x₂)
    (fun x _ ↦ (hW_d x).continuousAt.continuousWithinAt) (fun x _ ↦ hW_d x)
  have hc_gt_M : M < c :=
    ((le_max_right r M).trans_lt (by dsimp [x₁]; linarith : max r M < x₁)).trans hc_mem.1
  have hWc_pos : 0 < ((c - M) ^ 2 / 4) * ψ c * w c :=
    mul_pos (mul_pos (div_pos (sq_pos_of_pos (sub_pos.mpr hc_gt_M)) (by norm_num))
      (mul_pos (Real.exp_pos _)
        (hermiteℝ_eval_pos_of_gt_hermiteLargestRoot hK (hx₁_ge_r.trans_lt hc_mem.1))))
      (airyAi_pos_of_gt_neg_airyAiNegZero_one
        (harg_ge.trans_lt (mul_lt_mul_of_pos_left (by linarith [hx₁_ge_r.trans_lt hc_mem.1]) hα)))
  have hWx₂_pos : 0 < W x₂ := by
    rw [show x₂ - x₁ = 1 by dsimp [x₂]; ring, div_one] at hc_eq; linarith
  have hW_tendsto : Tendsto W atTop (𝓝 0) := by
    obtain ⟨C₁, _, hbAi⟩ := Real.exists_abs_airyAi_le_exp_neg 1 zero_lt_one
    obtain ⟨C₂, _, hbdAi⟩ := Real.exists_abs_deriv_airyAi_le_exp_neg 1 zero_lt_one
    let Q : Polynomial ℝ := P.derivative - C (1 / 2 : ℝ) * X * P
    have h0₁ : Tendsto ψ₁ atTop (𝓝 0) :=
      (tendsto_exp_neg_quarter_sq_mul_eval_atTop Q).congr fun x ↦ by
        dsimp only [ψ₁, Q]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; ring
    have ht₁ : Tendsto (fun x : ℝ ↦ |ψ₁ x| * C₁) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, zero_mul] using
        ((continuous_abs.tendsto 0).comp h0₁).mul_const C₁
    have ht₂ : Tendsto (fun x : ℝ ↦ |ψ x| * (α * C₂)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, zero_mul] using
        ((continuous_abs.tendsto 0).comp (tendsto_exp_neg_quarter_sq_mul_eval_atTop P)).mul_const
          (α * C₂)
    refine squeeze_zero_norm' ?_ (by simpa using ht₁.add ht₂)
    filter_upwards [eventually_ge_atTop M] with x hx
    have ht_nn : 0 ≤ α * (x - M) := mul_nonneg hα.le (sub_nonneg.mpr hx)
    have hexp_le : Real.exp (-1 * (α * (x - M))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hw_le : |w x| ≤ C₁ := (hbAi _ ht_nn).trans (by nlinarith)
    have hw₁_le : |w₁ x| ≤ α * C₂ := by
      dsimp only [w₁]; rw [abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left ((hbdAi _ ht_nn).trans (by nlinarith)) hα.le
    rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_; rw [abs_mul (ψ₁ x), abs_mul (ψ x)]
    exact add_le_add (mul_le_mul_of_nonneg_left hw_le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hw₁_le (abs_nonneg _))
  obtain ⟨x₃, hx₃_ge, hx₃_lt⟩ :=
    ((eventually_ge_atTop x₂).and (hW_tendsto.eventually (eventually_lt_nhds hWx₂_pos))).exists
  have hx₂_ge_r : r ≤ x₂ := hx₁_ge_r.trans (by dsimp [x₂]; linarith)
  linarith [hW_mono hx₂_ge_r (hx₂_ge_r.trans hx₃_ge) hx₃_ge]

/-- Krasikov–Szegő upper bound $\beta_K \le B_K$ for all $K \ge 1$. -/
theorem hermiteLargestRoot_le_hermiteUpperBound {K : ℕ} (hK : 1 ≤ K) :
    hermiteLargestRoot K ≤ hermiteUpperBound K := (hermiteLargestRoot_lt_hermiteUpperBound hK).le

/-! ### 3. Krasikov Lower Bound $A_K \le \beta_K$ and $\beta_K = 2\sqrt{K} + o(\sqrt{K})$ -/

private def powSum (p n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (j : ℝ) ^ p

private theorem powSum_eval (n : ℕ) :
    powSum 0 n = (n : ℝ) ∧ 2 * powSum 1 n = (n : ℝ) * ((n : ℝ) - 1) ∧
    6 * powSum 2 n = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ∧
    4 * powSum 3 n = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 ∧ 30 * powSum 4 n =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4⟩
    simp only [powSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, pow_zero, pow_one] at *
    exact ⟨by linarith, by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4⟩

private theorem parabolic_sum_sq (L : ℕ) :
    30 * ∑ j ∈ Finset.range L, (((j : ℝ) + 1) * ((L : ℝ) - (j : ℝ))) ^ 2 =
      (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) * (((L : ℝ) + 1) ^ 2 + 1) := by
  rcases powSum_eval L with ⟨h0, h1, h2, h3, h4⟩; set a : ℝ := (L : ℝ)
  rw [show ∑ j ∈ Finset.range L, (((j : ℝ) + 1) * (a - (j : ℝ))) ^ 2 =
      a ^ 2 * powSum 0 L + (2 * a ^ 2 - 2 * a) * powSum 1 L +
      (a ^ 2 - 4 * a + 1) * powSum 2 L + (2 - 2 * a) * powSum 3 L + powSum 4 L by
    dsimp only [powSum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  dsimp only [a]; linear_combination 30 * (L : ℝ) ^ 2 * h0 +
    15 * (2 * (L : ℝ) ^ 2 - 2 * (L : ℝ)) * h1 + 5 * ((L : ℝ) ^ 2 - 4 * (L : ℝ) + 1) * h2 +
    15 / 2 * (2 - 2 * (L : ℝ)) * h3 + h4

private theorem parabolic_sum_shift {L : ℕ} (hL : 1 ≤ L) : 30 * ∑ j ∈ Finset.range (L - 1),
      (((j : ℝ) + 1) * ((L : ℝ) - (j : ℝ))) * (((j : ℝ) + 2) * ((L : ℝ) - 1 - (j : ℝ))) =
    (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) * (((L : ℝ) + 1) ^ 2 - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  rw [Nat.add_sub_cancel]; rcases powSum_eval m with ⟨h0, h1, h2, h3, h4⟩; set a : ℝ := (m : ℝ)
  rw [show ∑ j ∈ Finset.range m, (((j : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) - (j : ℝ))) *
        (((j : ℝ) + 2) * (((m + 1 : ℕ) : ℝ) - 1 - (j : ℝ))) =
      (2 * a ^ 2 + 2 * a) * powSum 0 m + (3 * a ^ 2 - a - 2) * powSum 1 m +
      (a ^ 2 - 5 * a - 1) * powSum 2 m + (2 - 2 * a) * powSum 3 m + powSum 4 m by
    dsimp only [powSum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [a]; push_cast; ring]
  push_cast; dsimp only [a]; linear_combination
    30 * (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * h0 + 15 * (3 * (m : ℝ) ^ 2 - (m : ℝ) - 2) * h1 +
    5 * ((m : ℝ) ^ 2 - 5 * (m : ℝ) - 1) * h2 + 15 / 2 * (2 - 2 * (m : ℝ)) * h3 + h4

/-- Krasikov's parabolic Rayleigh test-vector lower bound on $\beta_K$ for $1 \le L \le K$. -/
theorem parabolic_rayleigh_le_hermiteLargestRoot {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    (Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ)) * (1 - 5 / (((L : ℝ) + 1) ^ 2 + 1)) ≤
      hermiteLargestRoot K := by
  let M : ℕ := K - L; have hML : M + L = K := Nat.sub_add_cancel hLK
  let f : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) * ((L : ℝ) - (j : ℝ))
  have hray := tail_jacobi_rayleigh hL hLK f
  let g : ℕ → ℝ := fun j ↦ f j * (((j : ℝ) + 2) * ((L : ℝ) - 1 - (j : ℝ)))
  let c : ℕ → ℝ := fun j ↦ (1 - ((j : ℝ) + 1) / (L : ℝ)) * Real.sqrt (M : ℝ) +
    (((j : ℝ) + 1) / (L : ℝ)) * Real.sqrt (K : ℝ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hchord : ∀ j ∈ Finset.range (L - 1),
      c j * g j ≤ Real.sqrt ((M + j + 1 : ℕ) : ℝ) * (f j * f (j + 1)) := fun j hj ↦ by
    have hjlt : j < L - 1 := Finset.mem_range.mp hj
    have h1 : (j : ℝ) + 1 ≤ (L : ℝ) - 1 := by exact_mod_cast (by omega : j + 1 ≤ L - 1)
    have hgj : g j = f j * f (j + 1) := by dsimp [g, f]; push_cast; ring
    have hg_nn : 0 ≤ g j := by
      dsimp only [g, f]; exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by positivity) (by linarith))
    set θ : ℝ := ((j : ℝ) + 1) / (L : ℝ); have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ1 : 0 ≤ 1 - θ := by
      dsimp only [θ]; rw [sub_nonneg, div_le_one hL_pos]; exact_mod_cast (by omega : j + 1 ≤ L)
    have hsq : c j ^ 2 ≤ ((M + j + 1 : ℕ) : ℝ) := by
      refine (by nlinarith [sq_nonneg (Real.sqrt (K : ℝ) - Real.sqrt (M : ℝ)), mul_nonneg hθ0 hθ1] :
        c j ^ 2 ≤ (1 - θ) * Real.sqrt (M : ℝ) ^ 2 + θ * Real.sqrt (K : ℝ) ^ 2).trans_eq ?_
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        show (K : ℝ) = (M : ℝ) + (L : ℝ) by exact_mod_cast hML.symm]
      dsimp only [θ]; push_cast; field_simp [hL_pos.ne']; ring
    rw [← hgj]; exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hsq) hg_nn
  have hrefl : 2 * ∑ j ∈ Finset.range (L - 1), c j * g j =
      (Real.sqrt (K : ℝ) + Real.sqrt (M : ℝ)) * ∑ j ∈ Finset.range (L - 1), g j := by
    have h1 := (Finset.sum_range_reflect (fun j ↦ c j * g j) (L - 1)).symm
    rw [show 2 * ∑ j ∈ Finset.range (L - 1), c j * g j =
        ∑ j ∈ Finset.range (L - 1), (c j * g j + c (L - 1 - 1 - j) * g (L - 1 - 1 - j)) by
      rw [two_mul]; conv_lhs => rhs; rw [h1]
      rw [← Finset.sum_add_distrib], Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < L - 1 := Finset.mem_range.mp hj
    have hcast : ((L - 1 - 1 - j : ℕ) : ℝ) = (L : ℝ) - 2 - (j : ℝ) := by
      rw [show L - 1 - 1 - j = L - (j + 2) by omega, Nat.cast_sub (by omega : j + 2 ≤ L)]
      push_cast; ring
    rw [show g (L - 1 - 1 - j) = g j by dsimp [g, f]; rw [hcast]; ring, ← add_mul,
      show c j + c (L - 1 - 1 - j) = Real.sqrt (K : ℝ) + Real.sqrt (M : ℝ) by
        dsimp [c]; rw [hcast]; field_simp [hL_pos.ne']; ring]
  have hmul30 : (Real.sqrt (K : ℝ) + Real.sqrt (M : ℝ)) * (30 * ∑ j ∈ Finset.range (L - 1), g j) ≤
      hermiteLargestRoot K * (30 * ∑ j ∈ Finset.range L, f j ^ 2) := by
    linarith [hrefl ▸ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchord) zero_le_two).trans hray]
  dsimp only [g, f] at hmul30; rw [parabolic_sum_shift hL, parabolic_sum_sq L] at hmul30
  set D : ℝ := (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) * (((L : ℝ) + 1) ^ 2 + 1)
  rw [show (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) * (((L : ℝ) + 1) ^ 2 - 4) =
      (1 - 5 / (((L : ℝ) + 1) ^ 2 + 1)) * D by
    dsimp [D]; field_simp [ne_of_gt (by positivity : 0 < ((L : ℝ) + 1) ^ 2 + 1)]; ring] at hmul30
  exact le_of_mul_le_mul_right (by linarith :
    ((Real.sqrt (K : ℝ) + Real.sqrt (M : ℝ)) * (1 - 5 / (((L : ℝ) + 1) ^ 2 + 1))) * D ≤
      hermiteLargestRoot K * D) (by dsimp [D]; positivity)

private theorem lr {K : ℕ} (L : ℕ) (u v : ℝ)
    (h : 0 ≤ u ∧ (K : ℝ) ≤ u ^ 2 ∧ 0 ≤ v ∧ v ^ 2 ≤ ((K - L : ℕ) : ℝ) ∧
      ((1 + 5 / (((L : ℝ) + 1) ^ 2 + 1)) * u -
        (1 - 5 / (((L : ℝ) + 1) ^ 2 + 1)) * v) ^ 6 * 1024 * (K : ℝ) ≤ 9 ^ 6 := by norm_num)
    (hL : 1 ≤ L := by omega) (hLK : L ≤ K := by omega) :
    hermiteLowerBound K ≤ hermiteLargestRoot K := by
  rcases h with ⟨hu0, hu2, _, hv2, hw6⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (hL.trans hLK)
  set δ : ℝ := 5 / (((L : ℝ) + 1) ^ 2 + 1)
  have hδ1 : 0 ≤ 1 - δ := by
    dsimp only [δ]; rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  set w : ℝ := (1 + δ) * u - (1 - δ) * v
  have hw_ge : 2 * Real.sqrt (K : ℝ) -
      (Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ)) * (1 - δ) ≤ w := by
    dsimp only [w]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hu0, hu2⟩)
      (by dsimp [δ]; positivity : 0 ≤ 1 + δ),
      mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hv2) hδ1]
  set q : ℝ := 9 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6)
  have hq6 : q ^ 6 * 1024 * (K : ℝ) = 9 ^ 6 := by
    dsimp only [q]; rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 6,
      ← Real.rpow_mul (by norm_num), show -(5 : ℝ) / 3 * (6 : ℕ) = -10 by norm_num,
      Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = 1024 by norm_num,
      ← Real.rpow_natCast ((K : ℝ) ^ _) 6, ← Real.rpow_mul hK_pos.le,
      show -(1 : ℝ) / 6 * (6 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; field_simp [hK_pos.ne']
  have hw_le_q : w ≤ q := by
    by_contra! hgt
    linarith [hq6, hw6, mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hgt (by dsimp [q]; positivity) (by omega) : q ^ 6 < w ^ 6)
      (by positivity : 0 < 1024 * (K : ℝ))]
  have hpar := parabolic_rayleigh_le_hermiteLargestRoot hL hLK
  rw [hermiteLowerBound_apply]; dsimp only [δ] at hw_ge
  change 2 * Real.sqrt (K : ℝ) - q ≤ hermiteLargestRoot K; linarith

/-- Krasikov's lower bound $A_K \le \beta_K$ for all $K \ge 1$. -/
theorem hermiteLowerBound_le_hermiteLargestRoot {K : ℕ} (hK : 1 ≤ K) :
    hermiteLowerBound K ≤ hermiteLargestRoot K := by
  rcases lt_or_ge K 23 with hK23 | hK23
  · interval_cases K <;> [ exact lr 1 1 0; exact lr 2 (3/2) 0; exact lr 2 (7/4) 1;
      exact lr 3 2 1; exact lr 4 (7/3) 1; exact lr 4 (5/2) (4/3); exact lr 4 (8/3) (3/2);
      exact lr 5 3 (5/3); exact lr 5 3 2; exact lr 5 (10/3) (11/5); exact lr 6 (7/2) (11/5);
      exact lr 6 (7/2) (7/3); exact lr 6 (11/3) (5/2); exact lr 6 (15/4) (8/3);
      exact lr 7 4 (11/4); exact lr 7 4 3; exact lr 7 (13/3) (22/7); exact lr 7 (13/3) (13/4);
      exact lr 7 (9/2) (17/5); exact lr 7 (9/2) (7/2); exact lr 8 (14/3) (7/2);
      exact lr 8 (19/4) (11/3) ]
  · have ⟨hK_real, hK_pos⟩ : (23 : ℝ) ≤ K ∧ (0 : ℝ) < K := ⟨by exact_mod_cast hK23, by positivity⟩
    set s : ℝ := (2 * (K : ℝ)) ^ (1 / 3 : ℝ); set t : ℝ := 11 / 4 * s
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
    have hs3 : s ^ 3 = 2 * (K : ℝ) := by
      dsimp only [s]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
    have ht_ge : 1 ≤ t := by
      have : 1 < s := by by_contra! hle; linarith [pow_le_one₀ (n := 3) hs_pos.le hle, hs3, hK_real]
      dsimp only [t]; linarith
    have ht_le : t ≤ 7 / 16 * (K : ℝ) := by
      by_contra! hgt
      have hpow : (7 / 16 * (K : ℝ)) ^ 3 < t ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by omega)
      rw [show t ^ 3 = 1331 / 32 * (K : ℝ) by dsimp [t]; rw [mul_pow, hs3]; ring] at hpow
      nlinarith [mul_le_mul_of_nonneg_right (by nlinarith [hK_real] : 529 ≤ (K : ℝ) ^ 2) hK_pos.le]
    let L : ℕ := Nat.floor t; have hL1 : 1 ≤ L := Nat.le_floor (by simpa using ht_ge)
    have ⟨hL_le_t, ht_lt_L1, hsqrt_pos⟩ : (L : ℝ) ≤ t ∧ t < (L : ℝ) + 1 ∧ 0 < Real.sqrt K :=
      ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one t, Real.sqrt_pos.mpr hK_pos⟩
    have hLK : L ≤ K := by exact_mod_cast ((hL_le_t.trans ht_le).trans (by linarith) : (L : ℝ) ≤ K)
    have hsum_ge : 7 / 4 * Real.sqrt (K : ℝ) ≤
        Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ) := by
      have : (3 / 4 * Real.sqrt (K : ℝ)) ^ 2 ≤ ((K - L : ℕ) : ℝ) := by
        rw [Nat.cast_sub hLK, mul_pow, Real.sq_sqrt hK_pos.le]; linarith [hL_le_t.trans ht_le]
      linarith [Real.le_sqrt_of_sq_le this]
    have hsum_le : Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
      linarith [Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le K L : ((K - L : ℕ) : ℝ) ≤ K)]
    have hterm1 : Real.sqrt (K : ℝ) - Real.sqrt ((K - L : ℕ) : ℝ) ≤
        11 / 7 * (s / Real.sqrt (K : ℝ)) := by
      have hdiff_prod : (Real.sqrt (K : ℝ) - Real.sqrt ((K - L : ℕ) : ℝ)) *
          (Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ)) = (L : ℝ) := by
        rw [Nat.cast_sub hLK]; nlinarith [Real.sq_sqrt hK_pos.le,
          Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hLK : (L : ℝ) ≤ (K : ℝ)))]
      have hmul_le := (mul_le_mul_of_nonneg_left hsum_ge (by
        linarith [Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le K L : ((K - L : ℕ) : ℝ) ≤ K)])
        ).trans (hdiff_prod.trans_le hL_le_t)
      rw [mul_div_assoc', le_div_iff₀ hsqrt_pos]; dsimp only [t] at hmul_le; linarith
    have hterm2 : (Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ)) *
          (5 / (((L : ℝ) + 1) ^ 2 + 1)) ≤ 80 / 121 * (s / Real.sqrt (K : ℝ)) := by
      refine (mul_le_mul hsum_le (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith [pow_lt_pow_left₀ ht_lt_L1 (by positivity) (by omega : 2 ≠ 0)] :
          t ^ 2 ≤ ((L : ℝ) + 1) ^ 2 + 1)) (by positivity) (by positivity)).trans_eq ?_
      dsimp only [t]; field_simp [hs_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hK_pos.le, hs3]; ring
    have hs_div_eq : s / Real.sqrt (K : ℝ) =
        4 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6) := by
      dsimp only [s]; rw [Real.mul_rpow (by norm_num) hK_pos.le, Real.sqrt_eq_rpow, div_eq_mul_inv,
        ← Real.rpow_neg hK_pos.le, mul_assoc, ← Real.rpow_add hK_pos,
        show (1 / 3 : ℝ) + -(1 / 2) = -(1 : ℝ) / 6 by norm_num,
        show (2 : ℝ) ^ (1 / 3 : ℝ) = 4 * (2 : ℝ) ^ (-(5 : ℝ) / 3) by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]; norm_num,
        mul_assoc]
    have hsum_terms : (Real.sqrt (K : ℝ) - Real.sqrt ((K - L : ℕ) : ℝ)) +
        (Real.sqrt (K : ℝ) + Real.sqrt ((K - L : ℕ) : ℝ)) * (5 / (((L : ℝ) + 1) ^ 2 + 1)) ≤
        1891 / 847 * (s / Real.sqrt (K : ℝ)) := by linarith [hterm1, hterm2]
    rw [hs_div_eq] at hsum_terms; rw [hermiteLowerBound_apply]
    linarith [parabolic_rayleigh_le_hermiteLargestRoot hL1 hLK,
      show 0 ≤ (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6) by positivity]

/-- Two-sided Krasikov–Szegő bounds $A_K \le \beta_K \le B_K$ for $K \ge 1$. -/
theorem hermiteLargestRoot_bounds {K : ℕ} (hK : 1 ≤ K) :
    hermiteLowerBound K ≤ hermiteLargestRoot K ∧ hermiteLargestRoot K ≤ hermiteUpperBound K :=
  ⟨hermiteLowerBound_le_hermiteLargestRoot hK, hermiteLargestRoot_le_hermiteUpperBound hK⟩

/-- Asymptotic scaling $\lim_{K \to \infty} \frac{\beta_K}{\sqrt{K}} = 2$. -/
theorem tendsto_hermiteLargestRoot_div_sqrt :
    Tendsto (fun K : ℕ ↦ hermiteLargestRoot K / Real.sqrt (K : ℝ)) atTop (𝓝 2) := by
  have h0 := (Real.continuous_sqrt.tendsto 0).comp
    ((tendsto_const_nhds (x := (81 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero] at h0
  have hlow_lim : Tendsto (fun K : ℕ ↦ (2 : ℝ) - Real.sqrt ((81 : ℝ) / (K : ℝ))) atTop (𝓝 2) := by
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have herr : 9 * (2 : ℝ) ^ (-(5 : ℝ) / 3) * (K : ℝ) ^ (-(1 : ℝ) / 6) ≤ 9 := by
      nlinarith [Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : -(5 : ℝ) / 3 ≤ 0), Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (-(5 : ℝ) / 3), Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hK : (1 : ℝ) ≤ K)
          (by norm_num : -(1 : ℝ) / 6 ≤ 0), Real.rpow_nonneg hK_pos.le (-(1 : ℝ) / 6)]
    have hle := hermiteLowerBound_le_hermiteLargestRoot hK; rw [hermiteLowerBound_apply] at hle
    rw [Real.sqrt_div (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      le_div_iff₀ (Real.sqrt_pos.mpr hK_pos), sub_mul,
      div_mul_cancel₀ 9 (Real.sqrt_pos.mpr hK_pos).ne']; linarith
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      (hermiteLargestRoot_le_two_mul_sqrt K)

/-- Little-$o$ expansion $\beta_K = 2\sqrt{K} + o(\sqrt{K})$ as $K \to \infty$. -/
theorem isLittleO_hermiteLargestRoot_sub_two_mul_sqrt :
    (fun K : ℕ ↦ hermiteLargestRoot K - 2 * Real.sqrt (K : ℝ)) =o[atTop]
      (fun K : ℕ ↦ Real.sqrt (K : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_ge_atTop 1, tendsto_hermiteLargestRoot_div_sqrt.eventually
    (eventually_gt_nhds (by linarith : 2 - c < 2))] with K hK hgt
  have hpos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlow : (2 - c) * Real.sqrt (K : ℝ) < hermiteLargestRoot K := (lt_div_iff₀ hpos).mp hgt
  simp only [Real.norm_eq_abs, abs_of_pos hpos, abs_le]
  exact ⟨by linarith, by linarith [hermiteLargestRoot_le_two_mul_sqrt K]⟩

end Papers.arxiv_2506_16253
