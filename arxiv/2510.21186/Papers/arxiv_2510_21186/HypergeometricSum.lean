module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.ComplexReflections
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 2.3 Series Preliminaries: Binomial Series, Regularized Expansion, and Gauss Summation
(`arXiv:2510.21186v1`)

Analytic series identities underlying Section 2.3 of Benoît Collins and Sho Matsumoto,
*"Weingarten Calculus with Virtual Isometries"* (`arXiv:2510.21186v1`, *SIGMA* 22 (2026), 077):
integer binomial series, Gauss hypergeometric summation at $z = 1$, and the radially regularized
double-series limit for moments of $P_n(x) = I_n - R_n(x)$ on $S^{2n-1}$.

## Main declarations

- `risingFactorial_neg_natCast_of_lt`, `risingFactorial_neg_natCast_div_factorial`,
  `sum_choose_risingFactorial_div`: negative-integer rising factorials and terminating
  Chu–Vandermonde summation at $z = 1$.
- `hasSum_risingFactorial_neg_int_zpow`: integer binomial series and summability on $\|w\| < 1$.
- `gauss_hypergeometric_one_int`: integer-parameter Gauss hypergeometric summation at $z = 1$.
- `tendsto_tsum_sphere_moment_rankOneDiffMatrix`: regularized double-series limit for $P_n$ moments.

## Source correspondence

- `CollinsMatsumoto20251024.tex:511-535`: `hasSum_risingFactorial_neg_int_zpow`,
  `tendsto_tsum_sphere_moment_rankOneDiffMatrix`.
- `CollinsMatsumoto20251024.tex:554-571, 619-631`: `sum_choose_risingFactorial_div`,
  `gauss_hypergeometric_one_int`.

## Formalization Notes

None in the binomial and Gauss hypergeometric summation identities of Section 2.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Integer Binomial Series and Gauss Hypergeometric Summation at $z = 1$ -/

/-- For $d < m$, the rising factorial $(-d)^{\uparrow m}$ vanishes because its $d$-th factor is
zero. -/
theorem risingFactorial_neg_natCast_of_lt {d m : ℕ} (hdm : d < m) :
    risingFactorial (-(d : ℂ)) m = 0 := by
  rw [risingFactorial_def]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hdm) (by ring)

/-- For $m \le d$, $(-d)^{\uparrow m} / m! = (-1)^m \binom{d}{m}$. -/
theorem risingFactorial_neg_natCast_div_factorial {d m : ℕ} (hmd : m ≤ d) :
    risingFactorial (-(d : ℂ)) m / (m.factorial : ℂ) = (-1 : ℂ) ^ m * (d.choose m : ℂ) := by
  rw [risingFactorial_neg_natCast, fallingFactorial_eq_natCast_descFactorial hmd,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

private lemma risingFactorial_succ_natCast_div_factorial (u m : ℕ) :
    risingFactorial ((u + 1 : ℕ) : ℂ) m / (m.factorial : ℂ) = ((u + m).choose u : ℂ) := by
  rw [risingFactorial_natCast_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  simpa [add_comm] using congrArg (Nat.cast (R := ℂ)) (Nat.choose_symm_add (a := u) (b := m)).symm

private lemma partialSum_choose_mul_one_sub {R : Type*} [CommRing R] (u N : ℕ) (w : R) :
    (1 - w) * (∑ m ∈ Finset.range N, ((u + 1 + m).choose (u + 1) : R) * w ^ m) =
      (∑ m ∈ Finset.range N, ((u + m).choose u : R) * w ^ m) -
        ((u + N).choose (u + 1) : R) * w ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih,
      show u + (N + 1) = u + 1 + N by omega,
      show (u + 1 + N).choose (u + 1) = (u + N).choose (u + 1) + (u + N).choose u by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.choose_succ_succ (u + N) u,
      Nat.cast_add]
    ring

private lemma hasSum_choose_add_mul_pow (u : ℕ) :
    ∀ {w : ℂ}, ‖w‖ < 1 →
      HasSum (fun m : ℕ ↦ ((u + m).choose u : ℂ) * w ^ m) ((1 - w)⁻¹ ^ (u + 1)) ∧
        HasSum (fun m : ℕ ↦ ((u + m).choose u : ℝ) * ‖w‖ ^ m) ((1 - ‖w‖)⁻¹ ^ (u + 1)) := by
  induction u with
  | zero =>
    intro w hw
    exact ⟨by simpa using hasSum_geometric_of_norm_lt_one hw,
      by simpa using hasSum_geometric_of_lt_one (norm_nonneg w) hw⟩
  | succ u ih =>
    intro w hw
    have hsum_norm : Summable (fun m : ℕ ↦ ((u + 1 + m).choose (u + 1) : ℝ) * ‖w‖ ^ m) := by
      refine summable_of_sum_range_le (c := (1 - ‖w‖)⁻¹ ^ (u + 2))
        (fun _ ↦ by positivity) fun N ↦ ?_
      have hid := partialSum_choose_mul_one_sub u N ‖w‖
      have hle_u := sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity) (ih hw).2
      have hrem : 0 ≤ ((u + N).choose (u + 1) : ℝ) * ‖w‖ ^ N := by positivity
      exact ((le_div_iff₀' (sub_pos.mpr hw)).mpr (by linarith)).trans_eq
        (by rw [div_eq_mul_inv, ← pow_succ])
    have hrem_R : Tendsto (fun N : ℕ ↦ ((u + N).choose (u + 1) : ℝ) * ‖w‖ ^ N) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun N ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_choose (u + 1) (by omega))
          (pow_nonneg (norm_nonneg w) N))
        hsum_norm.tendsto_atTop_zero
    have hrem_C : Tendsto (fun N : ℕ ↦ ((u + N).choose (u + 1) : ℂ) * w ^ N) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [norm_pow] using hrem_R)
    have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ by
      have : (1 : ℝ) = ‖w‖ := by rw [← norm_one (α := ℂ), sub_eq_zero.mp h0]
      linarith
    have hdiv_C := (Tendsto.const_mul (1 - w)⁻¹ (by
      simp_rw [partialSum_choose_mul_one_sub]
      simpa using (ih hw).1.tendsto_sum_nat.sub hrem_C :
        Tendsto (fun N : ℕ ↦ (1 - w) * ∑ m ∈ Finset.range N,
          ((u + 1 + m).choose (u + 1) : ℂ) * w ^ m) atTop (𝓝 ((1 - w)⁻¹ ^ (u + 1))))).congr
      fun N ↦ inv_mul_cancel_left₀ h1w_ne _
    have hdiv_R := (Tendsto.const_mul (1 - ‖w‖)⁻¹ (by
      simp_rw [partialSum_choose_mul_one_sub]
      simpa using (ih hw).2.tendsto_sum_nat.sub hrem_R :
        Tendsto (fun N : ℕ ↦ (1 - ‖w‖) * ∑ m ∈ Finset.range N,
          ((u + 1 + m).choose (u + 1) : ℝ) * ‖w‖ ^ m) atTop (𝓝 ((1 - ‖w‖)⁻¹ ^ (u + 1))))).congr
      fun N ↦ inv_mul_cancel_left₀ (ne_of_gt (sub_pos.mpr hw)) _
    rw [mul_comm, ← pow_succ] at hdiv_C hdiv_R
    exact ⟨(Summable.of_norm_bounded hsum_norm fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]).hasSum_iff_tendsto_nat.mpr hdiv_C,
      hsum_norm.hasSum_iff_tendsto_nat.mpr hdiv_R⟩

/-- For any integer $s \in \mathbb{Z}$ and complex number $w \in \mathbb{C}$ with $\|w\| < 1$, the
binomial series $\sum_{m=0}^\infty \frac{(-s)^{\uparrow m}}{m!} w^m$ is absolutely summable and
converges to $(1 - w)^s$. -/
theorem hasSum_risingFactorial_neg_int_zpow (s : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ ↦ risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ) * w ^ m)
      ((1 - w) ^ s) ∧
      Summable (fun m : ℕ ↦ ‖risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ)‖ * ‖w‖ ^ m) := by
  rcases Int.eq_nat_or_neg s with ⟨d, rfl | rfl⟩
  · have hsupp : ∀ m ∉ Finset.range (d + 1),
        risingFactorial (-(((d : ℕ) : ℤ) : ℂ)) m / (m.factorial : ℂ) * w ^ m = 0 := fun m hm ↦ by
      have hlt : d < m := not_lt.mp (Finset.mem_range.not.mp hm)
      simp [Int.cast_natCast, risingFactorial_neg_natCast_of_lt hlt]
    refine ⟨?_, summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun m hm ↦ by
      have hlt : d < m := not_lt.mp (Finset.mem_range.not.mp hm)
      simp [Int.cast_natCast, risingFactorial_neg_natCast_of_lt hlt]⟩
    rw [zpow_natCast]
    have hsum_eq : (∑ m ∈ Finset.range (d + 1),
        risingFactorial (-(((d : ℕ) : ℤ) : ℂ)) m / (m.factorial : ℂ) * w ^ m) = (1 - w) ^ d := by
      rw [show (1 - w) ^ d = (-w + 1) ^ d by ring, add_pow]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [Int.cast_natCast,
          risingFactorial_neg_natCast_div_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        ring
    exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hsupp
  · cases d with
    | zero =>
      simp only [Nat.cast_zero, Int.cast_zero, neg_zero, zpow_zero]
      refine ⟨(hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ ?_,
        summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_⟩
      · rcases m with _ | m
        · simp
        · rw [ite_eq_right (Nat.succ_ne_zero m), risingFactorial_succ_left, zero_mul, zero_div,
            zero_mul]
      · rcases m with _ | m
        · exact absurd (Finset.mem_singleton_self 0) hm
        · rw [risingFactorial_succ_left, zero_mul, zero_div, norm_zero, zero_mul]
    | succ u =>
      have hcoeff : ∀ m : ℕ, risingFactorial (-((-(u + 1 : ℕ) : ℤ) : ℂ)) m / (m.factorial : ℂ) =
          ((u + m).choose u : ℂ) := fun m ↦ by
        rw [Int.cast_neg, Int.cast_natCast, neg_neg, risingFactorial_succ_natCast_div_factorial]
      simp_rw [hcoeff, Complex.norm_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      exact ⟨(hasSum_choose_add_mul_pow u hw).1, (hasSum_choose_add_mul_pow u hw).2.summable⟩

private lemma sum_range_succ_choose_mul {R : Type*} [CommRing R] (d : ℕ) (g : ℕ → R) :
    (∑ m ∈ Finset.range (d + 2), ((d + 1).choose m : R) * g m) =
      (∑ m ∈ Finset.range (d + 1), (d.choose m : R) * g m) +
        ∑ m ∈ Finset.range (d + 1), (d.choose m : R) * g (m + 1) := by
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => enter [1]; rw [Finset.sum_range_succ']
  have hlhs : (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : R) * g (k + 1)) =
      (∑ k ∈ Finset.range (d + 1), (d.choose k : R) * g (k + 1)) +
        ∑ k ∈ Finset.range (d + 1), (d.choose (k + 1) : R) * g (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
  rw [hlhs, Finset.sum_range_succ (fun k ↦ (d.choose (k + 1) : R) * g (k + 1)) d,
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  ring

/-- Terminating Chu–Vandermonde / Gauss hypergeometric summation at $z = 1$: for any
$d \in \mathbb{N}$ and $\beta, \gamma \in \mathbb{C}$ with $\gamma + k \ne 0$ for all $k < d$,
$\sum_{m=0}^d (-1)^m \binom{d}{m} \frac{\beta^{\uparrow m}}{\gamma^{\uparrow m}} =
\frac{(\gamma - \beta)^{\uparrow d}}{\gamma^{\uparrow d}}$. -/
theorem sum_choose_risingFactorial_div (d : ℕ) :
    ∀ (β γ : ℂ), (∀ k < d, γ + (k : ℂ) ≠ 0) →
      (∑ m ∈ Finset.range (d + 1),
        (-1 : ℂ) ^ m * (d.choose m : ℂ) * (risingFactorial β m / risingFactorial γ m)) =
        risingFactorial (γ - β) d / risingFactorial γ d := by
  have hrf_nz : ∀ {γ : ℂ} {k : ℕ}, (∀ j < k, γ + (j : ℂ) ≠ 0) → risingFactorial γ k ≠ 0 := by
    intro γ k h; rw [risingFactorial_def, Finset.prod_ne_zero_iff]
    exact fun j hj ↦ h j (Finset.mem_range.mp hj)
  induction d with
  | zero => intro _ _ _; simp
  | succ d ih =>
    intro β γ hγ
    have hγ0 : γ ≠ 0 := by simpa using hγ 0 (Nat.succ_pos d)
    have hγ_d : ∀ k < d, γ + (k : ℂ) ≠ 0 := fun k hk ↦ hγ k (Nat.lt_succ_of_lt hk)
    have hγ1_d : ∀ k < d, γ + 1 + (k : ℂ) ≠ 0 := fun k hk ↦ by
      have h := hγ (k + 1) (Nat.succ_lt_succ hk); push_cast at h
      exact fun h0 ↦ h (by linear_combination h0)
    have hsplit := sum_range_succ_choose_mul d
      (fun m ↦ (-1 : ℂ) ^ m * (risingFactorial β m / risingFactorial γ m))
    simp_rw [show ∀ s m : ℕ,
      (s.choose m : ℂ) * ((-1 : ℂ) ^ m * (risingFactorial β m / risingFactorial γ m)) =
        (-1 : ℂ) ^ m * (s.choose m : ℂ) * (risingFactorial β m / risingFactorial γ m) from
      fun _ _ ↦ by ring] at hsplit
    have hsecond : (∑ m ∈ Finset.range (d + 1), (d.choose m : ℂ) * ((-1 : ℂ) ^ (m + 1) *
        (risingFactorial β (m + 1) / risingFactorial γ (m + 1)))) =
        -(β / γ) * ∑ m ∈ Finset.range (d + 1), (-1 : ℂ) ^ m * (d.choose m : ℂ) *
          (risingFactorial (β + 1) m / risingFactorial (γ + 1) m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [pow_succ, risingFactorial_succ_left β m, risingFactorial_succ_left γ m]; ring
    rw [hsplit, ih β γ hγ_d, hsecond, ih (β + 1) (γ + 1) hγ1_d,
      show γ + 1 - (β + 1) = γ - β by ring, risingFactorial_succ (γ - β) d,
      risingFactorial_succ γ d]
    have heq_rf : γ * risingFactorial (γ + 1) d = risingFactorial γ d * (γ + (d : ℂ)) := by
      rw [← risingFactorial_succ_left, risingFactorial_succ]
    field_simp [hγ0, hrf_nz hγ_d, hrf_nz hγ1_d, hγ d (Nat.lt_succ_self d)]
    linear_combination risingFactorial (γ - β) d * β * heq_rf

private lemma ascFactorial_cast_pos (a m : ℕ) : (0 : ℝ) < ((a + 1).ascFactorial m : ℝ) := by
  exact_mod_cast Nat.ascFactorial_pos a m

private lemma ascFactorial_div_le_inv (v r₀ N : ℕ) :
    ((v + 1).ascFactorial N : ℝ) / ((r₀ + v + 2).ascFactorial N : ℝ) ≤
      ((v + 1 : ℕ) : ℝ) / ((v + 1 + N : ℕ) : ℝ) := by
  have hmono : ((v + 2).ascFactorial N : ℝ) ≤ ((r₀ + v + 2).ascFactorial N : ℝ) := by
    exact_mod_cast (by
      rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
      exact Finset.prod_le_prod fun j _ ↦ by omega :
        (v + 2).ascFactorial N ≤ (r₀ + v + 2).ascFactorial N)
  have hpos_v2 := ascFactorial_cast_pos (v + 1) N
  have hle := div_le_div_of_nonneg_left (Nat.cast_nonneg ((v + 1).ascFactorial N)) hpos_v2 hmono
  have hid : ((v + 1 : ℕ) : ℝ) * ((v + 2).ascFactorial N : ℝ) =
      ((v + 1 + N : ℕ) : ℝ) * ((v + 1).ascFactorial N : ℝ) := by
    exact_mod_cast Nat.succ_ascFactorial (v + 1) N
  have hpos_vN : (0 : ℝ) < ((v + 1 + N : ℕ) : ℝ) := by positivity
  exact hle.trans_eq ((div_eq_div_iff (ne_of_gt hpos_v2) (ne_of_gt hpos_vN)).mpr (by linarith))

private lemma hasSum_hypergeometric_pos_base (v₀ r₀ : ℕ) :
    HasSum
      (fun m : ℕ ↦ (((1 : ℕ).ascFactorial m : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
        ((m.factorial : ℝ) * ((r₀ + 0 + v₀ + 3).ascFactorial m : ℝ)))
      ((((r₀ + 0 + v₀ + 2).factorial : ℝ) * (r₀.factorial : ℝ)) /
        (((r₀ + v₀ + 1).factorial : ℝ) * ((r₀ + 0 + 1).factorial : ℝ))) := by
  simp only [add_zero, Nat.one_ascFactorial]
  let c₀ := r₀ + v₀ + 2
  let h : ℕ → ℝ := fun m ↦ ((v₀ + 1).ascFactorial m : ℝ) / (c₀.ascFactorial m : ℝ)
  have hterm : ∀ m : ℕ, ((m.factorial : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
      ((m.factorial : ℝ) * ((c₀ + 1).ascFactorial m : ℝ)) =
      ((c₀ : ℝ) / ((r₀ + 1 : ℕ) : ℝ)) * (h m - h (m + 1)) := fun m ↦ by
    have hc0_ne : (c₀ : ℝ) ≠ 0 := by positivity
    have hcm_pos : (0 : ℝ) < (c₀.ascFactorial m : ℝ) := ascFactorial_cast_pos (r₀ + v₀ + 1) m
    have hrel : (c₀ : ℝ) * ((c₀ + 1).ascFactorial m : ℝ) =
        (((c₀ + m : ℕ) : ℝ)) * (c₀.ascFactorial m : ℝ) := by
      exact_mod_cast Nat.succ_ascFactorial c₀ m
    have hdiff_h : h m - h (m + 1) = (((r₀ + 1 : ℕ) : ℝ) / (c₀ : ℝ)) *
        (((v₀ + 1).ascFactorial m : ℝ) / ((c₀ + 1).ascFactorial m : ℝ)) := by
      dsimp only [h]
      have hv_succ : ((v₀ + 1).ascFactorial (m + 1) : ℝ) =
          (((v₀ + 1 + m : ℕ) : ℝ)) * ((v₀ + 1).ascFactorial m : ℝ) := by
        exact_mod_cast Nat.ascFactorial_succ
      have hc_succ : (c₀.ascFactorial (m + 1) : ℝ) =
          (c₀ : ℝ) * ((c₀ + 1).ascFactorial m : ℝ) := by
        exact_mod_cast (Nat.ascFactorial_succ (n := c₀) (k := m)).trans
          (Nat.succ_ascFactorial c₀ m).symm
      rw [hv_succ, hc_succ]
      field_simp [hc0_ne, ne_of_gt hcm_pos, ne_of_gt (ascFactorial_cast_pos c₀ m),
        ne_of_gt (ascFactorial_cast_pos v₀ m)]
      have hsub : (((c₀ + m : ℕ) : ℝ)) - (((v₀ + 1 + m : ℕ) : ℝ)) = ((r₀ + 1 : ℕ) : ℝ) := by
        push_cast [c₀]; ring
      linear_combination hrel + (c₀.ascFactorial m : ℝ) * hsub
    rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), hdiff_h]
    field_simp [hc0_ne, (by positivity : ((r₀ + 1 : ℕ) : ℝ) ≠ 0)]
  have hh_tendsto : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by dsimp only [h]; positivity) (fun N ↦ ascFactorial_div_le_inv v₀ r₀ N)
      ((tendsto_const_nhds (x := ((v₀ + 1 : ℕ) : ℝ)).div_atTop
        (tendsto_atTop_add_const_left atTop ((v₀ + 1 : ℕ) : ℝ)
          tendsto_natCast_atTop_atTop)).congr fun _ ↦ by push_cast; ring)
  have htel : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      ((c₀ : ℝ) / ((r₀ + 1 : ℕ) : ℝ)) * (h m - h (m + 1))) atTop
      (𝓝 (((((r₀ + v₀ + 2).factorial : ℝ) * (r₀.factorial : ℝ)) /
        (((r₀ + v₀ + 1).factorial : ℝ) * ((r₀ + 1).factorial : ℝ))))) := by
    have hh0 : h 0 = 1 := by simp [h]
    simp_rw [← Finset.mul_sum, Finset.sum_range_sub', hh0]
    have htarget : ((c₀ : ℝ) / ((r₀ + 1 : ℕ) : ℝ)) * (1 - 0) =
        ((((r₀ + v₀ + 2).factorial : ℝ) * (r₀.factorial : ℝ)) /
          (((r₀ + v₀ + 1).factorial : ℝ) * ((r₀ + 1).factorial : ℝ))) := by
      rw [Nat.factorial_succ (r₀ + v₀ + 1), Nat.factorial_succ r₀]; push_cast [c₀]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r₀ + v₀ + 1)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r₀),
        (by positivity : ((r₀ + 1 : ℕ) : ℝ) ≠ 0)]
      ring
    exact htarget ▸ ((tendsto_const_nhds.sub hh_tendsto).const_mul _)
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr
    (htel.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ (hterm m).symm)

private lemma hasSum_hypergeometric_pos_real (u₀ : ℕ) :
    ∀ (v₀ r₀ : ℕ), HasSum
      (fun m : ℕ ↦ (((u₀ + 1).ascFactorial m : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
        ((m.factorial : ℝ) * ((r₀ + u₀ + v₀ + 3).ascFactorial m : ℝ)))
      ((((r₀ + u₀ + v₀ + 2).factorial : ℝ) * (r₀.factorial : ℝ)) /
        (((r₀ + v₀ + 1).factorial : ℝ) * ((r₀ + u₀ + 1).factorial : ℝ))) := by
  induction u₀ with
  | zero => exact hasSum_hypergeometric_pos_base
  | succ u₀ ih =>
    intro v₀ r₀
    let c₀ := r₀ + u₀ + v₀ + 3
    have hcomb := ((ih v₀ r₀).mul_left (c₀ : ℝ)).add
      ((ih v₀ (r₀ + 1)).mul_left (-((r₀ + v₀ + 2 : ℕ) : ℝ)))
    have hterm : ∀ m : ℕ,
        (c₀ : ℝ) * ((((u₀ + 1).ascFactorial m : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
            ((m.factorial : ℝ) * (c₀.ascFactorial m : ℝ))) +
          (-((r₀ + v₀ + 2 : ℕ) : ℝ)) *
            ((((u₀ + 1).ascFactorial m : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
              ((m.factorial : ℝ) * ((c₀ + 1).ascFactorial m : ℝ))) =
          ((u₀ + 1 : ℕ) : ℝ) *
            ((((u₀ + 2).ascFactorial m : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
              ((m.factorial : ℝ) * ((c₀ + 1).ascFactorial m : ℝ))) := fun m ↦ by
      have hcm_pos : (0 : ℝ) < (c₀.ascFactorial m : ℝ) :=
        ascFactorial_cast_pos (r₀ + u₀ + v₀ + 2) m
      have hrel_c : (c₀ : ℝ) * ((c₀ + 1).ascFactorial m : ℝ) =
          (((c₀ + m : ℕ) : ℝ)) * (c₀.ascFactorial m : ℝ) := by
        exact_mod_cast Nat.succ_ascFactorial c₀ m
      have hrel_u : ((u₀ + 1 : ℕ) : ℝ) * ((u₀ + 2).ascFactorial m : ℝ) =
          (((u₀ + 1 + m : ℕ) : ℝ)) * ((u₀ + 1).ascFactorial m : ℝ) := by
        exact_mod_cast Nat.succ_ascFactorial (u₀ + 1) m
      have hsub_c : (((c₀ + m : ℕ) : ℝ)) - ((r₀ + v₀ + 2 : ℕ) : ℝ) =
          (((u₀ + 1 + m : ℕ) : ℝ)) := by push_cast [c₀]; ring
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), ne_of_gt hcm_pos,
        ne_of_gt (ascFactorial_cast_pos c₀ m), ne_of_gt (ascFactorial_cast_pos v₀ m)]
      linear_combination ((u₀ + 1).ascFactorial m : ℝ) * hrel_c +
        ((u₀ + 1).ascFactorial m : ℝ) * (c₀.ascFactorial m : ℝ) * hsub_c -
        (c₀.ascFactorial m : ℝ) * hrel_u
    simp only [show r₀ + 1 + u₀ + v₀ + 3 = c₀ + 1 by omega,
      show r₀ + 1 + u₀ + v₀ + 2 = c₀ by omega, show r₀ + 1 + v₀ + 1 = r₀ + v₀ + 2 by omega,
      show r₀ + 1 + u₀ + 1 = r₀ + u₀ + 2 by omega, show r₀ + u₀ + v₀ + 3 = c₀ from rfl] at hcomb
    have hu_ne : ((u₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiv := ((hcomb.congr_fun fun m ↦ (hterm m).symm).mul_left
      ((u₀ + 1 : ℕ) : ℝ)⁻¹).congr_fun fun m ↦ (inv_mul_cancel_left₀ hu_ne _).symm
    simp only [show r₀ + (u₀ + 1) + v₀ + 3 = c₀ + 1 by omega,
      show r₀ + (u₀ + 1) + v₀ + 2 = c₀ by omega, show r₀ + (u₀ + 1) + 1 = r₀ + u₀ + 2 by omega]
    have hval_eq : ((u₀ + 1 : ℕ) : ℝ)⁻¹ *
        ((c₀ : ℝ) * ((((r₀ + u₀ + v₀ + 2).factorial : ℝ) * (r₀.factorial : ℝ)) /
            (((r₀ + v₀ + 1).factorial : ℝ) * ((r₀ + u₀ + 1).factorial : ℝ))) +
          (-((r₀ + v₀ + 2 : ℕ) : ℝ)) * (((c₀.factorial : ℝ) * ((r₀ + 1).factorial : ℝ)) /
            (((r₀ + v₀ + 2).factorial : ℝ) * ((r₀ + u₀ + 2).factorial : ℝ)))) =
        ((c₀.factorial : ℝ) * (r₀.factorial : ℝ)) /
          (((r₀ + v₀ + 1).factorial : ℝ) * ((r₀ + u₀ + 2).factorial : ℝ)) := by
      have hf_c : c₀.factorial = c₀ * (r₀ + u₀ + v₀ + 2).factorial := Nat.factorial_succ _
      rw [hf_c, Nat.factorial_succ r₀, Nat.factorial_succ (r₀ + v₀ + 1),
        Nat.factorial_succ (r₀ + u₀ + 1)]; push_cast [c₀]
      field_simp [hu_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r₀ + v₀ + 1)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r₀ + u₀ + 1)),
        (by positivity : ((r₀ + v₀ + 2 : ℕ) : ℝ) ≠ 0),
        (by positivity : ((r₀ + u₀ + 2 : ℕ) : ℝ) ≠ 0)]
      ring
    rwa [hval_eq] at hdiv

private lemma gauss_hypergeometric_one_of_le (c₀ d q₀ : ℕ) :
    let s : ℤ := ((c₀ + d : ℕ) : ℤ) - (c₀ : ℤ)
    let t : ℤ := (q₀ : ℤ) - (c₀ : ℤ)
    Summable (fun m : ℕ ↦ ‖risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
      ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m)‖) ∧
      (∑' m : ℕ, risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
        ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m)) =
        ((c₀.factorial : ℂ) * ((q₀ + d).factorial : ℂ)) /
          (((c₀ + d).factorial : ℂ) * (q₀.factorial : ℂ)) := by
  intro s t
  have hs : (-(s : ℂ)) = -(d : ℂ) := by dsimp [s]; push_cast; ring
  have ht : (-(t : ℂ)) = (c₀ : ℂ) - (q₀ : ℂ) := by dsimp [t]; push_cast; ring
  have hsupp_C : ∀ m ∉ Finset.range (d + 1),
      risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
        ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m) = 0 := fun m hm ↦ by
    simp [hs, risingFactorial_neg_natCast_of_lt (not_lt.mp (Finset.mem_range.not.mp hm))]
  refine ⟨summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun m hm ↦ by
    rw [hsupp_C m hm, norm_zero], ?_⟩
  rw [tsum_eq_sum hsupp_C]
  have hsum_rew : (∑ m ∈ Finset.range (d + 1),
      risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
        ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m)) =
      ∑ m ∈ Finset.range (d + 1), (-1 : ℂ) ^ m * (d.choose m : ℂ) *
        (risingFactorial ((c₀ : ℂ) - (q₀ : ℂ)) m / risingFactorial ((c₀ + 1 : ℕ) : ℂ) m) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [hs, ht, mul_div_mul_comm,
        risingFactorial_neg_natCast_div_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [hsum_rew, sum_choose_risingFactorial_div d ((c₀ : ℂ) - (q₀ : ℂ)) ((c₀ + 1 : ℕ) : ℂ)
    fun k _ ↦ by exact_mod_cast (by omega : c₀ + 1 + k ≠ 0),
    show ((c₀ + 1 : ℕ) : ℂ) - ((c₀ : ℂ) - (q₀ : ℂ)) = ((q₀ + 1 : ℕ) : ℂ) by push_cast; ring]
  have hfac : ∀ a k : ℕ, ((a + k).factorial : ℂ) =
      (a.factorial : ℂ) * risingFactorial ((a + 1 : ℕ) : ℂ) k := fun a k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, risingFactorial_succ]
      push_cast; ring
  rw [hfac c₀ d, hfac q₀ d]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c₀),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q₀),
    risingFactorial_natCast_ne_zero (Nat.succ_pos c₀) d]

/-- For natural numbers $c_0, p_0, q_0, r_0 \in \mathbb{N}$ satisfying $c_0 + r_0 = p_0 + q_0$,
setting $s = p_0 - c_0 \in \mathbb{Z}$ and $t = q_0 - c_0 \in \mathbb{Z}$, the Gauss
hypergeometric series $\sum_{m=0}^\infty \frac{(-s)^{\uparrow m} (-t)^{\uparrow m}}{m!\,
(c_0 + 1)^{\uparrow m}}$ at $z = 1$ is absolutely summable and equals
$\frac{c_0!\, r_0!}{p_0!\, q_0!}$. -/
theorem gauss_hypergeometric_one_int {c₀ p₀ q₀ r₀ : ℕ} (h : c₀ + r₀ = p₀ + q₀) :
    let s : ℤ := (p₀ : ℤ) - (c₀ : ℤ)
    let t : ℤ := (q₀ : ℤ) - (c₀ : ℤ)
    Summable (fun m : ℕ ↦ ‖risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
      ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m)‖) ∧
      (∑' m : ℕ, risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
        ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m)) =
        ((c₀.factorial : ℂ) * (r₀.factorial : ℂ)) / ((p₀.factorial : ℂ) * (q₀.factorial : ℂ)) := by
  intro s t
  by_cases hcp : c₀ ≤ p₀
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcp
    obtain rfl : r₀ = q₀ + d := by omega
    exact gauss_hypergeometric_one_of_le c₀ d q₀
  · by_cases hcq : c₀ ≤ q₀
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcq
      obtain rfl : r₀ = p₀ + d := by omega
      obtain ⟨hsum, hval⟩ := gauss_hypergeometric_one_of_le c₀ d p₀
      exact ⟨hsum.congr fun _ ↦ by congr 2; ring,
        (tsum_congr fun _ ↦ by ring).trans (hval.trans (by ring))⟩
    · push Not at hcp hcq
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℕ, c₀ = p₀ + (u₀ + 1) := ⟨c₀ - p₀ - 1, by omega⟩
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℕ, c₀ = q₀ + (v₀ + 1) := ⟨c₀ - q₀ - 1, by omega⟩
      have hp : p₀ = r₀ + v₀ + 1 := by omega
      have hq : q₀ = r₀ + u₀ + 1 := by omega
      have hc : c₀ = r₀ + u₀ + v₀ + 2 := by omega
      have hsC : -(s : ℂ) = ((u₀ + 1 : ℕ) : ℂ) := by dsimp [s]; subst hp hc; push_cast; ring
      have htC : -(t : ℂ) = ((v₀ + 1 : ℕ) : ℂ) := by dsimp [t]; subst hq hc; push_cast; ring
      have hreal := hasSum_hypergeometric_pos_real u₀ v₀ r₀
      have hterm_eq : ∀ m : ℕ, risingFactorial (-(s : ℂ)) m * risingFactorial (-(t : ℂ)) m /
          ((m.factorial : ℂ) * risingFactorial ((c₀ + 1 : ℕ) : ℂ) m) =
          (((((u₀ + 1).ascFactorial m : ℝ) * ((v₀ + 1).ascFactorial m : ℝ)) /
            ((m.factorial : ℝ) * ((r₀ + u₀ + v₀ + 3).ascFactorial m : ℝ)) : ℝ) : ℂ) := fun m ↦ by
        rw [hsC, htC, show c₀ + 1 = r₀ + u₀ + v₀ + 3 by omega,
          risingFactorial_natCast_eq_ascFactorial, risingFactorial_natCast_eq_ascFactorial,
          risingFactorial_natCast_eq_ascFactorial]
        push_cast; rfl
      refine ⟨hreal.summable.congr fun m ↦ ?_, ?_⟩
      · rw [hterm_eq m, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp_rw [hterm_eq]; rw [(Complex.hasSum_ofReal.mpr hreal).tsum_eq]
        subst hp hq hc; push_cast; rfl

/-! ### 2. Radially Regularized Binomial-Series Limit for $P_n(x)$ Moments -/

private lemma prod_univ_eq_lastIndex_mul_filter {n : ℕ} {M : Type*} [CommMonoid M]
    (hn : 1 ≤ n) (g : Fin n → M) :
    (∏ k : Fin n, g k) =
      g (lastIndex hn) * ∏ k ∈ Finset.univ.filter (· < lastIndex hn), g k := by
  have hins : insert (lastIndex hn) (Finset.univ.filter (· < lastIndex hn)) = Finset.univ := by
    ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle : k.1 ≤ (lastIndex hn).1 := by rw [lastIndex_val]; omega
    exact (eq_or_lt_of_le hle).imp Fin.ext id
  conv_lhs => rw [← hins]
  exact Finset.prod_insert (by simp)

private lemma eq_lastIndex_of_not_lt {n : ℕ} (hn : 1 ≤ n) {k : Fin n}
    (hk : ¬ k < lastIndex hn) : k = lastIndex hn := by
  apply Fin.ext; have hlt := k.isLt; have hge : (lastIndex hn).1 ≤ k.1 := not_lt.mp hk
  rw [lastIndex_val] at hge ⊢; omega

private lemma ae_lastIndex_ne_one_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)),
      (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn) ≠ 1 := by
  filter_upwards [ae_apply_ne_one_uniformSphereMeasure_complex hn (lastIndex hn)] with x hx h1
  apply hx
  have hsum : ∑ k : Fin n, ‖(x : EuclideanSpace ℂ (Fin n)) k‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
  ext k; by_cases hk : k = lastIndex hn
  · subst hk; simp [EuclideanSpace.single, h1]
  · have hpair := Finset.add_le_sum (fun j _ ↦ sq_nonneg ‖(x : EuclideanSpace ℂ (Fin n)) j‖)
      (Finset.mem_univ k) (Finset.mem_univ (lastIndex hn)) hk
    rw [hsum, h1, norm_one, one_pow] at hpair
    simp [EuclideanSpace.single, hk,
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))]

private def regColVec {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (x : EuclideanSpace ℂ (Fin n))
    (i : Fin n) : ℂ :=
  if i < lastIndex hn then -x i else 1 - (r : ℂ) * x (lastIndex hn)

private def regRowVec {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (x : EuclideanSpace ℂ (Fin n))
    (j : Fin n) : ℂ :=
  if j < lastIndex hn then
    -starRingEnd ℂ (x j) / (1 - (r : ℂ) * starRingEnd ℂ (x (lastIndex hn)))
  else 1

private def regRankOneDiff {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (x : EuclideanSpace ℂ (Fin n))
    (i j : Fin n) : ℂ :=
  regColVec hn r x i * regRowVec hn r x j

private lemma one_sub_mul_ne_zero_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : 1 - (r : ℂ) * z ≠ 0 := fun h0 ↦ by
  have hnorm : (1 : ℝ) = ‖(r : ℂ) * z‖ := by rw [← norm_one (α := ℂ), sub_eq_zero.mp h0]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at hnorm
  linarith [mul_le_mul_of_nonneg_left hz hr0]

private lemma continuous_regRankOneDiff {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (i j : Fin n) :
    Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      regRankOneDiff hn r (x : EuclideanSpace ℂ (Fin n)) i j := by
  have coord_cont : ∀ k : Fin n,
      Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (x : EuclideanSpace ℂ (Fin n)) k := fun k ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp continuous_subtype_val
  refine (?_ : Continuous fun x : Metric.sphere _ 1 ↦ regColVec hn r x.1 i).mul ?_
  · by_cases hi : i < lastIndex hn <;> simp only [regColVec, hi, ↓reduceIte]
    · exact (coord_cont i).neg
    · exact continuous_const.sub (continuous_const.mul (coord_cont (lastIndex hn)))
  · by_cases hj : j < lastIndex hn <;> simp only [regRowVec, hj, ↓reduceIte]
    · refine ((Complex.continuous_conj.comp (coord_cont j)).neg).div
        (continuous_const.sub (continuous_const.mul
          (Complex.continuous_conj.comp (coord_cont (lastIndex hn))))) fun x ↦
        one_sub_mul_ne_zero_of_lt_one hr0 hr1 ?_
      rw [Complex.norm_conj]
      exact (PiLp.norm_apply_le _ _).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
    · exact continuous_const

private lemma norm_regRankOneDiff_le_two {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (i j : Fin n) :
    ‖regRankOneDiff hn r (x : EuclideanSpace ℂ (Fin n)) i j‖ ≤ 2 := by
  let l := lastIndex hn
  let y : Fin n → ℂ := (x : EuclideanSpace ℂ (Fin n))
  have hx : ‖(x : EuclideanSpace ℂ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hcoord : ∀ k : Fin n, ‖y k‖ ≤ 1 := fun k ↦ (PiLp.norm_apply_le _ k).trans_eq hx
  have hsum : ∑ k : Fin n, ‖y k‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  by_cases hi : i < l <;> by_cases hj : j < l
  · simp only [regRankOneDiff, regColVec, regRowVec, l, hi, hj, ↓reduceIte]
    rw [show (-y i) * (-starRingEnd ℂ (y j) / (1 - (r : ℂ) * starRingEnd ℂ (y l))) =
      (y i * starRingEnd ℂ (y j)) / (1 - (r : ℂ) * starRingEnd ℂ (y l)) by ring,
      norm_div, norm_mul, Complex.norm_conj]
    have hsq_lt : ∀ {k : Fin n}, k < l → ‖y k‖ ^ 2 ≤ 1 - ‖y l‖ ^ 2 := fun {k} hk ↦ by
      linarith [Finset.add_le_sum (fun m _ ↦ sq_nonneg ‖y m‖) (Finset.mem_univ k)
        (Finset.mem_univ l) (ne_of_lt hk)]
    have h1l : 0 ≤ 1 - ‖y l‖ ^ 2 := by linarith [hsq_lt hi, sq_nonneg ‖y i‖]
    have hprod_le : ‖y i‖ * ‖y j‖ ≤ 1 - ‖y l‖ ^ 2 := by
      have hpsq : (‖y i‖ * ‖y j‖) ^ 2 ≤ (1 - ‖y l‖ ^ 2) ^ 2 := by
        rw [mul_pow, sq (1 - ‖y l‖ ^ 2)]
        exact mul_le_mul (hsq_lt hi) (hsq_lt hj) (sq_nonneg _) h1l
      nlinarith [norm_nonneg (y i), norm_nonneg (y j)]
    have hden_ge : 1 - r * ‖y l‖ ≤ ‖1 - (r : ℂ) * starRingEnd ℂ (y l)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * starRingEnd ℂ (y l))
      rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_conj]
        at htri
    rw [div_le_iff₀ (by linarith [mul_le_mul_of_nonneg_left (hcoord l) hr0])]
    nlinarith [hcoord l, norm_nonneg (y l), hr1.le]
  · simp only [regRankOneDiff, regColVec, regRowVec, l, hi, hj, ↓reduceIte, mul_one, norm_neg]
    exact (hcoord i).trans (by norm_num)
  · simp only [regRankOneDiff, regColVec, regRowVec, l, hi, hj, ↓reduceIte]
    have hconj_den : 1 - (r : ℂ) * starRingEnd ℂ (y l) = starRingEnd ℂ (1 - (r : ℂ) * y l) := by
      simp
    have hden_ne := one_sub_mul_ne_zero_of_lt_one hr0 hr1 (z := starRingEnd ℂ (y l))
      (by rw [Complex.norm_conj]; exact hcoord l)
    rw [norm_mul, norm_div, norm_neg, Complex.norm_conj, hconj_den, Complex.norm_conj]
    have hnorm_ne : ‖1 - (r : ℂ) * y l‖ ≠ 0 := by
      rw [← Complex.norm_conj, ← hconj_den]; exact norm_ne_zero_iff.mpr hden_ne
    change ‖1 - (r : ℂ) * y l‖ * (‖y j‖ / ‖1 - (r : ℂ) * y l‖) ≤ 2
    rw [mul_div_cancel₀ _ hnorm_ne]; exact (hcoord j).trans (by norm_num)
  · simp only [regRankOneDiff, regColVec, regRowVec, l, hi, hj, ↓reduceIte, mul_one]
    have htri := norm_sub_le (1 : ℂ) ((r : ℂ) * y l)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
    nlinarith [hcoord l, norm_nonneg (y l), hr1.le]

private lemma tendsto_regRankOneDiff_at_one {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hxl : x (lastIndex hn) ≠ 1)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (i j : Fin n) :
    Tendsto (fun N : ℕ ↦ regRankOneDiff hn (r N) x i j) atTop
      (𝓝 (rankOneDiffMatrix x i j)) := by
  let l := lastIndex hn
  have h1eq : regRankOneDiff hn 1 x i j = rankOneDiffMatrix x i j := by
    by_cases hi : i < l <;> by_cases hj : j < l
    · rw [rankOneDiffMatrix_apply_lt_lt hn hxl hi hj]
      simp only [regRankOneDiff, regColVec, regRowVec, l, hi, hj, ↓reduceIte,
        Complex.ofReal_one, one_mul]; ring
    · obtain rfl := eq_lastIndex_of_not_lt hn hj
      rw [rankOneDiffMatrix_apply_lt_last hn hx hi]
      simp [regRankOneDiff, regColVec, regRowVec, l, hi]
    · obtain rfl := eq_lastIndex_of_not_lt hn hi
      rw [rankOneDiffMatrix_apply_last_lt hn hxl hj]
      simp only [regRankOneDiff, regColVec, regRowVec, l, lt_irrefl, hj, ↓reduceIte,
        Complex.ofReal_one, one_mul]; ring
    · obtain rfl := eq_lastIndex_of_not_lt hn hi
      obtain rfl := eq_lastIndex_of_not_lt hn hj
      rw [rankOneDiffMatrix_apply_last_last hn hx]
      simp [regRankOneDiff, regColVec, regRowVec]
  rw [← h1eq]
  have hrC : Tendsto (fun N : ℕ ↦ (r N : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hr
  refine (?_ : Tendsto (fun N ↦ regColVec hn (r N) x i) atTop _).mul ?_
  · by_cases hi : i < lastIndex hn
    · simp [regColVec, hi]
    · simp only [regColVec, hi, ↓reduceIte, Complex.ofReal_one]
      exact tendsto_const_nhds.sub (hrC.mul_const _)
  · by_cases hj : j < lastIndex hn
    · simp only [regRowVec, hj, ↓reduceIte, Complex.ofReal_one]
      refine tendsto_const_nhds.div (tendsto_const_nhds.sub (hrC.mul_const _)) ?_
      rw [one_mul, sub_ne_zero]
      exact fun hc ↦ hxl (by simpa using (congrArg (starRingEnd ℂ) hc).symm)
    · simp [regRowVec, hj]

private lemma prod_regRankOneDiff_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (A B : Matrix (Fin n) (Fin n) ℕ) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    let l := lastIndex hn
    let w := (r : ℂ) * (x : EuclideanSpace ℂ (Fin n)) l
    let s : ℤ := (rowSum A l : ℤ) - ∑ k ∈ Finset.univ.filter (· < l), (colSum B k : ℤ)
    let t : ℤ := (rowSum B l : ℤ) - ∑ k ∈ Finset.univ.filter (· < l), (colSum A k : ℤ)
    let c : ℕ := ∑ k ∈ Finset.univ.filter (· < l),
      (rowSum A k + rowSum B k + colSum A k + colSum B k)
    (∏ i : Fin n, ∏ j : Fin n,
      (regRankOneDiff hn r (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
        (starRingEnd ℂ (regRankOneDiff hn r (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j) =
      (-1 : ℂ) ^ c *
        (∏ k ∈ Finset.univ.filter (· < l),
          ((x : EuclideanSpace ℂ (Fin n)) k) ^ (rowSum A k + colSum B k) *
            starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ (colSum A k + rowSum B k))) *
        (1 - w) ^ s * (1 - starRingEnd ℂ w) ^ t := by
  intro l w s t c
  let u := regColVec hn r (x : EuclideanSpace ℂ (Fin n))
  let v := regRowVec hn r (x : EuclideanSpace ℂ (Fin n))
  have h1w : 1 - w ≠ 0 := one_sub_mul_ne_zero_of_lt_one hr0 hr1
    ((PiLp.norm_apply_le _ _).trans_eq (mem_sphere_zero_iff_norm.mp x.2))
  have h1cw : 1 - starRingEnd ℂ w ≠ 0 := fun hc ↦ h1w (by simpa using congrArg (starRingEnd ℂ) hc)
  have houter :
      (∏ i : Fin n, ∏ j : Fin n, (u i * v j) ^ A i j * (starRingEnd ℂ (u i * v j)) ^ B i j) =
        (∏ i : Fin n, u i ^ rowSum A i * (starRingEnd ℂ (u i)) ^ rowSum B i) *
          (∏ j : Fin n, v j ^ colSum A j * (starRingEnd ℂ (v j)) ^ colSum B j) := by
    have hrow_i : ∀ i : Fin n,
        (∏ j : Fin n, (u i * v j) ^ A i j * (starRingEnd ℂ (u i * v j)) ^ B i j) =
          (u i ^ rowSum A i * (starRingEnd ℂ (u i)) ^ rowSum B i) *
            ∏ j : Fin n, v j ^ A i j * (starRingEnd ℂ (v j)) ^ B i j := fun i ↦ by
      simp_rw [show ∀ j : Fin n, (u i * v j) ^ A i j * (starRingEnd ℂ (u i * v j)) ^ B i j =
          (u i ^ A i j * (starRingEnd ℂ (u i)) ^ B i j) *
            (v j ^ A i j * (starRingEnd ℂ (v j)) ^ B i j) from fun _ ↦ by
        rw [mul_pow, map_mul, mul_pow]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, ← rowSum_def, ← rowSum_def]
    simp_rw [hrow_i]; rw [Finset.prod_mul_distrib]; congr 1; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        ← colSum_def, ← colSum_def]
  change (∏ i : Fin n, ∏ j : Fin n,
    (u i * v j) ^ A i j * (starRingEnd ℂ (u i * v j)) ^ B i j) = _
  rw [houter, prod_univ_eq_lastIndex_mul_filter hn (fun i ↦ u i ^ rowSum A i * _),
    prod_univ_eq_lastIndex_mul_filter hn (fun j ↦ v j ^ colSum A j * _),
    show u l ^ rowSum A l * (starRingEnd ℂ (u l)) ^ rowSum B l =
      (1 - w) ^ (rowSum A l : ℤ) * (1 - starRingEnd ℂ w) ^ (rowSum B l : ℤ) by
      simp [u, regColVec, l, w, zpow_natCast],
    show v l ^ colSum A l * (starRingEnd ℂ (v l)) ^ colSum B l = 1 by simp [v, regRowVec, l],
    one_mul, mul_assoc, ← Finset.prod_mul_distrib]
  have hlt_eq : ∀ k ∈ Finset.univ.filter (· < l),
      (u k ^ rowSum A k * (starRingEnd ℂ (u k)) ^ rowSum B k) *
        (v k ^ colSum A k * (starRingEnd ℂ (v k)) ^ colSum B k) =
      (-1 : ℂ) ^ (rowSum A k + rowSum B k + colSum A k + colSum B k) *
        (((x : EuclideanSpace ℂ (Fin n)) k) ^ (rowSum A k + colSum B k) *
          starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ (colSum A k + rowSum B k))) *
        (1 - w) ^ (-(colSum B k : ℤ)) * (1 - starRingEnd ℂ w) ^ (-(colSum A k : ℤ)) :=
    fun k hk ↦ by
      have hkl : k < l := (Finset.mem_filter.mp hk).2
      have hcw : (r : ℂ) * starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) l) =
          starRingEnd ℂ w := by simp [w]
      simp only [u, v, regColVec, regRowVec, l, hkl, ↓reduceIte, hcw]
      rw [show (-((x : EuclideanSpace ℂ (Fin n)) k)) =
          (-1 : ℂ) * (x : EuclideanSpace ℂ (Fin n)) k by ring,
        show starRingEnd ℂ (-1 * (x : EuclideanSpace ℂ (Fin n)) k) =
          (-1 : ℂ) * starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) k) by simp,
        show -starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) k) / (1 - starRingEnd ℂ w) =
          (-1 : ℂ) * starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) k) *
            (1 - starRingEnd ℂ w)⁻¹ by ring,
        show starRingEnd ℂ ((-1 : ℂ) * starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) k) *
            (1 - starRingEnd ℂ w)⁻¹) =
          (-1 : ℂ) * (x : EuclideanSpace ℂ (Fin n)) k * (1 - w)⁻¹ by simp,
        map_pow, zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow]
      simp only [mul_pow, pow_add]; ring
  have hzpow_prod : ∀ {z : ℂ} (hz : z ≠ 0) (f : Fin n → ℤ) (S : Finset (Fin n)),
      (∏ k ∈ S, z ^ f k) = z ^ (∑ k ∈ S, f k) := fun {z} hz f S ↦ by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hz]
  rw [Finset.prod_congr rfl hlt_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hzpow_prod h1w, hzpow_prod h1cw]
  have hw_eq : (1 - w) ^ (rowSum A l : ℤ) *
      (1 - w) ^ (∑ k ∈ Finset.univ.filter (· < l), -(colSum B k : ℤ)) = (1 - w) ^ s := by
    rw [← zpow_add₀ h1w, Finset.sum_neg_distrib]; rfl
  have hcw_eq : (1 - starRingEnd ℂ w) ^ (rowSum B l : ℤ) *
      (1 - starRingEnd ℂ w) ^ (∑ k ∈ Finset.univ.filter (· < l), -(colSum A k : ℤ)) =
      (1 - starRingEnd ℂ w) ^ t := by
    rw [← zpow_add₀ h1cw, Finset.sum_neg_distrib]; rfl
  rw [← hw_eq, ← hcw_eq]; dsimp only [c]; ring

private lemma continuous_prod_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For $n \ge 1$ and $n \times n$ nonnegative integer exponent matrices $A, B$, the radially
regularized binomial-series expansion along $r_N = 1 - \frac{1}{N + 2} \to 1^-$ converges to the
sphere expectation $\mathbb{E}[\prod_{i, j} p_{i j}^{a_{i j}} \overline{p_{i j}}^{b_{i j}}]$ of
$P_n(x) = I_n - R_n(x)$. -/
theorem tendsto_tsum_sphere_moment_rankOneDiffMatrix {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℕ) :
    let l := lastIndex hn
    let s : ℤ := (rowSum A l : ℤ) - ∑ k ∈ Finset.univ.filter (· < l), (colSum B k : ℤ)
    let t : ℤ := (rowSum B l : ℤ) - ∑ k ∈ Finset.univ.filter (· < l), (colSum A k : ℤ)
    let c : ℕ := ∑ k ∈ Finset.univ.filter (· < l),
      (rowSum A k + rowSum B k + colSum A k + colSum B k)
    Tendsto
      (fun N : ℕ ↦ ∑' m : ℕ, ∑' q : ℕ, (-1 : ℂ) ^ c *
        (risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ) *
          ((1 - 1 / ((N : ℝ) + 2) : ℝ) : ℂ) ^ m) *
        (risingFactorial (-(t : ℂ)) q / (q.factorial : ℂ) *
          ((1 - 1 / ((N : ℝ) + 2) : ℝ) : ℂ) ^ q) *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (∏ k : Fin n,
            ((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then rowSum A k + colSum B k else m) *
              starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^
                (if k < l then colSum A k + rowSum B k else q)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
      atTop
      (𝓝 (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ∏ j : Fin n,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) := by
  intro l s t c
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    ⟨⟨WithLp.toLp 2 (fun k : Fin n ↦ if k = l then (1 : ℂ) else 0), 0, fun h ↦
      (one_ne_zero (α := ℂ)) (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v l) h)⟩⟩
  let r : ℕ → ℝ := fun N ↦ 1 - 1 / ((N : ℝ) + 2)
  have hr0 : ∀ N : ℕ, 0 ≤ r N := fun N ↦ by
    dsimp [r]; linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (N : ℝ) + 2) (by positivity)]
  have hr1 : ∀ N : ℕ, r N < 1 := fun N ↦ by
    dsimp [r]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  have hr_lim : Tendsto r atTop (𝓝 1) :=
    (sub_zero (1 : ℝ)) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  refine (tendsto_integral_of_dominated_convergence
    (F := fun N (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) ↦ ∏ i : Fin n, ∏ j : Fin n,
      (regRankOneDiff hn (r N) (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
        (starRingEnd ℂ (regRankOneDiff hn (r N) (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j)
    (fun _ ↦ (2 : ℝ) ^ (matSum A + matSum B))
    (fun N ↦ (continuous_prod_finset _ fun i _ ↦ continuous_prod_finset _ fun j _ ↦
      ((continuous_regRankOneDiff hn (hr0 N) (hr1 N) i j).pow (A i j)).mul
        ((Complex.continuous_conj.comp
          (continuous_regRankOneDiff hn (hr0 N) (hr1 N) i j)).pow (B i j))).aestronglyMeasurable)
    (integrable_const _)
    (fun N ↦ Filter.Eventually.of_forall fun x ↦ by
      simp_rw [norm_prod, norm_mul, norm_pow, Complex.norm_conj]
      calc
        (∏ i : Fin n, ∏ j : Fin n,
            ‖regRankOneDiff hn (r N) (x : EuclideanSpace ℂ (Fin n)) i j‖ ^ A i j *
              ‖regRankOneDiff hn (r N) (x : EuclideanSpace ℂ (Fin n)) i j‖ ^ B i j)
            ≤ ∏ i : Fin n, ∏ j : Fin n, (2 : ℝ) ^ (A i j + B i j) := by
          gcongr with i _ j _; rw [← pow_add]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_regRankOneDiff_le_two hn (hr0 N) (hr1 N) x i j) _
        _ = (2 : ℝ) ^ (matSum A + matSum B) := by
          simp_rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
          rw [← matSum_def, ← matSum_def])
    (by
      filter_upwards [ae_lastIndex_ne_one_uniformSphereMeasure hn] with x hxl
      have hx : ‖(x : EuclideanSpace ℂ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      refine tendsto_prod_finset _ fun i _ ↦ tendsto_prod_finset _ fun j _ ↦ ?_
      have ht := tendsto_regRankOneDiff_at_one hn hx hxl hr_lim i j
      exact (ht.pow (A i j)).mul (((Complex.continuous_conj.tendsto _).comp ht).pow (B i j)))).congr
    fun N ↦ ?_
  let cs : ℕ → ℂ := fun m ↦ risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ) * (r N : ℂ) ^ m
  let ct : ℕ → ℂ := fun q ↦ risingFactorial (-(t : ℂ)) q / (q.factorial : ℂ) * (r N : ℂ) ^ q
  let F : ℕ → ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ := fun m q x ↦
    (-1 : ℂ) ^ c * cs m * ct q * ∏ k : Fin n,
      ((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then rowSum A k + colSum B k else m) *
        starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^
          (if k < l then colSum A k + rowSum B k else q))
  have hr_norm : ‖(r N : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0 N)]; exact hr1 N
  have hsum_s : Summable fun m : ℕ ↦ ‖cs m‖ :=
    ((hasSum_risingFactorial_neg_int_zpow s hr_norm).2).congr fun m ↦ by simp [cs, norm_pow]
  have hsum_t : Summable fun q : ℕ ↦ ‖ct q‖ :=
    ((hasSum_risingFactorial_neg_int_zpow t hr_norm).2).congr fun q ↦ by simp [ct, norm_pow]
  have hF_norm : ∀ (m q : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1),
      ‖F m q x‖ ≤ ‖cs m‖ * ‖ct q‖ := fun m q x ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [norm_prod]; refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    rw [norm_mul, Complex.norm_conj, norm_pow, norm_pow]
    have hk : ‖(x : EuclideanSpace ℂ (Fin n)) k‖ ≤ 1 :=
      (PiLp.norm_apply_le _ k).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) hk)).trans (pow_le_one₀ (norm_nonneg _) hk)
  have hpw : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ i : Fin n, ∏ j : Fin n,
        (regRankOneDiff hn (r N) (x : EuclideanSpace ℂ (Fin n)) i j) ^ A i j *
          (starRingEnd ℂ (regRankOneDiff hn (r N) (x : EuclideanSpace ℂ (Fin n)) i j)) ^ B i j) =
        ∑' m : ℕ, ∑' q : ℕ, F m q x := fun x ↦ by
    rw [prod_regRankOneDiff_eq hn (hr0 N) (hr1 N) A B x]
    have hxl_le : ‖(x : EuclideanSpace ℂ (Fin n)) l‖ ≤ 1 :=
      (PiLp.norm_apply_le _ l).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
    have hw_lt : ‖(r N : ℂ) * (x : EuclideanSpace ℂ (Fin n)) l‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 N)]
      exact (mul_le_mul_of_nonneg_left hxl_le (hr0 N)).trans_lt (by linarith [hr1 N])
    have hcw_lt : ‖starRingEnd ℂ ((r N : ℂ) * (x : EuclideanSpace ℂ (Fin n)) l)‖ < 1 := by
      rwa [Complex.norm_conj]
    let P₀ : ℂ := (-1 : ℂ) ^ c * ∏ k ∈ Finset.univ.filter (· < l),
      ((x : EuclideanSpace ℂ (Fin n)) k) ^ (rowSum A k + colSum B k) *
        starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ (colSum A k + rowSum B k))
    change P₀ * (1 - _) ^ s * (1 - _) ^ t = _
    rw [((hasSum_risingFactorial_neg_int_zpow s hw_lt).1).tsum_eq.symm,
      ((hasSum_risingFactorial_neg_int_zpow t hcw_lt).1).tsum_eq.symm,
      show P₀ * ∑' m : ℕ, risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ) *
          ((r N : ℂ) * (x : EuclideanSpace ℂ (Fin n)) l) ^ m =
        ∑' m : ℕ, P₀ * (risingFactorial (-(s : ℂ)) m / (m.factorial : ℂ) *
          ((r N : ℂ) * (x : EuclideanSpace ℂ (Fin n)) l) ^ m) from tsum_mul_left.symm,
      ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
    rw [mul_pow, show (starRingEnd ℂ ((r N : ℂ) * (x : EuclideanSpace ℂ (Fin n)) l)) ^ q =
      (r N : ℂ) ^ q * starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) l) ^ q) by simp [mul_pow]]
    have hexp : (∏ k : Fin n,
          ((x : EuclideanSpace ℂ (Fin n)) k) ^ (if k < l then rowSum A k + colSum B k else m) *
            starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^
              (if k < l then colSum A k + rowSum B k else q))) =
        (((x : EuclideanSpace ℂ (Fin n)) l) ^ m *
          starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) l) ^ q)) *
          ∏ k ∈ Finset.univ.filter (· < l),
            ((x : EuclideanSpace ℂ (Fin n)) k) ^ (rowSum A k + colSum B k) *
              starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) k) ^ (colSum A k + rowSum B k)) := by
      rw [prod_univ_eq_lastIndex_mul_filter hn]
      congr 1; · simp [l]
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    dsimp only [F, cs, ct, P₀]; rw [hexp]; ring
  simp_rw [hpw]
  have hF_meas : ∀ m q : ℕ, Measurable (F m q) := fun m q ↦ by
    dsimp only [F]
    refine measurable_const.mul (Finset.measurable_prod _ fun k _ ↦ ?_)
    have hk : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (x : EuclideanSpace ℂ (Fin n)) k :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).comp continuous_subtype_val).measurable
    exact (hk.pow_const _).mul (Complex.continuous_conj.measurable.comp (hk.pow_const _))
  have hF_int : ∀ m q : ℕ, Integrable (F m q)
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := fun m q ↦
    Integrable.of_bound (hF_meas m q).aestronglyMeasurable (‖cs m‖ * ‖ct q‖)
      (Filter.Eventually.of_forall (hF_norm m q))
  let T : ℝ := ∑' q : ℕ, ‖ct q‖
  have hG_bound : ∀ (m : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1),
      ‖∑' q : ℕ, F m q x‖ ≤ ‖cs m‖ * T := fun m x ↦ by
    have hsum_mq := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hF_norm m · x)
      (hsum_t.mul_left ‖cs m‖)
    exact (norm_tsum_le_tsum_norm hsum_mq).trans
      ((Summable.tsum_le_tsum (hF_norm m · x) hsum_mq
        (hsum_t.mul_left ‖cs m‖)).trans_eq tsum_mul_left)
  have hG_int : ∀ m : ℕ, Integrable (fun x ↦ ∑' q : ℕ, F m q x)
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := fun m ↦
    Integrable.of_bound (Measurable.tsum (hF_meas m)).aestronglyMeasurable (‖cs m‖ * T)
      (Filter.Eventually.of_forall (hG_bound m))
  have hG_sum_norm : Summable fun m : ℕ ↦
      ∫ x, ‖∑' q : ℕ, F m q x‖ ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (integral_mono (hG_int m).norm (integrable_const _) (hG_bound m)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
      (hsum_s.mul_right T)
  rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum_norm]
  refine tsum_congr fun m ↦ ?_
  have hF_sum_norm : Summable fun q : ℕ ↦
      ∫ x, ‖F m q x‖ ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun q ↦ (integral_mono (hF_int m q).norm (integrable_const _) (hF_norm m q)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
      (hsum_t.mul_left ‖cs m‖)
  rw [← integral_tsum_of_summable_integral_norm (hF_int m) hF_sum_norm]
  exact tsum_congr fun q ↦ by dsimp only [F, cs, ct, r]; exact integral_const_mul _ _

end Papers.arxiv_2510_21186

end
