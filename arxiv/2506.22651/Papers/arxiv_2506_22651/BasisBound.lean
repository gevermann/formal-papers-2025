module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_22651.FiniteReduction
public import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Prime Bound, Simultaneous Approximation, and Euclidean Embedding

Formalization of the explicit prime upper bound $p < \lceil 2 M (1 + \sqrt{1 + 3d}) \rceil^3$,
simultaneous Diophantine approximation, the finite $\alpha$-reduced PID criterion, and the
Euclidean lattice embedding $\phi : \mathbb{A} \to \mathbb{R}^4$ with Hadamard ratio for definite
rational quaternion algebras $\mathbb{A} = \left(\frac{-a,-b}{\mathbb{Q}}\right)$
($a, b \in \mathbb{Q}$, $a, b > 0$), verified under standard Lean axioms.

## Main definitions

* `quatToEuclidean`: the `ℚ`-linear isometric embedding
  $\phi : \mathbb{H}[\mathbb{Q}, -a, -b] \to \mathbb{R}^4$ mapping
  $t + x i + y j + z k \mapsto (t, x\sqrt{a}, y\sqrt{b}, z\sqrt{ab})$.
* `hadamardRatio`: the Hadamard orthogonality ratio
  $(|\det(v_0, \dots, v_{n-1})| / \prod_i \|v_i\|)^{1/n}$ for a family of vectors in
  `EuclideanSpace ℝ (Fin n)`.

## Main results

* `qNorm_div_prime_lt_one_of_bound`: small-coefficient reduced-norm bound (`Lemma \ref{estimateN}`):
  if $|d_0| \le p/2$ and $|d_r| < p/Q$ for $r \in \{1, 2, 3\}$ with
  $Q \ge 2M(1 + \sqrt{1 + 3(1+a)(1+b)})$, then $\mathrm{N}(\delta / p) < 1$.
* `simultaneous_diophantine_approx_real` & `hardy_wright_thm_201`: simultaneous Diophantine
  approximation (`Theorem \ref{Hardy-Wright-Thm}` / Hardy–Wright Theorem 201).
* `isPrincipalIdealRing_iff_reduction_primes`: reduction of the Dedekind-Hasse PID criterion to
  primes $p < \lceil 2M(1 + \sqrt{1 + 3d}) \rceil^3$ (`Theorem \ref{Reduction_primes}`).
* `isPrincipalIdealRing_iff_reduction_alphas`: finite-search PID criterion restricting both
  $\delta$ and $\alpha$ to bounded coordinates (`Theorem \ref{Reduction_alphas}`).
* `inner_quatToEuclidean` & `norm_sq_quatToEuclidean`: compatibility of `quatToEuclidean` with the
  reduced trace inner product $\frac{1}{2}\mathrm{Tr}(x\bar{y})$ and reduced norm $\mathrm{N}(x)$.

## Source correspondence

* `OrdersPID_ArXiv.tex` (`arXiv:2506.22651`, Section 4, lines 468–590 and 628–699): Lemma
  `\ref{estimateN}`, Theorem `\ref{Hardy-Wright-Thm}`, Theorem `\ref{Reduction_primes}`, Theorem
  `\ref{Reduction_alphas}`, Euclidean embedding $\phi$, and Hadamard ratio.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section SmallNormEstimate

variable {a b : ℚ}

private lemma real_quadratic_bound {m q dval : ℝ} (hm : 0 ≤ m) (hq : 0 < q) (hd : 0 < dval)
    (hQ : 2 * m * (1 + Real.sqrt (1 + 3 * dval)) ≤ q) :
    (1 / 2 + 3 * (m / q)) ^ 2 + dval * (3 * (m / q)) ^ 2 - (3 * (m / q)) ^ 2 ≤ 1 := by
  have hs_nonneg : 0 ≤ 1 + 3 * dval := by linarith
  set s := Real.sqrt (1 + 3 * dval)
  have hs_sq : s ^ 2 = 1 + 3 * dval := Real.sq_sqrt hs_nonneg
  have hs_pos : 0 ≤ s := Real.sqrt_nonneg _
  have hdiff_ge : 2 * m * s ≤ q - 2 * m := by linarith
  have hsq : (2 * m * s) ^ 2 ≤ (q - 2 * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff_ge 2
  have hquad : 4 * m * q + 12 * dval * m ^ 2 ≤ q ^ 2 := by
    nlinarith
  have hq_sq_pos : 0 < q ^ 2 := sq_pos_of_pos hq
  have hle :
      ((1 / 2 + 3 * (m / q)) ^ 2 + dval * (3 * (m / q)) ^ 2 - (3 * (m / q)) ^ 2) * q ^ 2 ≤
        1 * q ^ 2 := by
    calc ((1 / 2 + 3 * (m / q)) ^ 2 + dval * (3 * (m / q)) ^ 2 - (3 * (m / q)) ^ 2) * q ^ 2
        = q ^ 2 / 4 + 3 * m * q + 9 * dval * m ^ 2 := by field_simp; ring
      _ ≤ 1 * q ^ 2 := by linarith
  exact le_of_mul_le_mul_right hle hq_sq_pos

/-- **Small-coefficient norm bound**: if `|d 0| ≤ p / 2` and `|d r| < p / Q` for `r ∈ {1, 2, 3}`
with `Q ≥ 2 M (1 + √(1 + 3(1+a)(1+b)))`, then
`qNorm ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) < 1`. -/
theorem qNorm_div_prime_lt_one_of_bound (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (bH : Module.Basis (Fin 4) ℤ H) (hb0 : bH 0 = 1)
    {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ ({1, 2, 3} : Finset (Fin 4)),
      |(bH r : ℍ[ℚ,-a,-b]).re| ≤ M ∧ |(bH r : ℍ[ℚ,-a,-b]).imI| ≤ M ∧
        |(bH r : ℍ[ℚ,-a,-b]).imJ| ≤ M ∧ |(bH r : ℍ[ℚ,-a,-b]).imK| ≤ M)
    {Q : ℕ} (hQ1 : 1 ≤ Q)
    (hQ_bound :
      2 * (M : ℝ) * (1 + Real.sqrt (1 + 3 * ((1 + (a : ℝ)) * (1 + (b : ℝ))))) ≤ (Q : ℝ))
    {p : ℕ} (hp : Nat.Prime p) {d : Fin 4 → ℤ}
    (hd0 : |(d 0 : ℝ)| ≤ (p : ℝ) / 2)
    (hdr : ∀ r ∈ ({1, 2, 3} : Finset (Fin 4)), |(d r : ℝ)| < (p : ℝ) / (Q : ℝ)) :
    qNorm ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) < 1 := by
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_one]
  set ρ : ℍ[ℚ,-a,-b] := (p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr hb
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Rat.cast_nonneg.mpr hM0
  have hcomb_coe :
      (basisLinComb bH d : ℍ[ℚ,-a,-b]) =
        (d 0 : ℚ) • (1 : ℍ[ℚ,-a,-b]) + (d 1 : ℚ) • (bH 1 : ℍ[ℚ,-a,-b]) +
          (d 2 : ℚ) • (bH 2 : ℍ[ℚ,-a,-b]) + (d 3 : ℚ) • (bH 3 : ℍ[ℚ,-a,-b]) := by
    simp [basisLinComb_apply, Fin.sum_univ_four, hb0, ← QuaternionAlgebra.coe_mul_eq_smul,
      ← QuaternionAlgebra.coe_intCast]
  have hre :
      (ρ.re : ℝ) =
        ((d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ) +
          (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ) +
          (d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)) / (p : ℝ) := by
    dsimp only [ρ]
    rw [hcomb_coe]
    simp [smul_eq_mul]
    ring
  have himI :
      (ρ.imI : ℝ) =
        ((d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).imI : ℝ) +
          (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).imI : ℝ) +
          (d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).imI : ℝ)) / (p : ℝ) := by
    dsimp only [ρ]
    rw [hcomb_coe]
    simp [smul_eq_mul]
    ring
  have himJ :
      (ρ.imJ : ℝ) =
        ((d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).imJ : ℝ) +
          (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).imJ : ℝ) +
          (d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).imJ : ℝ)) / (p : ℝ) := by
    dsimp only [ρ]
    rw [hcomb_coe]
    simp [smul_eq_mul]
    ring
  have himK :
      (ρ.imK : ℝ) =
        ((d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).imK : ℝ) +
          (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).imK : ℝ) +
          (d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).imK : ℝ)) / (p : ℝ) := by
    dsimp only [ρ]
    rw [hcomb_coe]
    simp [smul_eq_mul]
    ring
  have hd0_div : |(d 0 : ℝ)| / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos zero_lt_two]
    linarith
  have hdr_div : ∀ r ∈ ({1, 2, 3} : Finset (Fin 4)), |(d r : ℝ)| / (p : ℝ) < 1 / (Q : ℝ) := by
    intro r hr
    have hlt := hdr r hr
    rw [div_lt_div_iff₀ hp_pos hQ_pos, one_mul]
    rw [lt_div_iff₀ hQ_pos] at hlt
    exact hlt
  have hM1 := hM 1 (by simp)
  have hM2 := hM 2 (by simp)
  have hM3 := hM 3 (by simp)
  have hM1_r :
      |((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| ≤ (M : ℝ) ∧ |((bH 1 : ℍ[ℚ,-a,-b]).imI : ℝ)| ≤ (M : ℝ) ∧
        |((bH 1 : ℍ[ℚ,-a,-b]).imJ : ℝ)| ≤ (M : ℝ) ∧
        |((bH 1 : ℍ[ℚ,-a,-b]).imK : ℝ)| ≤ (M : ℝ) := by
    exact_mod_cast hM1
  have hM2_r :
      |((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| ≤ (M : ℝ) ∧ |((bH 2 : ℍ[ℚ,-a,-b]).imI : ℝ)| ≤ (M : ℝ) ∧
        |((bH 2 : ℍ[ℚ,-a,-b]).imJ : ℝ)| ≤ (M : ℝ) ∧
        |((bH 2 : ℍ[ℚ,-a,-b]).imK : ℝ)| ≤ (M : ℝ) := by
    exact_mod_cast hM2
  have hM3_r :
      |((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| ≤ (M : ℝ) ∧ |((bH 3 : ℍ[ℚ,-a,-b]).imI : ℝ)| ≤ (M : ℝ) ∧
        |((bH 3 : ℍ[ℚ,-a,-b]).imJ : ℝ)| ≤ (M : ℝ) ∧
        |((bH 3 : ℍ[ℚ,-a,-b]).imK : ℝ)| ≤ (M : ℝ) := by
    exact_mod_cast hM3
  have hterm_le : ∀ {x y : ℝ}, |x| / (p : ℝ) ≤ 1 / (Q : ℝ) → |y| ≤ (M : ℝ) →
      |x * y| / (p : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by
    intro x y hx hy
    rw [abs_mul, mul_div_right_comm]
    calc (|x| / (p : ℝ)) * |y| ≤ (1 / (Q : ℝ)) * (M : ℝ) :=
          mul_le_mul hx hy (abs_nonneg _) (by positivity)
      _ = (M : ℝ) / (Q : ℝ) := by ring
  have hterm_lt : ∀ {x y : ℝ}, |x| / (p : ℝ) < 1 / (Q : ℝ) → 0 < |y| → |y| ≤ (M : ℝ) →
      |x * y| / (p : ℝ) < (M : ℝ) / (Q : ℝ) := by
    intro x y hx hy0 hy
    rw [abs_mul, mul_div_right_comm]
    calc (|x| / (p : ℝ)) * |y| < (1 / (Q : ℝ)) * |y| := mul_lt_mul_of_pos_right hx hy0
      _ ≤ (1 / (Q : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (M : ℝ) / (Q : ℝ) := by ring
  have hd1_lt := hdr_div 1 (by simp)
  have hd2_lt := hdr_div 2 (by simp)
  have hd3_lt := hdr_div 3 (by simp)
  have hre_le : |(ρ.re : ℝ)| ≤ 1 / 2 + 3 * ((M : ℝ) / (Q : ℝ)) := by
    rw [hre, abs_div, abs_of_pos hp_pos]
    have htri :
        |(d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ) +
            (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ) +
            (d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| ≤
          |(d 0 : ℝ)| + |(d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| +
            |(d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| +
            |(d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := by
      calc _ ≤ |(d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ) +
                (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| +
              |(d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := abs_add_le _ _
        _ ≤ |(d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| +
              |(d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| +
              |(d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := by
              gcongr; exact abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    have h1 := hterm_le hd1_lt.le hM1_r.1
    have h2 := hterm_le hd2_lt.le hM2_r.1
    have h3 := hterm_le hd3_lt.le hM3_r.1
    rw [div_le_iff₀ hp_pos] at hd0_div h1 h2 h3 ⊢
    linarith
  have him_le :
      ∀ {c₁ c₂ c₃ : ℝ}, |c₁| ≤ (M : ℝ) → |c₂| ≤ (M : ℝ) → |c₃| ≤ (M : ℝ) →
        |((d 1 : ℝ) * c₁ + (d 2 : ℝ) * c₂ + (d 3 : ℝ) * c₃) / (p : ℝ)| ≤
          3 * ((M : ℝ) / (Q : ℝ)) := by
    intro c₁ c₂ c₃ hc₁ hc₂ hc₃
    rw [abs_div, abs_of_pos hp_pos]
    have htri :
        |(d 1 : ℝ) * c₁ + (d 2 : ℝ) * c₂ + (d 3 : ℝ) * c₃| ≤
          |(d 1 : ℝ) * c₁| + |(d 2 : ℝ) * c₂| + |(d 3 : ℝ) * c₃| := by
      calc _ ≤ |(d 1 : ℝ) * c₁ + (d 2 : ℝ) * c₂| + |(d 3 : ℝ) * c₃| := abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    have h1 := hterm_le hd1_lt.le hc₁
    have h2 := hterm_le hd2_lt.le hc₂
    have h3 := hterm_le hd3_lt.le hc₃
    rw [div_le_iff₀ hp_pos] at h1 h2 h3 ⊢
    linarith
  have himI_le : |(ρ.imI : ℝ)| ≤ 3 * ((M : ℝ) / (Q : ℝ)) := by
    rw [himI]; exact him_le hM1_r.2.1 hM2_r.2.1 hM3_r.2.1
  have himJ_le : |(ρ.imJ : ℝ)| ≤ 3 * ((M : ℝ) / (Q : ℝ)) := by
    rw [himJ]; exact him_le hM1_r.2.2.1 hM2_r.2.2.1 hM3_r.2.2.1
  have himK_le : |(ρ.imK : ℝ)| ≤ 3 * ((M : ℝ) / (Q : ℝ)) := by
    rw [himK]; exact him_le hM1_r.2.2.2 hM2_r.2.2.2 hM3_r.2.2.2
  have hnorm_cast :
      (qNorm ρ : ℝ) =
        (ρ.re : ℝ) ^ 2 + (a : ℝ) * (ρ.imI : ℝ) ^ 2 + (b : ℝ) * (ρ.imJ : ℝ) ^ 2 +
          (a : ℝ) * (b : ℝ) * (ρ.imK : ℝ) ^ 2 := by
    rw [qNorm_apply]
    push_cast
    ring
  rw [hnorm_cast]
  by_cases hall_zero :
      ((bH 1 : ℍ[ℚ,-a,-b]).re = 0 ∧ (bH 1 : ℍ[ℚ,-a,-b]).imI = 0 ∧
        (bH 1 : ℍ[ℚ,-a,-b]).imJ = 0 ∧ (bH 1 : ℍ[ℚ,-a,-b]).imK = 0) ∧
      ((bH 2 : ℍ[ℚ,-a,-b]).re = 0 ∧ (bH 2 : ℍ[ℚ,-a,-b]).imI = 0 ∧
        (bH 2 : ℍ[ℚ,-a,-b]).imJ = 0 ∧ (bH 2 : ℍ[ℚ,-a,-b]).imK = 0) ∧
      ((bH 3 : ℍ[ℚ,-a,-b]).re = 0 ∧ (bH 3 : ℍ[ℚ,-a,-b]).imI = 0 ∧
        (bH 3 : ℍ[ℚ,-a,-b]).imJ = 0 ∧ (bH 3 : ℍ[ℚ,-a,-b]).imK = 0)
  · rcases hall_zero with ⟨⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
    rw [h10, h20, h30] at hre
    rw [h11, h21, h31] at himI
    rw [h12, h22, h32] at himJ
    rw [h13, h23, h33] at himK
    simp only [Rat.cast_zero, mul_zero, add_zero, zero_div] at hre himI himJ himK
    have hdiv_nonneg : 0 ≤ |(d 0 : ℝ)| / (p : ℝ) := div_nonneg (abs_nonneg _) hp_pos.le
    have hre_sq : (ρ.re : ℝ) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs, hre, abs_div, abs_of_pos hp_pos]
      nlinarith only [hd0_div, hdiv_nonneg]
    rw [himI, himJ, himK]
    nlinarith only [hre_sq]
  · have hquad_le :
        (1 / 2 + 3 * ((M : ℝ) / (Q : ℝ))) ^ 2 +
          ((a : ℝ) + (b : ℝ) + (a : ℝ) * (b : ℝ)) * (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 ≤ 1 := by
      have hd_pos : 0 < (1 + (a : ℝ)) * (1 + (b : ℝ)) := by positivity
      have hq := real_quadratic_bound hM_nonneg hQ_pos hd_pos hQ_bound
      linarith
    have hsq_re : (ρ.re : ℝ) ^ 2 ≤ (1 / 2 + 3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hre_le, abs_nonneg (ρ.re : ℝ)]
    have hsq_imI : (ρ.imI : ℝ) ^ 2 ≤ (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
      rw [← sq_abs]; nlinarith only [himI_le, abs_nonneg (ρ.imI : ℝ)]
    have hsq_imJ : (ρ.imJ : ℝ) ^ 2 ≤ (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
      rw [← sq_abs]; nlinarith only [himJ_le, abs_nonneg (ρ.imJ : ℝ)]
    have hsq_imK : (ρ.imK : ℝ) ^ 2 ≤ (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
      rw [← sq_abs]; nlinarith only [himK_le, abs_nonneg (ρ.imK : ℝ)]
    have him_lt_of :
        ∀ {c₁ c₂ c₃ : ℝ}, |c₁| ≤ (M : ℝ) → |c₂| ≤ (M : ℝ) → |c₃| ≤ (M : ℝ) →
          (0 < |c₁| ∨ 0 < |c₂| ∨ 0 < |c₃|) →
          |((d 1 : ℝ) * c₁ + (d 2 : ℝ) * c₂ + (d 3 : ℝ) * c₃) / (p : ℝ)| <
            3 * ((M : ℝ) / (Q : ℝ)) := by
      intro c₁ c₂ c₃ hc₁ hc₂ hc₃ hpos
      rw [abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
      have htri :
          |(d 1 : ℝ) * c₁ + (d 2 : ℝ) * c₂ + (d 3 : ℝ) * c₃| ≤
            |(d 1 : ℝ) * c₁| + |(d 2 : ℝ) * c₂| + |(d 3 : ℝ) * c₃| := by
        calc _ ≤ |(d 1 : ℝ) * c₁ + (d 2 : ℝ) * c₂| + |(d 3 : ℝ) * c₃| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
      have h1_le := (div_le_iff₀ hp_pos).mp (hterm_le hd1_lt.le hc₁)
      have h2_le := (div_le_iff₀ hp_pos).mp (hterm_le hd2_lt.le hc₂)
      have h3_le := (div_le_iff₀ hp_pos).mp (hterm_le hd3_lt.le hc₃)
      rcases hpos with hp1 | hp2 | hp3
      · have h1_lt := (div_lt_iff₀ hp_pos).mp (hterm_lt hd1_lt hp1 hc₁); linarith
      · have h2_lt := (div_lt_iff₀ hp_pos).mp (hterm_lt hd2_lt hp2 hc₂); linarith
      · have h3_lt := (div_lt_iff₀ hp_pos).mp (hterm_lt hd3_lt hp3 hc₃); linarith
    have hre_lt_of :
        (0 < |((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| ∨ 0 < |((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| ∨
          0 < |((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)|) →
        |(ρ.re : ℝ)| < 1 / 2 + 3 * ((M : ℝ) / (Q : ℝ)) := by
      intro hpos
      rw [hre, abs_div, abs_of_pos hp_pos, div_lt_iff₀ hp_pos]
      have htri :
          |(d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ) +
              (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ) +
              (d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| ≤
            |(d 0 : ℝ)| + |(d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| +
              |(d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| +
              |(d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := by
        calc _ ≤ |(d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ) +
                  (d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| +
                |(d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := abs_add_le _ _
          _ ≤ |(d 0 : ℝ) + (d 1 : ℝ) * ((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| +
                |(d 2 : ℝ) * ((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| +
                |(d 3 : ℝ) * ((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := by
                gcongr; exact abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
      have h0_le := (div_le_iff₀ hp_pos).mp hd0_div
      have h1_le := (div_le_iff₀ hp_pos).mp (hterm_le hd1_lt.le hM1_r.1)
      have h2_le := (div_le_iff₀ hp_pos).mp (hterm_le hd2_lt.le hM2_r.1)
      have h3_le := (div_le_iff₀ hp_pos).mp (hterm_le hd3_lt.le hM3_r.1)
      rcases hpos with hp1 | hp2 | hp3
      · have h1_lt := (div_lt_iff₀ hp_pos).mp (hterm_lt hd1_lt hp1 hM1_r.1); linarith
      · have h2_lt := (div_lt_iff₀ hp_pos).mp (hterm_lt hd2_lt hp2 hM2_r.1); linarith
      · have h3_lt := (div_lt_iff₀ hp_pos).mp (hterm_lt hd3_lt hp3 hM3_r.1); linarith
    have hab_pos : 0 < (a : ℝ) * (b : ℝ) := mul_pos ha_pos hb_pos
    by_cases hre_nz :
        ((bH 1 : ℍ[ℚ,-a,-b]).re ≠ 0 ∨ (bH 2 : ℍ[ℚ,-a,-b]).re ≠ 0 ∨
          (bH 3 : ℍ[ℚ,-a,-b]).re ≠ 0)
    · have hpos :
          0 < |((bH 1 : ℍ[ℚ,-a,-b]).re : ℝ)| ∨ 0 < |((bH 2 : ℍ[ℚ,-a,-b]).re : ℝ)| ∨
            0 < |((bH 3 : ℍ[ℚ,-a,-b]).re : ℝ)| := by
        rcases hre_nz with h1 | h2 | h3
        · exact Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h1))
        · exact Or.inr (Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h2)))
        · exact Or.inr (Or.inr (abs_pos.mpr (Rat.cast_ne_zero.mpr h3)))
      have hlt := hre_lt_of hpos
      have hsq_lt : (ρ.re : ℝ) ^ 2 < (1 / 2 + 3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hlt, abs_nonneg (ρ.re : ℝ)]
      nlinarith only [hsq_lt, hsq_imI, hsq_imJ, hsq_imK, hquad_le, ha_pos, hb_pos, hab_pos]
    · by_cases himI_nz :
          ((bH 1 : ℍ[ℚ,-a,-b]).imI ≠ 0 ∨ (bH 2 : ℍ[ℚ,-a,-b]).imI ≠ 0 ∨
            (bH 3 : ℍ[ℚ,-a,-b]).imI ≠ 0)
      · have hpos :
            0 < |((bH 1 : ℍ[ℚ,-a,-b]).imI : ℝ)| ∨ 0 < |((bH 2 : ℍ[ℚ,-a,-b]).imI : ℝ)| ∨
              0 < |((bH 3 : ℍ[ℚ,-a,-b]).imI : ℝ)| := by
          rcases himI_nz with h1 | h2 | h3
          · exact Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h1))
          · exact Or.inr (Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h2)))
          · exact Or.inr (Or.inr (abs_pos.mpr (Rat.cast_ne_zero.mpr h3)))
        have hlt : |(ρ.imI : ℝ)| < 3 * ((M : ℝ) / (Q : ℝ)) := by
          rw [himI]; exact him_lt_of hM1_r.2.1 hM2_r.2.1 hM3_r.2.1 hpos
        have hsq_lt : (ρ.imI : ℝ) ^ 2 < (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
          rw [← sq_abs]; nlinarith only [hlt, abs_nonneg (ρ.imI : ℝ)]
        nlinarith only [hsq_re, hsq_lt, hsq_imJ, hsq_imK, hquad_le, ha_pos, hb_pos, hab_pos]
      · by_cases himJ_nz :
            ((bH 1 : ℍ[ℚ,-a,-b]).imJ ≠ 0 ∨ (bH 2 : ℍ[ℚ,-a,-b]).imJ ≠ 0 ∨
              (bH 3 : ℍ[ℚ,-a,-b]).imJ ≠ 0)
        · have hpos :
              0 < |((bH 1 : ℍ[ℚ,-a,-b]).imJ : ℝ)| ∨ 0 < |((bH 2 : ℍ[ℚ,-a,-b]).imJ : ℝ)| ∨
                0 < |((bH 3 : ℍ[ℚ,-a,-b]).imJ : ℝ)| := by
            rcases himJ_nz with h1 | h2 | h3
            · exact Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h1))
            · exact Or.inr (Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h2)))
            · exact Or.inr (Or.inr (abs_pos.mpr (Rat.cast_ne_zero.mpr h3)))
          have hlt : |(ρ.imJ : ℝ)| < 3 * ((M : ℝ) / (Q : ℝ)) := by
            rw [himJ]; exact him_lt_of hM1_r.2.2.1 hM2_r.2.2.1 hM3_r.2.2.1 hpos
          have hsq_lt : (ρ.imJ : ℝ) ^ 2 < (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
            rw [← sq_abs]; nlinarith only [hlt, abs_nonneg (ρ.imJ : ℝ)]
          nlinarith only [hsq_re, hsq_imI, hsq_lt, hsq_imK, hquad_le, ha_pos, hb_pos, hab_pos]
        · have himK_nz :
              ((bH 1 : ℍ[ℚ,-a,-b]).imK ≠ 0 ∨ (bH 2 : ℍ[ℚ,-a,-b]).imK ≠ 0 ∨
                (bH 3 : ℍ[ℚ,-a,-b]).imK ≠ 0) := by
            tauto
          have hpos :
              0 < |((bH 1 : ℍ[ℚ,-a,-b]).imK : ℝ)| ∨ 0 < |((bH 2 : ℍ[ℚ,-a,-b]).imK : ℝ)| ∨
                0 < |((bH 3 : ℍ[ℚ,-a,-b]).imK : ℝ)| := by
            rcases himK_nz with h1 | h2 | h3
            · exact Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h1))
            · exact Or.inr (Or.inl (abs_pos.mpr (Rat.cast_ne_zero.mpr h2)))
            · exact Or.inr (Or.inr (abs_pos.mpr (Rat.cast_ne_zero.mpr h3)))
          have hlt : |(ρ.imK : ℝ)| < 3 * ((M : ℝ) / (Q : ℝ)) := by
            rw [himK]; exact him_lt_of hM1_r.2.2.2 hM2_r.2.2.2 hM3_r.2.2.2 hpos
          have hsq_lt : (ρ.imK : ℝ) ^ 2 < (3 * ((M : ℝ) / (Q : ℝ))) ^ 2 := by
            rw [← sq_abs]; nlinarith only [hlt, abs_nonneg (ρ.imK : ℝ)]
          nlinarith only [hsq_re, hsq_imI, hsq_imJ, hsq_lt, hquad_le, ha_pos, hb_pos, hab_pos]

end SmallNormEstimate

section SimultaneousApproximation

/-- Simultaneous Dirichlet approximation for real `Q > 1` (via `TauCeti.simultaneous_dirichlet`):
there exist `1 ≤ u ≤ Q ^ n` and `k : Fin n → ℤ` with `|(u : ℝ) * ξ i - k i| ≤ Q⁻¹` for all `i`. -/
theorem simultaneous_diophantine_approx_real {n : ℕ} (ξ : Fin n → ℝ) {Q : ℝ} (hQ : 1 < Q) :
    ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ Q ^ n ∧ ∃ k : Fin n → ℤ, ∀ i, |(u : ℝ) * ξ i - k i| ≤ Q⁻¹ := by
  obtain ⟨k, y, hy_pos, hy_le, hk⟩ := TauCeti.simultaneous_dirichlet ξ hQ
  refine ⟨y.toNat, ?_, ?_, k, fun i ↦ ?_⟩
  · omega
  · have hy_coe : (y.toNat : ℝ) = (y : ℝ) := by
      have : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
      exact_mod_cast this
    rw [hy_coe]
    simpa only [Fintype.card_fin] using hy_le
  · have hy_coe : (y.toNat : ℝ) = (y : ℝ) := by
      have : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
      exact_mod_cast this
    rw [hy_coe, abs_sub_comm, mul_comm (y : ℝ) (ξ i)]
    exact hk i

/-- **Strict simultaneous Diophantine approximation** for a positive integer `Q ≥ 1`: there
exist `1 ≤ u ≤ Q ^ n` and `k : Fin n → ℤ` with `|(u : ℝ) * ξ i - k i| < (Q : ℝ)⁻¹` for every
`i : Fin n`. -/
theorem hardy_wright_thm_201 {Q : ℕ} (hQ : 1 ≤ Q) (n : ℕ) (ξ : Fin n → ℝ) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ Q ^ n ∧ ∃ k : Fin n → ℤ, ∀ i, |(u : ℝ) * ξ i - k i| < (Q : ℝ)⁻¹ := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → (Fin n → Fin Q) := fun m i ↦
    ⟨Nat.floor (Int.fract ((m : ℝ) * ξ i) * (Q : ℝ)),
      (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)).mpr
        (by nlinarith [Int.fract_lt_one ((m : ℝ) * ξ i)])⟩
  let s : Finset ℕ := Finset.range (Q ^ n + 1)
  let t : Finset (Fin n → Fin Q) := Finset.univ
  have hcard : t.card < s.card := by
    simp [s, t]
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.mem_range] at hm₁ hm₂
  have hdiff_bound : ∀ a b : ℕ, a < b → b < Q ^ n + 1 → f a = f b →
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ Q ^ n ∧ ∃ k : Fin n → ℤ, ∀ i, |(u : ℝ) * ξ i - k i| < (Q : ℝ)⁻¹ := by
    intro a b hab hb_lt hfab
    refine ⟨b - a, by omega, by omega, fun i ↦ ⌊(b : ℝ) * ξ i⌋ - ⌊(a : ℝ) * ξ i⌋, fun i ↦ ?_⟩
    have hfl :
        Nat.floor (Int.fract ((a : ℝ) * ξ i) * (Q : ℝ)) =
          Nat.floor (Int.fract ((b : ℝ) * ξ i) * (Q : ℝ)) :=
      congrArg Fin.val (congrFun hfab i)
    set xa := Int.fract ((a : ℝ) * ξ i) * (Q : ℝ)
    set xb := Int.fract ((b : ℝ) * ξ i) * (Q : ℝ)
    have hxa_ge : (Nat.floor xa : ℝ) ≤ xa :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)
    have hxb_ge : (Nat.floor xb : ℝ) ≤ xb :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)
    have hxa_lt : xa < (Nat.floor xa : ℝ) + 1 := Nat.lt_floor_add_one xa
    have hxb_lt : xb < (Nat.floor xb : ℝ) + 1 := Nat.lt_floor_add_one xb
    have hfl_real : (Nat.floor xa : ℝ) = (Nat.floor xb : ℝ) := by exact_mod_cast hfl
    have habs_x : |xb - xa| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hu_coe : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
    have hdiff_eq :
        (((b - a : ℕ) : ℝ) * ξ i - ((⌊(b : ℝ) * ξ i⌋ - ⌊(a : ℝ) * ξ i⌋ : ℤ) : ℝ)) * (Q : ℝ) =
          xb - xa := by
      rw [hu_coe]
      simp only [xb, xa, Int.fract, Int.cast_sub]
      ring
    rw [← one_div, lt_div_iff₀ hQ_pos, ← abs_of_pos hQ_pos, ← abs_mul, hdiff_eq]
    exact habs_x
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact hdiff_bound m₁ m₂ hlt hm₂ heq
  · exact absurd rfl hne
  · exact hdiff_bound m₂ m₁ hgt hm₁ heq.symm

end SimultaneousApproximation

section PrimeAndAlphaReduction

variable {a b : ℚ}

private lemma not_prime_cube (Q : ℕ) : ¬ Nat.Prime (Q ^ 3) := by
  intro hp
  rcases Nat.lt_trichotomy 1 Q with hQ1 | rfl | hQ0
  · have hcube : Q ^ 3 = Q * Q ^ 2 := by ring
    have hgt1 : 1 < Q ^ 2 := by nlinarith
    rw [hcube] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
  · simp only [one_pow] at hp
    exact Nat.not_prime_one hp
  · have hQ0' : Q = 0 := by omega
    rw [hQ0'] at hp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hp
    exact Nat.not_prime_zero hp

private theorem repr_basisLinComb {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (bH : Module.Basis (Fin 4) ℤ H) (d : Fin 4 → ℤ) (i : Fin 4) :
    bH.repr (basisLinComb bH d) i = d i := by
  rw [basisLinComb_apply, Fin.sum_univ_four, bH.repr.map_add, bH.repr.map_add,
    bH.repr.map_add, bH.repr.map_smul, bH.repr.map_smul, bH.repr.map_smul, bH.repr.map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self, Module.Basis.repr_self,
    Module.Basis.repr_self]
  fin_cases i <;> simp

/-- **Prime-bound finite reduction criterion**: for `a, b > 0` and a `ℤ`-basis `bH` of an order
`H` in `ℍ[ℚ,-a,-b]` with `bH 0 = 1` and coordinate bound `M`, setting
`Q = ⌈2 M (1 + √(1 + 3(1+a)(1+b)))⌉`, `H` is a principal ideal ring if and only if
`(p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b]) ∈ dedekindHasseSet H` for every prime `p < Q ^ 3`
and every nonzero `d : Fin 4 → ℤ` with `0 ≤ d 0`, `∀ i, |d i| ≤ p / 2`, and
`(p : ℤ) ∣ intNorm hH (basisLinComb bH d)`. -/
theorem isPrincipalIdealRing_iff_reduction_primes (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    (bH : Module.Basis (Fin 4) ℤ H) (hb0 : bH 0 = 1)
    {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ ({1, 2, 3} : Finset (Fin 4)),
      |(bH r : ℍ[ℚ,-a,-b]).re| ≤ M ∧ |(bH r : ℍ[ℚ,-a,-b]).imI| ≤ M ∧
        |(bH r : ℍ[ℚ,-a,-b]).imJ| ≤ M ∧ |(bH r : ℍ[ℚ,-a,-b]).imK| ≤ M) :
    let Q := Nat.ceil (2 * (M : ℝ) * (1 + Real.sqrt (1 + 3 * ((1 + (a : ℝ)) * (1 + (b : ℝ))))))
    IsPrincipalIdealRing H ↔
      ∀ p : ℕ, Nat.Prime p → p < Q ^ 3 → ∀ d : Fin 4 → ℤ,
        d ≠ 0 → 0 ≤ d 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
        ((p : ℤ) ∣ intNorm hH (basisLinComb bH d)) →
        ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H := by
  intro Q
  rw [isPrincipalIdealRing_iff_reduction_deltas ha hb hH bH]
  refine ⟨fun h p hp _ d hd_ne hd0 hd_bound hdvd ↦ h p hp d hd_ne hd0 hd_bound hdvd, ?_⟩
  intro hred_primes p hp d hd_ne hd0 hd_bound hdvd
  by_cases hpQ : p < Q ^ 3
  · exact hred_primes p hp hpQ d hd_ne hd0 hd_bound hdvd
  · have hM_pos : 0 < M := by
      have hb1_ne : (bH 1 : ℍ[ℚ,-a,-b]) ≠ 0 := Subtype.coe_ne_coe.mpr (bH.ne_zero 1)
      have hM1 := hM 1 (by simp)
      by_cases h0 : (bH 1 : ℍ[ℚ,-a,-b]).re ≠ 0
      · exact lt_of_lt_of_le (abs_pos.mpr h0) hM1.1
      · by_cases h1 : (bH 1 : ℍ[ℚ,-a,-b]).imI ≠ 0
        · exact lt_of_lt_of_le (abs_pos.mpr h1) hM1.2.1
        · by_cases h2 : (bH 1 : ℍ[ℚ,-a,-b]).imJ ≠ 0
          · exact lt_of_lt_of_le (abs_pos.mpr h2) hM1.2.2.1
          · by_cases h3 : (bH 1 : ℍ[ℚ,-a,-b]).imK ≠ 0
            · exact lt_of_lt_of_le (abs_pos.mpr h3) hM1.2.2.2
            · push Not at h0 h1 h2 h3
              exfalso
              apply hb1_ne
              ext <;> simp [h0, h1, h2, h3]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr hb
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Rat.cast_pos.mpr hM_pos
    have hQ_pos_real :
        0 < 2 * (M : ℝ) * (1 + Real.sqrt (1 + 3 * ((1 + (a : ℝ)) * (1 + (b : ℝ))))) := by
      have : 0 ≤ Real.sqrt (1 + 3 * ((1 + (a : ℝ)) * (1 + (b : ℝ)))) := Real.sqrt_nonneg _
      positivity
    have hQ1 : 1 ≤ Q := Nat.ceil_pos.mpr hQ_pos_real
    have hQ_bound :
        2 * (M : ℝ) * (1 + Real.sqrt (1 + 3 * ((1 + (a : ℝ)) * (1 + (b : ℝ))))) ≤ (Q : ℝ) :=
      Nat.le_ceil _
    have hp_gt : Q ^ 3 < p :=
      lt_of_le_of_ne (Nat.not_lt.mp hpQ) fun heq ↦ not_prime_cube Q (heq ▸ hp)
    obtain ⟨u, hu1, hu_le, k, hk⟩ :=
      hardy_wright_thm_201 hQ1 3 (fun j : Fin 3 ↦ (d j.succ : ℝ) / (p : ℝ))
    have hp_pos_rat : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hQ_pos_rat : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp_ne_int : (p : ℤ) ≠ 0 := ne_of_gt hp_pos_int
    have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let r : Fin 3 → ℤ := fun j ↦ (u : ℤ) * d j.succ - (p : ℤ) * k j
    have hr_lt : ∀ j : Fin 3, |(r j : ℝ)| < (p : ℝ) / (Q : ℝ) := by
      intro j
      have hkj := hk j
      rw [← one_div, lt_div_iff₀ hQ_pos_rat] at hkj
      have hr_eq : (r j : ℝ) = (p : ℝ) * ((u : ℝ) * ((d j.succ : ℝ) / (p : ℝ)) - (k j : ℝ)) := by
        simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        field_simp
      rw [hr_eq, abs_mul, abs_of_pos hp_pos_rat, lt_div_iff₀ hQ_pos_rat]
      nlinarith
    let d₀' : ℤ :=
      let rem := ((u : ℤ) * d 0) % (p : ℤ)
      if rem ≤ (p : ℤ) / 2 then rem else rem - (p : ℤ)
    let k₀ : ℤ :=
      let rem := ((u : ℤ) * d 0) % (p : ℤ)
      if rem ≤ (p : ℤ) / 2 then ((u : ℤ) * d 0) / (p : ℤ) else ((u : ℤ) * d 0) / (p : ℤ) + 1
    have hd₀'_bound : |d₀'| ≤ (p : ℤ) / 2 := by
      dsimp only [d₀']
      have hrem_nonneg : 0 ≤ ((u : ℤ) * d 0) % (p : ℤ) := Int.emod_nonneg _ hp_ne_int
      have hrem_lt : ((u : ℤ) * d 0) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos_int
      split_ifs with hle
      · rw [abs_of_nonneg hrem_nonneg]; exact hle
      · rw [abs_of_neg (by omega)]; omega
    have hd₀'_decomp : (u : ℤ) * d 0 = (p : ℤ) * k₀ + d₀' := by
      symm
      calc (p : ℤ) * k₀ + d₀'
          = (p : ℤ) * (((u : ℤ) * d 0) / (p : ℤ)) + ((u : ℤ) * d 0) % (p : ℤ) := by
              dsimp only [d₀', k₀]; split_ifs <;> ring
        _ = (u : ℤ) * d 0 := Int.mul_ediv_add_emod _ _
    let c : Fin 4 → ℤ := Fin.cons d₀' r
    let m_vec : Fin 4 → ℤ := Fin.cons k₀ k
    have hc_decomp : ∀ i : Fin 4, (u : ℤ) * d i = (p : ℤ) * m_vec i + c i := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hd₀'_decomp
      · simp only [m_vec, c, Fin.cons_succ, r]
        ring
    let δ_c : H := basisLinComb bH c
    let w : H := basisLinComb bH m_vec
    have hγ_not_mem : ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b])) ∉ H := by
      intro hmem
      let γ : H := ⟨(p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b]), hmem⟩
      have hcomb_eq : δ_c = (p : ℤ) • γ := by
        apply Subtype.ext
        have hp_coe : (((p : ℤ) : H) : ℍ[ℚ,-a,-b]) = ((p : ℚ) : ℍ[ℚ,-a,-b]) := by
          rw [coe_intCast_order, ← QuaternionAlgebra.coe_intCast, Int.cast_natCast]
        rw [zsmul_eq_mul, Subalgebra.coe_mul, hp_coe, QuaternionAlgebra.coe_mul_eq_smul]
        simp [γ, smul_smul, mul_inv_cancel₀ hp_ne_rat]
      have hpc_dvd : ∀ i : Fin 4, (p : ℤ) ∣ c i := by
        intro i
        have hcoord := congrArg (fun x : H ↦ bH.repr x i) hcomb_eq
        rw [repr_basisLinComb, bH.repr.map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoord
        exact ⟨bH.repr γ i, hcoord⟩
      have hpu_dvd : ∀ i : Fin 4, (p : ℤ) ∣ (u : ℤ) * d i := by
        intro i
        rw [hc_decomp i]
        exact dvd_add ⟨m_vec i, rfl⟩ (hpc_dvd i)
      have hp_prime_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
      have hp_not_dvd_u : ¬ ((p : ℤ) ∣ (u : ℤ)) := by
        intro hdvd_u
        have hdvd_nat : p ∣ u := Int.ofNat_dvd.mp hdvd_u
        exact Nat.not_dvd_of_pos_of_lt hu1 (lt_of_le_of_lt hu_le hp_gt) hdvd_nat
      apply hd_ne
      ext i
      have hdvd_di : (p : ℤ) ∣ d i :=
        (hp_prime_int.dvd_or_dvd (hpu_dvd i)).resolve_left hp_not_dvd_u
      obtain ⟨qᵢ, hqᵢ⟩ := hdvd_di
      have hbi := hd_bound i
      rw [hqᵢ, abs_mul, abs_of_pos hp_pos_int] at hbi
      have hqi0 : qᵢ = 0 := by
        by_contra hqi_ne
        have h1 : 1 ≤ |qᵢ| := Int.one_le_abs hqi_ne
        have h2 : (p : ℤ) * 1 ≤ (p : ℤ) * |qᵢ| := Int.mul_le_mul_of_nonneg_left h1 hp_pos_int.le
        omega
      simp [hqᵢ, hqi0]
    have hγ_lt : qNorm ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b])) < 1 := by
      refine qNorm_div_prime_lt_one_of_bound ha hb bH hb0 hM0 hM hQ1 hQ_bound hp ?_ ?_
      · have hcast_le : ((|c 0| : ℤ) : ℝ) ≤ (((p : ℤ) / 2 : ℤ) : ℝ) := Int.cast_le.mpr hd₀'_bound
        have hdiv_le : (((p : ℤ) / 2 : ℤ) : ℝ) ≤ (p : ℝ) / 2 := by
          have h2 : 2 * ((p : ℤ) / 2) ≤ (p : ℤ) := by
            have hrem_eq := Int.mul_ediv_add_emod (p : ℤ) 2
            have hrem_nn := Int.emod_nonneg (p : ℤ) (by decide : (2 : ℤ) ≠ 0)
            omega
          have h2_r : (2 : ℝ) * (((p : ℤ) / 2 : ℤ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
          linarith
        rw [Int.cast_abs] at hcast_le
        linarith
      · intro s hs
        fin_cases hs
        · exact hr_lt 0
        · exact hr_lt 1
        · exact hr_lt 2
    have hγ_pos : 0 < qNorm ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b])) := by
      refine qNorm_pos_of_ne_zero ha hb fun h0 ↦ hγ_not_mem ?_
      rw [h0]
      exact H.zero_mem
    have hγ_mem_dh : ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H :=
      mem_dedekindHasseSet_iff.mpr
        ⟨hγ_not_mem, 1, 0, by simpa [mem_unitNormBall_iff] using And.intro hγ_pos hγ_lt⟩
    have hsub_mem :
        ((u : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) -
          ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b])) ∈ H := by
      have hlin : (u : ℤ) • basisLinComb bH d = (p : ℤ) • w + δ_c := by
        apply bH.repr.injective
        ext i
        rw [bH.repr.map_smul, bH.repr.map_add, bH.repr.map_smul, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          repr_basisLinComb, repr_basisLinComb, repr_basisLinComb]
        exact hc_decomp i
      have hcoe :
          (u : ℚ) • (basisLinComb bH d : ℍ[ℚ,-a,-b]) =
            (p : ℚ) • (w : ℍ[ℚ,-a,-b]) + (δ_c : ℍ[ℚ,-a,-b]) := by
        have h := congrArg (fun z : H ↦ (z : ℍ[ℚ,-a,-b])) hlin
        rw [zsmul_eq_mul, Subalgebra.coe_mul, coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
          Int.cast_natCast, QuaternionAlgebra.coe_mul_eq_smul, Subalgebra.coe_add, zsmul_eq_mul,
          Subalgebra.coe_mul, coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
          Int.cast_natCast, QuaternionAlgebra.coe_mul_eq_smul] at h
        exact h
      have hu_coe : ((u : H) : ℍ[ℚ,-a,-b]) = ((u : ℚ) : ℍ[ℚ,-a,-b]) := by simp; rfl
      have heq :
          ((u : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) -
            ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b])) =
            (w : ℍ[ℚ,-a,-b]) := by
        rw [hu_coe, QuaternionAlgebra.coe_mul_eq_smul, smul_comm (u : ℚ) (p : ℚ)⁻¹, hcoe,
          smul_add, smul_smul, inv_mul_cancel₀ hp_ne_rat, one_smul, add_sub_cancel_right]
      rw [heq]
      exact w.2
    have hρ_not_mem : ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∉ H :=
      (div_prime_basisLinComb_not_mem_iff bH hp hd_bound).mpr hd_ne
    have hu_mul_not_mem :
        ((u : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∉ H := by
      intro hmem
      have : ((u : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) -
          (((u : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) -
            ((p : ℚ)⁻¹ • (δ_c : ℍ[ℚ,-a,-b]))) ∈ H := H.sub_mem hmem hsub_mem
      rw [sub_sub_cancel] at this
      exact hγ_not_mem this
    have hu_mul_dh :
        ((u : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∈
          dedekindHasseSet H :=
      (mem_dedekindHasseSet_iff_of_sub_mem hu_mul_not_mem hsub_mem).mpr hγ_mem_dh
    exact mem_dedekindHasseSet_of_mul_mem hρ_not_mem (u : H) hu_mul_dh

/-- **Finite multiplier-and-prime reduction criterion**: `H` is a principal ideal ring if and
only if for every prime `p < Q ^ 3` and every nonzero `d : Fin 4 → ℤ` with `0 ≤ d 0`,
`∀ i, |d i| ≤ p / 2`, and `(p : ℤ) ∣ intNorm hH (basisLinComb bH d)`, there exist nonzero
`c : Fin 4 → ℤ` with `∀ i, |c i| ≤ p / 2` and `β : H` such that
`(basisLinComb bH c) * ((p : ℚ)⁻¹ • basisLinComb bH d) - β ∈ unitNormBall a b`. -/
theorem isPrincipalIdealRing_iff_reduction_alphas (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H)
    (bH : Module.Basis (Fin 4) ℤ H) (hb0 : bH 0 = 1)
    {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ ({1, 2, 3} : Finset (Fin 4)),
      |(bH r : ℍ[ℚ,-a,-b]).re| ≤ M ∧ |(bH r : ℍ[ℚ,-a,-b]).imI| ≤ M ∧
        |(bH r : ℍ[ℚ,-a,-b]).imJ| ≤ M ∧ |(bH r : ℍ[ℚ,-a,-b]).imK| ≤ M) :
    let Q := Nat.ceil (2 * (M : ℝ) * (1 + Real.sqrt (1 + 3 * ((1 + (a : ℝ)) * (1 + (b : ℝ))))))
    IsPrincipalIdealRing H ↔
      ∀ p : ℕ, Nat.Prime p → p < Q ^ 3 → ∀ d : Fin 4 → ℤ,
        d ≠ 0 → 0 ≤ d 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
        ((p : ℤ) ∣ intNorm hH (basisLinComb bH d)) →
        ∃ c : Fin 4 → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (p : ℤ) / 2) ∧
          ∃ β : H,
            (basisLinComb bH c : ℍ[ℚ,-a,-b]) *
              ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) -
              (β : ℍ[ℚ,-a,-b]) ∈ unitNormBall a b := by
  intro Q
  have hprimes_iff := isPrincipalIdealRing_iff_reduction_primes ha hb hH bH hb0 hM0 hM
  dsimp only at hprimes_iff
  rw [hprimes_iff]
  refine ⟨?_, fun h p hp hpQ d hd_ne hd0 hd_bound hdvd ↦ ?_⟩
  · intro hprimes p hp hpQ d hd_ne hd0 hd_bound hdvd
    obtain ⟨_, α, β, hball⟩ := mem_dedekindHasseSet_iff.mp
      (hprimes p hp hpQ d hd_ne hd0 hd_bound hdvd)
    have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp_ne_int : (p : ℤ) ≠ 0 := ne_of_gt hp_pos_int
    let c : Fin 4 → ℤ := fun i ↦
      let rem := bH.repr α i % (p : ℤ)
      if rem ≤ (p : ℤ) / 2 then rem else rem - (p : ℤ)
    let k : Fin 4 → ℤ := fun i ↦
      let rem := bH.repr α i % (p : ℤ)
      if rem ≤ (p : ℤ) / 2 then bH.repr α i / (p : ℤ) else bH.repr α i / (p : ℤ) + 1
    have hc_bound : ∀ i, |c i| ≤ (p : ℤ) / 2 := by
      intro i
      dsimp only [c]
      have hrem_nonneg : 0 ≤ bH.repr α i % (p : ℤ) := Int.emod_nonneg _ hp_ne_int
      have hrem_lt : bH.repr α i % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos_int
      split_ifs with hle
      · rw [abs_of_nonneg hrem_nonneg]; exact hle
      · rw [abs_of_neg (by omega)]; omega
    have hα_decomp : α = basisLinComb bH c + (p : H) * basisLinComb bH k := by
      have hzsmul : (p : H) * basisLinComb bH k = (p : ℤ) • basisLinComb bH k := by
        rw [zsmul_eq_mul]
        rfl
      rw [hzsmul]
      apply bH.repr.injective
      ext i
      rw [bH.repr.map_add, bH.repr.map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        repr_basisLinComb, repr_basisLinComb]
      symm
      calc c i + (p : ℤ) * k i
          = (p : ℤ) * (bH.repr α i / (p : ℤ)) + bH.repr α i % (p : ℤ) := by
              dsimp only [c, k]; split_ifs <;> ring
        _ = bH.repr α i := Int.mul_ediv_add_emod _ _
    obtain ⟨β₁, hball₁⟩ :=
      (exists_mul_sub_mem_unitNormBall_iff_of_sub_mem_prime_mul hp
        ⟨basisLinComb bH k, hα_decomp⟩).mp ⟨β, hball⟩
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0] at hball₁
      have hzero : basisLinComb bH (0 : Fin 4 → ℤ) = 0 := by simp [basisLinComb_apply]
      rw [hzero, ZeroMemClass.coe_zero, zero_mul, zero_sub] at hball₁
      obtain ⟨hpos, hlt⟩ := mem_unitNormBall_iff.mp hball₁
      obtain ⟨z, hz⟩ := qNorm_mem_range_int hH (-β₁).2
      rw [NegMemClass.coe_neg] at hz
      rw [← hz] at hpos hlt
      have hz_pos : 0 < z := by exact_mod_cast hpos
      have hz_lt : z < 1 := by exact_mod_cast hlt
      omega
    exact ⟨c, hc_ne, hc_bound, β₁, hball₁⟩
  · obtain ⟨c, _, _, β, hball⟩ := h p hp hpQ d hd_ne hd0 hd_bound hdvd
    exact mem_dedekindHasseSet_iff.mpr
      ⟨(div_prime_basisLinComb_not_mem_iff bH hp hd_bound).mpr hd_ne, basisLinComb bH c, β, hball⟩

end PrimeAndAlphaReduction

section EuclideanEmbedding

variable {a b : ℚ}

/-- The `ℚ`-linear Euclidean embedding `ℍ[ℚ,-a,-b] →ₗ[ℚ] EuclideanSpace ℝ (Fin 4)` sending
`t + x i + y j + z k` to `(t, x √a, y √b, z √(ab))`. -/
noncomputable def quatToEuclidean (_ha : 0 < a) (_hb : 0 < b) :
    ℍ[ℚ,-a,-b] →ₗ[ℚ] EuclideanSpace ℝ (Fin 4) where
  toFun x :=
    !₂[(x.re : ℝ), (x.imI : ℝ) * Real.sqrt (a : ℝ), (x.imJ : ℝ) * Real.sqrt (b : ℝ),
      (x.imK : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ))]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' q x := by
    ext i
    fin_cases i <;> simp [Rat.smul_def] <;> ring

/-- The Euclidean inner product `inner ℝ (quatToEuclidean ha hb x) (quatToEuclidean ha hb y)`
equals `(1 / 2 : ℝ) * (reducedTrace (-a) 0 (-b) (x * star y) : ℝ)`. -/
theorem inner_quatToEuclidean (ha : 0 < a) (hb : 0 < b) (x y : ℍ[ℚ,-a,-b]) :
    inner ℝ (quatToEuclidean ha hb x) (quatToEuclidean ha hb y) =
      (1 / 2 : ℝ) * (QuaternionAlgebra.reducedTrace (-a) 0 (-b) (x * star y) : ℝ) := by
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha.le
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Rat.cast_nonneg.mpr hb.le
  have hab_nonneg : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := mul_nonneg ha_nonneg hb_nonneg
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [quatToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    RCLike.inner_apply, conj_trivial]
  have htr :
      (QuaternionAlgebra.reducedTrace (-a) 0 (-b) (x * star y) : ℝ) =
        2 * ((x.re : ℝ) * (y.re : ℝ) + (a : ℝ) * (x.imI : ℝ) * (y.imI : ℝ) +
          (b : ℝ) * (x.imJ : ℝ) * (y.imJ : ℝ) +
          (a : ℝ) * (b : ℝ) * (x.imK : ℝ) * (y.imK : ℝ)) := by
    simp [QuaternionAlgebra.re_mul]
  rw [htr]
  calc (y.re : ℝ) * (x.re : ℝ) +
        (y.imI : ℝ) * Real.sqrt (a : ℝ) * ((x.imI : ℝ) * Real.sqrt (a : ℝ)) +
        (y.imJ : ℝ) * Real.sqrt (b : ℝ) * ((x.imJ : ℝ) * Real.sqrt (b : ℝ)) +
        (y.imK : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) *
          ((x.imK : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)))
      = (x.re : ℝ) * (y.re : ℝ) +
          (x.imI : ℝ) * (y.imI : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) +
          (x.imJ : ℝ) * (y.imJ : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) +
          (x.imK : ℝ) * (y.imK : ℝ) *
            (Real.sqrt ((a : ℝ) * (b : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ))) := by ring
    _ = (x.re : ℝ) * (y.re : ℝ) + (x.imI : ℝ) * (y.imI : ℝ) * (a : ℝ) +
          (x.imJ : ℝ) * (y.imJ : ℝ) * (b : ℝ) +
          (x.imK : ℝ) * (y.imK : ℝ) * ((a : ℝ) * (b : ℝ)) := by
        rw [Real.mul_self_sqrt ha_nonneg, Real.mul_self_sqrt hb_nonneg,
          Real.mul_self_sqrt hab_nonneg]
    _ = _ := by ring

/-- The squared Euclidean norm `‖quatToEuclidean ha hb x‖ ^ 2` equals the reduced norm
`(qNorm x : ℝ)`. -/
theorem norm_sq_quatToEuclidean (ha : 0 < a) (hb : 0 < b) (x : ℍ[ℚ,-a,-b]) :
    ‖quatToEuclidean ha hb x‖ ^ 2 = (qNorm x : ℝ) := by
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha.le
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Rat.cast_nonneg.mpr hb.le
  have hab_nonneg : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := mul_nonneg ha_nonneg hb_nonneg
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [quatToEuclidean, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    RCLike.inner_apply, conj_trivial]
  rw [qNorm_apply]
  push_cast
  calc (x.re : ℝ) * (x.re : ℝ) +
        (x.imI : ℝ) * Real.sqrt (a : ℝ) * ((x.imI : ℝ) * Real.sqrt (a : ℝ)) +
        (x.imJ : ℝ) * Real.sqrt (b : ℝ) * ((x.imJ : ℝ) * Real.sqrt (b : ℝ)) +
        (x.imK : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) *
          ((x.imK : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)))
      = (x.re : ℝ) ^ 2 +
          (x.imI : ℝ) ^ 2 * (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) +
          (x.imJ : ℝ) ^ 2 * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) +
          (x.imK : ℝ) ^ 2 *
            (Real.sqrt ((a : ℝ) * (b : ℝ)) * Real.sqrt ((a : ℝ) * (b : ℝ))) := by ring
    _ = _ := by
        rw [Real.mul_self_sqrt ha_nonneg, Real.mul_self_sqrt hb_nonneg,
          Real.mul_self_sqrt hab_nonneg]
        ring

/-- The Hadamard orthogonality ratio
`(|det(v_0, …, v_{n-1})| / ∏ i, ‖v i‖) ^ (1 / n)` for a family of vectors in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hadamardRatio {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (|Matrix.det (Matrix.of fun i j ↦ v j i)| / ∏ i, ‖v i‖) ^ ((1 : ℝ) / n)

/-- Definitional formula for `hadamardRatio`. -/
lemma hadamardRatio_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    hadamardRatio v =
      (|Matrix.det (Matrix.of fun i j ↦ v j i)| / ∏ i, ‖v i‖) ^ ((1 : ℝ) / n) :=
  rfl

/-- The Hadamard ratio is always nonnegative. -/
theorem hadamardRatio_nonneg {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    0 ≤ hadamardRatio v :=
  Real.rpow_nonneg
    (div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) _

end EuclideanEmbedding

end Papers.arxiv_2506_22651
