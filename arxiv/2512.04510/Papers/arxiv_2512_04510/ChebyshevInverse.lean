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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_04510.QuantumBlockEncoding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Childs–Kothari–Somma Chebyshev Inversion & Lemma 3 Bullet 3 (`arXiv:2512.04510`, `lem: block1`)

Formalizes the Childs–Kothari–Somma (2017) odd Chebyshev polynomial approximation of `1 / x`,
combines it with the QRAM block-encoding, qubitization walk operator, and LCU construction from
`QuantumBlockEncoding.lean`, and proves Lemma 3, bullet 3 (`lem: block1`, `main.tex:686`) under
standard Lean axioms.

## Main definitions

- `cksCoeff`: Childs–Kothari–Somma (2017) binomial tail coefficient
  `c_{b, j} = 2^{-2b} ∑_{i = j + 1}^{b} C(2b, b + i)`.
- `cksTruncPoly`: truncated odd Chebyshev polynomial
  `P_{b, j₀}(x) = 4 ∑_{j < j₀} (-1)^j c_{b, j} T_{2j + 1}(x)`.

## Main results

- `cksCoeff_le_exp`: Cramér–Chernoff / Hoeffding tail bound `c_{b, j} ≤ exp(-j² / b)`.
- `cksFullPoly_mul_X`: exact algebraic identity `X · P_{b, b}(X) = 1 - (1 - X²)^b` in `ℝ[X]`.
- `cksTruncPoly_approx_inv`: uniform `ε`-approximation of `1 / x` on `[-1, -γ] ∪ [γ, 1]` by
  `cksTruncPoly b j₀` with `j₀ = O((1 / γ) log(1 / (γ ε)))`.
- `lemma_block1_part3_blockEncoding_inv`: constructive `(β_inv, anc, ε)`-block-encoding of `B⁻¹`
  for any nonsingular real symmetric matrix `B` with `β_inv ≤ 2(j₀ + 1) / ‖B‖_F` using
  `O((κ · ‖B‖_F / ‖B‖₂) log((κ · ‖B‖_F / ‖B‖₂) / ε'))` calls to `qramBlockEncoding B`.
- `blockEncoding_norm_estimate`: Lemma 3, bullet 4 (`main.tex:687`) block-encoding norm-estimation
  reduction showing `|β * a - ‖M v‖| ≤ ε` for post-selected amplitude `a ∈ [0, 1]`.
- `lemma_block1_part1_and_part3_nonvacuity`: unconditional non-degenerate `2 × 2` witness
  (`B = [[2, 1], [1, 2]]`) simultaneously inhabiting Lemma 3 bullets 1 and 3.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset

/-! ### Part 1: Childs–Kothari–Somma Chebyshev Inverse Polynomial -/

private theorem two_zpow_neg_two_mul (n : ℕ) :
    (2 : ℝ) ^ (-(2 * (n : ℤ))) = ((2 : ℝ) ^ (2 * n))⁻¹ := by
  rw [_root_.zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

/-- Childs–Kothari–Somma (2017) Chebyshev coefficient
`c_{b, j} = 2^{-2b} ∑_{i = j + 1}^{b} C(2b, b + i)`. -/
noncomputable def cksCoeff (b j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * b : ℤ)) * ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)

theorem cksCoeff_nonneg (b j : ℕ) : 0 ≤ cksCoeff b j := by
  unfold cksCoeff
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Upper bound `cksCoeff b j ≤ 1 / 2` for all `b, j : ℕ` (by binomial symmetry). -/
theorem cksCoeff_le_half (b j : ℕ) : cksCoeff b j ≤ 1 / 2 := by
  unfold cksCoeff
  have hsym : ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ) ≤ (2 : ℝ) ^ (2 * b) / 2 := by
    have hnat : 2 * ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) ≤ 2 ^ (2 * b) := by
      have htot := Nat.sum_range_choose (2 * b)
      have h1 : ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) =
          ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : b + i ≤ 2 * b := by have := (Finset.mem_Icc.mp hi).2; omega
        rw [← Nat.choose_symm hle]
        congr 1; omega
      let S_hi := (Finset.Icc 1 b).image (fun i ↦ b + i)
      let S_lo := (Finset.Icc 1 b).image (fun i ↦ b - i)
      have hdisj : Disjoint S_lo S_hi := by
        rw [Finset.disjoint_left]
        intro x hlo hhi
        obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hlo
        obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp hhi
        have := (Finset.mem_Icc.mp hi1).1
        have := (Finset.mem_Icc.mp hi1).2
        have := (Finset.mem_Icc.mp hi2).1
        omega
      have hsub : S_lo ∪ S_hi ⊆ Finset.range (2 * b + 1) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_range,
          S_lo, S_hi] at hx ⊢
        rcases hx with ⟨i, ⟨_, _⟩, rfl⟩ | ⟨i, ⟨_, _⟩, rfl⟩ <;> omega
      have hsum_hi : ∑ x ∈ S_hi, Nat.choose (2 * b) x =
          ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) :=
        Finset.sum_image fun a _ c _ h ↦ by omega
      have hsum_lo : ∑ x ∈ S_lo, Nat.choose (2 * b) x =
          ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b - i) :=
        Finset.sum_image fun a ha c hc h ↦ by
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hc).2; omega
      have hle_sum : ∑ x ∈ S_lo ∪ S_hi, Nat.choose (2 * b) x ≤
          ∑ x ∈ Finset.range (2 * b + 1), Nat.choose (2 * b) x :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_union hdisj, hsum_lo, hsum_hi, ← h1, htot] at hle_sum
      omega
    have hcast : (2 : ℝ) * ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ) ≤
        (2 : ℝ) ^ (2 * b) := by exact_mod_cast hnat
    linarith
  have hsub_j : ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
    intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  rw [two_zpow_neg_two_mul]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * b) := by positivity
  calc ((2 : ℝ) ^ (2 * b))⁻¹ * ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)
      ≤ ((2 : ℝ) ^ (2 * b))⁻¹ * ((2 : ℝ) ^ (2 * b) / 2) :=
        mul_le_mul_of_nonneg_left (hsub_j.trans hsym) (inv_nonneg.mpr h2pos.le)
    _ = 1 / 2 := by field_simp [h2pos.ne']

/-- Hoeffding/Chernoff tail bound for the CKS Chebyshev coefficients:
for `b ≥ 1`, `cksCoeff b j ≤ exp(-(j² / b))`. -/
theorem cksCoeff_le_exp {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    cksCoeff b j ≤ Real.exp (-((j : ℝ) ^ 2 / (b : ℝ))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set t : ℝ := 2 * (j : ℝ) / (b : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  -- Cramér–Chernoff bound: for `i ≥ j + 1 > j`, `1 ≤ exp(t * (i - j))`.
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc (j + 1) b) :
      (Nat.choose (2 * b) (b + i) : ℝ) ≤
        Real.exp (-t * (j : ℝ)) * ((Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (i : ℝ))) := by
    have hij : (j : ℝ) ≤ (i : ℝ) := by
      have := (Finset.mem_Icc.mp hi).1; exact_mod_cast (show j ≤ i by omega)
    have h1 : (1 : ℝ) ≤ Real.exp (t * ((i : ℝ) - (j : ℝ))) :=
      Real.one_le_exp (mul_nonneg ht_nn (by linarith))
    have hexp : Real.exp (-t * (j : ℝ)) * Real.exp (t * (i : ℝ)) =
        Real.exp (t * ((i : ℝ) - (j : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Nat.choose (2 * b) (b + i) : ℝ)
        = (Nat.choose (2 * b) (b + i) : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * ((i : ℝ) - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = Real.exp (-t * (j : ℝ)) *
            ((Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (i : ℝ))) := by
          rw [← hexp]; ring
  have hmgf : (2 : ℝ) ^ (-(2 * b : ℤ)) *
      ∑ k ∈ Finset.range (2 * b + 1),
        (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) =
      (Real.cosh (t / 2)) ^ (2 * b) := by
    have hbin := add_pow (Real.exp (t / 2)) (Real.exp (-(t / 2))) (2 * b)
    have hcosh : Real.exp (t / 2) + Real.exp (-(t / 2)) = 2 * Real.cosh (t / 2) := by
      rw [Real.cosh_eq]; ring
    rw [hcosh, mul_pow] at hbin
    have hsum_eq : ∑ k ∈ Finset.range (2 * b + 1),
        Real.exp (t / 2) ^ k * Real.exp (-(t / 2)) ^ (2 * b - k) * (Nat.choose (2 * b) k : ℝ) =
        ∑ k ∈ Finset.range (2 * b + 1),
          (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ 2 * b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm]
      congr 1; congr 1
      rw [Nat.cast_sub hkle, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hsum_eq] at hbin
    rw [two_zpow_neg_two_mul, ← hbin]
    have h2ne : (2 : ℝ) ^ (2 * b) ≠ 0 := by positivity
    field_simp [h2ne]
  have hsub_sum : ∑ i ∈ Finset.Icc (j + 1) b,
      (Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (i : ℝ)) ≤
      ∑ k ∈ Finset.range (2 * b + 1),
        (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) := by
    let S := (Finset.Icc (j + 1) b).image (fun i ↦ b + i)
    have hsub : S ⊆ Finset.range (2 * b + 1) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (Finset.mem_Icc.mp hi).2
      simp only [Finset.mem_range]; omega
    have himg : ∑ k ∈ S, (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) =
        ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (i : ℝ)) := by
      rw [Finset.sum_image (fun a _ c _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring_nf
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hcosh_le : (Real.cosh (t / 2)) ^ (2 * b) ≤ Real.exp ((b : ℝ) * t ^ 2 / 4) := by
    have h1 := Real.cosh_le_exp_half_sq (t / 2)
    have h2 := pow_le_pow_left₀ (Real.cosh_pos _).le h1 (2 * b)
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans_eq ?_
    congr 1; push_cast; ring
  calc cksCoeff b j
      ≤ (2 : ℝ) ^ (-(2 * b : ℤ)) *
          (Real.exp (-t * (j : ℝ)) *
            ∑ i ∈ Finset.Icc (j + 1) b,
              (Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (i : ℝ))) := by
        unfold cksCoeff
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ ≤ Real.exp (-t * (j : ℝ)) *
          ((2 : ℝ) ^ (-(2 * b : ℤ)) *
            ∑ k ∈ Finset.range (2 * b + 1),
              (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ)))) := by
        have h := mul_le_mul_of_nonneg_left hsub_sum (by positivity :
          0 ≤ (2 : ℝ) ^ (-(2 * b : ℤ)) * Real.exp (-t * (j : ℝ)))
        linarith
    _ = Real.exp (-t * (j : ℝ)) * (Real.cosh (t / 2)) ^ (2 * b) := by rw [hmgf]
    _ ≤ Real.exp (-t * (j : ℝ)) * Real.exp ((b : ℝ) * t ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hcosh_le (Real.exp_pos _).le
    _ = Real.exp (-((j : ℝ) ^ 2 / (b : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        field_simp [hb_pos.ne']
        ring

/-- Truncated Childs–Kothari–Somma odd Chebyshev polynomial approximating `1 / x`:
`P_{b, j₀}(x) = 4 ∑_{j < j₀} (-1)^j c_{b, j} T_{2j + 1}(x)`. -/
noncomputable def cksTruncPoly (b j₀ : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range j₀,
    Polynomial.C (4 * (-1 : ℝ) ^ j * cksCoeff b j) * Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)

/-- Exact polynomial identity: `X * cksTruncPoly b b = 1 - (1 - X²)^b` in `ℝ[X]`. -/
theorem cksFullPoly_mul_X (b : ℕ) :
    Polynomial.X * cksTruncPoly b b = 1 - (1 - Polynomial.X ^ 2) ^ b := by
  -- Cosine/Chebyshev expansion of `(1 - X²)^m` by induction on `m`.
  have hcos_exp : ∀ m : ℕ,
      (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m =
        Polynomial.C ((2 : ℝ) ^ (-(2 * m : ℤ)) * (Nat.choose (2 * m) m : ℝ)) +
          ∑ r ∈ Finset.Icc 1 m,
            Polynomial.C (2 * (-1 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * m : ℤ)) *
              (Nat.choose (2 * m) (m + r) : ℝ)) *
              Polynomial.Chebyshev.T ℝ (2 * r : ℤ) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [pow_succ, ih]
      have h1X2 : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
          Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.Chebyshev.T ℝ 2) := by
        have h2C : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
          change Polynomial.C 2 * Polynomial.C (1 / 2 : ℝ) = 1
          rw [← map_mul]; norm_num
        have h2 : (2 : Polynomial ℝ) * (1 - Polynomial.X ^ 2) =
            (2 : Polynomial ℝ) *
              (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.Chebyshev.T ℝ 2)) := by
          rw [← mul_assoc, h2C, one_mul, Polynomial.Chebyshev.T_two]; ring
        exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℝ) ≠ 0) h2
      have hfull (n : ℕ) :
          Polynomial.C ((2 : ℝ) ^ (-(2 * n : ℤ)) * (Nat.choose (2 * n) n : ℝ)) +
            ∑ r ∈ Finset.Icc 1 n,
              Polynomial.C (2 * (-1 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * n : ℤ)) *
                (Nat.choose (2 * n) (n + r) : ℝ)) *
                Polynomial.Chebyshev.T ℝ (2 * r : ℤ) =
          Polynomial.C ((2 : ℝ) ^ (-(2 * n : ℤ))) *
            ∑ k ∈ Finset.range (2 * n + 1),
              Polynomial.C ((-1 : ℝ) ^ (k + n) * (Nat.choose (2 * n) k : ℝ)) *
                Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (n : ℤ)) := by
        let S_hi := (Finset.Icc 1 n).image (fun r ↦ n + r)
        let S_lo := (Finset.Icc 1 n).image (fun r ↦ n - r)
        have hdisj1 : Disjoint ({n} : Finset ℕ) S_hi := by
          rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_image, Finset.mem_Icc, S_hi]
          rintro ⟨r, ⟨hr1, _⟩, heq⟩; omega
        have hdisj2 : Disjoint ({n} ∪ S_hi) S_lo := by
          rw [Finset.disjoint_left]
          intro x hx hlo
          obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hlo
          have := (Finset.mem_Icc.mp hr2).1
          have := (Finset.mem_Icc.mp hr2).2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc,
            S_hi] at hx
          rcases hx with heq | ⟨r1, ⟨_, _⟩, heq⟩ <;> omega
        have hunion : ({n} ∪ S_hi) ∪ S_lo = Finset.range (2 * n + 1) := by
          ext k
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc,
            Finset.mem_range, S_hi, S_lo]
          constructor
          · rintro ((rfl | ⟨r, ⟨_, _⟩, rfl⟩) | ⟨r, ⟨_, _⟩, rfl⟩) <;> omega
          · intro hk
            by_cases hkn : k = n
            · exact Or.inl (Or.inl hkn)
            · by_cases hlt : n < k
              · exact Or.inl (Or.inr ⟨k - n, ⟨by omega, by omega⟩, by omega⟩)
              · exact Or.inr ⟨n - k, ⟨by omega, by omega⟩, by omega⟩
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        rw [Finset.sum_image (fun a _ c _ h ↦ by omega),
          Finset.sum_image (fun a ha c hc h ↦ by
            have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hc).2; omega)]
        have hmid : Polynomial.C ((-1 : ℝ) ^ (n + n) * (Nat.choose (2 * n) n : ℝ)) *
            Polynomial.Chebyshev.T ℝ (2 * (n : ℤ) - 2 * (n : ℤ)) =
            Polynomial.C (Nat.choose (2 * n) n : ℝ) := by
          have heven : (-1 : ℝ) ^ (n + n) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [heven, one_mul, sub_self, Polynomial.Chebyshev.T_zero, mul_one]
        have hlo_eq : ∑ r ∈ Finset.Icc 1 n,
            Polynomial.C ((-1 : ℝ) ^ (n - r + n) * (Nat.choose (2 * n) (n - r) : ℝ)) *
              Polynomial.Chebyshev.T ℝ (2 * ((n - r : ℕ) : ℤ) - 2 * (n : ℤ)) =
            ∑ r ∈ Finset.Icc 1 n,
              Polynomial.C ((-1 : ℝ) ^ r * (Nat.choose (2 * n) (n + r) : ℝ)) *
                Polynomial.Chebyshev.T ℝ (2 * (r : ℤ)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrle : r ≤ n := (Finset.mem_Icc.mp hr).2
          have hchoose : Nat.choose (2 * n) (n - r) = Nat.choose (2 * n) (n + r) := by
            rw [← Nat.choose_symm (by omega : n + r ≤ 2 * n)]; congr 1; omega
          have hsign : (-1 : ℝ) ^ (n - r + n) = (-1 : ℝ) ^ r := by
            have h1 : n - r + n + r = 2 * n := by omega
            have h2 : (-1 : ℝ) ^ (n - r + n) * (-1 : ℝ) ^ r = 1 := by
              rw [← pow_add, h1, pow_mul]; norm_num
            have h3 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc (-1 : ℝ) ^ (n - r + n)
                = (-1 : ℝ) ^ (n - r + n) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) := by rw [h3, mul_one]
              _ = ((-1 : ℝ) ^ (n - r + n) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by ring
              _ = (-1 : ℝ) ^ r := by rw [h2, one_mul]
          have hidx : 2 * ((n - r : ℕ) : ℤ) - 2 * (n : ℤ) = -(2 * (r : ℤ)) := by
            rw [Nat.cast_sub hrle]; ring
          rw [hchoose, hsign, hidx, Polynomial.Chebyshev.T_neg]
        have hhi_eq : ∑ r ∈ Finset.Icc 1 n,
            Polynomial.C ((-1 : ℝ) ^ (n + r + n) * (Nat.choose (2 * n) (n + r) : ℝ)) *
              Polynomial.Chebyshev.T ℝ (2 * ((n + r : ℕ) : ℤ) - 2 * (n : ℤ)) =
            ∑ r ∈ Finset.Icc 1 n,
              Polynomial.C ((-1 : ℝ) ^ r * (Nat.choose (2 * n) (n + r) : ℝ)) *
                Polynomial.Chebyshev.T ℝ (2 * (r : ℤ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hsign : (-1 : ℝ) ^ (n + r + n) = (-1 : ℝ) ^ r := by
            have h1 : n + r + n = 2 * n + r := by omega
            rw [h1, pow_add, pow_mul]; norm_num
          have hidx : 2 * ((n + r : ℕ) : ℤ) - 2 * (n : ℤ) = 2 * (r : ℤ) := by
            push_cast; ring
          rw [hsign, hidx]
        rw [hmid, hlo_eq, hhi_eq, mul_add, mul_add, ← map_mul, Finset.mul_sum,
          add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add]
        congr 1; congr 1; ring
      rw [hfull m, hfull (m + 1), h1X2]
      have hmul_T (d : ℤ) :
          Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.Chebyshev.T ℝ 2) *
            Polynomial.Chebyshev.T ℝ d =
          Polynomial.C (1 / 4 : ℝ) *
            (2 * Polynomial.Chebyshev.T ℝ d - Polynomial.Chebyshev.T ℝ (d + 2) -
              Polynomial.Chebyshev.T ℝ (d - 2)) := by
        have hTT := Polynomial.Chebyshev.T_mul_T ℝ d 2
        have hcomm : Polynomial.Chebyshev.T ℝ 2 * Polynomial.Chebyshev.T ℝ d =
            Polynomial.Chebyshev.T ℝ d * Polynomial.Chebyshev.T ℝ 2 := mul_comm _ _
        have hprod : 2 * (Polynomial.Chebyshev.T ℝ 2 * Polynomial.Chebyshev.T ℝ d) =
            Polynomial.Chebyshev.T ℝ (d + 2) + Polynomial.Chebyshev.T ℝ (d - 2) := by
          rw [hcomm, ← mul_assoc]; exact hTT
        have h4 : (4 : Polynomial ℝ) * (Polynomial.C (1 / 2 : ℝ) *
            (1 - Polynomial.Chebyshev.T ℝ 2) * Polynomial.Chebyshev.T ℝ d) =
            (4 : Polynomial ℝ) * (Polynomial.C (1 / 4 : ℝ) *
              (2 * Polynomial.Chebyshev.T ℝ d - Polynomial.Chebyshev.T ℝ (d + 2) -
                Polynomial.Chebyshev.T ℝ (d - 2))) := by
          have h42 : (4 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 2 := by
            change Polynomial.C 4 * Polynomial.C (1 / 2 : ℝ) = Polynomial.C 2
            rw [← map_mul]; norm_num
          have h44 : (4 : Polynomial ℝ) * Polynomial.C (1 / 4 : ℝ) = 1 := by
            change Polynomial.C 4 * Polynomial.C (1 / 4 : ℝ) = 1
            rw [← map_mul]; norm_num
          calc (4 : Polynomial ℝ) * (Polynomial.C (1 / 2 : ℝ) *
                (1 - Polynomial.Chebyshev.T ℝ 2) * Polynomial.Chebyshev.T ℝ d)
              = 2 * Polynomial.Chebyshev.T ℝ d -
                  2 * (Polynomial.Chebyshev.T ℝ 2 * Polynomial.Chebyshev.T ℝ d) := by
                rw [← mul_assoc, ← mul_assoc, h42]; ring
            _ = 2 * Polynomial.Chebyshev.T ℝ d - Polynomial.Chebyshev.T ℝ (d + 2) -
                  Polynomial.Chebyshev.T ℝ (d - 2) := by rw [hprod]; ring
            _ = (4 : Polynomial ℝ) * (Polynomial.C (1 / 4 : ℝ) *
                  (2 * Polynomial.Chebyshev.T ℝ d - Polynomial.Chebyshev.T ℝ (d + 2) -
                    Polynomial.Chebyshev.T ℝ (d - 2))) := by
                rw [← mul_assoc, h44, one_mul]
        exact mul_left_cancel₀ (by norm_num : (4 : Polynomial ℝ) ≠ 0) h4
      have hpow_step : (2 : ℝ) ^ (-(2 * m : ℤ)) * (1 / 4 : ℝ) =
          (2 : ℝ) ^ (-(2 * (m + 1) : ℤ)) := by
        rw [two_zpow_neg_two_mul m,
          show -(2 * ((m : ℤ) + 1)) = -(2 * ((m + 1 : ℕ) : ℤ)) by push_cast; ring,
          two_zpow_neg_two_mul (m + 1)]
        have h : (2 : ℝ) ^ (2 * (m + 1)) = (2 : ℝ) ^ (2 * m) * 4 := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num
        rw [h]; field_simp
      have hLHS :
          Polynomial.C ((2 : ℝ) ^ (-(2 * m : ℤ))) *
            (∑ k ∈ Finset.range (2 * m + 1),
              Polynomial.C ((-1 : ℝ) ^ (k + m) * (Nat.choose (2 * m) k : ℝ)) *
                Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (m : ℤ))) *
            (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.Chebyshev.T ℝ 2)) =
          Polynomial.C ((2 : ℝ) ^ (-(2 * (m + 1) : ℤ))) *
            ((∑ k ∈ Finset.range (2 * m + 1),
                Polynomial.C (2 * (-1 : ℝ) ^ (k + m) * (Nat.choose (2 * m) k : ℝ)) *
                  Polynomial.Chebyshev.T ℝ (2 * ((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ))) +
             (∑ k ∈ Finset.range (2 * m + 1),
                Polynomial.C ((-1 : ℝ) ^ (k + m + 1) * (Nat.choose (2 * m) k : ℝ)) *
                  Polynomial.Chebyshev.T ℝ (2 * ((k + 2 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ))) +
             (∑ k ∈ Finset.range (2 * m + 1),
                Polynomial.C ((-1 : ℝ) ^ (k + m + 1) * (Nat.choose (2 * m) k : ℝ)) *
                  Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)))) := by
        rw [← hpow_step, map_mul, mul_assoc, mul_assoc]
        congr 1
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep := hmul_T (2 * (k : ℤ) - 2 * (m : ℤ))
        have hcomm : Polynomial.C ((-1 : ℝ) ^ (k + m) * (Nat.choose (2 * m) k : ℝ)) *
            Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (m : ℤ)) *
            (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.Chebyshev.T ℝ 2)) =
            Polynomial.C ((-1 : ℝ) ^ (k + m) * (Nat.choose (2 * m) k : ℝ)) *
            (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.Chebyshev.T ℝ 2) *
              Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (m : ℤ))) := by ring
        rw [hcomm, hstep]
        have hi0 : 2 * ((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) =
            2 * (k : ℤ) - 2 * (m : ℤ) := by push_cast; ring
        have hi2 : 2 * ((k + 2 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) =
            2 * (k : ℤ) - 2 * (m : ℤ) + 2 := by push_cast; ring
        have him : 2 * (k : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) =
            2 * (k : ℤ) - 2 * (m : ℤ) - 2 := by push_cast; ring
        rw [hi0, hi2, him]
        have hsign : (-1 : ℝ) ^ (k + m + 1) = -((-1 : ℝ) ^ (k + m)) := by rw [pow_succ]; ring
        simp only [hsign, map_mul, map_neg, map_ofNat]
        ring
      rw [hLHS]
      congr 1
      let Tterm (k : ℕ) : Polynomial ℝ :=
        Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * ((m + 1 : ℕ) : ℤ))
      have hS1 : ∑ k ∈ Finset.range (2 * m + 1),
          Polynomial.C (2 * (-1 : ℝ) ^ (k + m) * (Nat.choose (2 * m) k : ℝ)) * Tterm (k + 1) =
          ∑ k ∈ Finset.range (2 * (m + 1) + 1),
            Polynomial.C ((-1 : ℝ) ^ (k + (m + 1)) *
              (if 1 ≤ k ∧ k ≤ 2 * m + 1 then 2 * (Nat.choose (2 * m) (k - 1) : ℝ) else 0)) *
              Tterm k := by
        have h2m : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        conv_rhs => rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ']
        have hzero0 : ¬ (1 ≤ 0 ∧ 0 ≤ 2 * m + 1) := by omega
        have hzeroLast : ¬ (1 ≤ 2 * m + 1 + 1 ∧ 2 * m + 1 + 1 ≤ 2 * m + 1) := by omega
        simp only [hzero0, hzeroLast, ↓reduceIte, mul_zero, map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < 2 * m + 1 := Finset.mem_range.mp hk
        have hcond : 1 ≤ k + 1 ∧ k + 1 ≤ 2 * m + 1 := by omega
        have hsign : (-1 : ℝ) ^ (k + 1 + (m + 1)) = (-1 : ℝ) ^ (k + m) := by
          have : k + 1 + (m + 1) = k + m + 2 := by omega
          rw [this, pow_add]; norm_num
        simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, hsign]
        congr 1; congr 1; ring
      have hS2 : ∑ k ∈ Finset.range (2 * m + 1),
          Polynomial.C ((-1 : ℝ) ^ (k + m + 1) * (Nat.choose (2 * m) k : ℝ)) * Tterm (k + 2) =
          ∑ k ∈ Finset.range (2 * (m + 1) + 1),
            Polynomial.C ((-1 : ℝ) ^ (k + (m + 1)) *
              (if 2 ≤ k then (Nat.choose (2 * m) (k - 2) : ℝ) else 0)) * Tterm k := by
        have h2m : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        conv_rhs => rw [h2m, Finset.sum_range_succ', Finset.sum_range_succ']
        have h0 : ¬ (2 ≤ 0) := by omega
        have h1 : ¬ (2 ≤ 1) := by omega
        simp only [h0, h1, ↓reduceIte, mul_zero, map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h2 : 2 ≤ k + 1 + 1 := by omega
        have hsub : k + 1 + 1 - 2 = k := by omega
        have hsign : (-1 : ℝ) ^ (k + 1 + 1 + (m + 1)) = (-1 : ℝ) ^ (k + m + 1) := by
          have : k + 1 + 1 + (m + 1) = k + m + 1 + 2 := by omega
          rw [this, pow_add]; norm_num
        simp only [h2, ↓reduceIte, hsub, hsign]
      have hS3 : ∑ k ∈ Finset.range (2 * m + 1),
          Polynomial.C ((-1 : ℝ) ^ (k + m + 1) * (Nat.choose (2 * m) k : ℝ)) * Tterm k =
          ∑ k ∈ Finset.range (2 * (m + 1) + 1),
            Polynomial.C ((-1 : ℝ) ^ (k + (m + 1)) *
              (if k ≤ 2 * m then (Nat.choose (2 * m) k : ℝ) else 0)) * Tterm k := by
        have h2m : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        conv_rhs => rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ]
        have hlast1 : ¬ (2 * m + 1 ≤ 2 * m) := by omega
        have hlast2 : ¬ (2 * m + 1 + 1 ≤ 2 * m) := by omega
        simp only [hlast1, hlast2, ↓reduceIte, mul_zero, map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hkle, ↓reduceIte]
        congr 1
      change _ = ∑ k ∈ Finset.range (2 * (m + 1) + 1),
          Polynomial.C ((-1 : ℝ) ^ (k + (m + 1)) * (Nat.choose (2 * (m + 1)) k : ℝ)) * Tterm k
      rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← add_mul, ← add_mul, ← map_add, ← map_add]
      congr 1; congr 1
      have hpascal : (if 1 ≤ k ∧ k ≤ 2 * m + 1 then 2 * (Nat.choose (2 * m) (k - 1) : ℝ) else 0) +
          (if 2 ≤ k then (Nat.choose (2 * m) (k - 2) : ℝ) else 0) +
          (if k ≤ 2 * m then (Nat.choose (2 * m) k : ℝ) else 0) =
          (Nat.choose (2 * (m + 1)) k : ℝ) := by
        have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2m2]
        match k with
        | 0 => simp
        | 1 =>
          simp only [le_refl, true_and, show 1 ≤ 2 * m + 1 by omega, ↓reduceIte,
            Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
            show ¬ (2 ≤ 1) by omega, add_zero]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · simp [show 1 ≤ 2 * m by omega, Nat.choose_one_right]; ring
        | k' + 2 =>
          have h1 : 1 ≤ k' + 2 := by omega
          have h2 : 2 ≤ k' + 2 := by omega
          have hchoose : Nat.choose (2 * m + 1 + 1) (k' + 2) =
              Nat.choose (2 * m) (k' + 2) + 2 * Nat.choose (2 * m) (k' + 1) +
                Nat.choose (2 * m) k' := by
            rw [Nat.choose_succ_succ (2 * m + 1) (k' + 1),
              Nat.choose_succ_succ (2 * m) (k' + 1),
              Nat.choose_succ_succ (2 * m) k']
            ring
          rw [hchoose]
          have hc2 : (k' + 2 - 2) = k' := by omega
          by_cases hkA : k' + 2 ≤ 2 * m
          · have hkB : k' + 2 ≤ 2 * m + 1 := by omega
            simp only [h1, hkB, and_self, ↓reduceIte, h2, hkA, hc2]
            push_cast; ring
          · by_cases hkB : k' + 2 ≤ 2 * m + 1
            · have hzero : Nat.choose (2 * m) (k' + 2) = 0 :=
                Nat.choose_eq_zero_of_lt (by omega)
              simp only [h1, hkB, and_self, ↓reduceIte, h2, hkA, hc2, hzero]
              push_cast; ring
            · have hzero1 : Nat.choose (2 * m) (k' + 2) = 0 :=
                Nat.choose_eq_zero_of_lt (by omega)
              have hzero2 : Nat.choose (2 * m) (k' + 1) = 0 :=
                Nat.choose_eq_zero_of_lt (by omega)
              simp only [h1, hkB, and_false, ↓reduceIte, h2, hkA, hc2, hzero1, hzero2]
              push_cast; ring
      linear_combination (-1 : ℝ) ^ (k + (m + 1)) * hpascal
  -- Telescope `X * cksTruncPoly b b` via `2 X T_{2j+1} = T_{2j+2} + T_{2j}`.
  rw [hcos_exp b]
  unfold cksTruncPoly
  rw [Finset.mul_sum]
  have hstep (j : ℕ) :
      Polynomial.X * (Polynomial.C (4 * (-1 : ℝ) ^ j * cksCoeff b j) *
        Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)) =
      Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
        Polynomial.Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ)) +
      Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
        Polynomial.Chebyshev.T ℝ (2 * (j : ℤ)) := by
    have hTT := Polynomial.Chebyshev.T_mul_T ℝ (2 * (j : ℤ) + 1) 1
    rw [Polynomial.Chebyshev.T_one] at hTT
    have h1 : (2 * (j : ℤ) + 1) + 1 = 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (2 * (j : ℤ) + 1) - 1 = 2 * (j : ℤ) := by ring
    rw [h1, h2] at hTT
    have hXT : 2 * (Polynomial.X * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)) =
        Polynomial.Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ)) +
          Polynomial.Chebyshev.T ℝ (2 * (j : ℤ)) := by
      have : 2 * (Polynomial.X * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)) =
          2 * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1) * Polynomial.X := by ring
      rw [this]; exact hTT
    have hC : Polynomial.C (4 * (-1 : ℝ) ^ j * cksCoeff b j) =
        Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) * 2 := by
      change _ = _ * Polynomial.C 2
      rw [← map_mul]; congr 1; ring
    calc Polynomial.X * (Polynomial.C (4 * (-1 : ℝ) ^ j * cksCoeff b j) *
            Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1))
        = Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
            (2 * (Polynomial.X * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1))) := by
          rw [hC]; ring
      _ = Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
            (Polynomial.Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ)) +
              Polynomial.Chebyshev.T ℝ (2 * (j : ℤ))) := by rw [hXT]
      _ = _ := by rw [mul_add]
  have hsum_rew : ∑ j ∈ Finset.range b,
      Polynomial.X * (Polynomial.C (4 * (-1 : ℝ) ^ j * cksCoeff b j) *
        Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)) =
      (∑ j ∈ Finset.range b,
        Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
          Polynomial.Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ))) +
      (∑ j ∈ Finset.range b,
        Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
          Polynomial.Chebyshev.T ℝ (2 * (j : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hstep j
  rw [hsum_rew]
  by_cases hb0 : b = 0
  · subst hb0; simp
  have h2nd : ∑ j ∈ Finset.range b,
      Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ)) =
      Polynomial.C (2 * cksCoeff b 0) +
        ∑ r ∈ Finset.Icc 1 b,
          Polynomial.C (2 * (-1 : ℝ) ^ r * cksCoeff b r) *
            Polynomial.Chebyshev.T ℝ (2 * (r : ℤ)) := by
    have hcb : cksCoeff b b = 0 := by simp [cksCoeff]
    have hrange : Finset.range b = Finset.range ((b - 1) + 1) := by congr 1; omega
    have hsplit0 : ∑ j ∈ Finset.range b,
        Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ)) =
        Polynomial.C (2 * cksCoeff b 0) +
          ∑ j ∈ Finset.range (b - 1),
            Polynomial.C (2 * (-1 : ℝ) ^ (j + 1) * cksCoeff b (j + 1)) *
              Polynomial.Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ)) := by
      rw [hrange, Finset.sum_range_succ', add_comm]
      simp [Polynomial.Chebyshev.T_zero]
    rw [hsplit0]
    congr 1
    have hIcc : Finset.Icc 1 b = (Finset.range b).image (· + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨j, hj, hr⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega), hrange, Finset.sum_range_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb0), hcb]
    simp
  have h1st : ∑ j ∈ Finset.range b,
      Polynomial.C (2 * (-1 : ℝ) ^ j * cksCoeff b j) *
        Polynomial.Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ)) =
      ∑ r ∈ Finset.Icc 1 b,
        Polynomial.C (2 * (-1 : ℝ) ^ (r - 1) * cksCoeff b (r - 1)) *
          Polynomial.Chebyshev.T ℝ (2 * (r : ℤ)) := by
    have hIcc : Finset.Icc 1 b = (Finset.range b).image (· + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨j, hj, hr⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hc0 : 2 * cksCoeff b 0 = 1 - (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) b : ℝ) := by
    unfold cksCoeff
    have htot := Nat.sum_range_choose (2 * b)
    have hsym : 2 * ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) + Nat.choose (2 * b) b =
        2 ^ (2 * b) := by
      let S_hi := (Finset.Icc 1 b).image (fun i ↦ b + i)
      let S_lo := (Finset.Icc 1 b).image (fun i ↦ b - i)
      have h1 : ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) =
          ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Nat.choose_symm (by have := (Finset.mem_Icc.mp hi).2; omega : b + i ≤ 2 * b)]
        congr 1; omega
      have hdisj1 : Disjoint ({b} : Finset ℕ) S_hi := by
        rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_image, Finset.mem_Icc, S_hi]
        rintro ⟨i, ⟨hi1, _⟩, heq⟩; omega
      have hdisj2 : Disjoint ({b} ∪ S_hi) S_lo := by
        rw [Finset.disjoint_left]
        intro x hx hlo
        obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hlo
        have := (Finset.mem_Icc.mp hi2).1
        have := (Finset.mem_Icc.mp hi2).2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc,
          S_hi] at hx
        rcases hx with heq | ⟨i1, ⟨_, _⟩, heq⟩ <;> omega
      have hunion : ({b} ∪ S_hi) ∪ S_lo = Finset.range (2 * b + 1) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc,
          Finset.mem_range, S_hi, S_lo]
        constructor
        · rintro ((rfl | ⟨i, ⟨_, _⟩, rfl⟩) | ⟨i, ⟨_, _⟩, rfl⟩) <;> omega
        · intro hk
          by_cases hkb : k = b
          · exact Or.inl (Or.inl hkb)
          · by_cases hlt : b < k
            · exact Or.inl (Or.inr ⟨k - b, ⟨by omega, by omega⟩, by omega⟩)
            · exact Or.inr ⟨b - k, ⟨by omega, by omega⟩, by omega⟩
      have hsum := congrArg (fun s ↦ ∑ k ∈ s, Nat.choose (2 * b) k) hunion
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
        Finset.sum_image (fun _ _ _ _ h ↦ by omega),
        Finset.sum_image (fun a ha c hc h ↦ by
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hc).2; omega),
        ← h1, htot] at hsum
      omega
    have hcast : 2 * ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ) +
        (Nat.choose (2 * b) b : ℝ) = (2 : ℝ) ^ (2 * b) := by exact_mod_cast hsym
    have h2ne : (2 : ℝ) ^ (2 * b) ≠ 0 := by positivity
    rw [two_zpow_neg_two_mul]
    field_simp [h2ne]
    linarith
  have hcdiff (r : ℕ) (hr : r ∈ Finset.Icc 1 b) :
      cksCoeff b (r - 1) - cksCoeff b r =
        (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) (b + r) : ℝ) := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrb : r ≤ b := (Finset.mem_Icc.mp hr).2
    unfold cksCoeff
    rw [← mul_sub, Nat.sub_add_cancel hr1]
    congr 1
    have hIcc_split : Finset.Icc r b = insert r (Finset.Icc (r + 1) b) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : r ∉ Finset.Icc (r + 1) b := by simp
    rw [hIcc_split, Finset.sum_insert hnotmem, add_sub_cancel_right]
  rw [h1st, h2nd, hc0, add_left_comm, ← Finset.sum_add_distrib]
  have hsum_neg : ∑ r ∈ Finset.Icc 1 b,
      (Polynomial.C (2 * (-1 : ℝ) ^ (r - 1) * cksCoeff b (r - 1)) *
          Polynomial.Chebyshev.T ℝ (2 * (r : ℤ)) +
        Polynomial.C (2 * (-1 : ℝ) ^ r * cksCoeff b r) *
          Polynomial.Chebyshev.T ℝ (2 * (r : ℤ))) =
      -(∑ r ∈ Finset.Icc 1 b,
        Polynomial.C (2 * (-1 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * b : ℤ)) *
          (Nat.choose (2 * b) (b + r) : ℝ)) * Polynomial.Chebyshev.T ℝ (2 * (r : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hsign : (-1 : ℝ) ^ (r - 1) = -((-1 : ℝ) ^ r) := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    rw [← add_mul, ← map_add, ← neg_mul, ← map_neg]
    congr 1; congr 1
    have hd := hcdiff r hr
    rw [hsign]
    linear_combination -2 * (-1 : ℝ) ^ r * hd
  rw [hsum_neg, map_sub, map_one]
  ring

/-- **Uniform approximation of `1/x` on `[-1, -γ] ∪ [γ, 1]` by the truncated CKS Chebyshev
polynomial `cksTruncPoly b j₀`** of degree `≤ 2 j₀ - 1 = O((1 / γ) log(1 / (γ ε)))`. -/
theorem cksTruncPoly_approx_inv {γ ε : ℝ} (hγ0 : 0 < γ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let b : ℕ := max 1 ⌈(1 / γ ^ 2) * Real.log (2 / (γ * ε))⌉₊
    let j₀ : ℕ := min b ⌈√((b : ℝ) * Real.log (8 * (b : ℝ) / ε))⌉₊
    ∀ x : ℝ, γ ≤ |x| → |x| ≤ 1 → |(cksTruncPoly b j₀).eval x - x⁻¹| ≤ ε := by
  intro b j₀ x hx_lo hx_hi
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx_lo; linarith
  have hb1 : 1 ≤ b := le_max_left 1 _
  have hb1_real : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hfull_err : |(cksTruncPoly b b).eval x - x⁻¹| ≤ ε / 2 := by
    have hid := congrArg (Polynomial.eval x) (cksFullPoly_mul_X b)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow] at hid
    have hdiff : (cksTruncPoly b b).eval x - x⁻¹ = -((1 - x ^ 2) ^ b / x) := by
      field_simp [hx_ne]
      linarith
    rw [hdiff, abs_neg, abs_div]
    have h1x2_nn : 0 ≤ 1 - x ^ 2 := by
      have : x ^ 2 ≤ 1 := by rw [← sq_abs x]; nlinarith
      linarith
    have h1x2_le : 1 - x ^ 2 ≤ Real.exp (-(γ ^ 2)) := by
      have hsq : γ ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hγ0.le hx_lo 2
      have hexp := Real.add_one_le_exp (-(γ ^ 2))
      linarith
    have hpow_le : (1 - x ^ 2) ^ b ≤ Real.exp (-(b : ℝ) * γ ^ 2) := by
      calc (1 - x ^ 2) ^ b ≤ Real.exp (-(γ ^ 2)) ^ b := pow_le_pow_left₀ h1x2_nn h1x2_le b
        _ = Real.exp ((b : ℝ) * -(γ ^ 2)) := (Real.exp_nat_mul _ b).symm
        _ = Real.exp (-(b : ℝ) * γ ^ 2) := by ring_nf
    have hb_ge : (1 / γ ^ 2) * Real.log (2 / (γ * ε)) ≤ (b : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hexp_le : Real.exp (-(b : ℝ) * γ ^ 2) ≤ γ * ε / 2 := by
      have hmul : Real.log (2 / (γ * ε)) ≤ (b : ℝ) * γ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hb_ge (sq_nonneg γ)
        have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0.ne'
        have hr : (1 / γ ^ 2) * Real.log (2 / (γ * ε)) * γ ^ 2 = Real.log (2 / (γ * ε)) := by
          field_simp [hγ2]
        linarith
      have hlog : -(b : ℝ) * γ ^ 2 ≤ Real.log (γ * ε / 2) := by
        have hinv : Real.log (γ * ε / 2) = -Real.log (2 / (γ * ε)) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv]; linarith
      calc Real.exp (-(b : ℝ) * γ ^ 2) ≤ Real.exp (Real.log (γ * ε / 2)) :=
            Real.exp_le_exp.mpr hlog
        _ = γ * ε / 2 := Real.exp_log (by positivity)
    rw [abs_of_nonneg (pow_nonneg h1x2_nn b)]
    calc (1 - x ^ 2) ^ b / |x|
        ≤ (γ * ε / 2) / γ := div_le_div₀ (by positivity) (hpow_le.trans hexp_le) hγ0 hx_lo
      _ = ε / 2 := by field_simp [hγ0.ne']
  have htail_err : |(cksTruncPoly b j₀).eval x - (cksTruncPoly b b).eval x| ≤ ε / 2 := by
    have hj₀_le : j₀ ≤ b := min_le_left _ _
    have hT_le (k : ℤ) : |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 := by
      have hcos : x = Real.cos (Real.arccos x) :=
        (Real.cos_arccos (neg_le_of_abs_le hx_hi) (le_of_abs_le hx_hi)).symm
      rw [hcos, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    have hdiff_eval : (cksTruncPoly b b).eval x - (cksTruncPoly b j₀).eval x =
        ∑ j ∈ Finset.Ico j₀ b,
          4 * (-1 : ℝ) ^ j * cksCoeff b j * (Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)).eval x := by
      unfold cksTruncPoly
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      have hsplit : Finset.range b = Finset.range j₀ ∪ Finset.Ico j₀ b := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range j₀) (Finset.Ico j₀ b) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [abs_sub_comm, hdiff_eval]
    by_cases hjb : j₀ = b
    · rw [hjb, Finset.Ico_self, Finset.sum_empty, abs_zero]; positivity
    · have hj₀_eq : j₀ = ⌈√((b : ℝ) * Real.log (8 * (b : ℝ) / ε))⌉₊ := by
        dsimp only [j₀] at hjb ⊢
        exact min_eq_right (le_of_not_ge fun h ↦ hjb (min_eq_left h))
      have hj₀_sq : (b : ℝ) * Real.log (8 * (b : ℝ) / ε) ≤ (j₀ : ℝ) ^ 2 := by
        have harg_nn : 0 ≤ (b : ℝ) * Real.log (8 * (b : ℝ) / ε) := by
          have h8 : (1 : ℝ) ≤ 8 * (b : ℝ) / ε := by
            rw [le_div_iff₀ hε0]; linarith
          exact mul_nonneg hb_pos.le (Real.log_nonneg h8)
        have hle : √((b : ℝ) * Real.log (8 * (b : ℝ) / ε)) ≤ (j₀ : ℝ) := by
          rw [hj₀_eq]; exact Nat.le_ceil _
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        rwa [Real.sq_sqrt harg_nn] at hsq
      have hterm_le (j : ℕ) (hj : j ∈ Finset.Ico j₀ b) :
          |4 * (-1 : ℝ) ^ j * cksCoeff b j *
            (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x| ≤ ε / (2 * (b : ℝ)) := by
        have hj_ge : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        have h1 : |4 * (-1 : ℝ) ^ j * cksCoeff b j *
            (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x| ≤ 4 * cksCoeff b j := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg (cksCoeff_nonneg b j)]
          have hT := hT_le (2 * (j : ℤ) + 1)
          have hnn : 0 ≤ 4 * cksCoeff b j := by linarith [cksCoeff_nonneg b j]
          nlinarith
        have h2 : cksCoeff b j ≤ Real.exp (-((j : ℝ) ^ 2 / (b : ℝ))) := cksCoeff_le_exp hb1 j
        have h3 : Real.exp (-((j : ℝ) ^ 2 / (b : ℝ))) ≤ ε / (8 * (b : ℝ)) := by
          have hjsq : (j₀ : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg j₀) hj_ge 2
          have hdiv : Real.log (8 * (b : ℝ) / ε) ≤ (j : ℝ) ^ 2 / (b : ℝ) := by
            rw [le_div_iff₀ hb_pos]; linarith
          have hlog : -((j : ℝ) ^ 2 / (b : ℝ)) ≤ Real.log (ε / (8 * (b : ℝ))) := by
            have hinv : Real.log (ε / (8 * (b : ℝ))) = -Real.log (8 * (b : ℝ) / ε) := by
              rw [← Real.log_inv, inv_div]
            rw [hinv]; linarith
          calc Real.exp (-((j : ℝ) ^ 2 / (b : ℝ)))
              ≤ Real.exp (Real.log (ε / (8 * (b : ℝ)))) := Real.exp_le_exp.mpr hlog
            _ = ε / (8 * (b : ℝ)) := Real.exp_log (by positivity)
        have h4 : 4 * (ε / (8 * (b : ℝ))) = ε / (2 * (b : ℝ)) := by field_simp [hb_pos.ne']; ring
        linarith
      calc |∑ j ∈ Finset.Ico j₀ b,
              4 * (-1 : ℝ) ^ j * cksCoeff b j *
                (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x|
          ≤ ∑ j ∈ Finset.Ico j₀ b,
              |4 * (-1 : ℝ) ^ j * cksCoeff b j *
                (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Ico j₀ b, (ε / (2 * (b : ℝ))) := Finset.sum_le_sum hterm_le
        _ = ((b - j₀ : ℕ) : ℝ) * (ε / (2 * (b : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (b : ℝ) * (ε / (2 * (b : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Nat.sub_le b j₀
        _ = ε / 2 := by field_simp [hb_pos.ne']
  have htri := abs_add_le ((cksTruncPoly b j₀).eval x - (cksTruncPoly b b).eval x)
    ((cksTruncPoly b b).eval x - x⁻¹)
  have heq : ((cksTruncPoly b j₀).eval x - (cksTruncPoly b b).eval x) +
      ((cksTruncPoly b b).eval x - x⁻¹) = (cksTruncPoly b j₀).eval x - x⁻¹ := by ring
  rw [heq] at htri
  linarith

/-! ### Part 2: Constructive Matrix-Inversion Block-Encoding (Lemma 3, Bullet 3) -/

/-- Helper: a unitary matrix `Q ∈ U(ι)` preserves the Euclidean norm on `EuclideanSpace ℂ ι`. -/
private theorem norm_toEuclideanLin_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Qᴴ * Q = 1) (v : EuclideanSpace ℂ ι) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hC : ((∑ i : ι, ‖(Q.toEuclideanLin v).ofLp i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j : ι, ‖v.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
      have hterm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
      simp only [Complex.ofReal_sum, hterm, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct]
      calc ∑ i : ι, star (∑ k : ι, Q i k * v.ofLp k) * (∑ l : ι, Q i l * v.ofLp l)
          = ∑ k : ι, ∑ l : ι, (∑ i : ι, star (Q i k) * Q i l) * (star (v.ofLp k) * v.ofLp l) := by
            have h1 :
                ∑ i : ι, star (∑ k : ι, Q i k * v.ofLp k) * (∑ l : ι, Q i l * v.ofLp l) =
                ∑ i : ι, ∑ k : ι, ∑ l : ι,
                  (star (Q i k) * Q i l) * (star (v.ofLp k) * v.ofLp l) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [star_mul']; ring
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ k : ι, ∑ l : ι, (if k = l then (1 : ℂ) else 0) *
              (star (v.ofLp k) * v.ofLp l) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            congr 1
            have hkl := congrFun (congrFun hQ k) l
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hkl
        _ = ∑ k : ι, star (v.ofLp k) * v.ofLp k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hlk; simp [hlk.symm]
            · intro h; exact absurd (Finset.mem_univ k) h
    exact Complex.ofReal_injective hC
  nlinarith [norm_nonneg (Q.toEuclideanLin v), norm_nonneg v]

/-- **Lemma 3, bullet 3 (`lem: block1`, `main.tex:686`) — Constructive Matrix-Inversion
Block-Encoding via Qubitization + Chebyshev Polynomial + LCU**:
given any real symmetric nonsingular matrix `B : Matrix (Fin p → Bool) (Fin p → Bool) ℝ` with
real eigenvalues `λ_i = (Matrix.isHermitian_iff_isSymm.mpr hBsymm).eigenvalues i` satisfying
`0 < lmin ≤ |λ_i|` (automatically `|λ_i| ≤ ‖B‖_F` since `∑ λ_i² = ‖B‖_F²`) and target precision
`0 < ε`, letting `α = ‖B‖_F`, `γ = lmin / α ∈ (0, 1]`, `ε' = min 1 (ε * α)`,
`b = max 1 ⌈(1 / γ²) log(2 / (γ ε'))⌉₊`, `j₀ = min b ⌈√(b log(8 b / ε'))⌉₊`, we constructively
build a unitary `U_inv` (making at most `2 j₀ + 1 = O((‖B‖_F / lmin) log((‖B‖_F / lmin) / ε'))`
calls to `qramBlockEncoding B`) that is a `(β_inv, anc, ε)`-block-encoding of `B⁻¹` with
`0 < β_inv ≤ 2 (j₀ + 1) / ‖B‖_F`. -/
theorem lemma_block1_part3_blockEncoding_inv {p : ℕ}
    (B : Matrix (Fin p → Bool) (Fin p → Bool) ℝ)
    (hBsymm : B.IsSymm)
    {lmin ε : ℝ} (hlmin : 0 < lmin) (hε0 : 0 < ε)
    (heig : ∀ i, lmin ≤ |(Matrix.isHermitian_iff_isSymm.mpr hBsymm).eigenvalues i|) :
    let α : ℝ := frobeniusNorm B
    let γ : ℝ := lmin / α
    let ε' : ℝ := min 1 (ε * α)
    let b : ℕ := max 1 ⌈(1 / γ ^ 2) * Real.log (2 / (γ * ε'))⌉₊
    let j₀ : ℕ := min b ⌈√((b : ℝ) * Real.log (8 * (b : ℝ) / ε'))⌉₊
    ∃ (β_inv : ℝ)
      (U_inv : Matrix.unitaryGroup
        ((Fin (j₀ + 1) × (Bool × (Fin p → Bool))) × (Fin p → Bool)) ℂ),
      0 < β_inv ∧ β_inv ≤ 2 * ((j₀ + 1 : ℕ) : ℝ) / α ∧
      IsBlockEncoding (0, (false, fun _ ↦ false)) U_inv β_inv ε
        ((B.map Complex.ofReal)⁻¹) := by
  intro α γ ε' b j₀
  have hBHerm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hBsymm
  set lam : (Fin p → Bool) → ℝ := hBHerm.eigenvalues
  set Q : Matrix (Fin p → Bool) (Fin p → Bool) ℝ := hBHerm.eigenvectorUnitary.1
  have hQQ' : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hBHerm.eigenvectorUnitary.2
  have hQ'Q : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hBHerm.eigenvectorUnitary.2
  have hB_spec : B = Q * Matrix.diagonal lam * Qᵀ := by
    have h := hBHerm.spectral_theorem
    simpa [Q, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id] using h
  -- Frobenius norm identity `α² = ∑_i lam_i²`.
  have hFsq_eq_eig : α ^ 2 = ∑ i : Fin p → Bool, (lam i) ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusSq_eq]
    have htr1 : (Bᵀ * B).trace = ∑ i, ∑ j, (B i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have htr2 : (Bᵀ * B).trace = ∑ i, (lam i) ^ 2 := by
      have hBB : Bᵀ * B = Q * (Matrix.diagonal lam * Matrix.diagonal lam) * Qᵀ := by
        rw [hBsymm.eq]
        calc B * B = (Q * Matrix.diagonal lam * Qᵀ) * (Q * Matrix.diagonal lam * Qᵀ) := by
                rw [hB_spec]
          _ = Q * Matrix.diagonal lam * (Qᵀ * Q) * Matrix.diagonal lam * Qᵀ := by
                simp only [Matrix.mul_assoc]
          _ = Q * (Matrix.diagonal lam * Matrix.diagonal lam) * Qᵀ := by
                rw [hQ'Q, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hBB, Matrix.trace_mul_cycle, hQ'Q, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag, sq]
    exact htr1.symm.trans htr2
  have heig_le_α (i : Fin p → Bool) : |lam i| ≤ α := by
    have hsq : |lam i| ^ 2 ≤ α ^ 2 := by
      rw [sq_abs, hFsq_eq_eig]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [abs_nonneg (lam i), frobeniusNorm_nonneg B]
  have hα_ge : lmin ≤ α := (heig (fun _ ↦ false)).trans (heig_le_α (fun _ ↦ false))
  have hα_pos : 0 < α := hlmin.trans_le hα_ge
  have hγ_pos : 0 < γ := div_pos hlmin hα_pos
  have hε'_pos : 0 < ε' := lt_min zero_lt_one (mul_pos hε0 hα_pos)
  have hε'_le1 : ε' ≤ 1 := min_le_left _ _
  have hε'_le : ε' ≤ ε * α := min_le_right _ _
  -- Lift `B = Q * diag(lam) * Qᵀ` to `ℂ`: `BC = QC * diag(lam) * QCᴴ`.
  set BC : Matrix (Fin p → Bool) (Fin p → Bool) ℂ := B.map Complex.ofReal
  set QC : Matrix (Fin p → Bool) (Fin p → Bool) ℂ := Q.map Complex.ofReal
  have hof : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
  have hQC_conj : QCᴴ = Qᵀ.map Complex.ofReal := by
    ext i j; simp [QC, Matrix.conjTranspose_apply]
  have hQCQC' : QC * QCᴴ = 1 := by
    rw [hQC_conj]
    have h := congrArg (Matrix.map · Complex.ofRealHom) hQQ'
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hof] at h
    exact h
  have hQC'QC : QCᴴ * QC = 1 := by
    rw [hQC_conj]
    have h := congrArg (Matrix.map · Complex.ofRealHom) hQ'Q
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hof] at h
    exact h
  have hBC_spec : BC = QC * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * QCᴴ := by
    rw [hQC_conj]
    have h := congrArg (Matrix.map · Complex.ofRealHom) hB_spec
    rw [Matrix.map_mul, Matrix.map_mul, hof] at h
    have hdiag : (Matrix.diagonal lam).map Complex.ofReal =
        Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
      ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [hdiag] at h
    exact h
  have hBCHerm : BC.IsHermitian := by
    ext i j
    simp only [BC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hBsymm.eq i) j)
  -- Construct `U_B = qramBlockEncoding B` and its walk operator `W`.
  let U_B := qramBlockEncoding B
  have hUB_block : blockExtract (fun _ ↦ false) U_B.1 = (α : ℂ)⁻¹ • BC := by
    ext i j
    have hbe := (isBlockEncoding_iff _ _ _ _ _).mp (lemma_block1_part1_qramBlockEncoding B hα_pos)
    have h0 : (BC - (α : ℂ) • blockExtract (fun _ ↦ false) U_B.1).toEuclideanLin
        (EuclideanSpace.single j 1) = 0 := by
      have hle := hbe.2 (EuclideanSpace.single j 1)
      rw [zero_mul] at hle
      exact norm_le_zero_iff.mp hle
    have hij := congrArg (fun v : EuclideanSpace ℂ (Fin p → Bool) ↦ v.ofLp i) h0
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      WithLp.ofLp_zero, Pi.zero_apply] at hij
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1 : (α : ℂ) * blockExtract (fun _ ↦ false) U_B.1 i j = BC i j :=
      (sub_eq_zero.mp hij).symm
    exact (eq_inv_mul_iff_mul_eq₀ hαC).mpr h1
  have hH_herm : (blockExtract (fun _ ↦ false) U_B.1).IsHermitian := by
    rw [hUB_block, Matrix.IsHermitian, Matrix.conjTranspose_smul, hBCHerm.eq]
    simp [Complex.conj_ofReal]
  let W := qubitizationWalk (fun _ ↦ false) U_B
  have hj₀_pos : 1 ≤ j₀ := by
    dsimp only [j₀]
    refine le_min (le_max_left 1 _) ?_
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ b)
    have hlog_ge : (1 : ℝ) ≤ Real.log (8 * (b : ℝ) / ε') := by
      have h8 : Real.exp 1 ≤ 8 * (b : ℝ) / ε' := by
        have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        rw [le_div_iff₀ hε'_pos]; nlinarith
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h8
    have hsqrt_pos : 0 < √((b : ℝ) * Real.log (8 * (b : ℝ) / ε')) :=
      Real.sqrt_pos.mpr (by nlinarith)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hsqrt_pos).ne'
  have hc0_pos : 0 < cksCoeff b 0 := by
    unfold cksCoeff
    have hb1 : 1 ≤ b := le_max_left 1 _
    refine mul_pos (by positivity) ?_
    have hmem : b ∈ Finset.Icc (0 + 1) b := Finset.mem_Icc.mpr ⟨hb1, le_rfl⟩
    have hterm : (0 : ℝ) < (Nat.choose (2 * b) (b + b) : ℝ) := by
      rw [← two_mul, Nat.choose_self]; norm_num
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i ↦ (Nat.choose (2 * b) (b + i) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hmem)
  let w : Fin (j₀ + 1) → ℝ := fun j ↦
    if j.1 < j₀ then 4 * (-1 : ℝ) ^ j.1 * cksCoeff b j.1 else 0
  have hβ_pos : 0 < ∑ j : Fin (j₀ + 1), |w j| := by
    have h0 : 0 < |w 0| := by
      simp only [w, Fin.val_zero, show 0 < j₀ by omega, ↓reduceIte, pow_zero, mul_one,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hc0_pos]
      linarith
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun j : Fin (j₀ + 1) ↦ |w j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (0 : Fin (j₀ + 1))))
  set βP : ℝ := ∑ j : Fin (j₀ + 1), |w j|
  have hβP_le : βP ≤ 2 * ((j₀ + 1 : ℕ) : ℝ) := by
    calc βP ≤ ∑ _j : Fin (j₀ + 1), (2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [w]
          split_ifs
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_neg,
              abs_one, one_pow, mul_one, abs_of_nonneg (cksCoeff_nonneg b j.1)]
            linarith [cksCoeff_le_half b j.1]
          · norm_num
      _ = 2 * ((j₀ + 1 : ℕ) : ℝ) := by simp [mul_comm]
  let V : Fin (j₀ + 1) → Matrix.unitaryGroup ((Bool × (Fin p → Bool)) × (Fin p → Bool)) ℂ :=
    fun j ↦ W ^ (2 * j.1 + 1)
  let U_lcu := lcuBlockEncoding w V
  let assocE : (Fin (j₀ + 1) × (Bool × (Fin p → Bool))) × (Fin p → Bool) ≃
      Fin (j₀ + 1) × ((Bool × (Fin p → Bool)) × (Fin p → Bool)) :=
    Equiv.prodAssoc _ _ _
  let U_inv : Matrix.unitaryGroup
      ((Fin (j₀ + 1) × (Bool × (Fin p → Bool))) × (Fin p → Bool)) ℂ := by
    refine ⟨Matrix.of fun x y ↦ U_lcu.1 (assocE x) (assocE y), ?_⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv assocE _ (fun z ↦ U_lcu.1 (assocE x) z * star (U_lcu.1 (assocE y) z))
      (fun _ ↦ rfl)]
    have hu := Matrix.mem_unitaryGroup_iff.mp U_lcu.2
    have hxy := congrFun (congrFun hu (assocE x)) (assocE y)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, assocE.injective.eq_iff] using hxy
  refine ⟨βP / α, U_inv, div_pos hβ_pos hα_pos, div_le_div_of_nonneg_right hβP_le hα_pos.le, ?_⟩
  rw [isBlockEncoding_iff]
  refine ⟨div_pos hβ_pos hα_pos, fun v ↦ ?_⟩
  have hblock_poly :
      ((βP / α : ℝ) : ℂ) • blockExtract (0, (false, fun _ ↦ false)) U_inv.1 =
        (α : ℂ)⁻¹ •
          ((cksTruncPoly b j₀).map Complex.ofRealHom).aeval ((α : ℂ)⁻¹ • BC) := by
    ext r c
    have hlcu := lcuBlockEncoding_blockExtract w hβ_pos V ((false, fun _ ↦ false), r)
      ((false, fun _ ↦ false), c)
    have hUinv_eq : blockExtract (0, (false, fun _ ↦ false)) U_inv.1 r c =
        blockExtract (0 : Fin (j₀ + 1)) U_lcu.1 ((false, fun _ ↦ false), r)
          ((false, fun _ ↦ false), c) := by
      simp only [blockExtract_apply, U_inv, Matrix.of_apply, assocE, Equiv.prodAssoc_apply]
    rw [Matrix.smul_apply, smul_eq_mul, hUinv_eq, hlcu, Complex.ofReal_div]
    have hβC : (βP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
    have hcancel : (βP : ℂ) / (α : ℂ) * (βP : ℂ)⁻¹ = (α : ℂ)⁻¹ := by
      field_simp [hβC]
    rw [← mul_assoc, hcancel, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hV_block (j : Fin (j₀ + 1)) :
        (V j).1 ((false, fun _ ↦ false), r) ((false, fun _ ↦ false), c) =
          ((Polynomial.Chebyshev.T ℂ (2 * j.1 + 1 : ℤ)).aeval ((α : ℂ)⁻¹ • BC)) r c := by
      have hq := qubitizationWalk_pow_blockExtract (fun _ ↦ false) U_B hH_herm (2 * j.1 + 1)
      rw [hUB_block] at hq
      have hrc := congrFun (congrFun hq r) c
      simpa [V, W, blockExtract_apply] using hrc
    have hsum_V : ∑ j : Fin (j₀ + 1), (w j : ℂ) * (V j).1 ((false, fun _ ↦ false), r)
          ((false, fun _ ↦ false), c) =
        ∑ j ∈ Finset.range j₀,
          (4 * (-1 : ℂ) ^ j * (cksCoeff b j : ℂ)) *
            ((Polynomial.Chebyshev.T ℂ (2 * (j : ℤ) + 1)).aeval ((α : ℂ)⁻¹ • BC)) r c := by
      rw [Fin.sum_univ_castSucc]
      have hlast : w (Fin.last j₀) = 0 := by simp [w]
      rw [hlast, Complex.ofReal_zero, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hV_block (Fin.castSucc j)]
      simp only [w, Fin.val_castSucc, j.2, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hsum_V]
    unfold cksTruncPoly
    rw [Polynomial.map_sum, map_sum]
    simp only [Matrix.sum_apply, Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hTmap : (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)).map Complex.ofRealHom =
        Polynomial.Chebyshev.T ℂ (2 * (j : ℤ) + 1) := by
      simp [Polynomial.Chebyshev.map_T]
    rw [hTmap]
    have h4 : Complex.ofRealHom 4 = 4 := by simp
    have h1 : Complex.ofRealHom ((-1 : ℝ) ^ j) = (-1 : ℂ) ^ j := by simp
    have h2 : Complex.ofRealHom (cksCoeff b j) = (cksCoeff b j : ℂ) := rfl
    rw [h4, h1, h2]
    ring
  -- Spectral diagonalization of `BC⁻¹ - α⁻¹ P_{b, j₀}(α⁻¹ BC)`.
  rw [hblock_poly]
  have heig_ne (i : Fin p → Bool) : lam i ≠ 0 := fun h0 ↦ by
    have := heig i; rw [h0, abs_zero] at this; linarith
  have hBCinv_spec : BC⁻¹ = QC * Matrix.diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * QCᴴ := by
    apply Matrix.inv_eq_right_inv
    calc BC * (QC * Matrix.diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * QCᴴ)
        = (QC * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * QCᴴ) *
            (QC * Matrix.diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * QCᴴ) := by rw [hBC_spec]
      _ = QC * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (QCᴴ * QC) *
            Matrix.diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * QCᴴ := by simp only [Matrix.mul_assoc]
      _ = QC * (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            Matrix.diagonal (fun i ↦ ((lam i)⁻¹ : ℂ))) * QCᴴ := by
            rw [hQC'QC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = QC * 1 * QCᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h
            · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (heig_ne i))
            · rfl
      _ = 1 := by rw [Matrix.mul_one, hQCQC']
  have hpoly_spec (P : Polynomial ℝ) :
      (P.map Complex.ofRealHom).aeval ((α : ℂ)⁻¹ • BC) =
        QC * Matrix.diagonal (fun i ↦ ((P.eval (lam i / α) : ℝ) : ℂ)) * QCᴴ := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq, Polynomial.eval_add, Complex.ofReal_add]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    | monomial k a =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_monomial]
      have hpow_spec (k : ℕ) :
          ((α : ℂ)⁻¹ • BC) ^ k =
            QC * Matrix.diagonal (fun i ↦ (((lam i / α) ^ k : ℝ) : ℂ)) * QCᴴ := by
        induction k with
        | zero =>
          simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hQCQC']
        | succ k ihk =>
          rw [pow_succ, ihk]
          have hsmul : (α : ℂ)⁻¹ • BC =
              QC * Matrix.diagonal (fun i ↦ ((lam i / α : ℝ) : ℂ)) * QCᴴ := by
            rw [hBC_spec, ← Matrix.smul_mul, ← Matrix.mul_smul]
            congr 2; ext i j
            simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs
            · rw [Complex.ofReal_div, div_eq_inv_mul]
            · simp
          rw [hsmul]
          calc (QC * Matrix.diagonal (fun i ↦ (((lam i / α) ^ k : ℝ) : ℂ)) * QCᴴ) *
                (QC * Matrix.diagonal (fun i ↦ ((lam i / α : ℝ) : ℂ)) * QCᴴ)
              = QC * Matrix.diagonal (fun i ↦ (((lam i / α) ^ k : ℝ) : ℂ)) * (QCᴴ * QC) *
                  Matrix.diagonal (fun i ↦ ((lam i / α : ℝ) : ℂ)) * QCᴴ := by
                simp only [Matrix.mul_assoc]
            _ = QC * (Matrix.diagonal (fun i ↦ (((lam i / α) ^ k : ℝ) : ℂ)) *
                  Matrix.diagonal (fun i ↦ ((lam i / α : ℝ) : ℂ))) * QCᴴ := by
                rw [hQC'QC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by
                congr 2; rw [Matrix.diagonal_mul_diagonal]
                congr 1; ext i; simp [pow_succ]
      rw [hpow_spec k, Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp [Complex.ofReal_mul]
  let errDiag : (Fin p → Bool) → ℝ := fun i ↦
    (lam i)⁻¹ - α⁻¹ * (cksTruncPoly b j₀).eval (lam i / α)
  have hDiff_spec :
      BC⁻¹ - (α : ℂ)⁻¹ • ((cksTruncPoly b j₀).map Complex.ofRealHom).aeval ((α : ℂ)⁻¹ • BC) =
        QC * Matrix.diagonal (fun i ↦ (errDiag i : ℂ)) * QCᴴ := by
    rw [hBCinv_spec, hpoly_spec (cksTruncPoly b j₀), ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, errDiag]
    split_ifs <;> simp [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]
  have herr_le (i : Fin p → Bool) : |errDiag i| ≤ ε := by
    set x := lam i / α
    have hx_lo : γ ≤ |x| := by
      rw [abs_div, abs_of_pos hα_pos]
      exact div_le_div_of_nonneg_right (heig i) hα_pos.le
    have hx_hi : |x| ≤ 1 := by
      rw [abs_div, abs_of_pos hα_pos, div_le_one hα_pos]
      exact heig_le_α i
    have happrox := cksTruncPoly_approx_inv hγ_pos hε'_pos hε'_le1 x hx_lo hx_hi
    have hrew : errDiag i = -(α⁻¹ * ((cksTruncPoly b j₀).eval x - x⁻¹)) := by
      dsimp only [errDiag, x]
      field_simp [hα_pos.ne', heig_ne i]
      ring
    rw [hrew, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
    calc α⁻¹ * |(cksTruncPoly b j₀).eval x - x⁻¹|
        ≤ α⁻¹ * ε' := mul_le_mul_of_nonneg_left happrox (inv_nonneg.mpr hα_pos.le)
      _ ≤ α⁻¹ * (ε * α) := mul_le_mul_of_nonneg_left hε'_le (inv_nonneg.mpr hα_pos.le)
      _ = ε := by field_simp [hα_pos.ne']
  rw [hDiff_spec, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    LinearMap.comp_apply, norm_toEuclideanLin_of_unitary hQC'QC]
  set wv : EuclideanSpace ℂ (Fin p → Bool) := QCᴴ.toEuclideanLin v
  have hnorm_wv : ‖wv‖ = ‖v‖ := by
    have hQ'' : (QCᴴ)ᴴ * QCᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hQCQC'
    exact norm_toEuclideanLin_of_unitary hQ'' v
  rw [← hnorm_wv]
  have hsq : ‖(Matrix.diagonal (fun i ↦ (errDiag i : ℂ))).toEuclideanLin wv‖ ^ 2 ≤
      (ε * ‖wv‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (herr_le i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.diagonal (fun i ↦ (errDiag i : ℂ))).toEuclideanLin wv),
    mul_nonneg hε0.le (norm_nonneg wv)]

/-! ### Part 3: Block-Encoding Norm-Estimation Reduction (Lemma 3, Bullet 4 Core) -/

/-- **Lemma 3, bullet 4 (`lem: block1`, `main.tex:687`) — Block-Encoding Norm-Estimation
Reduction**: given any `(β, anc, ε)`-block-encoding `U` of `M : Matrix sys sys ℂ`, for every unit
state `v : EuclideanSpace ℂ sys` (`‖v‖ = 1`), the post-selected `|zeroAnc⟩`-subspace amplitude
`a := ‖(blockExtract zeroAnc U.1).toEuclideanLin v‖` satisfies `0 ≤ a ≤ 1` and
`|β * a - ‖M.toEuclideanLin v‖| ≤ ε`. Applying this to `U_inv` from
`lemma_block1_part3_blockEncoding_inv` reduces estimating `‖B⁻¹ v‖` to amplitude estimation of
`a ∈ [0, 1]` whenever state-preparation access to `|v⟩` is available. -/
theorem blockEncoding_norm_estimate {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] {zeroAnc : anc}
    {U : Matrix.unitaryGroup (anc × sys) ℂ} {β ε : ℝ} {M : Matrix sys sys ℂ}
    (hbe : IsBlockEncoding zeroAnc U β ε M) {v : EuclideanSpace ℂ sys} (hv : ‖v‖ = 1) :
    let a : ℝ := ‖(blockExtract zeroAnc U.1).toEuclideanLin v‖
    0 ≤ a ∧ a ≤ 1 ∧ |β * a - ‖M.toEuclideanLin v‖| ≤ ε := by
  intro a
  obtain ⟨hβ, herr⟩ := (isBlockEncoding_iff zeroAnc U β ε M).mp hbe
  have ha_nn : 0 ≤ a := norm_nonneg _
  have ha_le1 : a ≤ 1 := by
    let vLift : EuclideanSpace ℂ (anc × sys) :=
      WithLp.toLp 2 fun p : anc × sys ↦ if p.1 = zeroAnc then v.ofLp p.2 else 0
    have hvLift_norm : ‖vLift‖ = 1 := by
      have hsq : ‖vLift‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Finset.sum_eq_single zeroAnc]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [vLift]
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [vLift, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hv, one_pow] at hsq
      nlinarith [norm_nonneg vLift]
    have hU'U : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUv_norm : ‖U.1.toEuclideanLin vLift‖ = 1 := by
      rw [norm_toEuclideanLin_of_unitary hU'U vLift, hvLift_norm]
    have hcoord (i : sys) :
        ((blockExtract zeroAnc U.1).toEuclideanLin v).ofLp i =
          (U.1.toEuclideanLin vLift).ofLp (zeroAnc, i) := by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        blockExtract_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single zeroAnc]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [vLift]
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [vLift, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq_le : a ^ 2 ≤ 1 := by
      have h1 : ‖U.1.toEuclideanLin vLift‖ ^ 2 = 1 := by rw [hUv_norm]; norm_num
      rw [← h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hsub : ∑ i : sys, ‖((blockExtract zeroAnc U.1).toEuclideanLin v).ofLp i‖ ^ 2 =
          ∑ i : sys, ‖(U.1.toEuclideanLin vLift).ofLp (zeroAnc, i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      rw [hsub]
      exact Finset.single_le_sum
        (f := fun b : anc ↦ ∑ i : sys, ‖(U.1.toEuclideanLin vLift).ofLp (b, i)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ zeroAnc)
    nlinarith
  have hdiff : |β * a - ‖M.toEuclideanLin v‖| ≤ ε := by
    have hsmul : ‖((β : ℂ) • blockExtract zeroAnc U.1).toEuclideanLin v‖ = β * a := by
      rw [map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ]
    have htri := abs_norm_sub_norm_le (((β : ℂ) • blockExtract zeroAnc U.1).toEuclideanLin v)
      (M.toEuclideanLin v)
    rw [hsmul] at htri
    have hneg : ((β : ℂ) • blockExtract zeroAnc U.1).toEuclideanLin v - M.toEuclideanLin v =
        -((M - (β : ℂ) • blockExtract zeroAnc U.1).toEuclideanLin v) := by
      rw [map_sub, LinearMap.sub_apply, neg_sub]
    rw [hneg, norm_neg] at htri
    have hbd := herr v
    rw [hv, mul_one] at hbd
    exact htri.trans hbd
  exact ⟨ha_nn, ha_le1, hdiff⟩

/-! ### Part 4: Unconditional Non-Degenerate Witness for Lemma 3 Bullets 1 and 3 -/

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 3 bullets 1 and 3:
the `2 × 2` real symmetric nonsingular matrix `B = [[2, 1], [1, 2]]` (indexed by `Fin 1 → Bool`)
satisfies `‖B‖_F = √10 > 0`, `B.IsSymm`, eigenvalues `|λ_i| ≥ 1`, and admits BOTH an exact
`(√10, 1, 0)`-block-encoding (`qramBlockEncoding B`) AND a constructive `(β_inv, anc, 1/4)`
block-encoding of `B⁻¹`. -/
theorem lemma_block1_part1_and_part3_nonvacuity :
    ∃ (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ) (hBsymm : B.IsSymm),
      0 < frobeniusNorm B ∧
      IsBlockEncoding (fun _ : Fin 1 ↦ false) (qramBlockEncoding B) (frobeniusNorm B) 0
        (B.map Complex.ofReal) ∧
      (∀ i, (1 : ℝ) ≤ |(Matrix.isHermitian_iff_isSymm.mpr hBsymm).eigenvalues i|) ∧
      ∃ (β_inv : ℝ) (j₀ : ℕ)
        (U_inv : Matrix.unitaryGroup
          ((Fin (j₀ + 1) × (Bool × (Fin 1 → Bool))) × (Fin 1 → Bool)) ℂ),
        0 < β_inv ∧
        IsBlockEncoding (0, (false, fun _ ↦ false)) U_inv β_inv (1 / 4 : ℝ)
          ((B.map Complex.ofReal)⁻¹) := by
  let B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ := Matrix.of fun x y ↦ if x = y then 2 else 1
  have hBsymm : B.IsSymm := by
    ext x y; simp only [B, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  have hBHerm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hBsymm
  have hFsq : frobeniusSq B = 10 := by
    rw [frobeniusSq_eq]
    let x0 : Fin 1 → Bool := fun _ ↦ false
    let x1 : Fin 1 → Bool := fun _ ↦ true
    have hne : x0 ≠ x1 := fun h ↦ by have := congrFun h 0; simp [x0, x1] at this
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {x0, x1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0 with
      | false => left; funext i; fin_cases i; exact hx
      | true => right; funext i; fin_cases i; exact hx
    rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    simp [B, hne, Ne.symm hne]
    norm_num
  have hFpos : 0 < frobeniusNorm B := by
    rw [frobeniusNorm_eq, hFsq]; exact Real.sqrt_pos.mpr (by norm_num)
  have heig : ∀ i, (1 : ℝ) ≤ |hBHerm.eigenvalues i| := by
    intro i
    let x0 : Fin 1 → Bool := fun _ ↦ false
    let x1 : Fin 1 → Bool := fun _ ↦ true
    have hne : x0 ≠ x1 := fun h ↦ by have := congrFun h 0; simp [x0, x1] at this
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {x0, x1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0 with
      | false => left; funext i; fin_cases i; exact hx
      | true => right; funext i; fin_cases i; exact hx
    set lam := hBHerm.eigenvalues i
    set v : EuclideanSpace ℝ (Fin 1 → Bool) := hBHerm.eigenvectorBasis i
    have hv_norm : (v.ofLp x0) ^ 2 + (v.ofLp x1) ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hBHerm.eigenvectorBasis.orthonormal.1 i]; norm_num
      rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair hne] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hv_eig : B *ᵥ v.ofLp = lam • v.ofLp := hBHerm.mulVec_eigenvectorBasis i
    have hray : lam = 2 * ((v.ofLp x0) ^ 2 + (v.ofLp x1) ^ 2) + 2 * (v.ofLp x0 * v.ofLp x1) := by
      have hdot : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = lam := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul]
        have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
          simp only [dotProduct, huniv, Finset.sum_pair hne]
          linarith [hv_norm]
        rw [hvv, mul_one]
      rw [← hdot]
      simp only [dotProduct, Matrix.mulVec, huniv, Finset.sum_pair hne, B, Matrix.of_apply,
        ↓reduceIte, hne, Ne.symm hne]
      ring
    have hge1 : 1 ≤ lam := by nlinarith [sq_nonneg (v.ofLp x0 + v.ofLp x1)]
    rw [abs_of_pos (by linarith)]
    exact hge1
  obtain ⟨β_inv, U_inv, hβ_pos, _, hbe_inv⟩ :=
    lemma_block1_part3_blockEncoding_inv B hBsymm (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 4) heig
  exact ⟨B, hBsymm, hFpos, lemma_block1_part1_qramBlockEncoding B hFpos, heig,
    β_inv, _, U_inv, hβ_pos, hbe_inv⟩

end Papers.arxiv_2512_04510
