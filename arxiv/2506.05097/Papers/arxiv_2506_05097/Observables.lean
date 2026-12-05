module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.Basic

/-!
# Algebraic Properties of Heisenberg-Weyl Observables and Signed Pauli Powers

Formalizes Section 3.1 and Lemma 3.1 of Section 3.2 in `arXiv:2506.05097v1`: commutation of
Heisenberg-Weyl observables along cyclic rays (Proposition 3.1 and Remark 3.1), quadratic sum
identities (Propositions 3.2 and 3.3), $d$-th power formulas for generalized Pauli products
$Z^k X^\ell$ (Lemma 3.1), and the algebraic and trace API for signed displacement operators
$(-1)^{k\ell} D_{k,\ell}$ and signed Heisenberg-Weyl observables $(-1)^{k\ell} Q_{k,\ell}$.

## Main declarations

* `Papers.arxiv_2506_05097.weylOp_comm_mul_indices`,
  `Papers.arxiv_2506_05097.pairwise_commute_weylOp_Ico`,
  `Papers.arxiv_2506_05097.not_isHermitian_weylOp_zero_one`: Section 2 Weyl operator commutation
  along cyclic rays and non-Hermiticity for $d > 2$.
* `Papers.arxiv_2506_05097.hwObservable_comm_mul_indices`,
  `Papers.arxiv_2506_05097.pairwise_commute_hwObservable_Ico`: Proposition 3.1 and Remark 3.1.
* `Papers.arxiv_2506_05097.hwObservable_sq_add_neg_sq`,
  `Papers.arxiv_2506_05097.hwObservable_sq_add_sub_sq`: Proposition 3.2
  ($Q_{k,l}^2 + Q_{d-k,d-l}^2 = 2 I$).
* `Papers.arxiv_2506_05097.sum_Ico_hwObservable_sq`: Proposition 3.3
  ($\sum_{n=1}^{d-1} Q_{nk,nl}^2 = (d - 1) I$).
* `Papers.arxiv_2506_05097.phaseUnitary_mul_shiftUnitary_pow_self`,
  `Papers.arxiv_2506_05097.signed_displacementOp_pow_self`: Lemma 3.1 ($(Z^k X^\ell)^d$).
* `Papers.arxiv_2506_05097.signedDisplacementOp`,
  `Papers.arxiv_2506_05097.signedHWObservable`: signed operators $(-1)^{k\ell} D_{k,\ell}$ and
  $(-1)^{k\ell} Q_{k,\ell}$, with unitary, Hermitian, power, and trace identities.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 2
  (lines 125–134), Section 3.1 (Propositions 3.1–3.3 and Remark 3.1, lines 222–320), and
  Section 3.2 (Lemma 3.1, lines 334–390).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Section 2: Commutation along cyclic rays and non-Hermiticity of Weyl operators -/

/-- Commutation of Weyl operators along a cyclic ray (Section 2, lines 125–127):
$W_{n_1 k, n_1 l} W_{n_2 k, n_2 l} = W_{n_2 k, n_2 l} W_{n_1 k, n_1 l}$. -/
theorem weylOp_comm_mul_indices (d : ℕ) [NeZero d] (k l n₁ n₂ : ℤ) :
    Commute (weylOp d (n₁ * k) (n₁ * l)) (weylOp d (n₂ * k) (n₂ * l)) := by
  rw [Commute, SemiconjBy, weylOp_mul, weylOp_mul]
  have h1 : 2 * Real.pi * Complex.I * ((n₁ * k : ℤ) : ℂ) * ((n₂ * l : ℤ) : ℂ) / (d : ℕ) =
      2 * Real.pi * Complex.I * ((n₂ * k : ℤ) : ℂ) * ((n₁ * l : ℤ) : ℂ) / (d : ℕ) := by
    push_cast; ring
  have h2 : n₁ * k + n₂ * k = n₂ * k + n₁ * k := by ring
  have h3 : n₁ * l + n₂ * l = n₂ * l + n₁ * l := by ring
  rw [h1, h2, h3]

/-- Pairwise commutativity of $\{W_{r k, r l} : 1 \le r \le d - 1\}$ (Section 2, line 127). -/
theorem pairwise_commute_weylOp_Ico (d : ℕ) [NeZero d] (k l : ℤ) :
    Set.Pairwise
      {W | ∃ r ∈ Finset.Ico (1 : ℕ) d, W = weylOp d ((r : ℤ) * k) ((r : ℤ) * l)}
      Commute := by
  rintro _ ⟨r₁, _, rfl⟩ _ ⟨r₂, _, rfl⟩ _
  exact weylOp_comm_mul_indices d k l r₁ r₂

/-- Non-Hermiticity of Weyl operators for $d > 2$ (Section 2, line 134): unlike $d = 2$ Pauli
operators, $W_{0,1} = X$ is not Hermitian whenever $d > 2$. -/
theorem not_isHermitian_weylOp_zero_one {d : ℕ} [NeZero d] (hd : 2 < d) :
    ¬ (weylOp d 0 1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by
  intro hH
  have hW : weylOp d 0 1 = shiftOp d := by simpa using weylOp_natCast d 0 1
  rw [hW] at hH
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hentry := congrFun (congrFun hH.eq i1) i0
  simp only [Matrix.conjTranspose_apply, shiftOp_apply, i0, i1, Nat.cast_zero, Nat.cast_one,
    zero_add, ↓reduceIte] at hentry
  have hne : (0 : ZMod d) ≠ (1 : ZMod d) + 1 := by
    intro h2
    have hval := congrArg ZMod.val h2
    have h2eq : (1 : ZMod d) + 1 = ((2 : ℕ) : ZMod d) := by norm_num
    rw [ZMod.val_zero, h2eq, ZMod.val_natCast_of_lt hd] at hval
    omega
  simp [hne] at hentry

/-! ### Section 3.1: Algebraic properties of Heisenberg-Weyl observables -/

private lemma commute_displacementOp_mul_indices (d : ℕ) [NeZero d] (k l a b : ℤ) :
    Commute (displacementOp d (a * k) (a * l)) (displacementOp d (b * k) (b * l)) := by
  rw [Commute, SemiconjBy, displacementOp_mul, displacementOp_mul]
  have h1 : (((a * k : ℤ) : ℂ) * ((b * l : ℤ) : ℂ) -
      ((a * l : ℤ) : ℂ) * ((b * k : ℤ) : ℂ)) = 0 := by push_cast; ring
  have h2 : (((b * k : ℤ) : ℂ) * ((a * l : ℤ) : ℂ) -
      ((b * l : ℤ) : ℂ) * ((a * k : ℤ) : ℂ)) = 0 := by push_cast; ring
  have h3 : a * k + b * k = b * k + a * k := by ring
  have h4 : a * l + b * l = b * l + a * l := by ring
  rw [h1, h2, h3, h4]

/-- Proposition 3.1 (generalized to arbitrary $d \ge 1$ and integer multiples): Heisenberg-Weyl
observables along the same cyclic ray $(n k, n l)$ commute ($[Q_{n_1 k, n_1 l}, Q_{n_2 k, n_2 l}]
= 0$). -/
theorem hwObservable_comm_mul_indices (d : ℕ) [NeZero d] (χ : ℂ) (k l n₁ n₂ : ℤ) :
    Commute (hwObservable d χ (n₁ * k) (n₁ * l)) (hwObservable d χ (n₂ * k) (n₂ * l)) := by
  rw [hwObservable_eq_add_neg, hwObservable_eq_add_neg]
  have hn₁k : -(n₁ * k) = (-n₁) * k := by ring
  have hn₁l : -(n₁ * l) = (-n₁) * l := by ring
  have hn₂k : -(n₂ * k) = (-n₂) * k := by ring
  have hn₂l : -(n₂ * l) = (-n₂) * l := by ring
  rw [hn₁k, hn₁l, hn₂k, hn₂l]
  exact Commute.add_left
    (Commute.add_right
      ((commute_displacementOp_mul_indices d k l n₁ n₂).smul_left χ |>.smul_right χ)
      ((commute_displacementOp_mul_indices d k l n₁ (-n₂)).smul_left χ |>.smul_right (star χ)))
    (Commute.add_right
      ((commute_displacementOp_mul_indices d k l (-n₁) n₂).smul_left (star χ) |>.smul_right χ)
      ((commute_displacementOp_mul_indices d k l (-n₁) (-n₂)).smul_left (star χ)
        |>.smul_right (star χ)))

/-- Explicit product form of Proposition 3.1:
$Q_{n_1 k, n_1 l} Q_{n_2 k, n_2 l} = Q_{n_2 k, n_2 l} Q_{n_1 k, n_1 l}$. -/
theorem hwObservable_mul_comm_mul_indices (d : ℕ) [NeZero d] (χ : ℂ) (k l n₁ n₂ : ℤ) :
    hwObservable d χ (n₁ * k) (n₁ * l) * hwObservable d χ (n₂ * k) (n₂ * l) =
      hwObservable d χ (n₂ * k) (n₂ * l) * hwObservable d χ (n₁ * k) (n₁ * l) :=
  (hwObservable_comm_mul_indices d χ k l n₁ n₂).eq

/-- Prime-dimension specialization of Proposition 3.1 (Section 3.1, lines 224–230 of
`arXiv:2506.05097v1`). -/
theorem hwObservable_mul_comm_of_prime (d : ℕ) [Fact (Nat.Prime d)] (χ : ℂ) (k l : ℤ)
    (n₁ n₂ : ℕ) :
    hwObservable d χ ((n₁ : ℤ) * k) ((n₁ : ℤ) * l) *
        hwObservable d χ ((n₂ : ℤ) * k) ((n₂ : ℤ) * l) =
      hwObservable d χ ((n₂ : ℤ) * k) ((n₂ : ℤ) * l) *
        hwObservable d χ ((n₁ : ℤ) * k) ((n₁ : ℤ) * l) :=
  hwObservable_mul_comm_mul_indices d χ k l n₁ n₂

/-- Remark 3.1 (generalized to arbitrary $d \ge 1$): the family
$\{Q_{n k, n l} : 1 \le n \le d - 1\}$ is pairwise commuting. -/
theorem pairwise_commute_hwObservable_Ico (d : ℕ) [NeZero d] (χ : ℂ) (k l : ℤ) :
    Set.Pairwise
      {Q | ∃ n ∈ Finset.Ico (1 : ℕ) d, Q = hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * l)}
      Commute := by
  rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩ _
  exact hwObservable_comm_mul_indices d χ k l n₁ n₂

/-- Remark 3.1 in prime dimension $d$ (Section 3.1, line 249 of `arXiv:2506.05097v1`). -/
theorem pairwise_commute_hwObservable_Ico_of_prime (d : ℕ) [Fact (Nat.Prime d)] (χ : ℂ)
    (k l : ℤ) :
    Set.Pairwise
      {Q | ∃ n ∈ Finset.Ico (1 : ℕ) d, Q = hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * l)}
      Commute :=
  pairwise_commute_hwObservable_Ico d χ k l

/-- Square of a Heisenberg-Weyl observable:
$Q_{k,l}^2 = \chi^2 D_{2k,2l} + \overline{\chi}^2 D_{-2k,-2l} + I$. -/
theorem hwObservable_sq (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    hwObservable d χ k l ^ 2 =
      (χ ^ 2) • displacementOp d (2 * k) (2 * l) +
        (star χ ^ 2) • displacementOp d (-(2 * k)) (-(2 * l)) + 1 := by
  rw [sq, hwObservable_eq_add_neg]
  have hexp :
      (χ • displacementOp d k l + star χ • displacementOp d (-k) (-l)) *
        (χ • displacementOp d k l + star χ • displacementOp d (-k) (-l)) =
        (χ ^ 2) • (displacementOp d k l ^ 2) +
          (star χ ^ 2) • (displacementOp d (-k) (-l) ^ 2) +
          (χ * star χ) • (displacementOp d k l * displacementOp d (-k) (-l)) +
          (star χ * χ) • (displacementOp d (-k) (-l) * displacementOp d k l) := by
    simp only [add_mul, mul_add, smul_mul_smul, sq]; abel
  have h2 := displacementOp_pow d k l 2
  have h2neg := displacementOp_pow d (-k) (-l) 2
  push_cast at h2 h2neg
  have hnk : (2 : ℤ) * -k = -(2 * k) := by ring
  have hnl : (2 : ℤ) * -l = -(2 * l) := by ring
  rw [hnk, hnl] at h2neg
  rw [hexp, h2, h2neg, displacementOp_mul_neg_self, displacementOp_neg_mul_self,
    hχ.mul_star, hχ.star_mul, add_assoc, ← add_smul]
  have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
  rw [h1, one_smul]

/-- Proposition 3.2 in negated-index form: $Q_{k,l}^2 + Q_{-k,-l}^2 = 2 I$. -/
theorem hwObservable_sq_add_neg_sq (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    hwObservable d χ k l ^ 2 + hwObservable d χ (-k) (-l) ^ 2 = (2 : ℂ) • 1 := by
  rw [hwObservable_sq d hχ k l, hwObservable_sq d hχ (-k) (-l)]
  have hnk : (2 : ℤ) * -k = -(2 * k) := by ring
  have hnl : (2 : ℤ) * -l = -(2 * l) := by ring
  rw [hnk, hnl, neg_neg, neg_neg]
  set A := displacementOp d (2 * k) (2 * l)
  set B := displacementOp d (-(2 * k)) (-(2 * l))
  have hcomb :
      ((χ ^ 2) • A + (star χ ^ 2) • B + (1 : Matrix (Fin d) (Fin d) ℂ)) +
        ((χ ^ 2) • B + (star χ ^ 2) • A + 1) =
        (χ ^ 2 + star χ ^ 2) • (A + B) + (2 : ℂ) • 1 := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hcomb, hχ.sq_add_star_sq, zero_smul, zero_add]

/-- Proposition 3.2 (Eq. `\label{p1}`, lines 253–306 of `arXiv:2506.05097v1`):
$Q_{k,l}^2 + Q_{d-k, d-l}^2 = 2 I$. -/
theorem hwObservable_sq_add_sub_sq (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    hwObservable d χ k l ^ 2 + hwObservable d χ ((d : ℤ) - k) ((d : ℤ) - l) ^ 2 =
      (2 : ℂ) • 1 := by
  have hcongr :
      hwObservable d χ ((d : ℤ) - k) ((d : ℤ) - l) ^ 2 = hwObservable d χ (-k) (-l) ^ 2 :=
    hwObservable_sq_congr d χ ⟨1, by ring⟩ ⟨1, by ring⟩
  rw [hcongr, hwObservable_sq_add_neg_sq d hχ k l]

/-- Proposition 3.3 (Section 3.1, lines 310–320 of `arXiv:2506.05097v1`):
$\sum_{n=1}^{d-1} Q_{n k, n l}^2 = (d - 1) I$. -/
theorem sum_Ico_hwObservable_sq (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (k l : ℤ) :
    ∑ n ∈ Finset.Ico (1 : ℕ) d, hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * l) ^ 2 =
      ((d - 1 : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  set S : Matrix (Fin d) (Fin d) ℂ :=
    ∑ n ∈ Finset.Ico (1 : ℕ) d, hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * l) ^ 2
  have hrev : S =
      ∑ n ∈ Finset.Ico (1 : ℕ) d,
        hwObservable d χ (((d - n : ℕ) : ℤ) * k) (((d - n : ℕ) : ℤ) * l) ^ 2 := by
    refine Finset.sum_nbij' (fun n ↦ d - n) (fun n ↦ d - n) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn
      have hsub : d - (d - n) = n := by omega
      rw [hsub]
  have hrev' : S =
      ∑ n ∈ Finset.Ico (1 : ℕ) d,
        hwObservable d χ (-((n : ℤ) * k)) (-((n : ℤ) * l)) ^ 2 := by
    rw [hrev]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : n ≤ d := (Finset.mem_Ico.mp hn).2.le
    exact hwObservable_sq_congr d χ
      ⟨k, by rw [Nat.cast_sub hle]; ring⟩ ⟨l, by rw [Nat.cast_sub hle]; ring⟩
  have htwo : (2 : ℂ) • S = ((2 : ℂ) * ((d - 1 : ℕ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [two_smul]
    calc
      S + S =
          (∑ n ∈ Finset.Ico (1 : ℕ) d, hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * l) ^ 2) +
            ∑ n ∈ Finset.Ico (1 : ℕ) d,
              hwObservable d χ (-((n : ℤ) * k)) (-((n : ℤ) * l)) ^ 2 := by congr 1
      _ = ∑ n ∈ Finset.Ico (1 : ℕ) d,
            (hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * l) ^ 2 +
              hwObservable d χ (-((n : ℤ) * k)) (-((n : ℤ) * l)) ^ 2) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ _n ∈ Finset.Ico (1 : ℕ) d, (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
        Finset.sum_congr rfl fun n _ ↦ hwObservable_sq_add_neg_sq d hχ ((n : ℤ) * k) _
      _ = ((2 : ℂ) * ((d - 1 : ℕ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [Finset.sum_const, Nat.card_Ico]
        ext i j; simp; ring
  simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) htwo

/-! ### Section 3.2: Lemma 3.1 ($d$-th powers of generalized Pauli products) -/

private lemma neg_one_zpow_self_mul (m : ℤ) :
    (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [← zpow_add₀ hne, ← two_mul, zpow_mul]
  norm_num

private lemma star_neg_one_zpow (m : ℤ) :
    star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by
  rw [Complex.star_def, map_zpow₀]
  congr 1
  simp

/-- For any dimension $d \ge 1$ and integer indices $k, \ell$, the signed displacement operator
$(-1)^{k\ell} D_{k,\ell}$ has $d$-th power equal to the identity matrix. -/
theorem signed_displacementOp_pow_self (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    ((-1 : ℂ) ^ (k * ℓ) • displacementOp d k ℓ) ^ d = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [smul_pow, displacementOp_pow, displacementOp_def]
  have hP : (phaseUnitary d ^ ((d : ℤ) * k) : Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
    rw [zpow_mul, zpow_natCast, phaseUnitary_pow_self, one_zpow]
  have hS : (shiftUnitary d ^ ((d : ℤ) * ℓ) : Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
    rw [zpow_mul, zpow_natCast, shiftUnitary_pow_self, one_zpow]
  rw [hP, hS, OneMemClass.coe_one, mul_one, smul_smul]
  have hexp :
      -Real.pi * Complex.I * (((d : ℤ) * k : ℤ) : ℂ) * (((d : ℤ) * ℓ : ℤ) : ℂ) / d =
        ((-(d : ℤ) * (k * ℓ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast; field_simp [hd]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← zpow_natCast ((-1 : ℂ) ^ (k * ℓ)),
    ← zpow_mul, mul_comm (k * ℓ) (d : ℤ), ← zpow_add₀ hne]
  have h0 : (d : ℤ) * (k * ℓ) + -(d : ℤ) * (k * ℓ) = 0 := by ring
  rw [h0, zpow_zero, one_smul]

/-- Unified form of Lemma 3.1 (Section 3.2, lines 334–390 of `arXiv:2506.05097v1`):
$(Z^k X^\ell)^d = (-1)^{k\ell} I$ if $d$ is even, and $(Z^k X^\ell)^d = I$ if $d$ is odd. -/
theorem phaseUnitary_mul_shiftUnitary_pow_self (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ ℓ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) ^ d =
      if Even d then ((-1 : ℂ) ^ (k * ℓ)) • 1 else 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set ZX : Matrix (Fin d) (Fin d) ℂ :=
    ((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ ℓ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
  have hZX :
      ZX = (Complex.exp (Real.pi * Complex.I * k * ℓ / d) * (-1 : ℂ) ^ (k * ℓ)) •
        ((-1 : ℂ) ^ (k * ℓ) • displacementOp d k ℓ) := by
    rw [displacementOp_def, smul_smul, smul_smul, mul_assoc (Complex.exp _),
      neg_one_zpow_self_mul, mul_one, ← Complex.exp_add]
    have h0 : Real.pi * Complex.I * (k : ℂ) * ℓ / d + -Real.pi * Complex.I * k * ℓ / d = 0 := by
      ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [hZX, smul_pow, signed_displacementOp_pow_self, mul_pow]
  have hexp : Complex.exp (Real.pi * Complex.I * k * ℓ / d) ^ d = (-1 : ℂ) ^ (k * ℓ) := by
    rw [← Complex.exp_nat_mul]
    have harg : (d : ℂ) * (Real.pi * Complex.I * k * ℓ / d) =
        ((k * ℓ : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; field_simp [hd]
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hexp]
  rcases Nat.even_or_odd d with hev | hodd
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨m, rfl⟩
    have hpow : ((-1 : ℂ) ^ (k * ℓ)) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul, sq, neg_one_zpow_self_mul, one_pow]
    rw [hpow, mul_one]
  · have hnot : ¬ Even d := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte]
    rcases hodd with ⟨m, rfl⟩
    have hpow : ((-1 : ℂ) ^ (k * ℓ)) ^ (2 * m + 1) = (-1 : ℂ) ^ (k * ℓ) := by
      rw [pow_add, pow_one, pow_mul, sq, neg_one_zpow_self_mul, one_pow, one_mul]
    rw [hpow, neg_one_zpow_self_mul, one_smul]

/-- Lemma 3.1 (even dimension, integer exponents): $(Z^k X^\ell)^d = (-1)^{k\ell} I$ when $d$ is
even. -/
theorem phaseUnitary_mul_shiftUnitary_pow_self_of_even {d : ℕ} [NeZero d] (hd : Even d)
    (k ℓ : ℤ) :
    (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ ℓ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) ^ d =
      ((-1 : ℂ) ^ (k * ℓ)) • 1 := by
  simpa [hd] using phaseUnitary_mul_shiftUnitary_pow_self d k ℓ

/-- Lemma 3.1 (even dimension, natural exponents): $(Z^k X^\ell)^d = (-1)^{k\ell} I$ when $d$ is
even. -/
theorem phaseOp_pow_mul_shiftOp_pow_self_of_even {d : ℕ} [NeZero d] (hd : Even d) (k ℓ : ℕ) :
    (phaseOp d ^ k * shiftOp d ^ ℓ) ^ d = ((-1 : ℂ) ^ (k * ℓ)) • 1 := by
  have h := phaseUnitary_mul_shiftUnitary_pow_self_of_even hd (k : ℤ) (ℓ : ℤ)
  simp only [zpow_natCast, SubmonoidClass.coe_pow, coe_phaseUnitary, coe_shiftUnitary] at h
  rwa [← Nat.cast_mul, zpow_natCast] at h

/-- Lemma 3.1 (odd dimension, integer exponents): $(Z^k X^\ell)^d = I$ when $d$ is odd. -/
theorem phaseUnitary_mul_shiftUnitary_pow_self_of_odd {d : ℕ} [NeZero d] (hd : Odd d)
    (k ℓ : ℤ) :
    (((phaseUnitary d ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
      ((shiftUnitary d ^ ℓ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) ^ d =
      1 := by
  have hnot : ¬ Even d := Nat.not_even_iff_odd.mpr hd
  simpa [hnot] using phaseUnitary_mul_shiftUnitary_pow_self d k ℓ

/-- Lemma 3.1 (odd dimension, natural exponents): $(Z^k X^\ell)^d = I$ when $d$ is odd. -/
theorem phaseOp_pow_mul_shiftOp_pow_self_of_odd {d : ℕ} [NeZero d] (hd : Odd d) (k ℓ : ℕ) :
    (phaseOp d ^ k * shiftOp d ^ ℓ) ^ d = 1 := by
  simpa [zpow_natCast, SubmonoidClass.coe_pow] using
    phaseUnitary_mul_shiftUnitary_pow_self_of_odd hd k ℓ

/-! ### Signed displacement operators and signed Heisenberg-Weyl observables -/

/-- Signed displacement operator $(-1)^{k\ell} D_{k,\ell}$ on $\mathbb{C}^d$
(Corollary 3.1 of `arXiv:2506.05097v1`). -/
noncomputable def signedDisplacementOp (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (-1 : ℂ) ^ (k * ℓ) • displacementOp d k ℓ

theorem signedDisplacementOp_def (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    signedDisplacementOp d k ℓ = (-1 : ℂ) ^ (k * ℓ) • displacementOp d k ℓ := by rfl

@[simp]
theorem signedDisplacementOp_zero_zero (d : ℕ) [NeZero d] :
    signedDisplacementOp d 0 0 = 1 := by
  simp [signedDisplacementOp_def]

@[simp]
theorem signedDisplacementOp_pow_self (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    signedDisplacementOp d k ℓ ^ d = 1 :=
  signed_displacementOp_pow_self d k ℓ

@[simp]
theorem conjTranspose_signedDisplacementOp (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    (signedDisplacementOp d k ℓ)ᴴ = signedDisplacementOp d (-k) (-ℓ) := by
  rw [signedDisplacementOp_def, signedDisplacementOp_def, Matrix.conjTranspose_smul,
    star_neg_one_zpow, conjTranspose_displacementOp, neg_mul_neg]

theorem signedDisplacementOp_mul_conjTranspose (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    signedDisplacementOp d k ℓ * (signedDisplacementOp d k ℓ)ᴴ = 1 := by
  rw [conjTranspose_signedDisplacementOp, signedDisplacementOp_def, signedDisplacementOp_def,
    neg_mul_neg, smul_mul_smul, neg_one_zpow_self_mul, displacementOp_mul_neg_self, one_smul]

theorem conjTranspose_mul_signedDisplacementOp (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    (signedDisplacementOp d k ℓ)ᴴ * signedDisplacementOp d k ℓ = 1 := by
  rw [conjTranspose_signedDisplacementOp, signedDisplacementOp_def, signedDisplacementOp_def,
    neg_mul_neg, smul_mul_smul, neg_one_zpow_self_mul, displacementOp_neg_mul_self, one_smul]

theorem signedDisplacementOp_mem_unitaryGroup (d : ℕ) [NeZero d] (k ℓ : ℤ) :
    signedDisplacementOp d k ℓ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact signedDisplacementOp_mul_conjTranspose d k ℓ

theorem signedDisplacementOp_pow (d : ℕ) [NeZero d] (k ℓ : ℤ) (m : ℕ) :
    signedDisplacementOp d k ℓ ^ m = signedDisplacementOp d ((m : ℤ) * k) ((m : ℤ) * ℓ) := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have h2pow : ∀ t : ℤ, (-1 : ℂ) ^ (2 * t) = 1 := fun t ↦ by
    rw [zpow_mul]; norm_num
  rw [signedDisplacementOp_def, signedDisplacementOp_def, smul_pow, displacementOp_pow]
  congr 1
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hlhs : ((-1 : ℂ) ^ (k * ℓ)) ^ (q + q) = 1 := by
      rw [← two_mul, pow_mul, sq, neg_one_zpow_self_mul, one_pow]
    have hexp : (((q + q : ℕ) : ℤ) * k) * (((q + q : ℕ) : ℤ) * ℓ) =
        2 * ((q : ℤ) * (2 * (q : ℤ) * (k * ℓ))) := by push_cast; ring
    rw [hlhs, hexp, h2pow]
  · have hlhs : ((-1 : ℂ) ^ (k * ℓ)) ^ (2 * q + 1) = (-1 : ℂ) ^ (k * ℓ) := by
      rw [pow_add, pow_one, pow_mul, sq, neg_one_zpow_self_mul, one_pow, one_mul]
    have hexp : (((2 * q + 1 : ℕ) : ℤ) * k) * (((2 * q + 1 : ℕ) : ℤ) * ℓ) =
        (k * ℓ) + 2 * ((2 * (q : ℤ) ^ 2 + 2 * (q : ℤ)) * (k * ℓ)) := by push_cast; ring
    rw [hlhs, hexp, zpow_add₀ hne, h2pow, mul_one]

theorem trace_signedDisplacementOp_of_not_dvd (d : ℕ) [NeZero d] {k ℓ : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ ℓ)) :
    (signedDisplacementOp d k ℓ).trace = 0 := by
  rw [signedDisplacementOp_def, Matrix.trace_smul, trace_displacementOp_of_not_dvd d h, smul_zero]

/-- Signed Heisenberg-Weyl observable $(-1)^{k\ell} Q_{k,\ell}$ on $\mathbb{C}^d$
(Proposition 3.4 and Corollary 3.2 of `arXiv:2506.05097v1`). -/
noncomputable def signedHWObservable (d : ℕ) [NeZero d] (χ : ℂ) (k ℓ : ℤ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (-1 : ℂ) ^ (k * ℓ) • hwObservable d χ k ℓ

theorem signedHWObservable_def (d : ℕ) [NeZero d] (χ : ℂ) (k ℓ : ℤ) :
    signedHWObservable d χ k ℓ = (-1 : ℂ) ^ (k * ℓ) • hwObservable d χ k ℓ := by rfl

theorem isHermitian_signedHWObservable (d : ℕ) [NeZero d] (χ : ℂ) (k ℓ : ℤ) :
    (signedHWObservable d χ k ℓ).IsHermitian := by
  rw [Matrix.IsHermitian, signedHWObservable_def, Matrix.conjTranspose_smul, star_neg_one_zpow,
    conjTranspose_hwObservable]

@[simp]
theorem conjTranspose_signedHWObservable (d : ℕ) [NeZero d] (χ : ℂ) (k ℓ : ℤ) :
    (signedHWObservable d χ k ℓ)ᴴ = signedHWObservable d χ k ℓ :=
  isHermitian_signedHWObservable d χ k ℓ

theorem trace_signedHWObservable_of_not_dvd (d : ℕ) [NeZero d] (χ : ℂ) {k ℓ : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ ℓ)) :
    (signedHWObservable d χ k ℓ).trace = 0 := by
  rw [signedHWObservable_def, Matrix.trace_smul, trace_hwObservable_of_not_dvd d χ h, smul_zero]

theorem signedHWObservable_eq_signedDisplacementOp (d : ℕ) [NeZero d] (χ : ℂ) (k ℓ : ℤ) :
    signedHWObservable d χ k ℓ =
      χ • signedDisplacementOp d k ℓ + star χ • (signedDisplacementOp d k ℓ)ᴴ := by
  rw [signedHWObservable_def, hwObservable_eq_add_neg, conjTranspose_signedDisplacementOp,
    signedDisplacementOp_def, signedDisplacementOp_def, neg_mul_neg, smul_add,
    smul_comm ((-1 : ℂ) ^ (k * ℓ)) χ, smul_comm ((-1 : ℂ) ^ (k * ℓ)) (star χ)]

/-! ### Character sums of $\omega_d$ and trace of coprime powers -/

/-- Non-multiples of $d$ give non-trivial powers of $\omega_d$: $\omega_d^a \neq 1$ when
$d \nmid a$. -/
theorem omega_zpow_ne_one_of_not_dvd (d : ℕ) [NeZero d] {a : ℤ}
    (ha : ¬ (d : ℤ) ∣ a) : omega d ^ a ≠ 1 := by
  intro h1
  apply ha
  have hexp : Complex.exp (2 * Real.pi * Complex.I * a / d) = 1 := by rwa [← omega_zpow_eq_exp]
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I) * (a : ℂ) =
      (2 * Real.pi * Complex.I) * ((d : ℂ) * q) := by
    calc
      (2 * Real.pi * Complex.I) * (a : ℂ) =
          (2 * Real.pi * Complex.I * a / d) * d := by field_simp [hd0]
      _ = (q * (2 * Real.pi * Complex.I)) * d := by rw [hq]
      _ = (2 * Real.pi * Complex.I) * ((d : ℂ) * q) := by ring
  exact_mod_cast (show (a : ℂ) = (((d : ℤ) * q : ℤ) : ℂ) by
    simpa using mul_left_cancel₀ hpi hmul)

/-- Discrete Fourier character orthogonality for $\omega_d = \exp(2\pi i / d)$:
$\sum_{m=0}^{d-1} \omega_d^{a m} = d$ if $d \mid a$, and $0$ otherwise. -/
theorem sum_range_omega_zpow (d : ℕ) [NeZero d] (a : ℤ) :
    ∑ m ∈ Finset.range d, omega d ^ (a * (m : ℤ)) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  have hterm : ∀ m : ℕ, omega d ^ (a * (m : ℤ)) = (omega d ^ a) ^ m := fun m ↦ by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hterm]
  by_cases ha : (d : ℤ) ∣ a
  · rcases ha with ⟨q, rfl⟩
    have h1 : omega d ^ ((d : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, omega_pow_self, one_zpow]
    simp [h1]
  · have hne : omega d ^ a ≠ 1 := omega_zpow_ne_one_of_not_dvd d ha
    simp only [ha, ↓reduceIte]
    rw [geom_sum_eq hne, ← zpow_natCast (omega d ^ a), ← zpow_mul,
      mul_comm a (d : ℤ), zpow_mul, zpow_natCast, omega_pow_self, one_zpow, sub_self, zero_div]

private lemma not_dvd_mul_of_coprime {d : ℕ} {k ℓ : ℤ}
    (hgcd : Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1) {m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m < d) :
    ¬ ((d : ℤ) ∣ (m : ℤ) * k ∧ (d : ℤ) ∣ (m : ℤ) * ℓ) := by
  rintro ⟨hdk, hdℓ⟩
  have h1 : d ∣ m * k.natAbs := by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdk
  have h2 : d ∣ m * ℓ.natAbs := by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdℓ
  have hdgcd : d ∣ m * Nat.gcd k.natAbs ℓ.natAbs := by
    rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h1 h2
  have hdm : d ∣ m := (Nat.coprime_comm.mp hgcd).dvd_of_dvd_mul_right hdgcd
  exact absurd (Nat.le_of_dvd hm1 hdm) (not_le_of_gt hmd)

/-- Every non-identity power $((-1)^{k\ell} D_{k,\ell})^m$ ($1 \le m < d$) is traceless whenever
$\gcd(\gcd(|k|, |\ell|), d) = 1$. -/
theorem trace_signedDisplacementOp_pow_eq_zero (d : ℕ) [NeZero d] {k ℓ : ℤ}
    (hgcd : Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1) {m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m < d) :
    (signedDisplacementOp d k ℓ ^ m).trace = 0 := by
  rw [signedDisplacementOp_pow]
  exact trace_signedDisplacementOp_of_not_dvd d (not_dvd_mul_of_coprime hgcd hm1 hmd)

end Papers.arxiv_2506_05097
