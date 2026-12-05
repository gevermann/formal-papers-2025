module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.TheoremOne

/-!
# Explicit Examples for Square-Free Moduli 11 ≤ n ≤ 15 (Section 4)

Formalizes Section 4 of Kurt Girstmair's *"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`,
`main.tex`:615–662), expressing $\widehat{\mathrm{ct}}_1^{(r)}$ in $s_j^* = i\sin(\pi j/n)$
(odd $r$) and $c_j^* = \cos(\pi j/n)$ (even $r$) for square-free $11 \le n \le 15$, $1 \le r \le 4$.

## Main declarations

* `sinStar`, `cosStar`, `sinStar_sub`, `cosStar_sub`, `sinRoot_eq_two_mul_sinStar`,
  `cosRoot_eq_two_mul_cosStar`: normalized roots $s_j^*, c_j^*$ (`main.tex`:619).
* `compMu`, `compBernoulli`, `compBernoulliMatrix`: computable $\mathbb{Q}$-evaluator for
  `bernoulliMatrix n r` ($1 \le r \le 4$, $n \in \{11, 13, 14, 15\}$).
* `invCotangentNum_one_eq_sum_sinStar_of_mulVec`, `invCotangentNum_one_eq_sum_cosStar_of_mulVec`:
  witness-vector reductions (`compBernoulliMatrix n r *ᵥ v = Pi.single ⟨1, _⟩ 1`) to $s_m^*, c_m^*$.
* `invCotangentNum_11_1`–`invCotangentNum_15_4`, `linearIndependent_cosStar_13`,
  `invCotangentNum_13_4_cosStar_one_coeff`: Section 4 formulas (`main.tex`:623–661) and uniqueness
  of the $n = 13, r = 4$ coefficient of $c_1^*$.
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-! ### Normalized Sine and Cosine Roots $s_j^*, c_j^*$ -/

/-- Normalized sine root $s_j^* = i \sin(\pi j / n) \in \mathbb{C}$. -/
noncomputable def sinStar (n : ℕ) (j : ℤ) : ℂ :=
  Complex.I * Real.sin (Real.pi * (j : ℝ) / (n : ℝ))

/-- Definitional unfolding of `sinStar`. -/
theorem sinStar_def (n : ℕ) (j : ℤ) :
    sinStar n j = Complex.I * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := rfl

/-- Normalized cosine root $c_j^* = \cos(\pi j / n) \in \mathbb{C}$. -/
noncomputable def cosStar (n : ℕ) (j : ℤ) : ℂ := Real.cos (Real.pi * (j : ℝ) / (n : ℝ))

/-- Definitional unfolding of `cosStar`. -/
theorem cosStar_def (n : ℕ) (j : ℤ) :
    cosStar n j = Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) := rfl

/-- Reflection symmetry $s_{n - k}^* = s_k^*$ for $0 < n$ and $k \le n$. -/
theorem sinStar_sub {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    sinStar n (n - k : ℕ) = sinStar n k := by
  rw [sinStar_def, sinStar_def, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hk]
  have harg : Real.pi * ((n : ℝ) - (k : ℝ)) / (n : ℝ) =
      Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by field_simp [Nat.cast_ne_zero.mpr hn.ne']
  rw [harg, Real.sin_pi_sub]

/-- Reflection symmetry $c_{n - k}^* = -c_k^*$ for $0 < n$ and $k \le n$. -/
theorem cosStar_sub {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    cosStar n (n - k : ℕ) = -cosStar n k := by
  rw [cosStar_def, cosStar_def, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hk]
  have harg : Real.pi * ((n : ℝ) - (k : ℝ)) / (n : ℝ) =
      Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by field_simp [Nat.cast_ne_zero.mpr hn.ne']
  rw [harg, Real.cos_pi_sub, Complex.ofReal_neg]

/-- Relation $s_l = 2 s_{2l}^*$ for $0 < n$. -/
theorem sinRoot_eq_two_mul_sinStar {n : ℕ} (hn : 0 < n) (l : ℤ) :
    sinRoot n l = 2 * sinStar n (2 * l) := by
  rw [sinRoot_eq_two_mul_I_mul_sin hn l, sinStar_def,
    show (2 * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ)) =
      ((Real.pi * ((2 * l : ℤ) : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin]; ring

/-- Relation $c_l = 2 c_{2l}^*$ for $0 < n$. -/
theorem cosRoot_eq_two_mul_cosStar {n : ℕ} (hn : 0 < n) (l : ℤ) :
    cosRoot n l = 2 * cosStar n (2 * l) := by
  rw [cosRoot_eq_two_mul_cos hn l, cosStar_def,
    show (2 * (Real.pi : ℂ) * (l : ℂ) / (n : ℂ)) =
      ((Real.pi * ((2 * l : ℤ) : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos]

/-! ### Computable $\mathbb{Q}$-Evaluator for $\widetilde{B}^{(r)}$ -/

/-- Computable Möbius evaluator on small square-free divisors up to `15`. -/
def compMu (d : ℕ) : ℤ := match d with
  | 1 | 6 | 10 | 14 | 15 => 1 | 2 | 3 | 5 | 7 | 11 | 13 => -1 | _ => 0

/-- Agreement of `compMu` with `ArithmeticFunction.moebius` on divisors of `11, 13, 14, 15`. -/
theorem compMu_eq_moebius_of_mem {n d : ℕ} (hn : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15)
    (hd : d ∈ n.divisors) : compMu d = μ d := by
  have hp : ∀ p, Nat.Prime p → μ p = -1 := fun _ ↦ ArithmeticFunction.moebius_apply_prime
  have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by
    rcases hn with rfl | rfl | rfl | rfl <;> exact (by revert d hd; decide)
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [compMu]
  · simp [compMu, hp 2 (by decide)]
  · simp [compMu, hp 3 (by decide)]
  · simp [compMu, hp 5 (by decide)]
  · simp [compMu, hp 7 (by decide)]
  · simp [compMu, hp 11 (by decide)]
  · simp [compMu, hp 13 (by decide)]
  · simp [compMu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 2 7), hp 2 (by decide), hp 7 (by decide)]
  · simp [compMu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 3 5), hp 3 (by decide), hp 5 (by decide)]

/-- Computable evaluation of the Bernoulli polynomial $B_r(x)$ for $1 \le r \le 4$. -/
def compBernoulli (r : ℕ) (x : ℚ) : ℚ := match r with
  | 1 => x - 1 / 2 | 2 => x ^ 2 - x + 1 / 6
  | 3 => x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x
  | 4 => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 | _ => 0

/-- Agreement of `compBernoulli r x` with `(Polynomial.bernoulli r).eval x` for $1 \le r \le 4$. -/
theorem compBernoulli_eq {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (x : ℚ) :
    compBernoulli r x = (Polynomial.bernoulli r).eval x := by
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl
  · simp [compBernoulli, Polynomial.bernoulli_one]
  all_goals
    norm_num [compBernoulli, Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli,
      Nat.choose]; ring

/-- Computable canonical residue representative in `{1, ..., n}` matching `modRep n a`. -/
def compModRep (n : ℕ) (a : ℤ) : ℕ :=
  let m := (a % (n : ℤ)).toNat
  if m = 0 then n else m

/-- Agreement of `compModRep` with `modRep` for `0 < n`. -/
theorem compModRep_eq_modRep {n : ℕ} (hn : 0 < n) (a : ℤ) :
    compModRep n a = modRep n a := by
  have : NeZero n := ⟨hn.ne'⟩
  have hval : (a : ZMod n).val = (a % (n : ℤ)).toNat := by
    have hv := ZMod.val_intCast (n := n) a
    have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by exact_mod_cast hn.ne')
    omega
  have h0 : ((a : ZMod n) = 0) ↔ ((a % (n : ℤ)).toNat = 0) := by rw [← ZMod.val_eq_zero, hval]
  rw [compModRep, modRep_def, hval]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (h0.mpr h1) h2 | exact absurd (h0.mp h2) h1

/-- Computable modular inverse in `{1, ..., n}` matching `invMod n j` when `Nat.Coprime j n`. -/
def compInvMod (n j : ℕ) : ℕ :=
  ((List.range' 1 n).find? (fun k ↦ (j * k) % n == 1)).getD 0

/-- Agreement of `compInvMod` with `invMod` for `2 ≤ n` and `Nat.Coprime j n`. -/
theorem compInvMod_eq_invMod {n j : ℕ} (hn : 2 ≤ n) (hj : Nat.Coprime j n) :
    compInvMod n j = invMod n (j : ℤ) := by
  have : NeZero n := ⟨by omega⟩
  have hinv_mem := invMod_mem_Icc (n := n) (j : ℤ)
  have hunit : IsUnit (j : ZMod n) := (ZMod.isUnit_iff_coprime j n).mpr hj
  have hmul_zmod : ((j * invMod n (j : ℤ) : ℕ) : ZMod n) = (1 : ZMod n) := by
    push_cast; rw [natCast_invMod_zmod (j : ℤ), Int.cast_natCast, ZMod.mul_inv_of_unit _ hunit]
  have hmod1 : (j * invMod n (j : ℤ)) % n = 1 := by
    have hmul' : ((j * invMod n (j : ℤ) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa using hmul_zmod
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)] using
      (ZMod.natCast_eq_natCast_iff (j * invMod n (j : ℤ)) 1 n).mp hmul'
  have hisSome : ((List.range' 1 n).find? (fun k ↦ (j * k) % n == 1)).isSome = true :=
    List.find?_isSome.mpr ⟨invMod n (j : ℤ),
      List.mem_range'.mpr ⟨invMod n (j : ℤ) - 1, by omega, by omega⟩, by simp [hmod1]⟩
  obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp hisSome
  have hk₀_range := List.mem_range'.mp (List.mem_of_find?_eq_some hk₀)
  have hk₀_mod : (j * k₀) % n = 1 := by simpa using List.find?_some hk₀
  have hk₀_lt : k₀ < n := by
    by_contra hge; have heq : k₀ = n := by omega
    rw [heq, Nat.mul_mod_left] at hk₀_mod; omega
  have hinv_lt : invMod n (j : ℤ) < n := by
    by_contra hge; have heq : invMod n (j : ℤ) = n := by omega
    rw [heq, Nat.mul_mod_left] at hmod1; omega
  have hk₀_zmod : (k₀ : ZMod n) = ((invMod n (j : ℤ) : ℕ) : ZMod n) := by
    have hm : ((j * k₀ : ℕ) : ZMod n) = (1 : ZMod n) := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)] using hk₀_mod
    rw [Nat.cast_mul] at hm; have heq := hm.trans hmul_zmod.symm
    rw [Nat.cast_mul] at heq; exact hunit.mul_left_cancel heq
  rw [compInvMod, hk₀, Option.getD_some]
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ n).mp hk₀_zmod) hk₀_lt hinv_lt

/-- Computable $\mathbb{Q}$-evaluator for $\widetilde{B}_j^{(r)}$ on $n \in \{11, 13, 14, 15\}$
and $1 \le r \le 4$. -/
def compBernoulliTildeCoeff (n r j : ℕ) : ℚ :=
  ((-1 : ℚ) ^ r * 2 ^ r * (n : ℚ) ^ (r - 1) / (r : ℚ)) *
    ∑ d ∈ n.divisors, (compMu d : ℚ) *
      ∑ k ∈ (Finset.Icc 1 (if r % 2 = 1 then n - 1 else n)).filter
          (fun k ↦ Nat.gcd k n = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]),
        compBernoulli r ((k : ℚ) / (n : ℚ))

/-- Computable $\mathbb{Q}$-evaluator for $\widetilde{B}^{(r)}$ on $n \in \{11, 13, 14, 15\}$ and
$1 \le r \le 4$. -/
def compBernoulliMatrix (n r : ℕ) : Matrix (halfResidues n) (halfResidues n) ℚ :=
  Matrix.of fun j k ↦
    compBernoulliTildeCoeff n r (compModRep n ((j.1 : ℤ) * (compInvMod n k.1 : ℤ)))

/-- Agreement of `compBernoulliTildeCoeff` with `bernoulliTildeCoeff` for
$n \in \{11, 13, 14, 15\}$ and $1 \le r \le 4$. -/
theorem compBernoulliTildeCoeff_eq {n r j : ℕ}
    (hn : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    compBernoulliTildeCoeff n r j = bernoulliTildeCoeff n r j := by
  rw [compBernoulliTildeCoeff, bernoulliTildeCoeff_def]; congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [compMu_eq_moebius_of_mem hn hd, bernoulliBound_def]
  simp_rw [Nat.odd_iff, compBernoulli_eq hr1 hr4]

/-- Agreement of `compBernoulliMatrix` with `bernoulliMatrix` for $n \in \{11, 13, 14, 15\}$
and $1 \le r \le 4$. -/
theorem compBernoulliMatrix_eq {n r : ℕ}
    (hn : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    compBernoulliMatrix n r = bernoulliMatrix n r := by
  have hn3 : 3 ≤ n := by rcases hn with rfl | rfl | rfl | rfl <;> omega
  rw [compBernoulliMatrix, bernoulliMatrix_def]; ext j k; simp only [Matrix.of_apply]
  rw [compInvMod_eq_invMod (by omega) (mem_halfResidues_iff.mp k.2).2.2,
    compModRep_eq_modRep (by omega), compBernoulliTildeCoeff_eq hn hr1 hr4]

/-- Common integer denominator multiplier $D_r$ clearing denominators of $\widetilde{B}_j^{(r)}$
over $D_r n$ for $1 \le r \le 4$. -/
def compBernoulliDenom (r : ℕ) : ℤ :=
  match r with | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 15 | _ => 1

/-- Cleared-denominator integer summand inside $D_r n \widetilde{B}_j^{(r)}$ for $1 \le r \le 4$. -/
def compBernoulliTermInt (n r k : ℕ) : ℤ := match r with
  | 1 => -(2 * (k : ℤ) - n) | 2 => 6 * (k : ℤ) ^ 2 - 6 * k * n + (n : ℤ) ^ 2
  | 3 => -4 * (2 * (k : ℤ) ^ 3 - 3 * k ^ 2 * n + k * n ^ 2)
  | 4 => 2 * (30 * (k : ℤ) ^ 4 - 60 * k ^ 3 * n + 30 * k ^ 2 * n ^ 2 - n ^ 4) | _ => 0

/-- Cleared-denominator integer numerator $D_r n \widetilde{B}_j^{(r)}$ for $1 \le r \le 4$. -/
def compBernoulliTildeInt (n r j : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, compMu d *
    ∑ k ∈ (Finset.Icc 1 (if r % 2 = 1 then n - 1 else n)).filter
        (fun k ↦ Nat.gcd k n = d ∧ ((k : ℤ) - (j : ℤ)) % (n / d : ℕ) = 0),
      compBernoulliTermInt n r k

/-- Exact rational relation `compBernoulliTildeCoeff n r j = compBernoulliTildeInt / (D_r * n)`
for $0 < n$ and $1 \le r \le 4$. -/
theorem compBernoulliTildeCoeff_eq_div {n r j : ℕ} (hn : 0 < n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    compBernoulliTildeCoeff n r j =
      (compBernoulliTildeInt n r j : ℚ) / ((compBernoulliDenom r * (n : ℤ) : ℤ) : ℚ) := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmod_iff (d k : ℕ) :
      ((k : ℤ) ≡ (j : ℤ) [ZMOD (n / d : ℕ)]) ↔ ((k : ℤ) - (j : ℤ)) % (n / d : ℕ) = 0 := by
    rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub, Int.dvd_iff_emod_eq_zero]
  rw [compBernoulliTildeCoeff, compBernoulliTildeInt]; simp_rw [hmod_iff]
  rw [Finset.mul_sum, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Int.cast_mul]
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;>
  · simp [compBernoulli, compBernoulliTermInt, compBernoulliDenom]; field_simp [hnQ]; ring

/-! ### Reusable Reduction from Matrix-Vector Witnesses to $s_m^*, c_m^*$ Expansions -/

/-- Folded index in `{1, ..., n / 2}` mapping `2 * l` to `2 * l` or `n - 2 * l`. -/
def foldStarIdx (n l : ℕ) : ℕ := if 2 * l ≤ n / 2 then 2 * l else n - 2 * l

/-- Cosine reflection sign (`1` if `2 * l ≤ n / 2`, `-1` if `2 * l > n / 2`). -/
def foldStarSign (n l : ℕ) : ℤ := if 2 * l ≤ n / 2 then 1 else -1

private lemma foldStarIdx_mem_Icc {n l : ℕ} (hn : 3 ≤ n) (hl : l ∈ halfResidues n) :
    foldStarIdx n l ∈ Finset.Icc 1 (n / 2) := by
  have hpos := (pos_and_lt_of_mem_halfResidues hn hl).1
  have h2lt := two_mul_lt_of_mem_halfResidues hn hl
  rw [foldStarIdx, Finset.mem_Icc]; split_ifs <;> omega

private lemma sinRoot_eq_two_mul_sinStar_fold {n l : ℕ} (hn : 3 ≤ n) (hl : l ∈ halfResidues n) :
    sinRoot n (l : ℤ) = 2 * sinStar n (foldStarIdx n l : ℤ) := by
  have h2lt := two_mul_lt_of_mem_halfResidues hn hl
  rw [sinRoot_eq_two_mul_sinStar (by omega) (l : ℤ), foldStarIdx]
  split_ifs with hle
  · norm_cast
  · rw [show 2 * (l : ℤ) = ((n - (n - 2 * l) : ℕ) : ℤ) by omega, sinStar_sub (by omega) (by omega)]

private lemma cosRoot_eq_two_mul_cosStar_fold {n l : ℕ} (hn : 3 ≤ n) (hl : l ∈ halfResidues n) :
    cosRoot n (l : ℤ) = 2 * (foldStarSign n l : ℂ) * cosStar n (foldStarIdx n l : ℤ) := by
  have h2lt := two_mul_lt_of_mem_halfResidues hn hl
  rw [cosRoot_eq_two_mul_cosStar (by omega) (l : ℤ), foldStarSign, foldStarIdx]
  split_ifs with hle
  · push_cast; ring
  · rw [show 2 * (l : ℤ) = ((n - (n - 2 * l) : ℕ) : ℤ) by omega, cosStar_sub (by omega) (by omega)]
    push_cast; ring

/-- Rational coefficient of $s_m^*$ ($1 \le m \le n / 2$) from a witness vector `v` (odd $r$). -/
def oddStarCoeff (n : ℕ) (v : halfResidues n → ℚ) (m : ℕ) : ℚ :=
  ∑ l ∈ (halfResidues n).attach.filter (fun l ↦ foldStarIdx n l.1 = m),
    (-2 / (n : ℚ)) * ∑ j ∈ (halfResidues n).attach,
      v j * ((divCongrCount n ((j.1 : ℤ) * (l.1 : ℤ)) : ℚ) -
        (divCongrCount n (-(j.1 : ℤ) * (l.1 : ℤ)) : ℚ))

/-- Rational coefficient of $c_m^*$ ($1 \le m \le n / 2$) from a witness vector `v` (even $r$). -/
def evenStarCoeff (n : ℕ) (v : halfResidues n → ℚ) (m : ℕ) : ℚ :=
  ∑ l ∈ (halfResidues n).attach.filter (fun l ↦ foldStarIdx n l.1 = m),
    (2 * (foldStarSign n l.1 : ℚ) / (n : ℚ)) * ∑ j ∈ (halfResidues n).attach,
      v j * ((divCongrCount n ((j.1 : ℤ) * (l.1 : ℤ)) : ℚ) +
        (divCongrCount n (-(j.1 : ℤ) * (l.1 : ℤ)) : ℚ) + rhoParity n)

/-- Reusable odd-$r$ reduction: a rational witness `v` satisfying
`compBernoulliMatrix n r *ᵥ v = Pi.single ⟨1, _⟩ 1` determines $\widehat{\mathrm{ct}}_1^{(r)}$
as a $\mathbb{Q}$-linear combination of $s_m^*$ ($1 \le m \le n / 2$). -/
theorem invCotangentNum_one_eq_sum_sinStar_of_mulVec {n r : ℕ}
    (hn_mem : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) (hsq : Squarefree n)
    (hodd : Odd r) (hr4 : r ≤ 4) (v : halfResidues n → ℚ)
    (hv : compBernoulliMatrix n r *ᵥ v = Pi.single
      ⟨1, one_mem_halfResidues (by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega)⟩ 1) :
    invCotangentNum n r 1 =
      ∑ m ∈ Finset.Icc 1 (n / 2), (oddStarCoeff n v m : ℂ) * sinStar n (m : ℤ) := by
  have hn : 3 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
  have hr1 : 1 ≤ r := hodd.pos
  rw [compBernoulliMatrix_eq hn_mem hr1 hr4] at hv
  have hcol := invBernoulliMatrix_col_eq_of_mulVec hn hsq hr1 ⟨1, one_mem_halfResidues hn⟩ v hv
  rw [invCotangentNum_one_eq_sum_sinRoot_expanded hn hsq hodd, ← Finset.sum_attach (halfResidues n)]
  trans ∑ l ∈ (halfResidues n).attach,
      ((-2 / (n : ℚ) * ∑ j ∈ (halfResidues n).attach,
        v j * ((divCongrCount n ((j.1 : ℤ) * (l.1 : ℤ)) : ℚ) -
          (divCongrCount n (-(j.1 : ℤ) * (l.1 : ℤ)) : ℚ))) : ℚ) *
        sinStar n (foldStarIdx n l.1 : ℤ)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hcol, sinRoot_eq_two_mul_sinStar_fold hn l.2]; push_cast; ring
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (n / 2))
    (g := fun l : halfResidues n ↦ foldStarIdx n l.1) (fun l _ ↦ foldStarIdx_mem_Icc hn l.2)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [oddStarCoeff, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]

/-- Reusable even-$r$ reduction: a rational witness `v` satisfying
`compBernoulliMatrix n r *ᵥ v = Pi.single ⟨1, _⟩ 1` determines $\widehat{\mathrm{ct}}_1^{(r)}$
as a $\mathbb{Q}$-linear combination of $c_m^*$ ($1 \le m \le n / 2$). -/
theorem invCotangentNum_one_eq_sum_cosStar_of_mulVec {n r : ℕ}
    (hn_mem : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) (hsq : Squarefree n)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (heven : Even r) (v : halfResidues n → ℚ)
    (hv : compBernoulliMatrix n r *ᵥ v = Pi.single
      ⟨1, one_mem_halfResidues (by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega)⟩ 1) :
    invCotangentNum n r 1 =
      ∑ m ∈ Finset.Icc 1 (n / 2), (evenStarCoeff n v m : ℂ) * cosStar n (m : ℤ) := by
  have hn : 3 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
  rw [compBernoulliMatrix_eq hn_mem hr1 hr4] at hv
  have hcol := invBernoulliMatrix_col_eq_of_mulVec hn hsq hr1 ⟨1, one_mem_halfResidues hn⟩ v hv
  rw [invCotangentNum_one_eq_sum_cosRoot_expanded hn hsq hr1 heven,
    ← Finset.sum_attach (halfResidues n)]
  trans ∑ l ∈ (halfResidues n).attach,
      ((2 * (foldStarSign n l.1 : ℚ) / (n : ℚ) * ∑ j ∈ (halfResidues n).attach,
        v j * ((divCongrCount n ((j.1 : ℤ) * (l.1 : ℤ)) : ℚ) +
          (divCongrCount n (-(j.1 : ℤ) * (l.1 : ℤ)) : ℚ) + rhoParity n)) : ℚ) *
        cosStar n (foldStarIdx n l.1 : ℤ)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hcol, cosRoot_eq_two_mul_cosStar_fold hn l.2]; push_cast; ring
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (n / 2))
    (g := fun l : halfResidues n ↦ foldStarIdx n l.1) (fun l _ ↦ foldStarIdx_mem_Icc hn l.2)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evenStarCoeff, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]

private lemma sum_attach_filter_eq {M : Type*} [AddCommMonoid M] (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] (f : ℕ → M) :
    ∑ x ∈ s.attach.filter (fun x ↦ p x.1), f x.1 = ∑ x ∈ s.filter p, f x :=
  Finset.sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ ↦ Subtype.ext)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Integer numerator of the $s_m^*$ coefficient ($1 \le m \le n/2$) over `n * vDen` (odd $r$). -/
def oddStarInt (n : ℕ) (vNum : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ l ∈ (halfResidues n).filter (fun l ↦ foldStarIdx n l = m),
    -2 * ∑ j ∈ halfResidues n,
      vNum j * ((divCongrCount n ((j : ℤ) * (l : ℤ)) : ℤ) -
        (divCongrCount n (-(j : ℤ) * (l : ℤ)) : ℤ))

/-- Integer numerator of the $c_m^*$ coefficient ($1 \le m \le n/2$) over `n * vDen` (even $r$). -/
def evenStarInt (n : ℕ) (vNum : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ l ∈ (halfResidues n).filter (fun l ↦ foldStarIdx n l = m),
    2 * foldStarSign n l * ∑ j ∈ halfResidues n,
      vNum j * ((divCongrCount n ((j : ℤ) * (l : ℤ)) : ℤ) +
        (divCongrCount n (-(j : ℤ) * (l : ℤ)) : ℤ) + if Odd n then 2 else 4)

/-- Integer-witness verification of `compBernoulliMatrix n r *ᵥ v = Pi.single ⟨1, _⟩ 1`. -/
theorem compBernoulliMatrix_mulVec_of_int {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (vNum : ℕ → ℤ) (vDen : ℕ) (hvDen : 0 < vDen)
    (hcheck : ∀ j ∈ halfResidues n,
      (∑ k ∈ halfResidues n,
        compBernoulliTildeInt n r (compModRep n ((j : ℤ) * (compInvMod n k : ℤ))) * vNum k) =
        if j = 1 then compBernoulliDenom r * (n : ℤ) * (vDen : ℤ) else 0) :
    compBernoulliMatrix n r *ᵥ (fun j : halfResidues n ↦ (vNum j.1 : ℚ) / (vDen : ℚ)) =
      Pi.single ⟨1, one_mem_halfResidues hn⟩ 1 := by
  ext j; dsimp only [Matrix.mulVec, dotProduct]
  rw [compBernoulliMatrix]; simp only [Matrix.of_apply]
  simp_rw [compBernoulliTildeCoeff_eq_div (n := n) (by omega) hr1 hr4, div_mul_div_comm]
  rw [← Finset.sum_div, Finset.sum_coe_sort (halfResidues n) (fun k ↦
    (compBernoulliTildeInt n r (compModRep n ((j.1 : ℤ) * (compInvMod n k : ℤ))) : ℚ) *
      (vNum k : ℚ))]
  have hnum : (∑ k ∈ halfResidues n,
      (compBernoulliTildeInt n r (compModRep n ((j.1 : ℤ) * (compInvMod n k : ℤ))) : ℚ) *
        (vNum k : ℚ)) =
      ((if j.1 = 1 then compBernoulliDenom r * (n : ℤ) * (vDen : ℤ) else 0 : ℤ) : ℚ) := by
    rw [← hcheck j.1 j.2]; push_cast; rfl
  have hden0 : (((compBernoulliDenom r * (n : ℤ) : ℤ) : ℚ) * (vDen : ℚ)) ≠ 0 := by
    have hd : compBernoulliDenom r ≠ 0 := by
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;>
        simp [compBernoulliDenom]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero hd (by omega))) (by positivity)
  rw [hnum]
  by_cases hj1 : j.1 = 1
  · rw [ite_eq_left hj1, show j = ⟨1, one_mem_halfResidues hn⟩ from Subtype.ext hj1,
      Pi.single_eq_same]; push_cast at hden0 ⊢; exact div_self hden0
  · rw [ite_eq_right hj1, Pi.single_eq_of_ne (fun h ↦ hj1 (congrArg Subtype.val h)),
      Int.cast_zero, zero_div]

private lemma rat_eq_of_cross_mul {n vDen : ℕ} (hn : 3 ≤ n) (hvDen : 0 < vDen)
    {num cNum cDen : ℤ} (hcDen : cDen ≠ 0) (hc : num * cDen = cNum * ((n : ℤ) * (vDen : ℤ))) :
    (num : ℚ) / (((n : ℤ) * (vDen : ℤ) : ℤ) : ℚ) = (cNum : ℚ) / (cDen : ℚ) := by
  have hce : (num : ℚ) * (cDen : ℚ) = (cNum : ℚ) * ((n : ℚ) * (vDen : ℚ)) := by exact_mod_cast hc
  push_cast
  exact (div_eq_div_iff (mul_ne_zero (by positivity) (by positivity))
    (Int.cast_ne_zero.mpr hcDen)).mpr hce

/-- Odd-$r$ witness verification reducing $\widehat{\mathrm{ct}}_1^{(r)}$ directly to integer
matrix-vector and coefficient cross-multiplication checks. -/
theorem invCotangentNum_one_eq_sum_sinStar_of_int {n r : ℕ}
    (hn_mem : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) (hsq : Squarefree n)
    (hodd : Odd r) (hr4 : r ≤ 4) (vNum : ℕ → ℤ) (vDen : ℕ) (hvDen : 0 < vDen)
    (hcheck : ∀ j ∈ halfResidues n,
      (∑ k ∈ halfResidues n,
        compBernoulliTildeInt n r (compModRep n ((j : ℤ) * (compInvMod n k : ℤ))) * vNum k) =
        if j = 1 then compBernoulliDenom r * (n : ℤ) * (vDen : ℤ) else 0)
    (cNum cDen : ℕ → ℤ) (hcDen : ∀ m ∈ Finset.Icc 1 (n / 2), cDen m ≠ 0)
    (hc : ∀ m ∈ Finset.Icc 1 (n / 2),
      oddStarInt n vNum m * cDen m = cNum m * ((n : ℤ) * (vDen : ℤ))) :
    invCotangentNum n r 1 =
      ∑ m ∈ Finset.Icc 1 (n / 2), ((cNum m : ℂ) / (cDen m : ℂ)) * sinStar n (m : ℤ) := by
  have hn : 3 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
  have hv := compBernoulliMatrix_mulVec_of_int hn hodd.pos hr4 vNum vDen hvDen hcheck
  rw [invCotangentNum_one_eq_sum_sinStar_of_mulVec hn_mem hsq hodd hr4 _ hv]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; congr 1
  let g : ℕ → ℕ → ℚ := fun l j ↦ ((vNum j : ℚ) / (vDen : ℚ)) *
    ((divCongrCount n ((j : ℤ) * (l : ℤ)) : ℚ) - (divCongrCount n (-(j : ℤ) * (l : ℤ)) : ℚ))
  let h : ℕ → ℚ := fun l ↦ ((-2 * ∑ j ∈ halfResidues n, vNum j *
    ((divCongrCount n ((j : ℤ) * (l : ℤ)) : ℤ) -
      (divCongrCount n (-(j : ℤ) * (l : ℤ)) : ℤ)) : ℤ) : ℚ) /
    (((n : ℤ) * (vDen : ℤ) : ℤ) : ℚ)
  have hinner (l : ℕ) : (-2 / (n : ℚ)) * ∑ j ∈ (halfResidues n).attach, g l j.1 = h l := by
    rw [Finset.sum_attach (halfResidues n) (g l)]; simp_rw [g, div_mul_eq_mul_div]
    rw [← Finset.sum_div, mul_div_assoc', div_div]; dsimp only [h]; push_cast; ring
  have hcoeff : oddStarCoeff n (fun j : halfResidues n ↦ (vNum j.1 : ℚ) / (vDen : ℚ)) m =
      (oddStarInt n vNum m : ℚ) / (((n : ℤ) * (vDen : ℤ) : ℤ) : ℚ) := by
    change ∑ l ∈ (halfResidues n).attach.filter (fun l ↦ foldStarIdx n l.1 = m),
      ((-2 / (n : ℚ)) * ∑ j ∈ (halfResidues n).attach, g l.1 j.1) = _
    simp_rw [hinner]
    rw [sum_attach_filter_eq (halfResidues n) (fun l ↦ foldStarIdx n l = m) h,
      ← Finset.sum_div, oddStarInt]; push_cast; rfl
  rw [hcoeff, rat_eq_of_cross_mul hn hvDen (hcDen m hm) (hc m hm)]; push_cast; rfl

/-- Even-$r$ witness verification reducing $\widehat{\mathrm{ct}}_1^{(r)}$ directly to integer
matrix-vector and coefficient cross-multiplication checks. -/
theorem invCotangentNum_one_eq_sum_cosStar_of_int {n r : ℕ}
    (hn_mem : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) (hsq : Squarefree n)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (heven : Even r) (vNum : ℕ → ℤ) (vDen : ℕ) (hvDen : 0 < vDen)
    (hcheck : ∀ j ∈ halfResidues n,
      (∑ k ∈ halfResidues n,
        compBernoulliTildeInt n r (compModRep n ((j : ℤ) * (compInvMod n k : ℤ))) * vNum k) =
        if j = 1 then compBernoulliDenom r * (n : ℤ) * (vDen : ℤ) else 0)
    (cNum cDen : ℕ → ℤ) (hcDen : ∀ m ∈ Finset.Icc 1 (n / 2), cDen m ≠ 0)
    (hc : ∀ m ∈ Finset.Icc 1 (n / 2),
      evenStarInt n vNum m * cDen m = cNum m * ((n : ℤ) * (vDen : ℤ))) :
    invCotangentNum n r 1 =
      ∑ m ∈ Finset.Icc 1 (n / 2), ((cNum m : ℂ) / (cDen m : ℂ)) * cosStar n (m : ℤ) := by
  have hn : 3 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
  have hv := compBernoulliMatrix_mulVec_of_int hn hr1 hr4 vNum vDen hvDen hcheck
  rw [invCotangentNum_one_eq_sum_cosStar_of_mulVec hn_mem hsq hr1 hr4 heven _ hv]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; congr 1
  have hrho : rhoParity n = ((if Odd n then (2 : ℤ) else 4 : ℤ) : ℚ) := by
    rw [rhoParity_def]; split_ifs <;> norm_num
  let g : ℕ → ℕ → ℚ := fun l j ↦ ((vNum j : ℚ) / (vDen : ℚ)) *
    ((divCongrCount n ((j : ℤ) * (l : ℤ)) : ℚ) +
      (divCongrCount n (-(j : ℤ) * (l : ℤ)) : ℚ) + rhoParity n)
  let h : ℕ → ℚ := fun l ↦ ((2 * foldStarSign n l * ∑ j ∈ halfResidues n, vNum j *
    ((divCongrCount n ((j : ℤ) * (l : ℤ)) : ℤ) +
      (divCongrCount n (-(j : ℤ) * (l : ℤ)) : ℤ) + if Odd n then 2 else 4) : ℤ) : ℚ) /
    (((n : ℤ) * (vDen : ℤ) : ℤ) : ℚ)
  have hinner (l : ℕ) :
      (2 * (foldStarSign n l : ℚ) / (n : ℚ)) * ∑ j ∈ (halfResidues n).attach, g l j.1 = h l := by
    rw [Finset.sum_attach (halfResidues n) (g l)]; simp_rw [g, hrho, div_mul_eq_mul_div]
    rw [← Finset.sum_div, mul_div_assoc', div_div]; dsimp only [h]; push_cast; ring
  have hcoeff : evenStarCoeff n (fun j : halfResidues n ↦ (vNum j.1 : ℚ) / (vDen : ℚ)) m =
      (evenStarInt n vNum m : ℚ) / (((n : ℤ) * (vDen : ℤ) : ℤ) : ℚ) := by
    change ∑ l ∈ (halfResidues n).attach.filter (fun l ↦ foldStarIdx n l.1 = m),
      ((2 * (foldStarSign n l.1 : ℚ) / (n : ℚ)) * ∑ j ∈ (halfResidues n).attach, g l.1 j.1) = _
    simp_rw [hinner]
    rw [sum_attach_filter_eq (halfResidues n) (fun l ↦ foldStarIdx n l = m) h,
      ← Finset.sum_div, evenStarInt]; push_cast; rfl
  rw [hcoeff, rat_eq_of_cross_mul hn hvDen (hcDen m hm) (hc m hm)]; push_cast; rfl

/-! ### Explicit Section 4 Examples ($11 \le n \le 15$, $1 \le r \le 4$) -/

private lemma squarefree_of_mem {n : ℕ} (hn : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15) :
    Squarefree n := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact (by decide : Nat.Prime 11).squarefree
  · exact (by decide : Nat.Prime 13).squarefree
  · exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 7)).mpr
      ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 7).squarefree⟩
  · exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩

private lemma sinStar_ex (n r : ℕ) (vNum : ℕ → ℤ) (vDen : ℕ) (cNum cDen : ℕ → ℤ)
    (hn : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by decide) (hodd : Odd r := by decide)
    (hr4 : r ≤ 4 := by decide) (hvDen : 0 < vDen := by decide)
    (hcheck : ∀ j ∈ halfResidues n, (∑ k ∈ halfResidues n,
      compBernoulliTildeInt n r (compModRep n ((j : ℤ) * (compInvMod n k : ℤ))) * vNum k) =
      if j = 1 then compBernoulliDenom r * (n : ℤ) * (vDen : ℤ) else 0 := by decide)
    (hcDen : ∀ m ∈ Finset.Icc 1 (n / 2), cDen m ≠ 0 := by decide)
    (hc : ∀ m ∈ Finset.Icc 1 (n / 2),
      oddStarInt n vNum m * cDen m = cNum m * ((n : ℤ) * (vDen : ℤ)) := by decide) :
    invCotangentNum n r 1 =
      ∑ m ∈ Finset.Icc 1 (n / 2), ((cNum m : ℂ) / (cDen m : ℂ)) * sinStar n (m : ℤ) :=
  invCotangentNum_one_eq_sum_sinStar_of_int hn (squarefree_of_mem hn) hodd hr4 vNum vDen hvDen
    hcheck cNum cDen hcDen hc

private lemma cosStar_ex (n r : ℕ) (vNum : ℕ → ℤ) (vDen : ℕ) (cNum cDen : ℕ → ℤ)
    (hn : n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by decide) (hr1 : 1 ≤ r := by decide)
    (hr4 : r ≤ 4 := by decide) (heven : Even r := by decide) (hvDen : 0 < vDen := by decide)
    (hcheck : ∀ j ∈ halfResidues n, (∑ k ∈ halfResidues n,
      compBernoulliTildeInt n r (compModRep n ((j : ℤ) * (compInvMod n k : ℤ))) * vNum k) =
      if j = 1 then compBernoulliDenom r * (n : ℤ) * (vDen : ℤ) else 0 := by decide)
    (hcDen : ∀ m ∈ Finset.Icc 1 (n / 2), cDen m ≠ 0 := by decide)
    (hc : ∀ m ∈ Finset.Icc 1 (n / 2),
      evenStarInt n vNum m * cDen m = cNum m * ((n : ℤ) * (vDen : ℤ)) := by decide) :
    invCotangentNum n r 1 =
      ∑ m ∈ Finset.Icc 1 (n / 2), ((cNum m : ℂ) / (cDen m : ℂ)) * cosStar n (m : ℤ) :=
  invCotangentNum_one_eq_sum_cosStar_of_int hn (squarefree_of_mem hn) hr1 hr4 heven vNum vDen
    hvDen hcheck cNum cDen hcDen hc

private lemma sum_Icc_5 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 5, f m = f 1 + f 2 + f 3 + f 4 + f 5 := by simp [Finset.sum_Icc_succ_top]

private lemma sum_Icc_6 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 6, f m = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Finset.sum_Icc_succ_top]

private lemma sum_Icc_7 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 7, f m = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Finset.sum_Icc_succ_top]

/-- Explicit evaluation for $n = 11, r = 1$:
$\widehat{\mathrm{ct}}_1^{(1)} = -s_1^*/11 - s_2^*/11 - s_4^*/11 - s_5^*/11$. -/
theorem invCotangentNum_11_1 :
    invCotangentNum 11 1 1 =
      (-1 / 11 : ℂ) * sinStar 11 1 - (1 / 11 : ℂ) * sinStar 11 2 -
        (1 / 11 : ℂ) * sinStar 11 4 - (1 / 11 : ℂ) * sinStar 11 5 := by
  rw [sinStar_ex 11 1 (fun | 1 => 1 | 2 => -1 | 4 => 1 | 5 => -1 | _ => 0) 2
    (fun | 1 | 2 | 4 | 5 => -1 | _ => 0) (fun _ ↦ 11), sum_Icc_5]; norm_num; ring

/-- Explicit evaluation for $n = 11, r = 2$:
$\widehat{\mathrm{ct}}_1^{(2)} = 13 c_1^*/275 + 9 c_2^*/550 + 21 c_3^*/550 - 3 c_4^*/275 +
c_5^*/50$. -/
theorem invCotangentNum_11_2 :
    invCotangentNum 11 2 1 =
      (13 / 275 : ℂ) * cosStar 11 1 + (9 / 550 : ℂ) * cosStar 11 2 +
        (21 / 550 : ℂ) * cosStar 11 3 - (3 / 275 : ℂ) * cosStar 11 4 +
        (1 / 50 : ℂ) * cosStar 11 5 := by
  rw [cosStar_ex 11 2 (fun | 1 => 19 | 2 => -16 | 3 => -11 | 4 => -1 | 5 => 4 | _ => 0) 100
    (fun | 1 => 13 | 2 => 9 | 3 => 21 | 4 => -3 | 5 => 1 | _ => 0)
    (fun | 1 => 275 | 2 | 3 => 550 | 4 => 275 | 5 => 50 | _ => 1), sum_Icc_5]; norm_num; ring

/-- Explicit evaluation for $n = 11, r = 3$:
$\widehat{\mathrm{ct}}_1^{(3)} = 79 s_1^*/42933 + 409 s_2^*/171732 + 41 s_3^*/15612 +
161 s_4^*/42933 + 769 s_5^*/171732$. -/
theorem invCotangentNum_11_3 :
    invCotangentNum 11 3 1 =
      (79 / 42933 : ℂ) * sinStar 11 1 + (409 / 171732 : ℂ) * sinStar 11 2 +
        (41 / 15612 : ℂ) * sinStar 11 3 + (161 / 42933 : ℂ) * sinStar 11 4 +
        (769 / 171732 : ℂ) * sinStar 11 5 := by
  rw [sinStar_ex 11 3 (fun | 1 => -409 | 2 => 316 | 3 => -451 | 4 => -769 | 5 => 644 | _ => 0)
    31224 (fun | 1 => 79 | 2 => 409 | 3 => 41 | 4 => 161 | 5 => 769 | _ => 0)
    (fun | 1 | 4 => 42933 | 2 | 5 => 171732 | 3 => 15612 | _ => 1), sum_Icc_5]; norm_num

/-- Explicit evaluation for $n = 11, r = 4$:
$\widehat{\mathrm{ct}}_1^{(4)} = -431305 c_1^*/568881181 + 27303 c_2^*/4551049448 -
2923827 c_3^*/4551049448 + 256209 c_4^*/1137762362 - 1899515 c_5^*/4551049448$. -/
theorem invCotangentNum_11_4 :
    invCotangentNum 11 4 1 =
      (-431305 / 568881181 : ℂ) * cosStar 11 1 + (27303 / 4551049448 : ℂ) * cosStar 11 2 -
        (2923827 / 4551049448 : ℂ) * cosStar 11 3 + (256209 / 1137762362 : ℂ) * cosStar 11 4 -
        (1899515 / 4551049448 : ℂ) * cosStar 11 5 := by
  rw [cosStar_ex 11 4 (fun
      | 1 => -1668319 | 2 => 1754818 | 3 => 1228205 | 4 => 203893 | 5 => -670786 | _ => 0)
    827463536
    (fun | 1 => -431305 | 2 => 27303 | 3 => -2923827 | 4 => 256209 | 5 => -1899515 | _ => 0)
    (fun | 1 => 568881181 | 2 | 3 | 5 => 4551049448 | 4 => 1137762362 | _ => 1), sum_Icc_5]
  norm_num; ring

/-- Explicit evaluation for $n = 13, r = 1$:
$\widehat{\mathrm{ct}}_1^{(1)} = -s_2^*/13 - s_3^*/13 - s_5^*/13 - s_6^*/13$. -/
theorem invCotangentNum_13_1 :
    invCotangentNum 13 1 1 =
      (-1 / 13 : ℂ) * sinStar 13 2 - (1 / 13 : ℂ) * sinStar 13 3 -
        (1 / 13 : ℂ) * sinStar 13 5 - (1 / 13 : ℂ) * sinStar 13 6 := by
  rw [sinStar_ex 13 1 (fun | 1 => 1 | 3 => -1 | 4 => -1 | 5 => -1 | _ => 0) 2
    (fun | 2 | 3 | 5 | 6 => -1 | _ => 0) (fun _ ↦ 13), sum_Icc_6]; norm_num; ring

/-- Explicit evaluation for $n = 13, r = 2$:
$\widehat{\mathrm{ct}}_1^{(2)} = 103 c_1^*/3458 + 37 c_2^*/3458 + 75 c_3^*/3458 - 6 c_4^*/1729 +
34 c_5^*/1729 - c_6^*/133$. -/
theorem invCotangentNum_13_2 :
    invCotangentNum 13 2 1 =
      (103 / 3458 : ℂ) * cosStar 13 1 + (37 / 3458 : ℂ) * cosStar 13 2 +
        (75 / 3458 : ℂ) * cosStar 13 3 - (6 / 1729 : ℂ) * cosStar 13 4 +
        (34 / 1729 : ℂ) * cosStar 13 5 - (1 / 133 : ℂ) * cosStar 13 6 := by
  rw [cosStar_ex 13 2
    (fun | 1 => 75 | 2 => -65 | 3 => -30 | 4 => 12 | 5 => -37 | 6 => 26 | _ => 0) 532
    (fun | 1 => 103 | 2 => 37 | 3 => 75 | 4 => -6 | 5 => 34 | 6 => -1 | _ => 0)
    (fun | 1 | 2 | 3 => 3458 | 4 | 5 => 1729 | 6 => 133 | _ => 1), sum_Icc_6]; norm_num; ring

/-- Explicit evaluation for $n = 13, r = 3$:
$\widehat{\mathrm{ct}}_1^{(3)} = 17 s_1^*/81252 + 135 s_2^*/117364 + 1775 s_3^*/1056276 +
32 s_4^*/20313 + 167 s_5^*/88023 + 203 s_6^*/88023$. -/
theorem invCotangentNum_13_3 :
    invCotangentNum 13 3 1 =
      (17 / 81252 : ℂ) * sinStar 13 1 + (135 / 117364 : ℂ) * sinStar 13 2 +
        (1775 / 1056276 : ℂ) * sinStar 13 3 + (32 / 20313 : ℂ) * sinStar 13 4 +
        (167 / 88023 : ℂ) * sinStar 13 5 + (203 / 88023 : ℂ) * sinStar 13 6 := by
  rw [sinStar_ex 13 3
    (fun | 1 => -1215 | 2 => 221 | 3 => 2004 | 4 => 2436 | 5 => 1775 | 6 => 1664 | _ => 0) 162504
    (fun | 1 => 17 | 2 => 135 | 3 => 1775 | 4 => 32 | 5 => 167 | 6 => 203 | _ => 0)
    (fun | 1 => 81252 | 2 => 117364 | 3 => 1056276 | 4 => 20313 | 5 | 6 => 88023 | _ => 1),
    sum_Icc_6]; norm_num

/-- Full explicit expansion for $n = 13, r = 4$:
$\widehat{\mathrm{ct}}_1^{(4)} = -\frac{186961973}{560088713912} c_1^* -
\frac{210809}{43083747224} c_2^* - \frac{160634787}{560088713912} c_3^* +
\frac{4927548}{70011089239} c_4^* - \frac{9196427}{40006336708} c_5^* +
\frac{1448113}{10770936806} c_6^*$. -/
theorem invCotangentNum_13_4 :
    invCotangentNum 13 4 1 =
      (-186961973 / 560088713912 : ℂ) * cosStar 13 1 -
        (210809 / 43083747224 : ℂ) * cosStar 13 2 -
        (160634787 / 560088713912 : ℂ) * cosStar 13 3 +
        (4927548 / 70011089239 : ℂ) * cosStar 13 4 -
        (9196427 / 40006336708 : ℂ) * cosStar 13 5 +
        (1448113 / 10770936806 : ℂ) * cosStar 13 6 := by
  rw [cosStar_ex 13 4 (fun
      | 1 => -93252591 | 2 => 96449899 | 3 => 38237904 | 4 => -15210198 | 5 => 70122713
      | 6 => -51091690 | _ => 0) 86167494448
    (fun
      | 1 => -186961973 | 2 => -210809 | 3 => -160634787 | 4 => 4927548 | 5 => -9196427
      | 6 => 1448113 | _ => 0)
    (fun
      | 1 | 3 => 560088713912 | 2 => 43083747224 | 4 => 70011089239 | 5 => 40006336708
      | 6 => 10770936806 | _ => 1), sum_Icc_6]; norm_num; ring

/-- $\mathbb{Q}$-linear independence of $\{c_1^*, \dots, c_6^*\}$ for $n = 13$. -/
theorem linearIndependent_cosStar_13 :
    LinearIndependent ℚ (fun m : Finset.Icc (1 : ℕ) 6 ↦ cosStar 13 (m.1 : ℤ)) := by
  have hhn : 3 ≤ 13 := by omega
  rw [linearIndependent_iff_card_eq_finrank_span]
  refine le_antisymm ?_ (finrank_range_le_card _)
  let S : Submodule ℚ ℂ :=
    Submodule.span ℚ (Set.range fun m : Finset.Icc (1 : ℕ) 6 ↦ cosStar 13 (m.1 : ℤ))
  have : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hmem_cosRoot (l : halfResidues 13) : cosRoot 13 (l.1 : ℤ) ∈ S := by
    rw [cosRoot_eq_two_mul_cosStar_fold hhn l.2]
    let m : Finset.Icc (1 : ℕ) 6 := ⟨foldStarIdx 13 l.1, foldStarIdx_mem_Icc hhn l.2⟩
    have hsmul : (2 * (foldStarSign 13 l.1 : ℂ)) * cosStar 13 (m.1 : ℤ) =
        ((2 * foldStarSign 13 l.1 : ℚ) • cosStar 13 (m.1 : ℤ)) := by
      rw [Rat.smul_def]; push_cast; rfl
    exact hsmul ▸ S.smul_mem _ (Submodule.subset_span ⟨m, rfl⟩)
  have hmem_cot (k : halfResidues 13) : cotangentNum 13 2 (k.1 : ℤ) ∈ S := by
    have hcop : IsCoprime (k.1 : ℤ) 13 := (mem_halfResidues_iff.mp k.2).2.2.isCoprime
    rw [cotangentNum_eq_sum_cosRoot hhn (squarefree_of_mem (by decide)) (by omega) (by decide) hcop]
    refine Submodule.sum_mem S fun l hl ↦ ?_
    have hsmul : (bernoulliTildeCoeff 13 2 (modRep 13 ((l : ℤ) * (invMod 13 k.1 : ℤ))) : ℂ) *
        cosRoot 13 (l : ℤ) =
        (bernoulliTildeCoeff 13 2 (modRep 13 ((l : ℤ) * (invMod 13 k.1 : ℤ)))) •
          cosRoot 13 (l : ℤ) := by rw [Rat.smul_def]
    exact hsmul ▸ S.smul_mem _ (hmem_cosRoot ⟨l, hl⟩)
  let V : Submodule ℚ ℂ :=
    Submodule.span ℚ (Set.range fun k : halfResidues 13 ↦ cotangentNum 13 2 (k.1 : ℤ))
  have hfin_le := Submodule.finrank_mono
    (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmem_cot k) : V ≤ S)
  rw [finrank_span_eq_card (linearIndependent_cotangentNum hhn (by omega)),
    (by decide : Fintype.card (halfResidues 13) = 6)] at hfin_le
  rwa [(by decide : Fintype.card (Finset.Icc (1 : ℕ) 6) = 6)]

/-- Unique extraction of the $c_1^*$ coefficient for $n = 13, r = 4$: in any expansion
$\widehat{\mathrm{ct}}_1^{(4)} = \sum_{m=1}^6 c_m c_m^*$ with $c_m \in \mathbb{Q}$, the
coefficient of $c_1^*$ is $-186961973 / 560088713912$. -/
theorem invCotangentNum_13_4_cosStar_one_coeff (c : ℕ → ℚ)
    (hc : invCotangentNum 13 4 1 =
      ∑ m ∈ Finset.Icc (1 : ℕ) 6, (c m : ℂ) * cosStar 13 (m : ℤ)) :
    c 1 = -186961973 / 560088713912 := by
  let c0 : ℕ → ℚ := fun
    | 1 => -186961973 / 560088713912 | 2 => -210809 / 43083747224
    | 3 => -160634787 / 560088713912 | 4 => 4927548 / 70011089239
    | 5 => -9196427 / 40006336708 | 6 => 1448113 / 10770936806 | _ => 0
  have hfull : invCotangentNum 13 4 1 =
      ∑ m ∈ Finset.Icc (1 : ℕ) 6, (c0 m : ℂ) * cosStar 13 (m : ℤ) := by
    rw [invCotangentNum_13_4, sum_Icc_6]; dsimp only [c0]; push_cast; ring
  have hdiff : ∑ m : Finset.Icc (1 : ℕ) 6, (c m.1 - c0 m.1) • cosStar 13 (m.1 : ℤ) = 0 := by
    rw [Finset.sum_coe_sort (Finset.Icc (1 : ℕ) 6) (fun m ↦ (c m - c0 m) • cosStar 13 (m : ℤ))]
    simp_rw [Rat.smul_def, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, ← hc, ← hfull, sub_self]
  have hzero := (Fintype.linearIndependent_iff.mp linearIndependent_cosStar_13)
    (fun m ↦ c m.1 - c0 m.1) hdiff ⟨1, by decide⟩
  exact sub_eq_zero.mp hzero

/-- Explicit evaluation for $n = 14, r = 1$:
$\widehat{\mathrm{ct}}_1^{(1)} = -s_4^*/7 - s_6^*/7$. -/
theorem invCotangentNum_14_1 :
    invCotangentNum 14 1 1 =
      (-1 / 7 : ℂ) * sinStar 14 4 - (1 / 7 : ℂ) * sinStar 14 6 := by
  rw [sinStar_ex 14 1 (fun | 3 => 1 | 5 => 1 | _ => 0) 2
    (fun | 4 | 6 => -1 | _ => 0) (fun _ ↦ 7), sum_Icc_7]; norm_num; ring

/-- Explicit evaluation for $n = 14, r = 2$:
$\widehat{\mathrm{ct}}_1^{(2)} = 13 c_2^*/252 - c_4^*/252 + c_6^*/36$. -/
theorem invCotangentNum_14_2 :
    invCotangentNum 14 2 1 =
      (13 / 252 : ℂ) * cosStar 14 2 - (1 / 252 : ℂ) * cosStar 14 4 +
        (1 / 36 : ℂ) * cosStar 14 6 := by
  rw [cosStar_ex 14 2 (fun | 1 => 7 | 3 => -5 | 5 => 1 | _ => 0) 72
    (fun | 2 => 13 | 4 => -1 | 6 => 1 | _ => 0) (fun | 2 | 4 => 252 | 6 => 36 | _ => 1),
    sum_Icc_7]; norm_num; ring

/-- Explicit evaluation for $n = 14, r = 3$:
$\widehat{\mathrm{ct}}_1^{(3)} = 3 s_2^*/2336 + 43 s_4^*/16352 + 51 s_6^*/16352$. -/
theorem invCotangentNum_14_3 :
    invCotangentNum 14 3 1 =
      (3 / 2336 : ℂ) * sinStar 14 2 + (43 / 16352 : ℂ) * sinStar 14 4 +
        (51 / 16352 : ℂ) * sinStar 14 6 := by
  rw [sinStar_ex 14 3 (fun | 1 => -21 | 3 => -43 | 5 => -51 | _ => 0) 4672
    (fun | 2 => 3 | 4 => 43 | 6 => 51 | _ => 0) (fun | 2 => 2336 | 4 | 6 => 16352 | _ => 1),
    sum_Icc_7]; norm_num

/-- Explicit evaluation for $n = 14, r = 4$:
$\widehat{\mathrm{ct}}_1^{(4)} = -11839 c_2^*/25880400 + 2239 c_4^*/25880400 -
7489 c_6^*/25880400$. -/
theorem invCotangentNum_14_4 :
    invCotangentNum 14 4 1 =
      (-11839 / 25880400 : ℂ) * cosStar 14 2 + (2239 / 25880400 : ℂ) * cosStar 14 4 -
        (7489 / 25880400 : ℂ) * cosStar 14 6 := by
  rw [cosStar_ex 14 4 (fun | 1 => -5677 | 3 => 3923 | 5 => -1327 | _ => 0) 7394400
    (fun | 2 => -11839 | 4 => 2239 | 6 => -7489 | _ => 0) (fun _ ↦ 25880400), sum_Icc_7]
  norm_num; ring

/-- Explicit evaluation for $n = 15, r = 1$:
$\widehat{\mathrm{ct}}_1^{(1)} = -s_1^*/6 - s_2^*/10 - s_4^*/30 - s_7^*/10$. -/
theorem invCotangentNum_15_1 :
    invCotangentNum 15 1 1 =
      (-1 / 6 : ℂ) * sinStar 15 1 - (1 / 10 : ℂ) * sinStar 15 2 -
        (1 / 30 : ℂ) * sinStar 15 4 - (1 / 10 : ℂ) * sinStar 15 7 := by
  rw [sinStar_ex 15 1 (fun | 1 => 1 | 2 => -1 | 4 => 1 | 7 => -1 | _ => 0) 4
    (fun | 1 | 2 | 4 | 7 => -1 | _ => 0) (fun | 1 => 6 | 2 | 7 => 10 | 4 => 30 | _ => 1),
    sum_Icc_7]; norm_num; ring

/-- Explicit evaluation for $n = 15, r = 2$:
$\widehat{\mathrm{ct}}_1^{(2)} = c_1^*/192 + 7 c_2^*/192 + 11 c_4^*/960 - 19 c_7^*/960$. -/
theorem invCotangentNum_15_2 :
    invCotangentNum 15 2 1 =
      (1 / 192 : ℂ) * cosStar 15 1 + (7 / 192 : ℂ) * cosStar 15 2 +
        (11 / 960 : ℂ) * cosStar 15 4 - (19 / 960 : ℂ) * cosStar 15 7 := by
  rw [cosStar_ex 15 2 (fun | 1 => 13 | 2 => -11 | 4 => -3 | 7 => 5 | _ => 0) 128
    (fun | 1 => 1 | 2 => 7 | 4 => 11 | 7 => -19 | _ => 0)
    (fun | 1 | 2 => 192 | 4 | 7 => 960 | _ => 1), sum_Icc_7]; norm_num; ring

/-- Explicit evaluation for $n = 15, r = 3$:
$\widehat{\mathrm{ct}}_1^{(3)} = 2797 s_1^*/981120 + 377 s_2^*/327040 + 899 s_4^*/981120 +
937 s_7^*/327040$. -/
theorem invCotangentNum_15_3 :
    invCotangentNum 15 3 1 =
      (2797 / 981120 : ℂ) * sinStar 15 1 + (377 / 327040 : ℂ) * sinStar 15 2 +
        (899 / 981120 : ℂ) * sinStar 15 4 + (937 / 327040 : ℂ) * sinStar 15 7 := by
  rw [sinStar_ex 15 3 (fun | 1 => -523 | 2 => 397 | 4 => -1083 | 7 => 835 | _ => 0) 130816
    (fun | 1 => 2797 | 2 => 377 | 4 => 899 | 7 => 937 | _ => 0)
    (fun | 1 | 4 => 981120 | 2 | 7 => 327040 | _ => 1), sum_Icc_7]; norm_num

/-- Explicit evaluation for $n = 15, r = 4$:
$\widehat{\mathrm{ct}}_1^{(4)} = 499 c_1^*/79412736 - 108943 c_2^*/397063680 -
56287 c_4^*/397063680 + 14179 c_7^*/79412736$. -/
theorem invCotangentNum_15_4 :
    invCotangentNum 15 4 1 =
      (499 / 79412736 : ℂ) * cosStar 15 1 - (108943 / 397063680 : ℂ) * cosStar 15 2 -
        (56287 / 397063680 : ℂ) * cosStar 15 4 + (14179 / 79412736 : ℂ) * cosStar 15 7 := by
  rw [cosStar_ex 15 4 (fun | 1 => -33089 | 2 => 33007 | 4 => 4959 | 7 => -20785 | _ => 0) 52941824
    (fun | 1 => 499 | 2 => -108943 | 4 => -56287 | 7 => 14179 | _ => 0)
    (fun | 1 | 7 => 79412736 | 2 | 4 => 397063680 | _ => 1), sum_Icc_7]; norm_num; ring

end Papers.arxiv_2503_01349
