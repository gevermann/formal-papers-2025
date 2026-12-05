module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Krushnachandra
   Panigrahy, "Positivity of GCD tensors and their determinants", arXiv:2506.24053,
   https://arxiv.org/abs/2506.24053, DOI: https://doi.org/10.1016/j.laa.2025.11.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24053.Defs

/-!
# Strong Complete Positivity and Fractional Hadamard Powers (`arXiv:2506.24053v2`)

Complete formalization of Sections 1–2 (positivity, strong complete positivity, generalized Euler
totient decompositions, Hadamard products, multiplicative arithmetic-function lifts, fractional
Hadamard powers, and infinite divisibility) of Choudhury–Panigrahy, *Positivity of GCD tensors
and their determinants* (`arXiv:2506.24053v2`).

## Main declarations

* `sum_totient_eq`, `sum_totient_filter_dvd_of_isFactorClosed`,
  `gcdTensor_eq_sum_totient_symOuterPow`: Gauss's totient sum on divisors and factor-closed sets,
  and the explicit rank-1 outer-power decomposition Eq. (2.2).
* `isStronglyCompletelyPositive_gcdTensor`, `isCompletelyPositive_gcdTensor`,
  `isPosDef_gcdTensor`, `pos_of_isHEigenvalue_gcdTensor`, `exists_pos_isHEigenvalue_gcdTensor`:
  Theorem 1.3 and Corollary 2.2 (all GCD tensors on distinct positive integers are strongly
  completely positive, and all of their real H-eigenvalues are strictly positive).
* `gcdTensor_eq_sum_genTotient_symOuterPow`, `example_posDef_not_isPosSemidef_hadamardPow_two`,
  `isStronglyCompletelyPositive_hadamardProd_gcdTensor`,
  `isStronglyCompletelyPositive_hadamardPow_gcdTensor`: Theorem 2.5 (GCD-closed decomposition via
  Bhat's generalized totient $\Psi_F$), Example 2.6 (positive definite quartic tensor whose Hadamard
  square is not positive semidefinite and has a negative real H-eigenvalue), and Corollary 2.7
  (Schur/Hadamard product and positive integer Hadamard power closure).
* `entryMap_natGcdTensor_eq_sum_moebius_symOuterPow`,
  `isStronglyCompletelyPositive_entryMap_natGcdTensor`: Theorem 2.9 (strong complete positivity of
  $g[\mathcal{T}_{[S]}]$ whenever $(g * \mu)(k) > 0$ for all $k \ge 1$).
* `rpowArith`, `isMultiplicative_rpowArith`, `rpowArith_mul_moebius_pos`,
  `hadamardRpow_gcdTensor_eq_entryMap`, `isStronglyCompletelyPositive_hadamardRpow_gcdTensor`,
  `hadamardRpow_gcdTensor_zero`, `isCompletelyPositive_hadamardRpow_gcdTensor_zero`,
  `not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_zero`,
  `not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_two_fin_two_zero`,
  `isCompletelyPositive_hadamardRpow_gcdTensor`, `isInfinitelyDivisible_gcdTensor`: Theorem 1.5
  ($r > 0$), Remark 1.6 ($r = 0$ outer-power identity and complete positivity), sharpness
  witnesses showing strong CP fails at $r = 0$ for $m, n \ge 2$, complete positivity for all
  $r \ge 0$, and infinite divisibility of even-order GCD tensors, plus concrete intended-domain
  non-vacuity witnesses on $S = \{2, 3, 6\}$ and $F = \{2, 4, 6\}$.

## Source correspondence

* `GCD-tensor-v9.tex` (`arXiv:2506.24053v2`):
  - Definition 1.2 & Definition 1.4 (lines 112–126):
    `CubicTensor.IsCompletelyPositive`, `CubicTensor.IsStronglyCompletelyPositive`,
    `CubicTensor.IsInfinitelyDivisible` (from `StructuredTensor.CompletelyPositive`).
  - Theorem 1.3 (`\label{thm:gcdcpt}`, lines 117–120): `isStronglyCompletelyPositive_gcdTensor`,
    `isCompletelyPositive_gcdTensor`, `isPosDef_gcdTensor`.
  - Theorem 1.5 (`\label{thrmfractpwr}`, lines 128–131 & 388–390):
    `isStronglyCompletelyPositive_hadamardRpow_gcdTensor` ($0 < r$).
  - Remark 1.6 (lines 132–134): `hadamardRpow_gcdTensor_zero`,
    `isCompletelyPositive_hadamardRpow_gcdTensor_zero`, complemented by the sharpness witnesses
    `not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_zero` and
    `not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_two_fin_two_zero`, together with
    `isCompletelyPositive_hadamardRpow_gcdTensor` ($0 \le r$) and `isInfinitelyDivisible_gcdTensor`.
  - Lemma 2.1 & Eq. (2.2) (lines 169–193): `sum_totient_eq`,
    `sum_totient_filter_dvd_of_isFactorClosed`, `gcdTensor_eq_sum_totient_symOuterPow`.
  - Corollary 2.2 (`\label{cor:hevgcdt}`, lines 263–265):
    `pos_of_isHEigenvalue_gcdTensor`, `exists_pos_isHEigenvalue_gcdTensor`.
  - Theorem 2.5 (Eq. (2.4), lines 289–300):
    `gcdTensor_eq_sum_genTotient_symOuterPow`.
  - Example 2.6 (lines 314–350): `example_posDef_not_isPosSemidef_hadamardPow_two`, backed by
    `CubicTensor.posDefNotHadamardSqWitness`, `CubicTensor.isPosDef_posDefNotHadamardSqWitness`,
    and `CubicTensor.not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness` (in
    `PaperLib.LinearAlgebra.StructuredTensor.CompletelyPositive`).
  - Corollary 2.7 (`\label{cor:cphp}`, lines 352–354):
    `isStronglyCompletelyPositive_hadamardProd_gcdTensor`,
    `isStronglyCompletelyPositive_hadamardPow_gcdTensor`.
  - Definition 2.8 & Theorem 2.9 (`\label{thm:gcdmult}`, lines 357–386):
    `rpowArith`, `entryMap_natGcdTensor_eq_sum_moebius_symOuterPow`,
    `isStronglyCompletelyPositive_entryMap_natGcdTensor`.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Matrix

namespace Papers.arxiv_2506_24053

open CubicTensor

/-! ### Section 1: Gauss's totient lemma on factor-closed sets -/


/-- **Lemma 2.1**: Gauss's totient sum identity,
`∑ d ∈ k.divisors, d.totient = k` for every `k : ℕ`. -/
theorem sum_totient_eq (k : ℕ) : ∑ d ∈ k.divisors, d.totient = k :=
  Nat.sum_totient k

/-- For any factor-closed `F : Finset ℕ` and `x ∈ F`, `F.filter (· ∣ x) = x.divisors`. -/
theorem IsFactorClosed.filter_dvd_eq_divisors {F : Finset ℕ} (hF : F.IsFactorClosed) {x : ℕ}
    (hx : x ∈ F) : F.filter (· ∣ x) = x.divisors := by
  ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hF.ne_zero_of_mem hx⟩, fun ⟨hd, _⟩ ↦ ⟨hF.mem_of_dvd hx hd, hd⟩⟩

/-- **Lemma 2.1 on factor-closed sets**: if `F : Finset ℕ` is factor-closed and
`x ∈ F`, then `∑ d ∈ F.filter (· ∣ x), (d.totient : ℝ) = (x : ℝ)`. -/
theorem sum_totient_filter_dvd_of_isFactorClosed {F : Finset ℕ} (hF : F.IsFactorClosed)
    {x : ℕ} (hx : x ∈ F) : ∑ d ∈ F.filter (· ∣ x), (d.totient : ℝ) = (x : ℝ) := by
  rw [IsFactorClosed.filter_dvd_eq_divisors hF hx]
  exact_mod_cast Nat.sum_totient x


/-! ### Section 2: Fractional power arithmetic function `rpowArith` -/


/-- Arithmetic function $k \mapsto k^r$ (for $k \ge 1$, vanishing at $0$) used in the proof of
Theorem 1.5. -/
noncomputable def rpowArith (r : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k ↦ if k = 0 then 0 else (k : ℝ) ^ r, by simp⟩

theorem rpowArith_def (r : ℝ) :
    rpowArith r = ⟨fun k ↦ if k = 0 then 0 else (k : ℝ) ^ r, by simp⟩ := rfl

@[simp, grind =] theorem rpowArith_apply (r : ℝ) (k : ℕ) :
    rpowArith r k = if k = 0 then 0 else (k : ℝ) ^ r := rfl

/-- At any positive integer `0 < k`, `rpowArith r k = (k : ℝ) ^ r`. -/
theorem rpowArith_apply_of_pos (r : ℝ) {k : ℕ} (hk : 0 < k) :
    rpowArith r k = (k : ℝ) ^ r := by
  simp [hk.ne']

/-- For every `r : ℝ`, `rpowArith r` is a multiplicative arithmetic function. -/
theorem isMultiplicative_rpowArith (r : ℝ) : (rpowArith r).IsMultiplicative := by
  refine ⟨by simp, fun {a b} _ ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · simp [ha, hb, mul_eq_zero, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

private lemma rpowArith_mul_moebius_prime_pow_pos {r : ℝ} (hr : 0 < r) {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) : 0 < (rpowArith r * (μ : ArithmeticFunction ℝ)) (p ^ a) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦ (μ : ArithmeticFunction ℝ) x * rpowArith r y,
    Nat.sum_divisors_prime_pow hp]
  rcases b with _ | b
  · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.div_one,
      Nat.div_self hp.pos, ArithmeticFunction.intCoe_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      rpowArith_apply_of_pos r hp.pos, rpowArith_apply_of_pos r zero_lt_one]
    push_cast; rw [Real.one_rpow]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith [Real.one_lt_rpow hp1 hr]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range (b + 1),
        (μ : ArithmeticFunction ℝ) (p ^ (k + 1 + 1)) *
          rpowArith r (p ^ (b + 1 + 1) / p ^ (k + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ArithmeticFunction.intCoe_apply,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        ite_eq_right (by omega), Int.cast_zero, zero_mul]
    have hdiv1 : p ^ (b + 1 + 1) / p ^ 1 = p ^ (b + 1) := by
      simpa using Nat.pow_div (by omega : 1 ≤ b + 2) hp.pos
    rw [htail, zero_add, pow_zero, Nat.div_one, hdiv1, pow_one,
      ArithmeticFunction.intCoe_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      rpowArith_apply_of_pos r (pow_pos hp.pos _), rpowArith_apply_of_pos r (pow_pos hp.pos _)]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    have hlt_nat : p ^ (b + 1) < p ^ (b + 1 + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hlt_rpow : ((p ^ (b + 1) : ℕ) : ℝ) ^ r < ((p ^ (b + 1 + 1) : ℕ) : ℝ) ^ r :=
      Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt_nat) hr
    linarith

/-- For every `r > 0` and every positive integer `k ≥ 1`, the Dirichlet convolution
`(rpowArith r * μ) k` is strictly positive. -/
theorem rpowArith_mul_moebius_pos {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) :
    0 < (rpowArith r * (μ : ArithmeticFunction ℝ)) k := by
  let ψ : ArithmeticFunction ℝ := rpowArith r * (μ : ArithmeticFunction ℝ)
  have hmult : ψ.IsMultiplicative :=
    (isMultiplicative_rpowArith r).mul ArithmeticFunction.isMultiplicative_moebius.intCast
  change 0 < ψ k
  rw [hmult.multiplicative_factorization _ hk.ne', Finsupp.prod]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_pf : p ∈ k.primeFactors := Nat.support_factorization k ▸ hp
  exact rpowArith_mul_moebius_prime_pow_pos hr (Nat.prime_of_mem_primeFactors hp_pf)
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))


/-! ### Section 3: Decompositions, strong complete positivity, H-eigenvalues, and Hadamard powers -/


private lemma sum_smul_symOuterPow_dvdRectMatrix_apply {m n l : ℕ} (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f) (w : ℕ → ℝ) (idx : Fin m → Fin n) :
    (∑ k : Fin l, w (f k) • symOuterPow m (fun i ↦ dvdRectMatrix ℝ s f i k)) idx =
      ∑ d ∈ (Finset.univ.image f).filter (· ∣ natGcdTensor m s idx), w d := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symOuterPow_col_dvdRectMatrix,
    mul_ite, mul_one, mul_zero]
  have hfilt : (Finset.univ.image f).filter (· ∣ natGcdTensor m s idx) =
      (Finset.univ.filter fun k : Fin l ↦ f k ∣ natGcdTensor m s idx).image f := by
    ext d; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨k, hk⟩, hd⟩ ↦ ⟨k, hk ▸ hd, hk⟩, fun ⟨k, hk, hfk⟩ ↦ ⟨⟨k, hfk⟩, hfk ▸ hk⟩⟩
  rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab), Finset.sum_filter]

private lemma exists_factorClosed_enum {n : ℕ} {s : Fin n → ℕ} (hs_pos : ∀ i, 0 < s i) :
    ∃ (l : ℕ) (f : Fin l → ℕ),
      Function.Injective f ∧
        (Finset.univ.image f).IsFactorClosed ∧
        (∀ i : Fin n, s i ∈ Set.range f) ∧
        (∀ k : Fin l, 0 < f k) := by
  let F : Finset ℕ := Finset.Icc 1 (Finset.univ.sup s)
  let e : F ≃ Fin F.card := F.equivFin
  let f : Fin F.card → ℕ := fun k ↦ (e.symm k).val
  have hf_inj : Function.Injective f := fun a b hab ↦ e.symm.injective (Subtype.ext hab)
  have himg : Finset.univ.image f = F := by
    ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e.symm k).2, fun hd ↦ ⟨e ⟨d, hd⟩, by simp⟩⟩
  have hF_fc : F.IsFactorClosed := Finset.isFactorClosed_Icc_one _
  refine ⟨F.card, f, hf_inj, himg.symm ▸ hF_fc, fun i ↦ ?_, fun k ↦ hF_fc.pos_of_mem (e.symm k).2⟩
  exact ⟨e ⟨s i, mem_Icc_one_sup_of_pos hs_pos i⟩, by simp [f]⟩

/-- **Eq. (2.2)**: factor-closed Euler-totient outer-power decomposition of
`gcdTensor m s` (`1 ≤ m`). -/
theorem gcdTensor_eq_sum_totient_symOuterPow {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : (Finset.univ.image f).IsFactorClosed) (hsub : ∀ i, s i ∈ Set.range f) :
    gcdTensor m s = ∑ k : Fin l,
      ((f k).totient : ℝ) • symOuterPow m (fun i ↦ dvdRectMatrix ℝ s f i k) := by
  funext idx
  rw [sum_smul_symOuterPow_dvdRectMatrix_apply s hf_inj (fun d ↦ (d.totient : ℝ)) idx,
    gcdTensor_apply]
  obtain ⟨k₀, hk₀⟩ := hsub (idx ⟨0, hm⟩)
  have hs_mem : s (idx ⟨0, hm⟩) ∈ Finset.univ.image f :=
    hk₀ ▸ Finset.mem_image_of_mem f (Finset.mem_univ k₀)
  have hg_mem : natGcdTensor m s idx ∈ Finset.univ.image f :=
    hF.mem_of_dvd hs_mem (natGcdTensor_dvd s idx ⟨0, hm⟩)
  exact (sum_totient_filter_dvd_of_isFactorClosed hF hg_mem).symm

/-- **Theorem 1.3**: for every order `1 ≤ m` and every injective tuple
`s : Fin n → ℕ` of positive integers, the GCD tensor `gcdTensor m s` is strongly completely
positive. -/
theorem isStronglyCompletelyPositive_gcdTensor {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    (gcdTensor m s).IsStronglyCompletelyPositive := by
  obtain ⟨l, f, hf_inj, hF, hsub, hf_pos⟩ := exists_factorClosed_enum hs_pos
  exact isStronglyCompletelyPositive_of_sum_smul_symOuterPow hm
    (fun k ↦ Nat.cast_pos.mpr (Nat.totient_pos.mpr (hf_pos k)))
    (fun k i ↦ dvdRectMatrix_nonneg s f i k)
    (span_cols_dvdRectMatrix_eq_top hs_inj hs_pos hsub)
    (gcdTensor_eq_sum_totient_symOuterPow hm s hf_inj hF hsub)

/-- Every GCD tensor `gcdTensor m s` (`1 ≤ m`) on distinct positive integers is completely
positive. -/
theorem isCompletelyPositive_gcdTensor {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    (gcdTensor m s).IsCompletelyPositive :=
  (isStronglyCompletelyPositive_gcdTensor hm hs_inj hs_pos).isCompletelyPositive

/-- Every even-order (`1 ≤ m`) GCD tensor `gcdTensor m s` on distinct positive integers is positive
definite, generalizing Beslin–Ligh (1989) from `m = 2` to arbitrary even orders. -/
theorem isPosDef_gcdTensor {m n : ℕ} (he : Even m) (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    (gcdTensor m s).IsPosDef :=
  (isStronglyCompletelyPositive_gcdTensor hm hs_inj hs_pos).isPosDef he

/-- **Corollary 2.2**: for every order `1 ≤ m` (both even and odd!) and
every injective positive tuple `s : Fin n → ℕ`, every real H-eigenvalue of `gcdTensor m s` is
strictly positive. -/
theorem pos_of_isHEigenvalue_gcdTensor {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) {lam : ℝ}
    (hlam : (gcdTensor m s).IsHEigenvalue lam) : 0 < lam :=
  (isStronglyCompletelyPositive_gcdTensor hm hs_inj hs_pos).pos_of_isHEigenvalue hm hlam

/-- Non-vacuity witness for Corollary 2.2: every even-order (`m ≥ 2`) GCD tensor in dimension
`n ≥ 1` on distinct positive integers possesses at least one strictly positive real H-eigenvalue. -/
theorem exists_pos_isHEigenvalue_gcdTensor {m n : ℕ} (he : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {s : Fin n → ℕ} (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    ∃ lam : ℝ, (gcdTensor m s).IsHEigenvalue lam ∧ 0 < lam := by
  have hmem : (gcdTensor m s).minHEigenvalue ∈ (gcdTensor m s).hEigenvalueSet :=
    minHEigenvalue_mem_hEigenvalueSet he hm hn (isSymmetric_gcdTensor m s)
  have hheig : (gcdTensor m s).IsHEigenvalue (gcdTensor m s).minHEigenvalue :=
    (mem_hEigenvalueSet_iff _ _).mp hmem
  exact ⟨(gcdTensor m s).minHEigenvalue, hheig,
    pos_of_isHEigenvalue_gcdTensor (by omega) hs_inj hs_pos hheig⟩

/-- **Theorem 2.5 (Eq. (2.4))**: GCD-closed generalized-totient outer-power decomposition of
`gcdTensor m s` (`1 ≤ m`) over any GCD-closed superset `Finset.univ.image f`. -/
theorem gcdTensor_eq_sum_genTotient_symOuterPow {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : IsGcdClosed (Finset.univ.image f)) (hsub : ∀ i, s i ∈ Set.range f) :
    gcdTensor m s = ∑ k : Fin l,
      genTotient (Finset.univ.image f) (f k) •
        symOuterPow m (fun i ↦ dvdRectMatrix ℝ s f i k) := by
  funext idx
  rw [sum_smul_symOuterPow_dvdRectMatrix_apply s hf_inj
    (genTotient (Finset.univ.image f)) idx, gcdTensor_apply]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hg_mem : natGcdTensor m s idx ∈ Finset.univ.image f := by
    refine hF.gcd_mem_of_nonempty hne fun t _ ↦ ?_
    obtain ⟨k, hk⟩ := hsub (idx t)
    exact hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)
  exact (sum_genTotient_filter_dvd (hF.pos_of_mem hg_mem) hg_mem).symm

/-- **Example 2.6 (`GCD-tensor-v9.tex`, lines 314–350)**: the fourth-order symmetric tensor
`posDefNotHadamardSqWitness ∈ ℝ^{[4, 2]}` has the exact $2 \times 2$ slices
`A(:,:,0,0) = ![![3, -2], ![-2, 1]]`, `A(:,:,0,1) = A(:,:,1,0) = ![![-2, 1], ![1, 1]]`, and
`A(:,:,1,1) = ![![1, 1], ![1, 1]]`, is symmetric and positive definite with all real
$H$-eigenvalues strictly positive (and at least one existing), while its Hadamard square
`A.hadamardPow 2` is not positive semidefinite and possesses a strictly negative real
$H$-eigenvalue. -/
theorem example_posDef_not_isPosSemidef_hadamardPow_two :
    let A := posDefNotHadamardSqWitness
    (∀ i j : Fin 2, A ![i, j, 0, 0] = (![![3, -2], ![-2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    (∀ i j : Fin 2, A ![i, j, 0, 1] = (![![-2, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    (∀ i j : Fin 2, A ![i, j, 1, 0] = (![![-2, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    (∀ i j : Fin 2, A ![i, j, 1, 1] = (![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    A.IsSymmetric ∧
    A.IsPosDef ∧
    (∀ lam : ℝ, A.IsHEigenvalue lam → 0 < lam) ∧
    (∃ lam : ℝ, A.IsHEigenvalue lam ∧ 0 < lam) ∧
    ¬ (A.hadamardPow 2).IsPosSemidef ∧
    (∃ lam : ℝ, (A.hadamardPow 2).IsHEigenvalue lam ∧ lam < 0) := by
  dsimp only
  set A := posDefNotHadamardSqWitness
  have hsymm : A.IsSymmetric := isSymmetric_posDefNotHadamardSqWitness
  have hpd : A.IsPosDef := isPosDef_posDefNotHadamardSqWitness
  have hmin_pos : 0 < A.minHEigenvalue :=
    (forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos
      (by decide) (by decide) (by decide) hsymm).mp ((isPosDef_iff A).mp hpd)
  have hheig_pos : ∀ lam : ℝ, A.IsHEigenvalue lam → 0 < lam := fun lam hlam ↦
    lt_of_lt_of_le hmin_pos (minHEigenvalue_le_of_isHEigenvalue (by decide) (by decide) hlam)
  have hex_pos : ∃ lam : ℝ, A.IsHEigenvalue lam ∧ 0 < lam := by
    have hmem : A.minHEigenvalue ∈ A.hEigenvalueSet :=
      minHEigenvalue_mem_hEigenvalueSet (by decide) (by decide) (by decide) hsymm
    exact ⟨A.minHEigenvalue, (mem_hEigenvalueSet_iff A _).mp hmem, hmin_pos⟩
  have hnot_psd : ¬ (A.hadamardPow 2).IsPosSemidef :=
    not_isPosSemidef_hadamardPow_two_posDefNotHadamardSqWitness
  have hsq_symm : (A.hadamardPow 2).IsSymmetric := hsymm.hadamardPow 2
  have hsq_min_neg : (A.hadamardPow 2).minHEigenvalue < 0 := by
    by_contra hnn
    push Not at hnn
    exact hnot_psd ((isPosSemidef_iff _).mpr
      ((forall_homogForm_nonneg_iff_minHEigenvalue_nonneg
        (by decide) (by decide) (by decide) hsq_symm).mpr hnn))
  have hex_neg : ∃ lam : ℝ, (A.hadamardPow 2).IsHEigenvalue lam ∧ lam < 0 := by
    have hmem : (A.hadamardPow 2).minHEigenvalue ∈ (A.hadamardPow 2).hEigenvalueSet :=
      minHEigenvalue_mem_hEigenvalueSet (by decide) (by decide) (by decide) hsq_symm
    exact ⟨(A.hadamardPow 2).minHEigenvalue, (mem_hEigenvalueSet_iff _ _).mp hmem, hsq_min_neg⟩
  refine ⟨?_, ?_, ?_, ?_, hsymm, hpd, hheig_pos, hex_pos, hnot_psd, hex_neg⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp only [A, posDefNotHadamardSqWitness_apply, countModeIdx_def, Fin.sum_univ_four,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp only [A, posDefNotHadamardSqWitness_apply, countModeIdx_def, Fin.sum_univ_four,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp only [A, posDefNotHadamardSqWitness_apply, countModeIdx_def, Fin.sum_univ_four,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp only [A, posDefNotHadamardSqWitness_apply, countModeIdx_def, Fin.sum_univ_four,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num

/-- **Corollary 2.7**: the Schur/Hadamard product of two GCD tensors on
distinct positive integers (`1 ≤ m`) is strongly completely positive. -/
theorem isStronglyCompletelyPositive_hadamardProd_gcdTensor {m n : ℕ} (hm : 1 ≤ m)
    {u v : Fin n → ℕ} (hu_inj : Function.Injective u) (hu_pos : ∀ i, 0 < u i)
    (hv_inj : Function.Injective v) (hv_pos : ∀ i, 0 < v i) :
    ((gcdTensor m u).hadamardProd (gcdTensor m v)).IsStronglyCompletelyPositive :=
  (isStronglyCompletelyPositive_gcdTensor hm hu_inj hu_pos).hadamardProd
    (isStronglyCompletelyPositive_gcdTensor hm hv_inj hv_pos)

/-- Every positive integer Hadamard power (`1 ≤ k`) of `gcdTensor m s` (`1 ≤ m`) on distinct
positive integers is strongly completely positive (`GCD-tensor-v9.tex`, Section 2, line 356). -/
theorem isStronglyCompletelyPositive_hadamardPow_gcdTensor {m n : ℕ} (hm : 1 ≤ m)
    {s : Fin n → ℕ} (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) {k : ℕ}
    (hk : 1 ≤ k) :
    ((gcdTensor m s).hadamardPow k).IsStronglyCompletelyPositive :=
  (isStronglyCompletelyPositive_gcdTensor hm hs_inj hs_pos).hadamardPow hk

/-- Möbius-inversion rank-1 outer-power decomposition of `(natGcdTensor m s).entryMap g` over any
factor-closed superset `Finset.univ.image f` (`1 ≤ m`, proof of Theorem 2.9). -/
theorem entryMap_natGcdTensor_eq_sum_moebius_symOuterPow {m n l : ℕ} (hm : 1 ≤ m)
    (s : Fin n → ℕ) (g : ArithmeticFunction ℝ) {f : Fin l → ℕ}
    (hf_inj : Function.Injective f) (hF : (Finset.univ.image f).IsFactorClosed)
    (hsub : ∀ i, s i ∈ Set.range f) :
    (natGcdTensor m s).entryMap g = ∑ k : Fin l,
      ((g * (μ : ArithmeticFunction ℝ)) (f k)) •
        symOuterPow m (fun i ↦ dvdRectMatrix ℝ s f i k) := by
  funext idx
  rw [sum_smul_symOuterPow_dvdRectMatrix_apply s hf_inj
    (fun d ↦ (g * (μ : ArithmeticFunction ℝ)) d) idx, entryMap_apply]
  set d₀ : ℕ := natGcdTensor m s idx
  obtain ⟨k₀, hk₀⟩ := hsub (idx ⟨0, hm⟩)
  have hs_mem : s (idx ⟨0, hm⟩) ∈ Finset.univ.image f :=
    hk₀ ▸ Finset.mem_image_of_mem f (Finset.mem_univ k₀)
  have hd₀_mem : d₀ ∈ Finset.univ.image f :=
    hF.mem_of_dvd hs_mem (natGcdTensor_dvd s idx ⟨0, hm⟩)
  have hinv : g = (g * (μ : ArithmeticFunction ℝ)) * ζ := by
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  conv_lhs => rw [hinv]
  rw [ArithmeticFunction.coe_mul_zeta_apply, IsFactorClosed.filter_dvd_eq_divisors hF hd₀_mem]

/-- **Theorem 2.9**: for `1 ≤ m`, distinct positive integers `s`, and any
arithmetic function `g : ArithmeticFunction ℝ` satisfying `0 < (g * μ) k` for all `k ≥ 1`, the
entrywise-transformed GCD tensor `(natGcdTensor m s).entryMap g` is strongly completely positive. -/
theorem isStronglyCompletelyPositive_entryMap_natGcdTensor {m n : ℕ} (hm : 1 ≤ m)
    {s : Fin n → ℕ} (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i)
    (g : ArithmeticFunction ℝ)
    (hpos : ∀ k : ℕ, 0 < k → 0 < (g * (μ : ArithmeticFunction ℝ)) k) :
    ((natGcdTensor m s).entryMap g).IsStronglyCompletelyPositive := by
  obtain ⟨l, f, hf_inj, hF, hsub, hf_pos⟩ := exists_factorClosed_enum hs_pos
  exact isStronglyCompletelyPositive_of_sum_smul_symOuterPow hm
    (fun k ↦ hpos (f k) (hf_pos k))
    (fun k i ↦ dvdRectMatrix_nonneg s f i k)
    (span_cols_dvdRectMatrix_eq_top hs_inj hs_pos hsub)
    (entryMap_natGcdTensor_eq_sum_moebius_symOuterPow hm s g hf_inj hF hsub)

/-- Identification of `(gcdTensor m s).hadamardRpow r` with
`(natGcdTensor m s).entryMap (rpowArith r)` when `1 ≤ m` and `s` is positive. -/
theorem hadamardRpow_gcdTensor_eq_entryMap {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_pos : ∀ i, 0 < s i) (r : ℝ) :
    (gcdTensor m s).hadamardRpow r =
      (natGcdTensor m s).entryMap (rpowArith r) := by
  funext idx
  rw [hadamardRpow_apply, gcdTensor_apply, entryMap_apply,
    rpowArith_apply_of_pos r (natGcdTensor_pos hm hs_pos idx)]

/-- **Theorem 1.5**: for `1 ≤ m`, distinct positive integers
`s : Fin n → ℕ`, and every strictly positive real exponent `0 < r`, the fractional Hadamard power
`(gcdTensor m s).hadamardRpow r` is strongly completely positive. -/
theorem isStronglyCompletelyPositive_hadamardRpow_gcdTensor {m n : ℕ} (hm : 1 ≤ m)
    {s : Fin n → ℕ} (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) {r : ℝ}
    (hr : 0 < r) :
    ((gcdTensor m s).hadamardRpow r).IsStronglyCompletelyPositive := by
  rw [hadamardRpow_gcdTensor_eq_entryMap hm hs_pos r]
  exact isStronglyCompletelyPositive_entryMap_natGcdTensor hm hs_inj hs_pos _ fun _ hk ↦
    rpowArith_mul_moebius_pos hr hk

/-- **Remark 1.6 (`GCD-tensor-v9.tex`, lines 132–134), outer-power identity**: at `r = 0`, every
entry of `(gcdTensor m s).hadamardRpow 0` equals `1`, so it equals `symOuterPow m (fun _ ↦ 1)`. -/
theorem hadamardRpow_gcdTensor_zero (m : ℕ) {n : ℕ} (s : Fin n → ℕ) :
    (gcdTensor m s).hadamardRpow 0 = symOuterPow m (fun _ : Fin n ↦ (1 : ℝ)) := by
  rw [hadamardRpow_zero, symOuterPow_one]

/-- **Remark 1.6 (`GCD-tensor-v9.tex`, lines 132–134), complete positivity at `r = 0`**:
`(gcdTensor m s).hadamardRpow 0` is completely positive. -/
theorem isCompletelyPositive_hadamardRpow_gcdTensor_zero (m : ℕ) {n : ℕ} (s : Fin n → ℕ) :
    ((gcdTensor m s).hadamardRpow 0).IsCompletelyPositive := by
  rw [hadamardRpow_zero]
  exact isCompletelyPositive_const_one

/-- **Sharpness of Theorem 1.5 at `r = 0`** (`2 ≤ m`, `2 ≤ n`): for *every* tuple
`s : Fin n → ℕ`, `(gcdTensor m s).hadamardRpow 0` is the all-ones rank-1 tensor and is **not**
strongly completely positive, showing that `0 < r` in Theorem 1.5 cannot be relaxed to `0 ≤ r` when
`2 ≤ m` and `2 ≤ n`. -/
theorem not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_zero {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (s : Fin n → ℕ) :
    ¬ ((gcdTensor m s).hadamardRpow 0).IsStronglyCompletelyPositive := by
  rw [hadamardRpow_zero]
  exact not_isStronglyCompletelyPositive_const_one hm hn

/-- **Concrete `r = 0` sharpness witness for Theorem 1.5 / Remark 1.6**: at `m = 2`, `n = 2`,
`s = ![2, 3]`, and `r = 0`, all standing hypotheses (`Injective s`, `∀ i, 0 < s i`, `0 ≤ r`) hold
and `((gcdTensor 2 ![2, 3]).hadamardRpow 0)` is completely positive yet not strongly completely
positive. -/
theorem not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_two_fin_two_zero :
    Function.Injective (![2, 3] : Fin 2 → ℕ) ∧
      (∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) i) ∧
      (0 : ℝ) ≤ 0 ∧
      ¬ ((gcdTensor 2 ![2, 3]).hadamardRpow 0).IsStronglyCompletelyPositive := by
  refine ⟨?_, ?_, le_rfl,
    not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_zero (le_refl 2) (le_refl 2) ![2, 3]⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i <;> decide

/-- For all `0 ≤ r` (including `r = 0`), `(gcdTensor m s).hadamardRpow r` is completely positive
whenever `1 ≤ m` and `s` consists of distinct positive integers. -/
theorem isCompletelyPositive_hadamardRpow_gcdTensor {m n : ℕ} (hm : 1 ≤ m)
    {s : Fin n → ℕ} (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) {r : ℝ}
    (hr : 0 ≤ r) :
    ((gcdTensor m s).hadamardRpow r).IsCompletelyPositive := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [hadamardRpow_zero]; exact isCompletelyPositive_const_one
  · exact (isStronglyCompletelyPositive_hadamardRpow_gcdTensor hm hs_inj hs_pos
      hr_pos).isCompletelyPositive

/-- **Infinite divisibility of even-order GCD tensors**: for every even order `m ≥ 1` and every
injective positive tuple `s : Fin n → ℕ`, `gcdTensor m s` is infinitely divisible. -/
theorem isInfinitelyDivisible_gcdTensor {m n : ℕ} (he : Even m) (hm : 1 ≤ m)
    {s : Fin n → ℕ} (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    (gcdTensor m s).IsInfinitelyDivisible :=
  isInfinitelyDivisible_of_forall_pos_isCompletelyPositive_hadamardRpow he
    (gcdTensor_apply_nonneg m s) fun _ hr ↦
      (isStronglyCompletelyPositive_hadamardRpow_gcdTensor hm hs_inj hs_pos
        hr).isCompletelyPositive

/-! ### Section 4: Intended-domain joint non-vacuity witnesses -/

/-- Joint intended-domain non-vacuity witness on the non-factor-closed, non-GCD-closed tuple
`s = ![2, 3, 6] : Fin 3 → ℕ` at quartic order `m = 4`: verifies injectivity, positivity, failure of
GCD-closure, strong complete positivity, positive definiteness, infinite divisibility, strict
H-eigenvalue positivity, and strong CP of all positive fractional Hadamard powers. -/
theorem gcdTensor_four_two_three_six_witness :
    let s : Fin 3 → ℕ := ![2, 3, 6]
    Function.Injective s ∧
      (∀ i : Fin 3, 0 < s i) ∧
      ¬ IsGcdClosed (Finset.univ.image s) ∧
      (gcdTensor 4 s).IsStronglyCompletelyPositive ∧
      (gcdTensor 4 s).IsPosDef ∧
      (gcdTensor 4 s).IsInfinitelyDivisible ∧
      (∃ lam : ℝ, (gcdTensor 4 s).IsHEigenvalue lam ∧ 0 < lam) ∧
      (∀ r : ℝ, 0 < r → ((gcdTensor 4 s).hadamardRpow r).IsStronglyCompletelyPositive) := by
  dsimp only
  have hs_inj : Function.Injective (![2, 3, 6] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hs_pos : ∀ i : Fin 3, 0 < (![2, 3, 6] : Fin 3 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hnot_gcd : ¬ IsGcdClosed (Finset.univ.image (![2, 3, 6] : Fin 3 → ℕ)) := by decide
  exact ⟨hs_inj, hs_pos, hnot_gcd,
    isStronglyCompletelyPositive_gcdTensor (by decide) hs_inj hs_pos,
    isPosDef_gcdTensor (by decide) (by decide) hs_inj hs_pos,
    isInfinitelyDivisible_gcdTensor (by decide) (by decide) hs_inj hs_pos,
    exists_pos_isHEigenvalue_gcdTensor (by decide) (by decide) (by decide) hs_inj hs_pos,
    fun _ hr ↦ isStronglyCompletelyPositive_hadamardRpow_gcdTensor (by decide) hs_inj hs_pos hr⟩

/-- Joint intended-domain witness for Theorem 2.5 on `f = ![2, 4, 6] : Fin 3 → ℕ`, whose image
`{2, 4, 6}` is GCD-closed yet **not** factor-closed. -/
theorem gcdClosed_not_factorClosed_two_four_six_witness :
    let f : Fin 3 → ℕ := ![2, 4, 6]
    Function.Injective f ∧
      IsGcdClosed (Finset.univ.image f) ∧
      ¬ (Finset.univ.image f).IsFactorClosed ∧
      gcdTensor 4 f = ∑ k : Fin 3,
        genTotient (Finset.univ.image f) (f k) •
          symOuterPow 4 (fun i ↦ dvdRectMatrix ℝ f f i k) := by
  dsimp only
  have hf_inj : Function.Injective (![2, 4, 6] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hgcd : IsGcdClosed (Finset.univ.image (![2, 4, 6] : Fin 3 → ℕ)) := by decide
  have hnot_fc : ¬ (Finset.univ.image (![2, 4, 6] : Fin 3 → ℕ)).IsFactorClosed := by decide
  exact ⟨hf_inj, hgcd, hnot_fc,
    gcdTensor_eq_sum_genTotient_symOuterPow (by decide) _ hf_inj hgcd fun i ↦ ⟨i, rfl⟩⟩


end Papers.arxiv_2506_24053
