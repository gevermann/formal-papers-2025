module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "New $q$-identities
   Via $q$-Derivative of Basic Hypergeometric Series with Respect to Parameters",
   arXiv:2502.20109, https://arxiv.org/abs/2502.20109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20109.Operators
public import Papers.arxiv_2502_20109.QDiffIdentities
public import Papers.arxiv_2502_20109.DeformedQExp
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $q$-Identities from the $q$-Chu--Vandermonde Summation

This module formalizes Section 5.2 of `arXiv:2502.20109` under standard Lean axioms:

* **Non-terminating-form $q$-Chu--Vandermonde identity** (`qChuVandermonde_phi21`, `eqn_qchu`):
  ${}_2\phi_1(q^{-n}, a; c; q, q) = \frac{(c/a; q)_n}{(c; q)_n} a^n$.
* **Repaired Theorem 14** (`qDiffOp_iterate_qChuVandermonde_eq` and
  `phi32_eq_qChuVandermonde_qDiffOp`): iterated $q$-differentiation of the $q$-Chu--Vandermonde
  identity with respect to $c$, restoring the condition $1 \le k$ and the missing factor
  $(1 - q^{-n})(1 - a)$.
* **Repaired Theorem 15** (`deformedQExpOp_qChuVandermonde`): action of the deformed
  $q$-exponential operator $\mathrm{T}(y D_{c, q} \mid u)$ on the $q$-Chu--Vandermonde
  identity, restoring the omitted factor $a^n$ on the right-hand side.
-/

public section

namespace Papers.arxiv_2502_20109

/-! ### Private algebraic and nonvanishing helpers -/

section Helpers

private lemma tsum_mul_left_of_ne_zero {ι 𝕜 : Type*} [NormedField 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (f : ι → 𝕜) : (∑' i, c * f i) = c * ∑' i, f i := by
  by_cases hf : Summable f
  · exact hf.tsum_mul_left c
  · have hcf : ¬ Summable fun i ↦ c * f i := fun h ↦
      hf ((h.mul_left c⁻¹).congr fun i ↦ by rw [inv_mul_cancel_left₀ hc])
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hcf, mul_zero]

private lemma qPochhammer_ne_zero_of_forall {K : Type*} [CommRing K] [IsDomain K]
    {c q : K} (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (n : ℕ) : TauCeti.qPochhammer c q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ ↦ hc m

private lemma qPochhammer_shift_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {c q : K} (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (j n : ℕ) :
    TauCeti.qPochhammer (q ^ j * c) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro m _
  rw [show q ^ j * c * q ^ m = c * q ^ (j + m) by rw [pow_add]; ring]
  exact hc (j + m)

private lemma prod_sub_mul_eq_qPochhammer_mul {K : Type*} [Field K] {a c q : K}
    (ha : a ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range n, (a - c * q ^ j)) = TauCeti.qPochhammer (c / a) q n * a ^ n := by
  have hpow : a ^ n = ∏ _j ∈ Finset.range n, a := by
    rw [Finset.prod_const, Finset.card_range]
  rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [ha]

end Helpers

/-! ### Non-terminating-form $q$-Chu--Vandermonde identity -/

section QChuVandermonde

/-- Terminating $q$-Chu--Vandermonde summation in ${}_2\phi_1$ form (`eqn_qchu`,
`main.tex:615-617`): for $q \ne 0$, $a \ne 0$, $(q; q)_n \ne 0$, and $(c; q)_n \ne 0$,
$${}_2\phi_1\left(\begin{array}{c} q^{-n}, a \\ c \end{array}; q, q\right) =
\frac{(c / a; q)_n}{(c; q)_n} a^n.$$ -/
theorem qChuVandermonde_phi21 {𝕜 : Type*} [NormedField 𝕜] {a c q : 𝕜} (n : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hcn : TauCeti.qPochhammer c q n ≠ 0) :
    QCalculus.phi21 ((q ^ n)⁻¹) a c q q =
      (TauCeti.qPochhammer (c / a) q n / TauCeti.qPochhammer c q n) * a ^ n := by
  rw [QCalculus.phi21_inv_pow_eq_sum_range hq n a c q,
    QCalculus.sum_qChuVandermonde_right hq a c hqn hcn,
    prod_sub_mul_eq_qPochhammer_mul ha n, ← div_mul_eq_mul_div]

end QChuVandermonde

/-! ### Repaired Theorem 14: Iterated $q$-differentiation of $q$-Chu--Vandermonde -/

section Theorem14

/-- **Repaired Theorem 14 (raw form)** (`main.tex:619-631`): for $1 \le k \le n$, $c \ne 0$,
$q \ne 0$, $\lVert q \rVert < 1$, $a \ne 0$, $c q^m \ne 1$, and $(c / a; q)_k \ne 0$,
applying $D_{c, q}^k$ to `qChuVandermonde_phi21` yields
$$\frac{(1 - q^{-n})(1 - a)(q; q)_k q}{(c; q)_{k + 1}(1 - q)}
{}_3\phi_2\left(\begin{array}{c} q^{-n + 1}, a q, q^{k + 1} \\ c q^{k + 1}, q^2 \end{array};
q, q\right) =
a^n \frac{(c / a; q)_n (q; q)_n}{(c; q)_n (c q^n; q)_k}
\sum_{i = 0}^k \binom{k}{i}_q q^{\binom{i}{2}} (-a^{-1})^i
\frac{(c; q)_i (q^n; q)_{k - i}}{(q; q)_{n - i} (c / a; q)_i}.$$
Notice this form remains valid at $a = 1$, where both sides vanish. -/
theorem qDiffOp_iterate_qChuVandermonde_eq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a c q : 𝕜} {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hc0 : c ≠ 0) (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0) (hc : ∀ m : ℕ, c * q ^ m ≠ 1)
    (hca : TauCeti.qPochhammer (c / a) q k ≠ 0) :
    ((1 - (q ^ n)⁻¹) * (1 - a) * TauCeti.qPochhammer q q k * q /
        (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
      QCalculus.phi32 ((q ^ n)⁻¹ * q) (a * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q q =
    a ^ n * (TauCeti.qPochhammer (c / a) q n * TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c * q ^ n) q k)) *
      ∑ i ∈ Finset.range (k + 1),
        QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a⁻¹) ^ i *
          (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
            (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (c / a) q i)) := by
  have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
  let f : 𝕜 → 𝕜 := fun t ↦ QCalculus.phi21 ((q ^ n)⁻¹) a t q q
  let g : 𝕜 → 𝕜 := fun t ↦
    a ^ n * (TauCeti.qPochhammer (a⁻¹ * t) q n / TauCeti.qPochhammer (1 * t) q n)
  have hcongr : (qDiffOp q)^[k] f c = (qDiffOp q)^[k] g c := by
    refine qDiffOp_iterate_congr q k hc0 hq0 fun j _ ↦ ?_
    have hcj : TauCeti.qPochhammer (q ^ j * c) q n ≠ 0 :=
      qPochhammer_shift_ne_zero hc j n
    dsimp only [f, g]
    rw [qChuVandermonde_phi21 n hq0 ha0 hqn hcj,
      show a⁻¹ * (q ^ j * c) = (q ^ j * c) / a by ring, one_mul, mul_comm]
  have hlhs : (qDiffOp q)^[k] f c =
      ((1 - (q ^ n)⁻¹) * (1 - a) * TauCeti.qPochhammer q q k * q /
        (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
        QCalculus.phi32 ((q ^ n)⁻¹ * q) (a * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q q :=
    qDiffOp_iterate_phi21 ((q ^ n)⁻¹) a hk hc0 hq0 hq1 hq1 hc
  have hca' : TauCeti.qPochhammer (a⁻¹ * c) q k ≠ 0 := by
    rwa [show a⁻¹ * c = c / a by ring]
  have h1c : TauCeti.qPochhammer (1 * c) q (n + k) ≠ 0 := by
    rw [one_mul]; exact qPochhammer_ne_zero_of_forall hc (n + k)
  have hrhs : (qDiffOp q)^[k] g c =
      a ^ n * (TauCeti.qPochhammer (c / a) q n * TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c * q ^ n) q k)) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a⁻¹) ^ i *
            (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
              (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (c / a) q i)) := by
    dsimp only [g]
    rw [qDiffOp_iterate_const_mul,
      qDiffOp_iterate_qPochhammer_div a⁻¹ 1 q hkn hc0 hq0 hqn hca' h1c,
      show a⁻¹ * c = c / a by ring, one_mul,
      show (1 : 𝕜) * q ^ n * c = c * q ^ n by ring, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one]
  exact hlhs.symm.trans (hcongr.trans hrhs)

/-- **Repaired Theorem 14 (isolated ${}_3\phi_2$ form)** (`main.tex:619-631`): dividing
`qDiffOp_iterate_qChuVandermonde_eq` by its nonzero prefactor under the additional assumption
$a \ne 1$, restoring both $1 \le k$ and the missing denominator factor $(1 - q^{-n})(1 - a)$:
$${}_3\phi_2\left(\begin{array}{c} q^{-n + 1}, a q, q^{k + 1} \\ c q^{k + 1}, q^2 \end{array};
q, q\right) =
a^n \frac{(1 - q)(q; q)_n (c; q)_{k + 1} (c / a; q)_n}
{(1 - q^{-n})(1 - a) q (q; q)_k (c; q)_n (c q^n; q)_k}
\sum_{i = 0}^k \binom{k}{i}_q q^{\binom{i}{2}} (-a^{-1})^i
\frac{(c; q)_i (q^n; q)_{k - i}}{(q; q)_{n - i} (c / a; q)_i}.$$ -/
theorem phi32_eq_qChuVandermonde_qDiffOp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a c q : 𝕜} {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hc0 : c ≠ 0) (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hc : ∀ m : ℕ, c * q ^ m ≠ 1)
    (hca : TauCeti.qPochhammer (c / a) q k ≠ 0) :
    QCalculus.phi32 ((q ^ n)⁻¹ * q) (a * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q q =
      a ^ n * ((1 - q) * TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q (k + 1) *
          TauCeti.qPochhammer (c / a) q n /
          ((1 - (q ^ n)⁻¹) * (1 - a) * q * TauCeti.qPochhammer q q k *
            TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c * q ^ n) q k)) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a⁻¹) ^ i *
            (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
              (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (c / a) q i)) := by
  have heq := qDiffOp_iterate_qChuVandermonde_eq hk hkn hc0 hq0 hq1 ha0 hc hca
  have h1qn : 1 - (q ^ n)⁻¹ ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ ?_
    have hqn1 : q ^ n = 1 := inv_eq_one.mp h.symm
    have hlt : ‖q ^ n‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [hqn1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1
  have hqk : TauCeti.qPochhammer q q k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 k
  have hck1 : TauCeti.qPochhammer c q (k + 1) ≠ 0 := qPochhammer_ne_zero_of_forall hc (k + 1)
  have hcn : TauCeti.qPochhammer c q n ≠ 0 := qPochhammer_ne_zero_of_forall hc n
  have hcqnk : TauCeti.qPochhammer (c * q ^ n) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro m _
    rw [mul_assoc, ← pow_add]
    exact hc (n + m)
  let P : 𝕜 := (1 - (q ^ n)⁻¹) * (1 - a) * TauCeti.qPochhammer q q k * q /
    (TauCeti.qPochhammer c q (k + 1) * (1 - q))
  have hP : P ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1qn h1a) hqk) hq0)
      (mul_ne_zero hck1 h1q)
  have hisol := congrArg (P⁻¹ * ·) heq
  rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul] at hisol
  rw [hisol, ← mul_assoc]
  congr 1
  dsimp only [P]
  rw [inv_div]
  field_simp [h1qn, h1a, h1q, hqk, hq0, hck1, hcn, hcqnk]

end Theorem14

/-! ### Repaired Theorem 15: Action of $\mathrm{T}(y D_{c, q} \mid u)$ on $q$-Chu--Vandermonde -/

section Theorem15

/-- **Repaired Theorem 15** (`main.tex:668-719`): for $c \ne 0$, $q \ne 0$, $\lVert q \rVert < 1$,
$a \ne 0$, nonvanishing denominator parameters $c q^m \ne 1$ and $(c / a) q^m \ne 1$, and
convergence condition
$\lVert u \rVert < 1 \lor (\lVert u \rVert \le 1 \land \lVert y \rVert < 1)$,
applying $\mathrm{T}(y D_{c, q} \mid u)$ to `qChuVandermonde_phi21` gives
$$\sum_{k = 0}^n \frac{(q^{-n}, a; q)_k}{(c, q; q)_k}
{}_1\Phi_1\left(\begin{array}{c} q^k \\ q^k c \end{array}; q, u q^{-1}, -y\right) q^k =
a^n \frac{(c / a; q)_n}{(c; q)_n} \sum_{i = 0}^n (u q)^{\binom{i}{2}} \binom{n}{i}_q
\frac{(c; q)_i (-a^{-1} y)^i}{(c / a; q)_i (q^n c; q)_i}
{}_1\Phi_1\left(\begin{array}{c} q^n \\ q^{n + i} c \end{array}; q, u q^{-1}, -u^i y\right),$$
restoring the omitted factor $a^n$ on the right-hand side. -/
theorem deformedQExpOp_qChuVandermonde
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a c q y u : 𝕜) (n : ℕ) (hc0 : c ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (hca : ∀ m : ℕ, c / a * q ^ m ≠ 1)
    (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y‖ < 1)) :
    (∑ k ∈ Finset.range (n + 1),
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a q k /
        (TauCeti.qPochhammer c q k * TauCeti.qPochhammer q q k)) *
        deformedPhi11 (q ^ k) (q ^ k * c) q (u * q⁻¹) (-y) * q ^ k) =
    a ^ n * (TauCeti.qPochhammer (c / a) q n / TauCeti.qPochhammer c q n) *
      ∑ i ∈ Finset.range (n + 1),
        (u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
          (TauCeti.qPochhammer c q i * (-a⁻¹ * y) ^ i /
            (TauCeti.qPochhammer (c / a) q i * TauCeti.qPochhammer (q ^ n * c) q i)) *
          deformedPhi11 (q ^ n) (q ^ (n + i) * c) q (u * q⁻¹) (-u ^ i * y) := by
  have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
  let f : 𝕜 → 𝕜 := fun t ↦ QCalculus.phi21 ((q ^ n)⁻¹) a t q q
  let g : 𝕜 → 𝕜 := fun t ↦
    a ^ n * (TauCeti.qPochhammer (a⁻¹ * t) q n / TauCeti.qPochhammer (1 * t) q n)
  have hcongr : deformedQExpOp q y u f c = deformedQExpOp q y u g c := by
    rw [deformedQExpOp_eq_tsum, deformedQExpOp_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    have hiter : (qDiffOp q)^[m] f c = (qDiffOp q)^[m] g c := by
      refine qDiffOp_iterate_congr q m hc0 hq0 fun j _ ↦ ?_
      have hcj : TauCeti.qPochhammer (q ^ j * c) q n ≠ 0 :=
        qPochhammer_shift_ne_zero hc j n
      dsimp only [f, g]
      rw [qChuVandermonde_phi21 n hq0 ha0 hqn hcj,
        show a⁻¹ * (q ^ j * c) = (q ^ j * c) / a by ring, one_mul, mul_comm]
    rw [hiter]
  let coeff : ℕ → 𝕜 := fun k ↦
    (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a q k /
      TauCeti.qPochhammer q q k) * q ^ k
  have hf_sum : f = fun t ↦ ∑ k ∈ Finset.range (n + 1),
      coeff k * (TauCeti.qPochhammer (1 * t) q k)⁻¹ := by
    ext t
    dsimp only [f, coeff]
    rw [QCalculus.phi21_inv_pow_eq_sum_range hq0 n a t q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_mul, div_eq_mul_inv, mul_inv]
    ring
  have h1c : ∀ m : ℕ, (1 : 𝕜) * c * q ^ m ≠ 1 := fun m ↦ by
    rw [one_mul]; exact hc m
  have huy1 : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖(1 : 𝕜) * y‖ < 1) := by
    simpa only [one_mul] using huy
  have hlhs : deformedQExpOp q y u f c =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a q k /
          (TauCeti.qPochhammer c q k * TauCeti.qPochhammer q q k)) *
          deformedPhi11 (q ^ k) (q ^ k * c) q (u * q⁻¹) (-y) * q ^ k := by
    have hterm : ∀ m : ℕ,
        deformedQExpOpTerm q y u f c m =
          ∑ k ∈ Finset.range (n + 1),
            coeff k * deformedQExpOpTerm q y u
              (fun t ↦ (TauCeti.qPochhammer (1 * t) q k)⁻¹) c m := fun m ↦ by
      rw [hf_sum, deformedQExpOpTerm_eq,
        qDiffOp_iterate_fun_sum (Finset.range (n + 1)) q _ m hc0 hq0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qDiffOp_iterate_const_mul, deformedQExpOpTerm_eq]
      ring
    have hsumm : ∀ k ∈ Finset.range (n + 1),
        Summable fun m ↦ coeff k *
          deformedQExpOpTerm q y u (fun t ↦ (TauCeti.qPochhammer (1 * t) q k)⁻¹) c m :=
      fun k _ ↦
        (summable_deformedQExpOpTerm_qPochhammer_inv k hq1 h1c huy1).mul_left (coeff k)
    rw [deformedQExpOp_def, tsum_congr hterm, Summable.tsum_finsetSum hsumm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsumm_k : Summable
        (deformedQExpOpTerm q y u (fun t ↦ (TauCeti.qPochhammer (1 * t) q k)⁻¹) c) :=
      summable_deformedQExpOpTerm_qPochhammer_inv k hq1 h1c huy1
    rw [hsumm_k.tsum_mul_left (coeff k), ← deformedQExpOp_def,
      deformedQExpOp_qPochhammer_inv (1 : 𝕜) q y u c k hq0 h1c, one_mul,
      show (1 : 𝕜) * q ^ k * c = q ^ k * c by ring, show -(1 : 𝕜) * y = -y by ring]
    dsimp only [coeff]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hca' : ∀ m : ℕ, a⁻¹ * c * q ^ m ≠ 1 := fun m ↦ by
    rw [show a⁻¹ * c * q ^ m = c / a * q ^ m by ring]
    exact hca m
  have hrhs : deformedQExpOp q y u g c =
      a ^ n * (TauCeti.qPochhammer (c / a) q n / TauCeti.qPochhammer c q n) *
        ∑ i ∈ Finset.range (n + 1),
          (u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
            (TauCeti.qPochhammer c q i * (-a⁻¹ * y) ^ i /
              (TauCeti.qPochhammer (c / a) q i * TauCeti.qPochhammer (q ^ n * c) q i)) *
            deformedPhi11 (q ^ n) (q ^ (n + i) * c) q (u * q⁻¹) (-u ^ i * y) := by
    have han_ne : a ^ n ≠ 0 := pow_ne_zero n ha0
    have hpull : deformedQExpOp q y u g c =
        a ^ n * deformedQExpOp q y u
          (fun t ↦ TauCeti.qPochhammer (a⁻¹ * t) q n / TauCeti.qPochhammer (1 * t) q n) c := by
      rw [deformedQExpOp_eq_tsum, deformedQExpOp_eq_tsum, ← tsum_mul_left_of_ne_zero han_ne]
      refine tsum_congr fun m ↦ ?_
      dsimp only [g]
      rw [qDiffOp_iterate_const_mul]
      ring
    rw [hpull, deformedQExpOp_qPochhammer_div a⁻¹ (1 : 𝕜) q y u n hc0 hq0 hq1 hca' h1c huy1,
      show a⁻¹ * c = c / a by ring, one_mul, show (1 : 𝕜) * q ^ n * c = q ^ n * c by ring,
      mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_mul, show -u ^ i * (1 : 𝕜) * y = -u ^ i * y by ring]
  exact hlhs.symm.trans (hcongr.trans hrhs)

end Theorem15

end Papers.arxiv_2502_20109
