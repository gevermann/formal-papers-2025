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
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Deformed $q$-Exponential Operator Identities

This module formalizes Section 4 of `arXiv:2502.20109` under standard Lean axioms, establishing
positive lower bounds and absolute convergence for reciprocal $q$-Pochhammer deformed
$q$-exponential series, together with the operator evaluations of $\mathrm{T}(y D_q \mid u)$ on
$(a x; q)_n^{-1}$, $(a x; q)_n / (b x; q)_n$, $x^n / (a x; q)_n$, $(a x; q)_n^{-1} {}_1\Phi_1$,
and ${}_r\Phi_s$.

## Main declarations

* Lower-bound and convergence helpers: `exists_pos_le_norm_qPochhammer`,
  `summable_norm_deformedQExpOpTerm_qPochhammer_inv`,
  `summable_deformedQExpOpTerm_qPochhammer_inv`.
* Theorem 8: `deformedQExpOp_qPochhammer_inv`.
* Theorem 9 and its $a = b$ corollary: `deformedQExpOp_qPochhammer_div`,
  `sum_qBinom_deformedPhi11_eq_one`.
* Theorem 10: `deformedQExpOp_pow_div_qPochhammer`.
* Theorem 11: `deformedQExpOp_qPochhammer_inv_mul_deformedPhi11`.
* Theorem 12: `deformedQExpOp_deformedBasicHypergeom`.
-/

public section

namespace Papers.arxiv_2502_20109

/-! ### Lower-bound and convergence helpers -/

section ConvergenceHelpers

private lemma tsum_mul_left_of_ne_zero {ι 𝕜 : Type*} [NormedField 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (f : ι → 𝕜) : (∑' i, c * f i) = c * ∑' i, f i := by
  by_cases hf : Summable f
  · exact hf.tsum_mul_left c
  · have hcf : ¬ Summable fun i ↦ c * f i := fun h ↦
      hf ((h.mul_left c⁻¹).congr fun i ↦ by rw [inv_mul_cancel_left₀ hc])
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hcf, mul_zero]

private lemma tsum_mul_left_of_summable_mul {ι 𝕜 : Type*} [NormedField 𝕜] {c : 𝕜} {f : ι → 𝕜}
    (h : Summable fun i ↦ c * f i) : (∑' i, c * f i) = c * ∑' i, f i := by
  by_cases hc : c = 0
  · simp [hc]
  · exact ((h.mul_left c⁻¹).congr fun i ↦ by rw [inv_mul_cancel_left₀ hc]).tsum_mul_left c

private lemma summable_uncurry_of_norm_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (T : ℕ → ℕ → 𝕜) {f g : ℕ → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ m, 0 ≤ f m) (hg0 : ∀ k, 0 ≤ g k)
    (hle : ∀ m k, ‖T m k‖ ≤ M * f m * g k) :
    Summable (Function.uncurry T) := by
  have hmul : Summable fun p : ℕ × ℕ ↦ M * f p.1 * g p.2 :=
    ((hf.mul_left M).mul_of_nonneg hg (fun m ↦ mul_nonneg hM (hf0 m)) hg0).congr
      fun (p : ℕ × ℕ) ↦ by ring
  exact (hmul.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun (p : ℕ × ℕ) ↦ hle p.1 p.2).of_norm

private lemma qPochhammer_ne_zero_of_forall {𝕜 : Type*} [NormedField 𝕜] {c q : 𝕜}
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (n : ℕ) : TauCeti.qPochhammer c q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ ↦ hc m

/-- Uniform positive lower bound for $\lVert (c; q)_n \rVert$ when $\lVert q \rVert < 1$ and
$c q^m \ne 1$ for all $m \in \mathbb{N}$. -/
theorem exists_pos_le_norm_qPochhammer {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {c q : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ m : ℕ, c * q ^ m ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖TauCeti.qPochhammer c q n‖ := by
  have hinf_ne : TauCeti.qPochhammerInf c q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hc
  have hinf_pos : 0 < ‖TauCeti.qPochhammerInf c q‖ := norm_pos_iff.mpr hinf_ne
  set ε : ℝ := ‖TauCeti.qPochhammerInf c q‖ / 2
  have hε : 0 < ε := half_pos hinf_pos
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖TauCeti.qPochhammer c q n‖)
      Filter.atTop (nhds ‖TauCeti.qPochhammerInf c q‖) :=
    (TauCeti.tendsto_qPochhammer hq c).norm
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Ici_mem_nhds (half_lt_self hinf_pos)))
  let S : Finset ℝ := insert ε ((Finset.range N).image fun n ↦ ‖TauCeti.qPochhammer c q n‖)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr ?_, fun n ↦ ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hε
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy'
      exact norm_pos_iff.mpr (qPochhammer_ne_zero_of_forall hc m)
  · by_cases hn : n < N
    · exact Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · exact (Finset.min'_le S _ (Finset.mem_insert_self _ _)).trans (hN n (Nat.le_of_not_lt hn))

private lemma summable_norm_deformedQExpTerm_mul_qPochhammer_div
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (A : 𝕜) {C q u Z : 𝕜}
    (hq1 : ‖q‖ < 1) (hc : ∀ m : ℕ, C * q ^ m ≠ 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖Z‖ < 1)) :
    Summable fun m : ℕ ↦
      ‖QCalculus.deformedQExpTerm q u Z m *
        (TauCeti.qPochhammer A q m / TauCeti.qPochhammer C q m)‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_qPochhammer hq1 hc
  set M : ℝ := Real.exp (‖A‖ / (1 - ‖q‖)) * δ⁻¹
  refine ((QCalculus.summable_norm_deformedQExpTerm hq1 huy_of).mul_left M).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  · have hnum : ‖TauCeti.qPochhammer A q m‖ ≤ Real.exp (‖A‖ / (1 - ‖q‖)) :=
      QCalculus.norm_qPochhammer_le_exp A hq1 m
    have hden : ‖TauCeti.qPochhammer C q m‖⁻¹ ≤ δ⁻¹ :=
      inv_anti₀ hδ_pos (hδ m)
    rw [norm_mul, norm_div, div_eq_mul_inv, mul_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hnum hden (by positivity) (by positivity))
      (norm_nonneg _)
  where huy_of := huz

private lemma deformedQExpOpTerm_qPochhammer_inv_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a q y u x : 𝕜) (n k : ℕ) (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1) :
    deformedQExpOpTerm q y u (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) x k =
      (TauCeti.qPochhammer (a * x) q n)⁻¹ *
        (QCalculus.deformedQExpTerm q u (a * y) k *
          (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer (a * x * q ^ n) q k)) := by
  have haxkn : TauCeti.qPochhammer (a * x) q (k + n) ≠ 0 :=
    qPochhammer_ne_zero_of_forall hax (k + n)
  rw [deformedQExpOpTerm_eq, qDiffOp_iterate_qPochhammer_inv a q k n haxkn,
    QCalculus.deformedQExpTerm_def, show k + n = n + k by omega, TauCeti.qPochhammer_add,
    mul_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Absolute summability of `deformedQExpOpTerm` applied to $t \mapsto (a t; q)_n^{-1}$ for
$\lVert q \rVert < 1$, $(a x q^m \ne 1)$, and $\lVert u \rVert < 1$ or
$(\lVert u \rVert \le 1 \land \lVert a y \rVert < 1)$. -/
theorem summable_norm_deformedQExpOpTerm_qPochhammer_inv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a q y u x : 𝕜} (n : ℕ) (hq1 : ‖q‖ < 1)
    (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1)
    (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1)) :
    Summable fun k ↦
      ‖deformedQExpOpTerm q y u (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) x k‖ := by
  have hax' : ∀ m : ℕ, (a * x * q ^ n) * q ^ m ≠ 1 := fun m ↦ by
    rw [mul_assoc, ← pow_add]
    exact hax (n + m)
  have hs := (summable_norm_deformedQExpTerm_mul_qPochhammer_div (q ^ n) hq1 hax' huy).mul_left
    ‖(TauCeti.qPochhammer (a * x) q n)⁻¹‖
  refine hs.congr fun k ↦ ?_
  rw [deformedQExpOpTerm_qPochhammer_inv_eq a q y u x n k hax]
  simp only [norm_mul]

/-- Summability of `deformedQExpOpTerm` applied to $t \mapsto (a t; q)_n^{-1}$ for
$\lVert q \rVert < 1$, $(a x q^m \ne 1)$, and $\lVert u \rVert < 1$ or
$(\lVert u \rVert \le 1 \land \lVert a y \rVert < 1)$. -/
theorem summable_deformedQExpOpTerm_qPochhammer_inv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a q y u x : 𝕜} (n : ℕ) (hq1 : ‖q‖ < 1)
    (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1)
    (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1)) :
    Summable (deformedQExpOpTerm q y u (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) x) :=
  (summable_norm_deformedQExpOpTerm_qPochhammer_inv n hq1 hax huy).of_norm

end ConvergenceHelpers

/-! ### Theorem 8: Action of $\mathrm{T}(y D_q \mid u)$ on $(a x; q)_n^{-1}$ -/

section Theorem8

private lemma deformedPhi11_term_inv_q {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq0 : q ≠ 0)
    (A B u Z : 𝕜) (m : ℕ) :
    (u * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer A q m / (TauCeti.qPochhammer q q m * TauCeti.qPochhammer B q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-Z) ^ m) =
      QCalculus.deformedQExpTerm q u Z m *
        (TauCeti.qPochhammer A q m / TauCeti.qPochhammer B q m) := by
  have hpow : (u * q⁻¹) ^ (m.choose 2) * q ^ (m.choose 2) = u ^ (m.choose 2) := by
    rw [← mul_pow, inv_mul_cancel_right₀ hq0]
  have hsign : (-1 : 𝕜) ^ m * (-Z) ^ m = Z ^ m := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  rw [QCalculus.deformedQExpTerm_def]
  calc
    (u * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer A q m / (TauCeti.qPochhammer q q m * TauCeti.qPochhammer B q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-Z) ^ m)
        = ((u * q⁻¹) ^ (m.choose 2) * q ^ (m.choose 2)) *
            ((TauCeti.qPochhammer A q m /
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer B q m)) *
              ((-1 : 𝕜) ^ m * (-Z) ^ m)) := by ring
    _ = u ^ (m.choose 2) *
          ((TauCeti.qPochhammer A q m / (TauCeti.qPochhammer q q m * TauCeti.qPochhammer B q m)) *
            Z ^ m) := by rw [hpow, hsign]
    _ = u ^ (m.choose 2) * (Z ^ m / TauCeti.qPochhammer q q m) *
          (TauCeti.qPochhammer A q m / TauCeti.qPochhammer B q m) := by
          simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Theorem 8** (`theo_dexp_qpoch`, `main.tex:373-384`): for all $n \in \mathbb{N}$, $q \ne 0$,
and $a x q^m \ne 1$ ($m \in \mathbb{N}$),
$$\mathrm{T}(y D_q \mid u)\left\{\frac{1}{(a x; q)_n}\right\} =
\frac{1}{(a x; q)_n} {}_1\Phi_1\left(
\begin{array}{c} q^n \\ a q^n x \end{array}; q, u q^{-1}, -a y\right).$$ -/
theorem deformedQExpOp_qPochhammer_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a q y u x : 𝕜) (n : ℕ) (hq0 : q ≠ 0) (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1) :
    deformedQExpOp q y u (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) x =
      (TauCeti.qPochhammer (a * x) q n)⁻¹ *
        deformedPhi11 (q ^ n) (a * q ^ n * x) q (u * q⁻¹) (-a * y) := by
  have haxn : (TauCeti.qPochhammer (a * x) q n)⁻¹ ≠ 0 :=
    inv_ne_zero (qPochhammer_ne_zero_of_forall hax n)
  rw [deformedQExpOp_def, deformedPhi11_eq_tsum, ← tsum_mul_left_of_ne_zero haxn]
  refine tsum_congr fun k ↦ ?_
  rw [deformedQExpOpTerm_qPochhammer_inv_eq a q y u x n k hax,
    show -a * y = -(a * y) by ring,
    deformedPhi11_term_inv_q hq0 (q ^ n) (a * q ^ n * x) u (a * y) k,
    show a * q ^ n * x = a * x * q ^ n by ring]

end Theorem8

/-! ### Theorem 9, $a = b$ corollary, and Theorem 10 -/

section Theorems9And10

private lemma huy_pow_mul {𝕜 : Type*} [NormedField 𝕜] {u Z : 𝕜}
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖Z‖ < 1)) (i : ℕ) :
    ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖u ^ i * Z‖ < 1) := by
  rcases huz with hu | ⟨hu, hz⟩
  · exact Or.inl hu
  · refine Or.inr ⟨hu, ?_⟩
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg Z) (pow_le_one₀ (norm_nonneg u) hu)).trans_lt hz

private lemma qDiffOp_qPochhammer_div_alg {K : Type*} [Field K]
    (uci ucm uim qci yi ym bm nai Pqn Pqi Pqm Pqni Pqim Paxn Paxi Pbxn Pbxi Pbqni Pbqnim Pqnm : K)
    (hqim : Pqim ≠ 0) :
    uci * ucm * uim * (yi * ym / Pqim) *
        (Paxn * Pqn / (Pbxn * (Pbqni * Pbqnim)) *
          (Pqim / (Pqi * Pqm) * qci * nai * bm * (Pbxi * Pqnm / (Pqni * Paxi)))) =
      Paxn / Pbxn *
          (uci * qci * (Pqn / (Pqi * Pqni)) * (Pbxi * (nai * yi) / (Paxi * Pbqni))) *
        (ucm * (uim * bm * ym / Pqm) * (Pqnm / Pbqnim)) := by
  simp only [div_eq_mul_inv, mul_inv]
  rw [← one_mul (Paxn * Pbxn⁻¹ * _), ← mul_inv_cancel₀ hqim]
  ring

private lemma qDiffOp_qPochhammer_div_summand {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a b q y u x : 𝕜) (n i m : ℕ) (hin : i ≤ n) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    u ^ ((i + m).choose 2) * (y ^ (i + m) / TauCeti.qPochhammer q q (i + m)) *
        ((TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q (i + m))) *
        (QAnalogue.qBinom q (i + m) i * q ^ (i.choose 2) * (-a) ^ i * b ^ (i + m - i) *
          (TauCeti.qPochhammer (b * x) q i * TauCeti.qPochhammer (q ^ n) q (i + m - i) /
            (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * x) q i)))) =
      (TauCeti.qPochhammer (a * x) q n / TauCeti.qPochhammer (b * x) q n) *
        ((u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
          (TauCeti.qPochhammer (b * x) q i * (-a * y) ^ i /
            (TauCeti.qPochhammer (a * x) q i * TauCeti.qPochhammer (b * q ^ n * x) q i))) *
        ((u * q⁻¹) ^ (m.choose 2) *
          ((TauCeti.qPochhammer (q ^ n) q m /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (b * q ^ (n + i) * x) q m)) *
            ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-u ^ i * b * y) ^ m)) := by
  have him : i ≤ i + m := Nat.le_add_right i m
  have hqb_im := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq1 him
  have hqb_ni := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq1 hin
  have hqim_ne : TauCeti.qPochhammer q q (i + m) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (i + m)
  have hadd_b : TauCeti.qPochhammer (b * q ^ n * x) q (i + m) =
      TauCeti.qPochhammer (b * q ^ n * x) q i *
        TauCeti.qPochhammer (b * q ^ (n + i) * x) q m := by
    rw [TauCeti.qPochhammer_add]
    congr 2
    rw [pow_add]; ring
  rw [show -u ^ i * b * y = -(u ^ i * b * y) by ring,
    deformedPhi11_term_inv_q hq0 (q ^ n) (b * q ^ (n + i) * x) u (u ^ i * b * y) m,
    QCalculus.deformedQExpTerm_def, choose_two_add, pow_add, pow_add, pow_add y i m,
    Nat.add_sub_cancel_left, hqb_im, hqb_ni, hadd_b, mul_pow (u ^ i * b) y, mul_pow (u ^ i) b,
    pow_mul u i m, mul_pow u q, mul_pow (-a) y]
  simp only [Nat.add_sub_cancel_left]
  exact qDiffOp_qPochhammer_div_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hqim_ne

/-- **Theorem 9** (`main.tex:403-415`): for $n \in \mathbb{N}$, $x \ne 0$, $q \ne 0$,
$\lVert q \rVert < 1$, nonvanishing denominator parameters, and convergence `huy`,
$$\mathrm{T}(y D_q \mid u)\left\{\frac{(a x; q)_n}{(b x; q)_n}\right\} =
\frac{(a x; q)_n}{(b x; q)_n} \sum_{i = 0}^n (u q)^{\binom{i}{2}} \binom{n}{i}_q
\frac{(b x; q)_i (-a y)^i}{(a x; q)_i (b q^n x; q)_i}
{}_1\Phi_1\left(\begin{array}{c} q^n \\ b q^{n + i} x \end{array}; q, u q^{-1}, -u^i b y\right).$$
-/
theorem deformedQExpOp_qPochhammer_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a b q y u : 𝕜) {x : 𝕜} (n : ℕ) (hx : x ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1) (hbx : ∀ m : ℕ, b * x * q ^ m ≠ 1)
    (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖b * y‖ < 1)) :
    deformedQExpOp q y u
        (fun t ↦ TauCeti.qPochhammer (a * t) q n / TauCeti.qPochhammer (b * t) q n) x =
      (TauCeti.qPochhammer (a * x) q n / TauCeti.qPochhammer (b * x) q n) *
        ∑ i ∈ Finset.range (n + 1),
          (u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
            (TauCeti.qPochhammer (b * x) q i * (-a * y) ^ i /
              (TauCeti.qPochhammer (a * x) q i * TauCeti.qPochhammer (b * q ^ n * x) q i)) *
            deformedPhi11 (q ^ n) (b * q ^ (n + i) * x) q (u * q⁻¹) (-u ^ i * b * y) := by
  have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
  let G : ℕ → ℕ → 𝕜 := fun i k ↦
    u ^ (k.choose 2) * (y ^ k / TauCeti.qPochhammer q q k) *
      ((TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q k)) *
      (QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a) ^ i * b ^ (k - i) *
        (TauCeti.qPochhammer (b * x) q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
          (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * x) q i))))
  have hterm : ∀ k : ℕ,
      deformedQExpOpTerm q y u
          (fun t ↦ TauCeti.qPochhammer (a * t) q n / TauCeti.qPochhammer (b * t) q n) x k =
        ∑ i ∈ Finset.range (n + 1), G i k := fun k ↦ by
    have haxm : TauCeti.qPochhammer (a * x) q (min k n) ≠ 0 :=
      qPochhammer_ne_zero_of_forall hax (min k n)
    have hbxnk : TauCeti.qPochhammer (b * x) q (n + k) ≠ 0 :=
      qPochhammer_ne_zero_of_forall hbx (n + k)
    rw [deformedQExpOpTerm_eq,
      qDiffOp_iterate_qPochhammer_div_min a b q n k hx hq0 hqn haxm hbxnk,
      Finset.mul_sum, Finset.mul_sum]
    have hsub :
        (∑ i ∈ Finset.range (min k n + 1), G i k) = ∑ i ∈ Finset.range (n + 1), G i k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
      rw [Finset.mem_range] at hi1 hi2
      have hki : k < i := by omega
      simp [G, QAnalogue.qBinom_eq_zero_of_lt q hki]
    rw [← hsub]
  have hsumG : ∀ i ∈ Finset.range (n + 1), Summable (G i) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let P_i : 𝕜 :=
      (TauCeti.qPochhammer (a * x) q n / TauCeti.qPochhammer (b * x) q n) *
        ((u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
          (TauCeti.qPochhammer (b * x) q i * (-a * y) ^ i /
            (TauCeti.qPochhammer (a * x) q i * TauCeti.qPochhammer (b * q ^ n * x) q i)))
    have hb_shift : ∀ m : ℕ, (b * q ^ (n + i) * x) * q ^ m ≠ 1 := fun m ↦ by
      rw [show b * q ^ (n + i) * x * q ^ m = b * x * q ^ (n + i + m) by
        rw [pow_add, pow_add]; ring]
      exact hbx (n + i + m)
    have hsum_shift : Summable fun m : ℕ ↦ G i (m + i) := by
      have hs := (summable_norm_deformedQExpTerm_mul_qPochhammer_div (q ^ n) hq1 hb_shift
        (huy_pow_mul huy i)).of_norm.mul_left P_i
      refine hs.congr fun m ↦ ?_
      have halg := qDiffOp_qPochhammer_div_summand a b q y u x n i m hin hq0 hq1
      rw [show -u ^ i * b * y = -(u ^ i * b * y) by ring,
        deformedPhi11_term_inv_q hq0 (q ^ n) (b * q ^ (n + i) * x) u (u ^ i * b * y) m] at halg
      simpa only [G, P_i, mul_assoc, add_comm m i] using halg.symm
    exact (summable_nat_add_iff i).mp hsum_shift
  rw [deformedQExpOp_def, tsum_congr hterm, Summable.tsum_finsetSum hsumG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hprefix : ∑ k ∈ Finset.range i, G i k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [G, QAnalogue.qBinom_eq_zero_of_lt q (Finset.mem_range.mp hk)]
  rw [← (hsumG i hi).sum_add_tsum_nat_add i, hprefix, zero_add, deformedPhi11_eq_tsum]
  let P_i : 𝕜 :=
    (TauCeti.qPochhammer (a * x) q n / TauCeti.qPochhammer (b * x) q n) *
      ((u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
        (TauCeti.qPochhammer (b * x) q i * (-a * y) ^ i /
          (TauCeti.qPochhammer (a * x) q i * TauCeti.qPochhammer (b * q ^ n * x) q i)))
  have hcongr : (fun m : ℕ ↦ G i (m + i)) = fun m : ℕ ↦ P_i *
      ((u * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer (q ^ n) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (b * q ^ (n + i) * x) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-u ^ i * b * y) ^ m)) :=
    funext fun m ↦ by
      rw [add_comm m i]
      exact qDiffOp_qPochhammer_div_summand a b q y u x n i m hin hq0 hq1
  rw [hcongr]
  have hb_shift : ∀ m : ℕ, (b * q ^ (n + i) * x) * q ^ m ≠ 1 := fun m ↦ by
    rw [show b * q ^ (n + i) * x * q ^ m = b * x * q ^ (n + i + m) by rw [pow_add, pow_add]; ring]
    exact hbx (n + i + m)
  have hsum_phi : Summable fun m : ℕ ↦
      (u * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer (q ^ n) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (b * q ^ (n + i) * x) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-u ^ i * b * y) ^ m) := by
    refine (summable_norm_deformedQExpTerm_mul_qPochhammer_div (q ^ n) hq1 hb_shift
      (huy_pow_mul huy i)).of_norm.congr fun m ↦ ?_
    rw [show -u ^ i * b * y = -(u ^ i * b * y) by ring,
      deformedPhi11_term_inv_q hq0 (q ^ n) (b * q ^ (n + i) * x) u (u ^ i * b * y) m,
      show u ^ i * (b * y) = u ^ i * b * y by ring]
  rw [hsum_phi.tsum_mul_left P_i]
  simp only [P_i]
  ring

/-- Corollary of Theorem 9 at $a = b$ (`main.tex:431-440`):
$$\sum_{i = 0}^n (u q)^{\binom{i}{2}} \binom{n}{i}_q \frac{(-a y)^i}{(a q^n x; q)_i}
{}_1\Phi_1\left(\begin{array}{c} q^n \\ a q^{n + i} x \end{array}; q, u q^{-1},
-u^i a y\right) = 1.$$
-/
theorem sum_qBinom_deformedPhi11_eq_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a q y u : 𝕜) {x : 𝕜} (n : ℕ) (hx : x ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1) (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1)) :
    (∑ i ∈ Finset.range (n + 1),
      (u * q) ^ (i.choose 2) * QAnalogue.qBinom q n i *
        ((-a * y) ^ i / TauCeti.qPochhammer (a * q ^ n * x) q i) *
        deformedPhi11 (q ^ n) (a * q ^ (n + i) * x) q (u * q⁻¹) (-u ^ i * a * y)) = 1 := by
  have hthm := deformedQExpOp_qPochhammer_div a a q y u n hx hq0 hq1 hax hax huy
  have hlhs : deformedQExpOp q y u
      (fun t ↦ TauCeti.qPochhammer (a * t) q n / TauCeti.qPochhammer (a * t) q n) x = 1 := by
    have hcongr : ∀ k : ℕ,
        (qDiffOp q)^[k]
            (fun t ↦ TauCeti.qPochhammer (a * t) q n / TauCeti.qPochhammer (a * t) q n) x =
          (qDiffOp q)^[k] (fun _ ↦ (1 : 𝕜)) x := fun k ↦ by
      refine qDiffOp_iterate_congr q k hx hq0 fun j _ ↦ ?_
      refine div_self ?_
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro r _
      rw [show a * (q ^ j * x) * q ^ r = a * x * q ^ (j + r) by rw [pow_add]; ring]
      exact hax (j + r)
    rw [deformedQExpOp_eq_tsum, tsum_congr fun k ↦ by rw [hcongr k], ← deformedQExpOp_eq_tsum,
      deformedQExpOp_const]
  have haxn : TauCeti.qPochhammer (a * x) q n ≠ 0 := qPochhammer_ne_zero_of_forall hax n
  rw [hlhs, div_self haxn, one_mul] at hthm
  rw [hthm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have haxi : TauCeti.qPochhammer (a * x) q i ≠ 0 := qPochhammer_ne_zero_of_forall hax i
  rw [mul_div_mul_left _ _ haxi]

private lemma qDiffOp_pow_div_qPochhammer_alg {K : Type*} [Field K]
    (uci ucm uim yi ym am xni Pqn Pqi Pqm Pqni Pqim Paxn Paxi Paqni Paqnim Pqnm : K)
    (hqim : Pqim ≠ 0) (hqi : Pqi ≠ 0) (hqm : Pqm ≠ 0) (hqni : Pqni ≠ 0)
    (haxn : Paxn ≠ 0) (haqni : Paqni ≠ 0) (haqnim : Paqnim ≠ 0) :
    uci * ucm * uim * (yi * ym / Pqim) *
        (Pqn / Paxn * (Pqim / (Pqi * Pqm) *
          (Pqnm * Paxi * am / (Pqni * (Paqni * Paqnim))) * xni)) =
      Paxn⁻¹ * (Pqn / (Pqi * Pqni) * uci * (Paxi / Paqni) * xni * yi) *
        (ucm * (uim * am * ym / Pqm) * (Pqnm / Paqnim)) := by
  field_simp [hqim, hqi, hqm, hqni, haxn, haqni, haqnim]

private lemma qDiffOp_pow_div_qPochhammer_summand {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a q y u x : 𝕜) (n i m : ℕ) (hin : i ≤ n) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hax : ∀ r : ℕ, a * x * q ^ r ≠ 1) :
    u ^ ((i + m).choose 2) * (y ^ (i + m) / TauCeti.qPochhammer q q (i + m)) *
        ((TauCeti.qPochhammer q q n / TauCeti.qPochhammer (a * x) q n) *
        (QAnalogue.qBinom q (i + m) i *
          (TauCeti.qPochhammer (q ^ n) q (i + m - i) * TauCeti.qPochhammer (a * x) q i *
            a ^ (i + m - i) /
            (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * q ^ n * x) q (i + m))) *
          x ^ (n - i))) =
      (TauCeti.qPochhammer (a * x) q n)⁻¹ *
        (QAnalogue.qBinom q n i * u ^ (i.choose 2) *
          (TauCeti.qPochhammer (a * x) q i / TauCeti.qPochhammer (a * q ^ n * x) q i) *
          x ^ (n - i) * y ^ i) *
        ((u * q⁻¹) ^ (m.choose 2) *
          ((TauCeti.qPochhammer (q ^ n) q m /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * q ^ (n + i) * x) q m)) *
            ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-u ^ i * a * y) ^ m)) := by
  have him : i ≤ i + m := Nat.le_add_right i m
  have hqb_im := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq1 him
  have hqb_ni := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq1 hin
  have hqim_ne : TauCeti.qPochhammer q q (i + m) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (i + m)
  have hqi_ne : TauCeti.qPochhammer q q i ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 i
  have hqm_ne : TauCeti.qPochhammer q q m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 m
  have hqni_ne : TauCeti.qPochhammer q q (n - i) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (n - i)
  have haxn_ne : TauCeti.qPochhammer (a * x) q n ≠ 0 :=
    qPochhammer_ne_zero_of_forall hax n
  have haqni_ne : TauCeti.qPochhammer (a * q ^ n * x) q i ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro r _
    rw [show a * q ^ n * x * q ^ r = a * x * q ^ (n + r) by rw [pow_add]; ring]
    exact hax (n + r)
  have haqnim_ne : TauCeti.qPochhammer (a * q ^ (n + i) * x) q m ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro r _
    rw [show a * q ^ (n + i) * x * q ^ r = a * x * q ^ (n + i + r) by rw [pow_add, pow_add]; ring]
    exact hax (n + i + r)
  have hadd_a : TauCeti.qPochhammer (a * q ^ n * x) q (i + m) =
      TauCeti.qPochhammer (a * q ^ n * x) q i *
        TauCeti.qPochhammer (a * q ^ (n + i) * x) q m := by
    rw [TauCeti.qPochhammer_add]
    congr 2
    rw [pow_add]; ring
  rw [show -u ^ i * a * y = -(u ^ i * a * y) by ring,
    deformedPhi11_term_inv_q hq0 (q ^ n) (a * q ^ (n + i) * x) u (u ^ i * a * y) m,
    QCalculus.deformedQExpTerm_def, choose_two_add, pow_add, pow_add, pow_add y i m,
    Nat.add_sub_cancel_left, hqb_im, hqb_ni, hadd_a, mul_pow (u ^ i * a) y, mul_pow (u ^ i) a,
    pow_mul u i m]
  simp only [Nat.add_sub_cancel_left]
  exact qDiffOp_pow_div_qPochhammer_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hqim_ne hqi_ne hqm_ne hqni_ne haxn_ne haqni_ne haqnim_ne

/-- **Theorem 10** (`main.tex:443-454`): for $n \in \mathbb{N}$, $x \ne 0$, $q \ne 0$,
$\lVert q \rVert < 1$, nonvanishing denominator parameters, and convergence `huy`,
$$\mathrm{T}(y D_q \mid u)\left\{\frac{x^n}{(a x; q)_n}\right\} =
\frac{1}{(a x; q)_n} \sum_{i = 0}^n \binom{n}{i}_q u^{\binom{i}{2}}
\frac{(a x; q)_i}{(a q^n x; q)_i} x^{n - i} y^i
{}_1\Phi_1\left(\begin{array}{c} q^n \\ a q^{n + i} x \end{array}; q, u q^{-1}, -u^i a y\right).$$
-/
theorem deformedQExpOp_pow_div_qPochhammer
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a q y u : 𝕜) {x : 𝕜} (n : ℕ) (hx : x ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1) (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1)) :
    deformedQExpOp q y u (fun t ↦ t ^ n / TauCeti.qPochhammer (a * t) q n) x =
      (TauCeti.qPochhammer (a * x) q n)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n i * u ^ (i.choose 2) *
            (TauCeti.qPochhammer (a * x) q i / TauCeti.qPochhammer (a * q ^ n * x) q i) *
            x ^ (n - i) * y ^ i *
            deformedPhi11 (q ^ n) (a * q ^ (n + i) * x) q (u * q⁻¹) (-u ^ i * a * y) := by
  have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
  let G : ℕ → ℕ → 𝕜 := fun i k ↦
    u ^ (k.choose 2) * (y ^ k / TauCeti.qPochhammer q q k) *
      ((TauCeti.qPochhammer q q n / TauCeti.qPochhammer (a * x) q n) *
      (QAnalogue.qBinom q k i *
        (TauCeti.qPochhammer (q ^ n) q (k - i) * TauCeti.qPochhammer (a * x) q i * a ^ (k - i) /
          (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * q ^ n * x) q k)) *
        x ^ (n - i)))
  have hterm : ∀ k : ℕ,
      deformedQExpOpTerm q y u (fun t ↦ t ^ n / TauCeti.qPochhammer (a * t) q n) x k =
        ∑ i ∈ Finset.range (n + 1), G i k := fun k ↦ by
    have haxnk : TauCeti.qPochhammer (a * x) q (n + k) ≠ 0 :=
      qPochhammer_ne_zero_of_forall hax (n + k)
    rw [deformedQExpOpTerm_eq, qDiffOp_iterate_pow_div_qPochhammer_min a q n k hx hq0 hqn haxnk,
      Finset.mul_sum, Finset.mul_sum]
    have hsub :
        (∑ i ∈ Finset.range (min k n + 1), G i k) = ∑ i ∈ Finset.range (n + 1), G i k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
      rw [Finset.mem_range] at hi1 hi2
      have hki : k < i := by omega
      simp [G, QAnalogue.qBinom_eq_zero_of_lt q hki]
    rw [← hsub]
  have hsumG : ∀ i ∈ Finset.range (n + 1), Summable (G i) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let P_i : 𝕜 :=
      (TauCeti.qPochhammer (a * x) q n)⁻¹ *
        (QAnalogue.qBinom q n i * u ^ (i.choose 2) *
          (TauCeti.qPochhammer (a * x) q i / TauCeti.qPochhammer (a * q ^ n * x) q i) *
          x ^ (n - i) * y ^ i)
    have ha_shift : ∀ m : ℕ, (a * q ^ (n + i) * x) * q ^ m ≠ 1 := fun m ↦ by
      rw [show a * q ^ (n + i) * x * q ^ m = a * x * q ^ (n + i + m) by
        rw [pow_add, pow_add]; ring]
      exact hax (n + i + m)
    have hsum_shift : Summable fun m : ℕ ↦ G i (m + i) := by
      have hs := (summable_norm_deformedQExpTerm_mul_qPochhammer_div (q ^ n) hq1 ha_shift
        (huy_pow_mul huy i)).of_norm.mul_left P_i
      refine hs.congr fun m ↦ ?_
      have halg := qDiffOp_pow_div_qPochhammer_summand a q y u x n i m hin hq0 hq1 hax
      rw [show -u ^ i * a * y = -(u ^ i * a * y) by ring,
        deformedPhi11_term_inv_q hq0 (q ^ n) (a * q ^ (n + i) * x) u (u ^ i * a * y) m] at halg
      simpa only [G, P_i, mul_assoc, add_comm m i] using halg.symm
    exact (summable_nat_add_iff i).mp hsum_shift
  rw [deformedQExpOp_def, tsum_congr hterm, Summable.tsum_finsetSum hsumG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hprefix : ∑ k ∈ Finset.range i, G i k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [G, QAnalogue.qBinom_eq_zero_of_lt q (Finset.mem_range.mp hk)]
  rw [← (hsumG i hi).sum_add_tsum_nat_add i, hprefix, zero_add, deformedPhi11_eq_tsum]
  let P_i : 𝕜 :=
    (TauCeti.qPochhammer (a * x) q n)⁻¹ *
      (QAnalogue.qBinom q n i * u ^ (i.choose 2) *
        (TauCeti.qPochhammer (a * x) q i / TauCeti.qPochhammer (a * q ^ n * x) q i) *
        x ^ (n - i) * y ^ i)
  have hcongr : (fun m : ℕ ↦ G i (m + i)) = fun m : ℕ ↦ P_i *
      ((u * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer (q ^ n) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * q ^ (n + i) * x) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-u ^ i * a * y) ^ m)) :=
    funext fun m ↦ by
      rw [add_comm m i]
      exact qDiffOp_pow_div_qPochhammer_summand a q y u x n i m hin hq0 hq1 hax
  rw [hcongr]
  have ha_shift : ∀ m : ℕ, (a * q ^ (n + i) * x) * q ^ m ≠ 1 := fun m ↦ by
    rw [show a * q ^ (n + i) * x * q ^ m = a * x * q ^ (n + i + m) by rw [pow_add, pow_add]; ring]
    exact hax (n + i + m)
  have hsum_phi : Summable fun m : ℕ ↦
      (u * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer (q ^ n) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * q ^ (n + i) * x) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-u ^ i * a * y) ^ m) := by
    refine (summable_norm_deformedQExpTerm_mul_qPochhammer_div (q ^ n) hq1 ha_shift
      (huy_pow_mul huy i)).of_norm.congr fun m ↦ ?_
    rw [show -u ^ i * a * y = -(u ^ i * a * y) by ring,
      deformedPhi11_term_inv_q hq0 (q ^ n) (a * q ^ (n + i) * x) u (u ^ i * a * y) m,
      show u ^ i * (a * y) = u ^ i * a * y by ring]
  rw [hsum_phi.tsum_mul_left P_i]
  simp only [P_i]
  ring

end Theorems9And10

/-! ### Theorem 11 and Theorem 12: Double-series identities via Fubini exchange -/

section Theorems11And12

/-- **Theorem 11** (`theo_dexp_1Phi1`, `main.tex:471-489`): for $n \in \mathbb{N}$, $x \ne 0$,
$q \ne 0$, $\lVert q \rVert < 1$, $a x q^m \ne 1$, and convergence `huy`, `hvz`,
$$\mathrm{T}(z D_q \mid v)\left\{\frac{1}{(a x; q)_n}
{}_1\Phi_1\left(\begin{array}{c} q^n \\ a q^n x \end{array}; q, u q^{-1}, -a y\right)\right\} =
\frac{1}{(a x; q)_n} \sum_{k = 0}^\infty u^{\binom{k}{2}}
\frac{(q^n; q)_k (a y)^k}{(q; q)_k (a q^n x; q)_k}
{}_1\Phi_1\left(\begin{array}{c} q^{n + k} \\ a q^{n + k} x \end{array}; q, v q^{-1},
-a z\right).$$
-/
theorem deformedQExpOp_qPochhammer_inv_mul_deformedPhi11
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a q y z u v : 𝕜) {x : 𝕜} (n : ℕ) (hx : x ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hax : ∀ m : ℕ, a * x * q ^ m ≠ 1)
    (huy : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖a * y‖ < 1))
    (hvz : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖a * z‖ < 1)) :
    deformedQExpOp q z v
        (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹ *
          deformedPhi11 (q ^ n) (a * q ^ n * t) q (u * q⁻¹) (-a * y)) x =
      (TauCeti.qPochhammer (a * x) q n)⁻¹ *
        ∑' k : ℕ, u ^ (k.choose 2) *
          (TauCeti.qPochhammer (q ^ n) q k * (a * y) ^ k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q ^ n * x) q k)) *
          deformedPhi11 (q ^ (n + k)) (a * q ^ (n + k) * x) q (v * q⁻¹) (-a * z) := by
  let g : ℕ → 𝕜 → 𝕜 := fun k t ↦
    (QCalculus.deformedQExpTerm q u (a * y) k * TauCeti.qPochhammer (q ^ n) q k) *
      (TauCeti.qPochhammer (a * t) q (n + k))⁻¹
  have hfun_eq : ∀ t : 𝕜,
      (TauCeti.qPochhammer (a * t) q n)⁻¹ *
          deformedPhi11 (q ^ n) (a * q ^ n * t) q (u * q⁻¹) (-a * y) =
        ∑' k : ℕ, g k t := fun t ↦ by
    by_cases htn : TauCeti.qPochhammer (a * t) q n = 0
    · rw [htn, inv_zero, zero_mul]
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero |>.symm
      dsimp only [g]
      rw [TauCeti.qPochhammer_add, htn, zero_mul, inv_zero, mul_zero]
    · have htinv : (TauCeti.qPochhammer (a * t) q n)⁻¹ ≠ 0 := inv_ne_zero htn
      rw [deformedPhi11_eq_tsum, ← tsum_mul_left_of_ne_zero htinv]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]
      rw [show -a * y = -(a * y) by ring,
        deformedPhi11_term_inv_q hq0 (q ^ n) (a * q ^ n * t) u (a * y) k,
        TauCeti.qPochhammer_add, show a * t * q ^ n = a * q ^ n * t by ring]
      simp only [div_eq_mul_inv, mul_inv]
      ring
  have hs_orbit : ∀ m : ℕ, ∀ j ≤ m, Summable fun k ↦ g k (q ^ j * x) := fun m j _ ↦ by
    have hxj : ∀ r : ℕ, a * (q ^ j * x) * q ^ r ≠ 1 := fun r ↦ by
      rw [show a * (q ^ j * x) * q ^ r = a * x * q ^ (j + r) by rw [pow_add]; ring]
      exact hax (j + r)
    obtain ⟨δj, hδj_pos, hδj⟩ := exists_pos_le_norm_qPochhammer hq1 hxj
    set Mj : ℝ := Real.exp (‖q ^ n‖ / (1 - ‖q‖)) * δj⁻¹
    refine ((QCalculus.summable_norm_deformedQExpTerm hq1 huy).mul_left Mj |>.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_inv]
    have hnum := QCalculus.norm_qPochhammer_le_exp (q ^ n) hq1 k
    have hden : ‖TauCeti.qPochhammer (a * (q ^ j * x)) q (n + k)‖⁻¹ ≤ δj⁻¹ :=
      inv_anti₀ hδj_pos (hδj (n + k))
    calc ‖QCalculus.deformedQExpTerm q u (a * y) k‖ * ‖TauCeti.qPochhammer (q ^ n) q k‖ *
            ‖TauCeti.qPochhammer (a * (q ^ j * x)) q (n + k)‖⁻¹
        ≤ ‖QCalculus.deformedQExpTerm q u (a * y) k‖ *
            (Real.exp (‖q ^ n‖ / (1 - ‖q‖)) * δj⁻¹) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hnum hden (by positivity) (by positivity))
            (norm_nonneg _)
      _ = Mj * ‖QCalculus.deformedQExpTerm q u (a * y) k‖ := by ring
  let T : ℕ → ℕ → 𝕜 := fun m k ↦
    v ^ (m.choose 2) * (z ^ m / TauCeti.qPochhammer q q m) *
      (QCalculus.deformedQExpTerm q u (a * y) k * TauCeti.qPochhammer (q ^ n) q k *
        (TauCeti.qPochhammer (q ^ (n + k)) q m * a ^ m /
          TauCeti.qPochhammer (a * x) q (m + (n + k))))
  have hT_eq : ∀ m k : ℕ,
      T m k = QCalculus.deformedQExpTerm q v (a * z) m *
        QCalculus.deformedQExpTerm q u (a * y) k *
        (TauCeti.qPochhammer (q ^ n) q k * TauCeti.qPochhammer (q ^ (n + k)) q m /
          TauCeti.qPochhammer (a * x) q (m + (n + k))) := fun m k ↦ by
    simp only [T, QCalculus.deformedQExpTerm_def, mul_pow, div_eq_mul_inv]
    ring
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_qPochhammer hq1 hax
  set M : ℝ := Real.exp (‖q ^ n‖ / (1 - ‖q‖)) * Real.exp (1 / (1 - ‖q‖)) * δ⁻¹
  have hsum_prod : Summable (Function.uncurry T) := by
    refine summable_uncurry_of_norm_le T M (by positivity)
      (QCalculus.summable_norm_deformedQExpTerm hq1 hvz)
      (QCalculus.summable_norm_deformedQExpTerm hq1 huy)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) fun m k ↦ ?_
    rw [hT_eq m k, norm_mul, norm_mul, norm_div]
    have hqn_k := QCalculus.norm_qPochhammer_le_exp (q ^ n) hq1 k
    have hqnk_m : ‖TauCeti.qPochhammer (q ^ (n + k)) q m‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
      refine (QCalculus.norm_qPochhammer_le_exp (q ^ (n + k)) hq1 m).trans
        (Real.exp_le_exp.mpr ?_)
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq1).le
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq1.le
    have hden := inv_anti₀ hδ_pos (hδ (m + (n + k)))
    have hfac : ‖TauCeti.qPochhammer (q ^ n) q k * TauCeti.qPochhammer (q ^ (n + k)) q m‖ /
        ‖TauCeti.qPochhammer (a * x) q (m + (n + k))‖ ≤ M := by
      rw [norm_mul, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul hqn_k hqnk_m (norm_nonneg _) (by positivity)) hden
        (by positivity) (by positivity)
    calc ‖QCalculus.deformedQExpTerm q v (a * z) m‖ * ‖QCalculus.deformedQExpTerm q u (a * y) k‖ *
            (‖TauCeti.qPochhammer (q ^ n) q k * TauCeti.qPochhammer (q ^ (n + k)) q m‖ /
              ‖TauCeti.qPochhammer (a * x) q (m + (n + k))‖)
        ≤ ‖QCalculus.deformedQExpTerm q v (a * z) m‖ *
            ‖QCalculus.deformedQExpTerm q u (a * y) k‖ * M := by gcongr
      _ = M * ‖QCalculus.deformedQExpTerm q v (a * z) m‖ *
            ‖QCalculus.deformedQExpTerm q u (a * y) k‖ := by ring
  have hlhs_eq :
      deformedQExpOp q z v
          (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹ *
            deformedPhi11 (q ^ n) (a * q ^ n * t) q (u * q⁻¹) (-a * y)) x =
        ∑' m : ℕ, ∑' k : ℕ, T m k := by
    rw [deformedQExpOp_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [show (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹ *
        deformedPhi11 (q ^ n) (a * q ^ n * t) q (u * q⁻¹) (-a * y)) =
        fun t ↦ ∑' k, g k t from funext hfun_eq,
      qDiffOp_iterate_tsum q g m hx hq0 (hs_orbit m)]
    have hinner : ∀ k : ℕ, (qDiffOp q)^[m] (g k) x =
        (QCalculus.deformedQExpTerm q u (a * y) k * TauCeti.qPochhammer (q ^ n) q k) *
          (TauCeti.qPochhammer (q ^ (n + k)) q m * a ^ m /
            TauCeti.qPochhammer (a * x) q (m + (n + k))) := fun k ↦ by
      have haxmnk : TauCeti.qPochhammer (a * x) q (m + (n + k)) ≠ 0 :=
        qPochhammer_ne_zero_of_forall hax (m + (n + k))
      change (qDiffOp q)^[m] (fun t ↦
          (QCalculus.deformedQExpTerm q u (a * y) k * TauCeti.qPochhammer (q ^ n) q k) *
            (TauCeti.qPochhammer (a * t) q (n + k))⁻¹) x = _
      rw [qDiffOp_iterate_const_mul, qDiffOp_iterate_qPochhammer_inv a q m (n + k) haxmnk]
    simp_rw [hinner]
    have hsum_m : Summable fun k : ℕ ↦
        v ^ (m.choose 2) * (z ^ m / TauCeti.qPochhammer q q m) *
          (QCalculus.deformedQExpTerm q u (a * y) k * TauCeti.qPochhammer (q ^ n) q k *
            (TauCeti.qPochhammer (q ^ (n + k)) q m * a ^ m /
              TauCeti.qPochhammer (a * x) q (m + (n + k)))) :=
      (hsum_prod.prod_factor m).congr fun k ↦ rfl
    exact (tsum_mul_left_of_summable_mul hsum_m).symm
  rw [hlhs_eq, ← hsum_prod.tsum_comm]
  have haxn : (TauCeti.qPochhammer (a * x) q n)⁻¹ ≠ 0 :=
    inv_ne_zero (qPochhammer_ne_zero_of_forall hax n)
  rw [← tsum_mul_left_of_ne_zero haxn]
  refine tsum_congr fun k ↦ ?_
  let P_k : 𝕜 := (TauCeti.qPochhammer (a * x) q n)⁻¹ *
    (u ^ (k.choose 2) *
      (TauCeti.qPochhammer (q ^ n) q k * (a * y) ^ k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q ^ n * x) q k)))
  have hTk : ∀ m : ℕ, T m k = P_k *
      ((v * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer (q ^ (n + k)) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * q ^ (n + k) * x) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-a * z) ^ m)) := fun m ↦ by
    have hden_add : TauCeti.qPochhammer (a * x) q (m + (n + k)) =
        TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer (a * q ^ n * x) q k *
          TauCeti.qPochhammer (a * q ^ (n + k) * x) q m := by
      rw [show m + (n + k) = (n + k) + m by omega, TauCeti.qPochhammer_add,
        TauCeti.qPochhammer_add, show a * x * q ^ n = a * q ^ n * x by ring,
        show a * x * q ^ (n + k) = a * q ^ (n + k) * x by ring]
    rw [show -a * z = -(a * z) by ring,
      deformedPhi11_term_inv_q hq0 (q ^ (n + k)) (a * q ^ (n + k) * x) v (a * z) m,
      hT_eq m k, hden_add, QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def,
      mul_pow a y, mul_pow a z]
    simp only [P_k, div_eq_mul_inv, mul_inv]
    ring
  simp_rw [hTk]
  have hsum_k : Summable fun m : ℕ ↦ P_k *
      ((v * q⁻¹) ^ (m.choose 2) *
        ((TauCeti.qPochhammer (q ^ (n + k)) q m /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * q ^ (n + k) * x) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) * (-a * z) ^ m)) :=
    (hsum_prod.prod_symm.prod_factor k).congr fun m ↦ hTk m
  rw [tsum_mul_left_of_summable_mul hsum_k, deformedPhi11_eq_tsum]
  simp only [P_k]
  ring

/-- **Theorem 12** (`main.tex:513-530`): for $x \ne 0$, $q \ne 0$, $\lVert q \rVert < 1$,
nonvanishing denominator parameters, and convergence `hconv`, `hvy`,
$$\mathrm{T}(y D_q \mid v)\left\{{}_r\Phi_s\left(
\begin{array}{c} a_1, \ldots, a_r \\ b_1 x, b_2, \ldots, b_s \end{array}; q, u, z
\right)\right\} =
\sum_{n = 0}^\infty u^{\binom{n}{2}}
\frac{(a_1, \ldots, a_r; q)_n}{(q, b_1 x, b_2, \ldots, b_s; q)_n}
{}_1\Phi_1\left(\begin{array}{c} q^n \\ q^n b_1 x \end{array}; q, v q^{-1}, -b_1 y\right)
\big((-1)^n q^{\binom{n}{2}}\big)^{1 + s - r} z^n.$$ -/
theorem deformedQExpOp_deformedBasicHypergeom
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (b₁ q y u v z : 𝕜) {x : 𝕜}
    (hx : x ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hb₁ : ∀ m : ℕ, b₁ * x * q ^ m ≠ 1) (hb : ∀ j : Fin s, ∀ m : ℕ, b j * q ^ m ≠ 1)
    (hconv : (r ≤ s + 1 ∧ ‖u‖ ≤ 1) ∨ (r = s + 2 ∧ (‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1))))
    (hvy : ‖v‖ < 1 ∨ (‖v‖ ≤ 1 ∧ ‖b₁ * y‖ < 1)) :
    deformedQExpOp q y v
        (fun t ↦ QCalculus.deformedBasicHypergeom a (Fin.cons (b₁ * t) b) q u z) x =
      ∑' n : ℕ, u ^ (n.choose 2) *
        (((∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
          (TauCeti.qPochhammer q q n *
            (TauCeti.qPochhammer (b₁ * x) q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n))) *
          deformedPhi11 (q ^ n) (q ^ n * b₁ * x) q (v * q⁻¹) (-b₁ * y) *
          ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((2 : ℤ) + s - r) * z ^ n) := by
  let c : ℕ → 𝕜 := fun n ↦
    u ^ (n.choose 2) *
      ((∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
        (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n)) *
      ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((2 : ℤ) + s - r) * z ^ n
  let g : ℕ → 𝕜 → 𝕜 := fun n t ↦ c n * (TauCeti.qPochhammer (b₁ * t) q n)⁻¹
  have hg_eq : ∀ (n : ℕ) (t : 𝕜),
      QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * t) b) q u z n = g n t := fun n t ↦ by
    dsimp only [g, c]
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hexp : ((1 : ℤ) + ((s + 1 : ℕ) : ℤ) - (r : ℤ)) = (2 : ℤ) + s - r := by
      push_cast; ring
    rw [hexp, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  have hs_orbit : ∀ m : ℕ, ∀ j ≤ m, Summable fun n ↦ g n (q ^ j * x) := fun m j _ ↦ by
    have hbj : ∀ (j' : Fin (s + 1)) (r' : ℕ),
        (Fin.cons (b₁ * (q ^ j * x)) b : Fin (s + 1) → 𝕜) j' * q ^ r' ≠ 1 := fun j' r' ↦ by
      refine Fin.cases ?_ (fun j0 ↦ hb j0 r') j'
      simpa only [Fin.cons_zero, mul_assoc, mul_left_comm (q ^ j) (b₁ * x),
        show b₁ * (q ^ j * x) * q ^ r' = b₁ * x * q ^ (j + r') by rw [pow_add]; ring] using
        hb₁ (j + r')
    refine (?_ : Summable fun n ↦
        QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * (q ^ j * x)) b) q u z n).congr
      fun n ↦ hg_eq n (q ^ j * x)
    rcases hconv with ⟨hrs, hu⟩ | ⟨hrs, huz⟩
    · exact QCalculus.summable_deformedBasicHypergeomTerm_of_le (by omega) a hq1 hu hbj z
    · exact QCalculus.summable_deformedBasicHypergeomTerm_of_eq_succ (by omega) a hq1 hbj huz
  let S : ℕ → ℕ → 𝕜 := fun k n ↦
    v ^ (k.choose 2) * (y ^ k / TauCeti.qPochhammer q q k) *
      (c n * (TauCeti.qPochhammer (q ^ n) q k * b₁ ^ k / TauCeti.qPochhammer (b₁ * x) q (k + n)))
  have hS_eq : ∀ k n : ℕ,
      S k n = c n * deformedQExpOpTerm q y v
        (fun t ↦ (TauCeti.qPochhammer (b₁ * t) q n)⁻¹) x k := fun k n ↦ by
    rw [deformedQExpOpTerm_eq, qDiffOp_iterate_qPochhammer_inv b₁ q k n
      (qPochhammer_ne_zero_of_forall hb₁ (k + n))]
    simp only [S]
    ring
  have hbx_norm : ∀ (j' : Fin (s + 1)) (r' : ℕ),
      (Fin.cons (b₁ * x) b : Fin (s + 1) → 𝕜) j' * q ^ r' ≠ 1 := fun j' r' ↦
    Fin.cases (by simpa only [Fin.cons_zero] using hb₁ r') (fun j0 ↦ hb j0 r') j'
  have hsum_hyp : Summable fun n : ℕ ↦
      ‖QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * x) b) q u z n‖ := by
    rcases hconv with ⟨hrs, hu⟩ | ⟨hrs, huz⟩
    · exact QCalculus.summable_norm_deformedBasicHypergeomTerm_of_le
        (by omega) a hq1 hu hbx_norm z
    · exact QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ (by omega) a hq1
        hbx_norm huz
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_norm_qPochhammer hq1 hb₁
  set M : ℝ := Real.exp (‖b₁ * x‖ / (1 - ‖q‖)) * Real.exp (1 / (1 - ‖q‖)) * δ⁻¹
  have hsum_prod : Summable (Function.uncurry S) := by
    refine summable_uncurry_of_norm_le S M (by positivity)
      (QCalculus.summable_norm_deformedQExpTerm hq1 hvy) hsum_hyp
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) fun k n ↦ ?_
    have hS_fac : S k n =
        QCalculus.deformedQExpTerm q v (b₁ * y) k *
          QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * x) b) q u z n *
          (TauCeti.qPochhammer (b₁ * x) q n * TauCeti.qPochhammer (q ^ n) q k /
            TauCeti.qPochhammer (b₁ * x) q (k + n)) := by
      have hbxn : TauCeti.qPochhammer (b₁ * x) q n ≠ 0 := qPochhammer_ne_zero_of_forall hb₁ n
      rw [hg_eq n x, QCalculus.deformedQExpTerm_def]
      dsimp only [S, g]
      rw [mul_pow b₁ y]
      field_simp [hbxn]
    rw [hS_fac, norm_mul, norm_mul, norm_div]
    have hbx_n := QCalculus.norm_qPochhammer_le_exp (b₁ * x) hq1 n
    have hqn_k : ‖TauCeti.qPochhammer (q ^ n) q k‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
      refine (QCalculus.norm_qPochhammer_le_exp (q ^ n) hq1 k).trans (Real.exp_le_exp.mpr ?_)
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq1).le
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq1.le
    have hden := inv_anti₀ hδ_pos (hδ (k + n))
    have hfac : ‖TauCeti.qPochhammer (b₁ * x) q n * TauCeti.qPochhammer (q ^ n) q k‖ /
        ‖TauCeti.qPochhammer (b₁ * x) q (k + n)‖ ≤ M := by
      rw [norm_mul, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul hbx_n hqn_k (norm_nonneg _) (by positivity)) hden
        (by positivity) (by positivity)
    calc ‖QCalculus.deformedQExpTerm q v (b₁ * y) k‖ *
            ‖QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * x) b) q u z n‖ *
            (‖TauCeti.qPochhammer (b₁ * x) q n * TauCeti.qPochhammer (q ^ n) q k‖ /
              ‖TauCeti.qPochhammer (b₁ * x) q (k + n)‖)
        ≤ ‖QCalculus.deformedQExpTerm q v (b₁ * y) k‖ *
            ‖QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * x) b) q u z n‖ * M := by
          gcongr
      _ = M * ‖QCalculus.deformedQExpTerm q v (b₁ * y) k‖ *
            ‖QCalculus.deformedBasicHypergeomTerm a (Fin.cons (b₁ * x) b) q u z n‖ := by ring
  have hlhs_eq :
      deformedQExpOp q y v
          (fun t ↦ QCalculus.deformedBasicHypergeom a (Fin.cons (b₁ * t) b) q u z) x =
        ∑' k : ℕ, ∑' n : ℕ, S k n := by
    rw [deformedQExpOp_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    have hfun : (fun t ↦ QCalculus.deformedBasicHypergeom a (Fin.cons (b₁ * t) b) q u z) =
        fun t ↦ ∑' n : ℕ, g n t := funext fun t ↦ by
      rw [QCalculus.deformedBasicHypergeom_def]
      exact tsum_congr fun n ↦ hg_eq n t
    rw [hfun, qDiffOp_iterate_tsum q g k hx hq0 (hs_orbit k)]
    have hinner : ∀ n : ℕ, (qDiffOp q)^[k] (g n) x =
        c n * (TauCeti.qPochhammer (q ^ n) q k * b₁ ^ k /
          TauCeti.qPochhammer (b₁ * x) q (k + n)) := fun n ↦ by
      have hbxkn : TauCeti.qPochhammer (b₁ * x) q (k + n) ≠ 0 :=
        qPochhammer_ne_zero_of_forall hb₁ (k + n)
      change (qDiffOp q)^[k] (fun t ↦ c n * (TauCeti.qPochhammer (b₁ * t) q n)⁻¹) x = _
      rw [qDiffOp_iterate_const_mul, qDiffOp_iterate_qPochhammer_inv b₁ q k n hbxkn]
    simp_rw [hinner]
    have hsum_k : Summable fun n : ℕ ↦
        v ^ (k.choose 2) * (y ^ k / TauCeti.qPochhammer q q k) *
          (c n * (TauCeti.qPochhammer (q ^ n) q k * b₁ ^ k /
            TauCeti.qPochhammer (b₁ * x) q (k + n))) :=
      (hsum_prod.prod_factor k).congr fun n ↦ rfl
    exact (tsum_mul_left_of_summable_mul hsum_k).symm
  rw [hlhs_eq, ← hsum_prod.tsum_comm]
  refine tsum_congr fun n ↦ ?_
  have hS_congr : (fun k : ℕ ↦ S k n) = fun k : ℕ ↦
      c n * deformedQExpOpTerm q y v (fun t ↦ (TauCeti.qPochhammer (b₁ * t) q n)⁻¹) x k :=
    funext fun k ↦ hS_eq k n
  have hsum_n : Summable fun k : ℕ ↦
      c n * deformedQExpOpTerm q y v (fun t ↦ (TauCeti.qPochhammer (b₁ * t) q n)⁻¹) x k :=
    (hsum_prod.prod_symm.prod_factor n).congr fun k ↦ hS_eq k n
  rw [hS_congr, tsum_mul_left_of_summable_mul hsum_n, ← deformedQExpOp_def,
    deformedQExpOp_qPochhammer_inv b₁ q y v x n hq0 hb₁,
    show b₁ * q ^ n * x = q ^ n * b₁ * x by ring]
  dsimp only [c]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Theorems11And12

end Papers.arxiv_2502_20109
