module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22500.OrderIdentities

/-!
# Characterizations and Algebraic Group Structure of Deformed $q$-Appell Sequences

Formalizes Sections 2.2 and 2.3 of Ronald Orozco López, *Deformed Bivariate $q$-Appell Polynomials*
(`arXiv:2505.22500v1`): characterizations of $u$-deformed $q$-Appell sequences and the umbral
operations and commutative group $\mathfrak{A}(q; u) \simeq^* (K\llbracket t \rrbracket)^\times$.

## Main declarations

* `Papers.«arxiv-2505.22500».IsDeformedQAppellSeq`,
  `Papers.«arxiv-2505.22500».coeff_indep_of_polyQDeriv`,
  `Papers.«arxiv-2505.22500».deformedQAppellSeq_tfae`,
  `Papers.«arxiv-2505.22500».isDeformedQAppellSeq_monic_iff_psComplexPow`.
* `Papers.«arxiv-2505.22500».polySeqAdd`, `Papers.«arxiv-2505.22500».polySeqSmul`,
  `Papers.«arxiv-2505.22500».umbralMul`, `Papers.«arxiv-2505.22500».deformedUmbralMul`,
  `Papers.«arxiv-2505.22500».deformedAppellId`, `Papers.«arxiv-2505.22500».HasDeterminingSeries`.
* `Papers.«arxiv-2505.22500».isDeformedQAppellSeq_polySeqAdd`,
  `Papers.«arxiv-2505.22500».isDeformedQAppellSeq_deformedUmbralMul`,
  `Papers.«arxiv-2505.22500».existsUnique_deformedUmbralMul_inv`,
  `Papers.«arxiv-2505.22500».DeformedQAppellElem`,
  `Papers.«arxiv-2505.22500».determiningSeriesMulEquiv`,
  `Papers.«arxiv-2505.22500».deformedUmbralMul_two_of_three`.

## Source correspondence

* Theorem 10 (`\label{theo-charac}`, Eqs. `\label{eqn_pn}`, `\label{eqn-der-pn}`, `\label{eqn_pn2}`,
  lines 373--429): `IsDeformedQAppellSeq`, `isDeformedQAppellSeq_iff_qDeriv`,
  `coeff_indep_of_polyQDeriv`, `isDeformedQAppellSeq_iff_exists_seq`, `exists_seq_iff_exists_qEGF`,
  `exists_seq_iff_exists_polyQDeriv_sum`, `deformedQAppellPoly_eq_sum_polyQDeriv_of_le`,
  `deformedQAppellSeq_tfae`, `isDeformedQAppellSeq_monic_iff_psComplexPow`.
* Section 2.3, Theorems 11--12 (`\label{theo_prod_qappel}`), Corollary 3, & $\mathfrak{A}(q; u)$
  (lines 433--493): `polySeqAdd`, `polySeqSmul`, `umbralMul`, `deformedUmbralMul`,
  `deformedAppellId`, `isDeformedQAppellSeq_polySeqAdd`, `hasDeterminingSeries_deformedUmbralMul`,
  `isDeformedQAppellSeq_deformedUmbralMul`, `deformedUmbralMul_comm`, `deformedUmbralMul_assoc`,
  `existsUnique_deformedUmbralMul_inv`, `DeformedQAppellElem`, `determiningSeriesMulEquiv`,
  `deformedUmbralMul_two_of_three`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

private lemma finset_sum_coeff {ι R : Type*} [CommRing R] (s : Finset ι) (F : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl
private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (u : R) (Q : Polynomial R) (m : ℕ) :
    (Q.comp (Polynomial.C u * Polynomial.X)).coeff m = Q.coeff m * u ^ m := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial i r =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : i = m <;> simp [h]

/-! ### Characterizations of $u$-deformed $q$-Appell polynomial sequences -/

/-- A polynomial sequence $(P_n)_{n \ge 0}$ is $u$-deformed $q$-Appell if $P_0 = C c_0$ for a unit
$c_0$ and $D_q P_{n+1}(X) = [n+1]_q P_n(u X)$ for all $n$. -/
def IsDeformedQAppellSeq {R : Type*} [CommRing R] (q u : R) (P : ℕ → Polynomial R) : Prop :=
  (∃ c₀ : R, IsUnit c₀ ∧ P 0 = Polynomial.C c₀) ∧ ∀ n : ℕ,
    QAnalogue.polyQDeriv q (P (n + 1)) =
      QAnalogue.qInt q (n + 1) • (P n).comp (Polynomial.C u * Polynomial.X)

/-- Unfolding equivalence for `IsDeformedQAppellSeq`. -/
theorem isDeformedQAppellSeq_def {R : Type*} [CommRing R] (q u : R) (P : ℕ → Polynomial R) :
    IsDeformedQAppellSeq q u P ↔ (∃ c₀ : R, IsUnit c₀ ∧ P 0 = Polynomial.C c₀) ∧ ∀ n : ℕ,
      QAnalogue.polyQDeriv q (P (n + 1)) =
        QAnalogue.qInt q (n + 1) • (P n).comp (Polynomial.C u * Polynomial.X) := Iff.rfl

/-- Every `deformedQAppellPoly q u a` with unit $a_0$ satisfies `IsDeformedQAppellSeq q u`. -/
theorem isDeformedQAppellSeq_deformedQAppellPoly {R : Type*} [CommRing R] (q u : R) {a : ℕ → R}
    (ha0 : IsUnit (a 0)) : IsDeformedQAppellSeq q u (deformedQAppellPoly q u a) :=
  ⟨⟨a 0, ha0, by rw [deformedQAppellPoly_def]; simp⟩,
   fun n ↦ by simpa using polyQDeriv_deformedQAppellPoly q u a (n + 1)⟩

/-- For $n < k$, the $k$-th iterated polynomial $q$-derivative of $X^n$ vanishes. -/
theorem iterate_polyQDeriv_X_pow_of_lt {R : Type*} [CommRing R] (q : R) {n k : ℕ} (hnk : n < k) :
    (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial R) ^ n) = 0 := by
  rw [iterate_polyQDeriv_X_pow, QAnalogue.qBinom_eq_zero_of_lt q hnk, zero_mul, zero_smul]

/-- Analytic Jackson $q$-derivative characterization over a nontrivially normed field. -/
theorem isDeformedQAppellSeq_iff_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 1) (u : 𝕜) (P : ℕ → Polynomial 𝕜) :
    IsDeformedQAppellSeq q u P ↔ (∃ c₀ : 𝕜, c₀ ≠ 0 ∧ P 0 = Polynomial.C c₀) ∧ ∀ n : ℕ, ∀ x : 𝕜,
      QCalculus.qDeriv q (fun t ↦ (P (n + 1)).eval t) x =
        QAnalogue.qInt q (n + 1) * (P n).eval (u * x) := by
  obtain ⟨w, hw⟩ := NormedField.exists_one_lt_norm 𝕜
  have : Infinite 𝕜 := Infinite.of_injective (fun m : ℕ ↦ w ^ m) fun _ _ hij ↦
    (pow_right_strictMono₀ hw).injective (by simpa [norm_pow] using congrArg norm hij)
  rw [isDeformedQAppellSeq_def]
  refine and_congr (exists_congr fun _ ↦ by simp [isUnit_iff_ne_zero]) (forall_congr' fun n ↦
    ⟨fun hn x ↦ ?_, fun hn ↦ Polynomial.funext fun x ↦ ?_⟩)
  · rw [← eval_polyQDeriv_eq_qDeriv hq, hn]; simp [Polynomial.eval_comp]
  · rw [eval_polyQDeriv_eq_qDeriv hq, hn x]; simp [Polynomial.eval_comp]

/-- Analytic non-vacuity witness: $\lVert q \rVert < 1$ gives `[n]_q! ≠ 0` for all $n$. -/
theorem fact_qFactorial_ne_zero_of_norm_lt_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) :=
  ⟨QCalculus.qFactorial_ne_zero_of_norm_lt_one hq⟩

section FieldCharacterizations

variable {K : Type*} [Field K]

/-- Over a field $K$, `IsDeformedQAppellSeq` requires $P_0 = C c_0$ with $c_0 \ne 0$. -/
theorem isDeformedQAppellSeq_iff_field (q u : K) (P : ℕ → Polynomial K) :
    IsDeformedQAppellSeq q u P ↔ (∃ c₀ : K, c₀ ≠ 0 ∧ P 0 = Polynomial.C c₀) ∧ ∀ n : ℕ,
      QAnalogue.polyQDeriv q (P (n + 1)) =
        QAnalogue.qInt q (n + 1) • (P n).comp (Polynomial.C u * Polynomial.X) :=
  (isDeformedQAppellSeq_def q u P).trans <|
    and_congr (exists_congr fun _ ↦ by simp [isUnit_iff_ne_zero]) Iff.rfl

private lemma qInt_ne_zero_of_qFactorial {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) : QAnalogue.qInt q m ≠ 0 := by
  rcases m with _ | k; · omega
  exact fun h0 ↦ hq (k + 1) (by rw [QAnalogue.qFactorial_succ, h0, mul_zero])
private lemma qBinom_ne_zero_of_qFactorial {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) : QAnalogue.qBinom q n k ≠ 0 := fun h0 ↦ by
  have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  rw [h0, zero_mul, zero_mul] at hbin; exact hq n hbin.symm

/-- Coefficient-independence step: $D_q P_{n+1}(X) = [n+1]_q P_n(u X)$ forces $c_{n+1,k} = c_{n,k}$
for $k \le n$ when $[m]_q! \ne 0$ and $u \ne 0$. -/
theorem coeff_indep_of_polyQDeriv {q u : K} (hq : ∀ m : ℕ, QAnalogue.qFactorial q m ≠ 0)
    (hu : u ≠ 0) {P : ℕ → Polynomial K} {c : ℕ → ℕ → K} (hP : ∀ m : ℕ, P m = ∑ k ∈ range (m + 1),
      Polynomial.monomial (m - k) (QAnalogue.qBinom q m k * c m k * u ^ ((m - k).choose 2)))
    {n : ℕ} (hderiv : QAnalogue.polyQDeriv q (P (n + 1)) =
      QAnalogue.qInt q (n + 1) • (P n).comp (Polynomial.C u * Polynomial.X))
    {k : ℕ} (hkn : k ≤ n) : c (n + 1) k = c n k := by
  have hPm : ∀ m, P m = deformedQAppellPoly q u (c m) m := fun m ↦ by
    rw [hP m, deformedQAppellPoly_def]; exact sum_congr rfl fun _ _ ↦ by rw [mul_right_comm]
  rw [hPm (n + 1), hPm n, polyQDeriv_deformedQAppellPoly] at hderiv
  have hc := congrArg (fun Q : Polynomial K ↦ Q.coeff (n - k)) hderiv
  simp only [Nat.add_sub_cancel, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_comp_C_mul_X,
    coeff_deformedQAppellPoly_of_le q u _ (Nat.sub_le n k), Nat.sub_sub_self hkn] at hc
  have hlin : (QAnalogue.qInt q (n + 1) * QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) *
      u ^ (n - k)) * (c (n + 1) k - c n k) = 0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left <| mul_ne_zero (mul_ne_zero (mul_ne_zero
    (qInt_ne_zero_of_qFactorial hq (n + 1) (Nat.succ_pos n)) (qBinom_ne_zero_of_qFactorial hq hkn))
    (pow_ne_zero ((n - k).choose 2) hu)) (pow_ne_zero (n - k) hu))

/-- Equivalence between `IsDeformedQAppellSeq` and `deformedQAppellPoly q u a` ($a_0 \ne 0$) for
all $u \in K$ (including $u = 0$) when $[n]_q! \ne 0$. -/
theorem isDeformedQAppellSeq_iff_exists_seq {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (P : ℕ → Polynomial K) : IsDeformedQAppellSeq q u P ↔
      ∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = deformedQAppellPoly q u a n := by
  refine ⟨fun hP ↦ ?_, fun ⟨a, ha0, hPa⟩ ↦ ?_⟩
  · rcases (isDeformedQAppellSeq_iff_field q u P).mp hP with ⟨⟨c₀, hc₀, hP0⟩, hderiv⟩
    refine ⟨fun n ↦ (P n).eval 0, by simpa [hP0] using hc₀, fun n ↦ ?_⟩
    induction n with
    | zero => simp [deformedQAppellPoly_def, hP0]
    | succ n ih =>
      have hdiff : QAnalogue.polyQDeriv q
          (P (n + 1) - deformedQAppellPoly q u (fun m ↦ (P m).eval 0) (n + 1)) = 0 := by
        rw [map_sub, hderiv n, ih, polyQDeriv_deformedQAppellPoly]
        simp
      have hconst := (QAnalogue.polyQDeriv_eq_zero_iff
        (fun d ↦ (isUnit_iff_ne_zero.mpr
          (qInt_ne_zero_of_qFactorial hq (d + 1) (Nat.succ_pos d))).isRegular)
        _).mp hdiff
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, eval_deformedQAppellPoly_zero,
        sub_self, map_zero] at hconst
      exact sub_eq_zero.mp hconst
  · rw [funext hPa]; exact isDeformedQAppellSeq_deformedQAppellPoly q u (isUnit_iff_ne_zero.mpr ha0)

/-- Exact degree `(P n).natDegree = n` when $[n]_q! \ne 0$ and $u \ne 0$. -/
theorem natDegree_of_isDeformedQAppellSeq {q u : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (hu : u ≠ 0) {P : ℕ → Polynomial K} (hP : IsDeformedQAppellSeq q u P) (n : ℕ) :
    (P n).natDegree = n := by
  obtain ⟨a, ha0, hPa⟩ := (isDeformedQAppellSeq_iff_exists_seq hq u P).mp hP; rw [hPa n]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_deformedQAppellPoly_le q u a n) ?_
  rw [coeff_deformedQAppellPoly_of_le q u a le_rfl]; simp [mul_ne_zero (pow_ne_zero _ hu) ha0]

/-- Nonzero leading coefficient $u^{\binom{n}{2}} P_0(0)$ when $[n]_q! \ne 0$ and $u \ne 0$. -/
theorem leadingCoeff_of_isDeformedQAppellSeq {q u : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (hu : u ≠ 0) {P : ℕ → Polynomial K} (hP : IsDeformedQAppellSeq q u P) (n : ℕ) :
    (P n).leadingCoeff = u ^ (n.choose 2) * (P 0).eval 0 ∧ (P n).leadingCoeff ≠ 0 := by
  obtain ⟨a, ha0, hPa⟩ := (isDeformedQAppellSeq_iff_exists_seq hq u P).mp hP
  have hlc : (P n).leadingCoeff = u ^ (n.choose 2) * a 0 := by
    rw [Polynomial.leadingCoeff, natDegree_of_isDeformedQAppellSeq hq hu hP n, hPa n,
      coeff_deformedQAppellPoly_of_le q u a le_rfl]; simp
  exact ⟨hlc.trans (by rw [hPa 0, eval_deformedQAppellPoly_zero]),
    hlc ▸ mul_ne_zero (pow_ne_zero _ hu) ha0⟩

/-- Operator representation $\mathrm{P}_{n,q}(X; u) =
\sum_{k=0}^n \frac{u^{\binom{n-k}{2}} a_k}{[k]_q!} D_q^k X^n$. -/
theorem deformedQAppellPoly_eq_sum_polyQDeriv {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (n : ℕ) : deformedQAppellPoly q u a n = ∑ k ∈ range (n + 1),
      (u ^ ((n - k).choose 2) * a k / QAnalogue.qFactorial q k) •
        (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n) := by
  rw [deformedQAppellPoly_def]; refine sum_congr rfl fun k _ ↦ ?_
  rw [iterate_polyQDeriv_X_pow, smul_smul, ← Polynomial.C_mul_X_pow_eq_monomial,
    ← Polynomial.smul_eq_C_mul]; congr 1; field_simp [hq k]

/-- Extending the $D_q$-operator sum to any $N \ge n + 1$ yields the identical polynomial. -/
theorem deformedQAppellPoly_eq_sum_polyQDeriv_of_le {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) {n N : ℕ} (hN : n + 1 ≤ N) :
    deformedQAppellPoly q u a n = ∑ k ∈ range N,
      (u ^ ((n - k).choose 2) * a k / QAnalogue.qFactorial q k) •
        (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n) := by
  rw [deformedQAppellPoly_eq_sum_polyQDeriv hq u a n]; refine sum_subset (range_mono hN) fun k _ h ↦
    by rw [mem_range, not_lt] at h; rw [iterate_polyQDeriv_X_pow_of_lt q (by omega), smul_zero]

/-- Equivalence between `deformedQAppellPoly` expansion and the iterated-$D_q$ formula. -/
theorem exists_seq_iff_exists_polyQDeriv_sum {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (P : ℕ → Polynomial K) :
    (∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = deformedQAppellPoly q u a n) ↔
      ∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = ∑ k ∈ range (n + 1),
        (u ^ ((n - k).choose 2) * a k / QAnalogue.qFactorial q k) •
          (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n) :=
  exists_congr fun a ↦ and_congr_right fun _ ↦ forall_congr' fun n ↦ by
    rw [deformedQAppellPoly_eq_sum_polyQDeriv hq u a n]

/-- Equivalence between `IsDeformedQAppellSeq` and the iterated-$D_q$ operator representation. -/
theorem isDeformedQAppellSeq_iff_exists_polyQDeriv_sum {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (P : ℕ → Polynomial K) :
    IsDeformedQAppellSeq q u P ↔ ∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = ∑ k ∈ range (n + 1),
      (u ^ ((n - k).choose 2) * a k / QAnalogue.qFactorial q k) •
        (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n) :=
  (isDeformedQAppellSeq_iff_exists_seq hq u P).trans (exists_seq_iff_exists_polyQDeriv_sum hq u P)

/-- Equivalence between `deformedQAppellPoly` and formal $q$-EGF over an infinite field. -/
theorem exists_seq_iff_exists_qEGF [Infinite K] {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (P : ℕ → Polynomial K) :
    (∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = deformedQAppellPoly q u a n) ↔
      ∃ A : PowerSeries K, PowerSeries.constantCoeff A ≠ 0 ∧ ∀ x : K,
        A * PowerSeries.rescale x (deformedQExpSeries q u) = qEGF q (fun n ↦ (P n).eval x) := by
  refine ⟨fun ⟨a, ha0, hPa⟩ ↦ ⟨qEGF q a, by simpa using ha0, fun x ↦ ?_⟩,
    fun ⟨A, hA0, hgf⟩ ↦ ⟨seqOfQEGF q A, by simpa using hA0, fun n ↦ Polynomial.funext fun x ↦ ?_⟩⟩
  · simp_rw [hPa]; exact qEGF_deformedQAppellPoly hq u a x
  · have hx := hgf x; rw [← qEGF_seqOfQEGF hq A, qEGF_deformedQAppellPoly hq] at hx
    simpa [seqOfQEGF_qEGF hq] using congrArg (fun F ↦ seqOfQEGF q F n) hx.symm

/-- Equivalence between `IsDeformedQAppellSeq` and formal $q$-EGF over an infinite field. -/
theorem isDeformedQAppellSeq_iff_exists_qEGF [Infinite K] {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (P : ℕ → Polynomial K) :
    IsDeformedQAppellSeq q u P ↔ ∃ A : PowerSeries K, PowerSeries.constantCoeff A ≠ 0 ∧ ∀ x : K,
      A * PowerSeries.rescale x (deformedQExpSeries q u) = qEGF q (fun n ↦ (P n).eval x) :=
  (isDeformedQAppellSeq_iff_exists_seq hq u P).trans (exists_seq_iff_exists_qEGF hq u P)

/-- Equivalence between formal $q$-EGF and iterated-$D_q$ formula over an infinite field. -/
theorem exists_qEGF_iff_exists_polyQDeriv_sum [Infinite K] {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (P : ℕ → Polynomial K) :
    (∃ A : PowerSeries K, PowerSeries.constantCoeff A ≠ 0 ∧ ∀ x : K,
      A * PowerSeries.rescale x (deformedQExpSeries q u) = qEGF q (fun n ↦ (P n).eval x)) ↔
      ∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = ∑ k ∈ range (n + 1),
        (u ^ ((n - k).choose 2) * a k / QAnalogue.qFactorial q k) •
          (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n) :=
  (exists_seq_iff_exists_qEGF hq u P).symm.trans (exists_seq_iff_exists_polyQDeriv_sum hq u P)

/-- Four-way equivalence characterizing $u$-deformed $q$-Appell sequences over an infinite field. -/
theorem deformedQAppellSeq_tfae [Infinite K] {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (P : ℕ → Polynomial K) : List.TFAE
      [IsDeformedQAppellSeq q u P,
       ∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = deformedQAppellPoly q u a n,
       ∃ A : PowerSeries K, PowerSeries.constantCoeff A ≠ 0 ∧ ∀ x : K,
         A * PowerSeries.rescale x (deformedQExpSeries q u) = qEGF q (fun n ↦ (P n).eval x),
       ∃ a : ℕ → K, a 0 ≠ 0 ∧ ∀ n : ℕ, P n = ∑ k ∈ range (n + 1),
         (u ^ ((n - k).choose 2) * a k / QAnalogue.qFactorial q k) •
           (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n)] := by
  tfae_have 1 ↔ 2 := isDeformedQAppellSeq_iff_exists_seq hq u P
  tfae_have 2 ↔ 3 := exists_seq_iff_exists_qEGF hq u P
  tfae_have 2 ↔ 4 := exists_seq_iff_exists_polyQDeriv_sum hq u P
  tfae_finish

end FieldCharacterizations

/-! ### Complex-order generating-series characterization over $\mathbb{C}$ -/

/-- Inversion of `psComplexPow` on constant-$1$ series for $\alpha \ne 0$. -/
theorem eq_psComplexPow_iff_of_constantCoeff_eq_one {A B : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A = 1) (hB : PowerSeries.constantCoeff B = 1) {α : ℂ}
    (hα : α ≠ 0) : B = psComplexPow A α ↔ A = psComplexPow B α⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h
  · rw [psComplexPow_mul_of_constantCoeff_eq_one hA, mul_inv_cancel₀ hα,
      psComplexPow_one (by simp [hA])]
  · rw [psComplexPow_mul_of_constantCoeff_eq_one hB, inv_mul_cancel₀ hα,
      psComplexPow_one (by simp [hB])]

/-- Complex-order generating-series characterization of normalized ($P_0 = 1$) $u$-deformed
$q$-Appell sequences over $\mathbb{C}$ for any $\alpha \ne 0$. -/
theorem isDeformedQAppellSeq_monic_iff_psComplexPow {q : ℂ}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : ℂ) {α : ℂ} (hα : α ≠ 0)
    (P : ℕ → Polynomial ℂ) : (IsDeformedQAppellSeq q u P ∧ P 0 = 1) ↔
      ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧ ∀ x : ℂ,
        psComplexPow A α * PowerSeries.rescale x (deformedQExpSeries q u) =
          qEGF q (fun n ↦ (P n).eval x) := by
  refine ⟨fun ⟨hP, hP0⟩ ↦ ?_, fun ⟨A, hA1, hgf⟩ ↦ ?_⟩
  · obtain ⟨B, _, hgf⟩ := (isDeformedQAppellSeq_iff_exists_qEGF hq u P).mp hP
    have hB1 : PowerSeries.constantCoeff B = 1 := by
      simpa [hP0] using congrArg PowerSeries.constantCoeff (hgf 0)
    have hA1 : PowerSeries.constantCoeff (psComplexPow B α⁻¹) = 1 := by
      rw [constantCoeff_psComplexPow (by simp [hB1]), hB1, Complex.log_one, mul_zero,
        Complex.exp_zero]
    exact ⟨psComplexPow B α⁻¹, hA1, fun x ↦ by
      rw [← (eq_psComplexPow_iff_of_constantCoeff_eq_one hA1 hB1 hα).mpr rfl]; exact hgf x⟩
  · have hA0 : PowerSeries.constantCoeff A ≠ 0 := by simp [hA1]
    have hP : IsDeformedQAppellSeq q u P := (isDeformedQAppellSeq_iff_exists_qEGF hq u P).mpr
      ⟨psComplexPow A α, constantCoeff_psComplexPow_ne_zero hA0 α, hgf⟩
    rcases (isDeformedQAppellSeq_iff_field q u P).mp hP with ⟨⟨c₀, _, hc₀⟩, _⟩
    have hc := congrArg PowerSeries.constantCoeff (hgf 0)
    rw [map_mul, constantCoeff_psComplexPow hA0, hA1, Complex.log_one, mul_zero,
      Complex.exp_zero] at hc
    exact ⟨hP, by simp [hc₀, show c₀ = 1 by simpa [hc₀] using hc.symm]⟩

/-! ### Determining series, umbral operations, and commutative group $\mathfrak{A}(q; u)$ -/

section PolySeqOps

variable {R : Type*} [CommRing R]

/-- Componentwise sum $(f + g)_n = f_n + g_n$ of two polynomial sequences. -/
noncomputable def polySeqAdd (f g : ℕ → Polynomial R) (n : ℕ) : Polynomial R := f n + g n
/-- Unfolding formula for `polySeqAdd`. -/
theorem polySeqAdd_def (f g : ℕ → Polynomial R) (n : ℕ) : polySeqAdd f g n = f n + g n := rfl

/-- Componentwise scalar multiple $(\alpha \cdot f)_n = \alpha f_n$ of a polynomial sequence. -/
noncomputable def polySeqSmul (α : R) (f : ℕ → Polynomial R) (n : ℕ) : Polynomial R := α • f n
/-- Unfolding formula for `polySeqSmul`. -/
theorem polySeqSmul_def (α : R) (f : ℕ → Polynomial R) (n : ℕ) : polySeqSmul α f n = α • f n := rfl

/-- Standard ($u = 1$) umbral product $(f * g)_n(X) = \sum_{k=0}^n ([X^k] f_n) g_k(X)$. -/
noncomputable def umbralMul (f g : ℕ → Polynomial R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ range (n + 1), (f n).coeff k • g k
/-- Unfolding formula for `umbralMul`. -/
theorem umbralMul_def (f g : ℕ → Polynomial R) (n : ℕ) :
    umbralMul f g n = ∑ k ∈ range (n + 1), (f n).coeff k • g k := rfl

/-- Identity polynomial sequence $I_n(X; u) = u^{\binom{n}{2}} X^n$. -/
noncomputable def deformedAppellId (u : R) (n : ℕ) : Polynomial R :=
  Polynomial.monomial n (u ^ (n.choose 2))
/-- Unfolding formula for `deformedAppellId`. -/
theorem deformedAppellId_def (u : R) (n : ℕ) :
    deformedAppellId u n = Polynomial.monomial n (u ^ (n.choose 2)) := rfl

/-- Commutativity of `polySeqAdd`: $f + g = g + f$. -/
theorem polySeqAdd_comm (f g : ℕ → Polynomial R) : polySeqAdd f g = polySeqAdd g f :=
  funext fun _ ↦ by simp only [polySeqAdd_def, add_comm]

/-- Associativity of `polySeqAdd`: $f + (g + h) = (f + g) + h$. -/
theorem polySeqAdd_assoc (f g h : ℕ → Polynomial R) :
    polySeqAdd f (polySeqAdd g h) = polySeqAdd (polySeqAdd f g) h :=
  funext fun _ ↦ by simp only [polySeqAdd_def, add_assoc]

private lemma deformedAppellId_eq_deformedQAppellPoly (q u : R) (n : ℕ) :
    deformedAppellId u n = deformedQAppellPoly q u (fun k ↦ if k = 0 then 1 else 0) n := by
  rw [deformedAppellId_def, deformedQAppellPoly_def, sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [hk0]
  · exact fun h ↦ absurd (mem_range.mpr (Nat.succ_pos n)) h

/-- The identity sequence `deformedAppellId u` is a $u$-deformed $q$-Appell sequence. -/
theorem isDeformedQAppellSeq_deformedAppellId (q u : R) :
    IsDeformedQAppellSeq q u (deformedAppellId u) := by
  rw [funext (deformedAppellId_eq_deformedQAppellPoly q u)]
  exact isDeformedQAppellSeq_deformedQAppellPoly q u (by simp)

end PolySeqOps

section AlgebraicStructure

variable {K : Type*} [Field K]

/-- The $u$-deformed umbral product $(f *_u g)_n(X) = \sum_{k=0}^n u^{-\binom{k}{2}} ([X^k] f_n)
g_k(X)$. -/
noncomputable def deformedUmbralMul (u : K) (f g : ℕ → Polynomial K) (n : ℕ) : Polynomial K :=
  ∑ k ∈ range (n + 1), ((u ^ (k.choose 2))⁻¹ * (f n).coeff k) • g k
/-- Unfolding formula for `deformedUmbralMul`. -/
theorem deformedUmbralMul_def (u : K) (f g : ℕ → Polynomial K) (n : ℕ) : deformedUmbralMul u f g n =
    ∑ k ∈ range (n + 1), ((u ^ (k.choose 2))⁻¹ * (f n).coeff k) • g k := rfl

/-- At $u = 1$, `deformedUmbralMul 1` coincides with `umbralMul`. -/
@[simp, grind =]
theorem deformedUmbralMul_one (f g : ℕ → Polynomial K) : deformedUmbralMul 1 f g = umbralMul f g :=
  funext fun _ ↦ by simp [deformedUmbralMul_def, umbralMul_def]

/-- Left scalar linearity $(\alpha \cdot f) *_u g = \alpha \cdot (f *_u g)$. -/
theorem deformedUmbralMul_polySeqSmul_left (u α : K) (f g : ℕ → Polynomial K) :
    deformedUmbralMul u (polySeqSmul α f) g = polySeqSmul α (deformedUmbralMul u f g) :=
  funext fun _ ↦ by
    simp only [deformedUmbralMul_def, polySeqSmul_def, smul_sum, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, smul_smul]; exact sum_congr rfl fun _ _ ↦ by congr 1; ring

/-- Right scalar linearity $f *_u (\alpha \cdot g) = \alpha \cdot (f *_u g)$. -/
theorem deformedUmbralMul_polySeqSmul_right (u α : K) (f g : ℕ → Polynomial K) :
    deformedUmbralMul u f (polySeqSmul α g) = polySeqSmul α (deformedUmbralMul u f g) :=
  funext fun _ ↦ by
    simp only [deformedUmbralMul_def, polySeqSmul_def, smul_sum, smul_smul]
    exact sum_congr rfl fun _ _ ↦ by congr 1; ring

/-- Umbral expansion $(f *_u g)_n = \sum_{k=0}^n \binom{n}{k}_q a_{n-k} g_k$ for $u \ne 0$. -/
theorem deformedUmbralMul_deformedQAppellPoly_left {u : K} (hu : u ≠ 0) (q : K) (a : ℕ → K)
    (g : ℕ → Polynomial K) (n : ℕ) : deformedUmbralMul u (deformedQAppellPoly q u a) g n =
      ∑ k ∈ range (n + 1), (QAnalogue.qBinom q n k * a (n - k)) • g k := by
  rw [deformedUmbralMul_def]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [coeff_deformedQAppellPoly_of_le q u a hkn, QAnalogue.qBinom_sub_self q hkn]
  congr 1; field_simp [pow_ne_zero (k.choose 2) hu]

/-- Predicate expressing that $f$ belongs to determining series $A \in K\llbracket t \rrbracket$. -/
def HasDeterminingSeries (q u : K) (f : ℕ → Polynomial K) (A : PowerSeries K) : Prop :=
  ∀ n : ℕ, f n = deformedQAppellPoly q u (seqOfQEGF q A) n
/-- Unfolding equivalence for `HasDeterminingSeries`. -/
theorem hasDeterminingSeries_def (q u : K) (f : ℕ → Polynomial K) (A : PowerSeries K) :
    HasDeterminingSeries q u f A ↔ ∀ n, f n = deformedQAppellPoly q u (seqOfQEGF q A) n := Iff.rfl

/-- Generating-function identity associated with `HasDeterminingSeries`. -/
theorem hasDeterminingSeries_qEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) {u : K}
    {f : ℕ → Polynomial K} {A : PowerSeries K} (hf : HasDeterminingSeries q u f A) (x : K) :
    A * PowerSeries.rescale x (deformedQExpSeries q u) = qEGF q (fun n ↦ (f n).eval x) := by
  simp_rw [hf _]; rw [← qEGF_deformedQAppellPoly hq, qEGF_seqOfQEGF hq]

private lemma eq_of_hasDet {q u : K} {f g : ℕ → Polynomial K} {A B : PowerSeries K}
    (hf : HasDeterminingSeries q u f A) (hg : HasDeterminingSeries q u g B) (h : A = B) : f = g :=
  funext fun n ↦ (hf n).trans (h ▸ (hg n).symm)
private lemma detSeries_eq_of_has {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) {u : K}
    {f : ℕ → Polynomial K} {A : PowerSeries K} (hf : HasDeterminingSeries q u f A) :
    qEGF q (fun n ↦ (f n).eval 0) = A := by
  simp_rw [hf _, eval_deformedQAppellPoly_zero, qEGF_seqOfQEGF hq]
private lemma hasDet_of_isAppell {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) {u : K}
    {f : ℕ → Polynomial K} (hf : IsDeformedQAppellSeq q u f) :
    HasDeterminingSeries q u f (qEGF q fun n ↦ (f n).eval 0) ∧
      PowerSeries.constantCoeff (qEGF q fun n ↦ (f n).eval 0) ≠ 0 := by
  obtain ⟨a, ha0, hfa⟩ := (isDeformedQAppellSeq_iff_exists_seq hq u f).mp hf
  have ha_eq : (fun n ↦ (f n).eval 0) = a := funext fun n ↦ by
    rw [hfa n, eval_deformedQAppellPoly_zero]
  exact ⟨fun n ↦ by rw [seqOfQEGF_qEGF hq, ha_eq, hfa n],
    by rw [constantCoeff_qEGF, hfa 0, eval_deformedQAppellPoly_zero]; exact ha0⟩
private lemma isAppell_iff_hasDet {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K)
    (f : ℕ → Polynomial K) : IsDeformedQAppellSeq q u f ↔
      ∃ A : PowerSeries K, PowerSeries.constantCoeff A ≠ 0 ∧ HasDeterminingSeries q u f A :=
  ⟨fun hf ↦ let ⟨hd, h0⟩ := hasDet_of_isAppell hq hf; ⟨_, h0, hd⟩,
   fun ⟨A, hA0, hA⟩ ↦ (isDeformedQAppellSeq_iff_exists_seq hq u f).mpr
    ⟨seqOfQEGF q A, by simpa using hA0, hA⟩⟩

/-- The identity sequence `deformedAppellId u` has determining series $1$. -/
theorem hasDeterminingSeries_deformedAppellId (q u : K) :
    HasDeterminingSeries q u (deformedAppellId u) 1 := fun n ↦ by
  rw [deformedAppellId_eq_deformedQAppellPoly q u n]
  exact congrArg (fun a ↦ deformedQAppellPoly q u a n) (funext (seqOfQEGF_one q)).symm

/-- Determining series of `polySeqAdd f g` is $A + B$. -/
theorem hasDeterminingSeries_polySeqAdd {q u : K} {f g : ℕ → Polynomial K} {A B : PowerSeries K}
    (hf : HasDeterminingSeries q u f A) (hg : HasDeterminingSeries q u g B) :
    HasDeterminingSeries q u (polySeqAdd f g) (A + B) := fun n ↦ by
  rw [polySeqAdd_def, hf n, hg n, deformedQAppellPoly_def, deformedQAppellPoly_def,
    deformedQAppellPoly_def, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [← map_add]; congr 1; simp only [seqOfQEGF_def, map_add]; ring

/-- Closure of `IsDeformedQAppellSeq` under `polySeqAdd` when $A(0) + B(0) \ne 0$. -/
theorem isDeformedQAppellSeq_polySeqAdd {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    {u : K} {f g : ℕ → Polynomial K} {A B : PowerSeries K} (hf : HasDeterminingSeries q u f A)
    (hg : HasDeterminingSeries q u g B)
    (hAB : PowerSeries.constantCoeff A + PowerSeries.constantCoeff B ≠ 0) :
    IsDeformedQAppellSeq q u (polySeqAdd f g) :=
  (isAppell_iff_hasDet hq u _).mpr
    ⟨A + B, by simpa using hAB, hasDeterminingSeries_polySeqAdd hf hg⟩

/-- Exact degree `(polySeqAdd f g n).natDegree = n` when $A(0) + B(0) \ne 0$ and $u \ne 0$. -/
theorem natDegree_polySeqAdd {q u : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0)
    {f g : ℕ → Polynomial K} {A B : PowerSeries K} (hf : HasDeterminingSeries q u f A)
    (hg : HasDeterminingSeries q u g B)
    (hAB : PowerSeries.constantCoeff A + PowerSeries.constantCoeff B ≠ 0) (n : ℕ) :
    (polySeqAdd f g n).natDegree = n :=
  natDegree_of_isDeformedQAppellSeq hq hu (isDeformedQAppellSeq_polySeqAdd hq hf hg hAB) n

private lemma qBinom_trinomial {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    {n m j : ℕ} (hmn : m ≤ n) (hjn : j ≤ n - m) :
    QAnalogue.qBinom q n j * QAnalogue.qBinom q (n - j) (n - m - j) =
      QAnalogue.qBinom q n m * QAnalogue.qBinom q (n - m) j := by
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (by omega : j ≤ n)
  have h2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (by omega : n - m - j ≤ n - j)
  rw [show n - j - (n - m - j) = m by omega] at h2
  have h3 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hmn
  have h4 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hjn
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hq j) (hq (n - m - j))) (hq m))
  linear_combination (QAnalogue.qBinom q n j * QAnalogue.qFactorial q j) * h2 + h1 - h3 -
    (QAnalogue.qBinom q n m * QAnalogue.qFactorial q m) * h4

/-- Determining series of `deformedUmbralMul u f g` is $A \cdot B$ for $[n]_q! \ne 0$, $u \ne 0$. -/
theorem hasDeterminingSeries_deformedUmbralMul {q u : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0) {f g : ℕ → Polynomial K}
    {A B : PowerSeries K} (hf : HasDeterminingSeries q u f A) (hg : HasDeterminingSeries q u g B) :
    HasDeterminingSeries q u (deformedUmbralMul u f g) (A * B) := fun n ↦ by
  have hAB_seq : ∀ r : ℕ, seqOfQEGF q (A * B) r = ∑ j ∈ range (r + 1),
      QAnalogue.qBinom q r j * seqOfQEGF q A j * seqOfQEGF q B (r - j) := fun r ↦ by
    have hmul : A * B = qEGF q (fun m ↦ ∑ j ∈ range (m + 1),
        QAnalogue.qBinom q m j * seqOfQEGF q A j * seqOfQEGF q B (m - j)) := by
      conv_lhs => rw [← qEGF_seqOfQEGF hq A, ← qEGF_seqOfQEGF hq B]
      exact qEGF_mul_qEGF hq _ _
    simpa [seqOfQEGF_qEGF hq] using congrArg (fun F ↦ seqOfQEGF q F r) hmul
  rw [funext hf, funext hg, deformedUmbralMul_deformedQAppellPoly_left hu]
  ext m; rw [finset_sum_coeff]
  by_cases hmn : m ≤ n
  · rw [coeff_deformedQAppellPoly_of_le q u _ hmn, hAB_seq (n - m),
      QAnalogue.qBinom_sub_self q hmn, mul_sum, ← sum_range_reflect]
    simp only [Nat.add_sub_cancel, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [← sum_subset (range_mono (by omega : n - m + 1 ≤ n + 1))]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n - m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show n - (n - j) = j by omega, QAnalogue.qBinom_sub_self q (by omega : j ≤ n),
        coeff_deformedQAppellPoly_of_le q u _ (by omega : m ≤ n - j),
        show n - j - m = n - m - j by omega]
      linear_combination u ^ m.choose 2 * seqOfQEGF q A j * seqOfQEGF q B (n - m - j) *
        qBinom_trinomial hq hmn hjn
    · intro j hj hjm; have hj_le_n : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [mem_range, not_lt] at hjm
      rw [coeff_deformedQAppellPoly_of_lt q u _ (by omega : n - j < m), mul_zero]
  · rw [coeff_deformedQAppellPoly_of_lt q u _ (by omega : n < m)]; refine sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [AddMonoidAlgebra.coeff_smul_apply,
      coeff_deformedQAppellPoly_of_lt q u _ (by omega : k < m), smul_zero]

/-- Closure of `IsDeformedQAppellSeq` under `deformedUmbralMul u` for $[n]_q! \ne 0$, $u \ne 0$. -/
theorem isDeformedQAppellSeq_deformedUmbralMul {q u : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0) {f g : ℕ → Polynomial K}
    (hf : IsDeformedQAppellSeq q u f) (hg : IsDeformedQAppellSeq q u g) :
    IsDeformedQAppellSeq q u (deformedUmbralMul u f g) := by
  obtain ⟨A, hA0, hA⟩ := (isAppell_iff_hasDet hq u f).mp hf
  obtain ⟨B, hB0, hB⟩ := (isAppell_iff_hasDet hq u g).mp hg
  exact (isAppell_iff_hasDet hq u _).mpr
    ⟨A * B, by simpa using mul_ne_zero hA0 hB0, hasDeterminingSeries_deformedUmbralMul hq hu hA hB⟩

/-- Commutativity $f *_u g = g *_u f$ on $u$-deformed $q$-Appell sequences. -/
theorem deformedUmbralMul_comm {q u : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0)
    {f g : ℕ → Polynomial K} (hf : IsDeformedQAppellSeq q u f)
    (hg : IsDeformedQAppellSeq q u g) : deformedUmbralMul u f g = deformedUmbralMul u g f :=
  eq_of_hasDet (hasDeterminingSeries_deformedUmbralMul hq hu (hasDet_of_isAppell hq hf).1
    (hasDet_of_isAppell hq hg).1) (hasDeterminingSeries_deformedUmbralMul hq hu
      (hasDet_of_isAppell hq hg).1 (hasDet_of_isAppell hq hf).1) (mul_comm _ _)

/-- Associativity $f *_u (g *_u h) = (f *_u g) *_u h$ on $u$-deformed $q$-Appell sequences. -/
theorem deformedUmbralMul_assoc {q u : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (hu : u ≠ 0) {f g h : ℕ → Polynomial K} (hf : IsDeformedQAppellSeq q u f)
    (hg : IsDeformedQAppellSeq q u g) (hh : IsDeformedQAppellSeq q u h) :
    deformedUmbralMul u f (deformedUmbralMul u g h) =
      deformedUmbralMul u (deformedUmbralMul u f g) h :=
  eq_of_hasDet (hasDeterminingSeries_deformedUmbralMul hq hu (hasDet_of_isAppell hq hf).1
    (hasDeterminingSeries_deformedUmbralMul hq hu (hasDet_of_isAppell hq hg).1
      (hasDet_of_isAppell hq hh).1))
    (hasDeterminingSeries_deformedUmbralMul hq hu (hasDeterminingSeries_deformedUmbralMul hq hu
      (hasDet_of_isAppell hq hf).1 (hasDet_of_isAppell hq hg).1) (hasDet_of_isAppell hq hh).1)
    (mul_assoc _ _ _).symm

private lemma deformedUmbralMul_left_cancel {q u : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0) {f g₁ g₂ : ℕ → Polynomial K}
    (hf : IsDeformedQAppellSeq q u f)
    (heq : deformedUmbralMul u f g₁ = deformedUmbralMul u f g₂) : g₁ = g₂ := by
  obtain ⟨a, ha0, hfa⟩ := (isDeformedQAppellSeq_iff_exists_seq hq u f).mp hf
  rw [funext hfa] at heq; refine funext fun n ↦ ?_
  induction n using Nat.strong_induction_on with | _ n ih =>
  have hn := congrFun heq n
  rw [deformedUmbralMul_deformedQAppellPoly_left hu, deformedUmbralMul_deformedQAppellPoly_left hu,
    sum_range_succ, sum_range_succ, sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.mp hk)],
    add_right_inj, QAnalogue.qBinom_self, Nat.sub_self, one_mul] at hn
  simpa [smul_smul, inv_mul_cancel₀ ha0] using congrArg (fun P : Polynomial K ↦ (a 0)⁻¹ • P) hn
private lemma deformedUmbralMul_right_cancel {q u : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0) {f₁ f₂ g : ℕ → Polynomial K}
    (hf₁ : ∀ n : ℕ, (f₁ n).natDegree ≤ n) (hf₂ : ∀ n : ℕ, (f₂ n).natDegree ≤ n)
    (hg : IsDeformedQAppellSeq q u g)
    (heq : deformedUmbralMul u f₁ g = deformedUmbralMul u f₂ g) : f₁ = f₂ := by
  funext n; by_contra hne
  have hp : f₁ n - f₂ n ≠ 0 := sub_ne_zero.mpr hne
  set m := (f₁ n - f₂ n).natDegree
  have hc : (deformedUmbralMul u f₁ g n - deformedUmbralMul u f₂ g n).coeff m = 0 := by
    rw [congrFun heq n, sub_self, Polynomial.coeff_zero]
  rw [deformedUmbralMul_def, deformedUmbralMul_def, ← sum_sub_distrib, finset_sum_coeff,
    sum_eq_single m] at hc
  · simp only [← sub_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← mul_sub,
      ← Polynomial.coeff_sub] at hc
    have hgm : (g m).coeff m ≠ 0 := by
      simpa [Polynomial.leadingCoeff, natDegree_of_isDeformedQAppellSeq hq hu hg m] using
        (leadingCoeff_of_isDeformedQAppellSeq hq hu hg m).2
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu))
      (Polynomial.leadingCoeff_ne_zero.mpr hp)) hgm hc
  · intro k _ hkm
    simp only [← sub_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← mul_sub,
      ← Polynomial.coeff_sub]
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_of_isDeformedQAppellSeq hq hu hg k).trans_lt hlt), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, zero_mul]
  · exact fun hm ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (hf₁ n) (hf₂ n))))) hm
private lemma constantCoeff_inv_ne_zero {A : PowerSeries K}
    (hA0 : PowerSeries.constantCoeff A ≠ 0) : PowerSeries.constantCoeff A⁻¹ ≠ 0 := fun h0 ↦ by
  have hc := congrArg PowerSeries.constantCoeff (PowerSeries.inv_mul_cancel A hA0); simp [h0] at hc

/-- Existence and uniqueness of the $u$-deformed umbral inverse $g$ of $f$ ($f *_u g = I$). -/
theorem existsUnique_deformedUmbralMul_inv {q u : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0) {f : ℕ → Polynomial K}
    {A : PowerSeries K} (hf : HasDeterminingSeries q u f A)
    (hA0 : PowerSeries.constantCoeff A ≠ 0) : ∃! g : ℕ → Polynomial K,
      IsDeformedQAppellSeq q u g ∧ HasDeterminingSeries q u g A⁻¹ ∧
        deformedUmbralMul u f g = deformedAppellId u := by
  let g₀ : ℕ → Polynomial K := deformedQAppellPoly q u (seqOfQEGF q A⁻¹)
  have hg₀_det : HasDeterminingSeries q u g₀ A⁻¹ := fun _ ↦ rfl
  have hg₀_app : IsDeformedQAppellSeq q u g₀ :=
    (isAppell_iff_hasDet hq u g₀).mpr ⟨A⁻¹, constantCoeff_inv_ne_zero hA0, hg₀_det⟩
  have hfg₀ : deformedUmbralMul u f g₀ = deformedAppellId u := eq_of_hasDet
    (hasDeterminingSeries_deformedUmbralMul hq hu hf hg₀_det)
    (hasDeterminingSeries_deformedAppellId q u)
    ((mul_comm A A⁻¹).trans (PowerSeries.inv_mul_cancel A hA0))
  exact ⟨g₀, ⟨hg₀_app, hg₀_det, hfg₀⟩, fun g ⟨_, _, hfg⟩ ↦ deformedUmbralMul_left_cancel hq hu
    ((isAppell_iff_hasDet hq u f).mpr ⟨A, hA0, hf⟩) (hfg.trans hfg₀.symm)⟩

end AlgebraicStructure

/-! ### Commutative group $\mathfrak{A}(q; u)$, isomorphism, and two-out-of-three theorem -/

/-- Bundled element of the class $\mathfrak{A}(q; u)$ of $u$-deformed $q$-Appell sequences. -/
@[ext]
structure DeformedQAppellElem (K : Type*) [Field K] (q u : K) where
  /-- Underlying polynomial sequence $(f_n)_{n \ge 0}$. -/
  seq : ℕ → Polynomial K
  /-- Proof that `seq` satisfies `IsDeformedQAppellSeq q u`. -/
  isAppell : IsDeformedQAppellSeq q u seq

section GroupAPI

/-- Commutative group structure on `DeformedQAppellElem K q u` under `deformedUmbralMul u`. -/
noncomputable instance instCommGroupDeformedQAppellElem (K : Type*) [Field K] (q u : K)
    [hq : Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [hu : NeZero u] :
    CommGroup (DeformedQAppellElem K q u) where
  one := ⟨deformedAppellId u, isDeformedQAppellSeq_deformedAppellId q u⟩
  mul f g := ⟨deformedUmbralMul u f.seq g.seq,
    isDeformedQAppellSeq_deformedUmbralMul hq.out hu.out f.isAppell g.isAppell⟩
  inv f := ⟨deformedQAppellPoly q u (seqOfQEGF q (qEGF q fun n ↦ (f.seq n).eval 0)⁻¹), by
    exact (isAppell_iff_hasDet hq.out u _).mpr ⟨_, constantCoeff_inv_ne_zero
      (hasDet_of_isAppell hq.out f.isAppell).2, fun _ ↦ rfl⟩⟩
  mul_assoc f g h := DeformedQAppellElem.ext
    (deformedUmbralMul_assoc hq.out hu.out f.isAppell g.isAppell h.isAppell).symm
  one_mul f := DeformedQAppellElem.ext <| by
    have hdet := (hasDet_of_isAppell hq.out f.isAppell).1
    exact eq_of_hasDet (hasDeterminingSeries_deformedUmbralMul hq.out hu.out
      (hasDeterminingSeries_deformedAppellId q u) hdet) hdet (one_mul _)
  mul_one f := DeformedQAppellElem.ext <| by
    have hdet := (hasDet_of_isAppell hq.out f.isAppell).1
    exact eq_of_hasDet (hasDeterminingSeries_deformedUmbralMul hq.out hu.out hdet
      (hasDeterminingSeries_deformedAppellId q u)) hdet (mul_one _)
  inv_mul_cancel f := DeformedQAppellElem.ext <| by
    obtain ⟨hdet, h0⟩ := hasDet_of_isAppell hq.out f.isAppell
    have hinv : HasDeterminingSeries q u
        (deformedQAppellPoly q u (seqOfQEGF q (qEGF q fun n ↦ (f.seq n).eval 0)⁻¹))
        (qEGF q fun n ↦ (f.seq n).eval 0)⁻¹ := fun _ ↦ rfl
    exact eq_of_hasDet (hasDeterminingSeries_deformedUmbralMul hq.out hu.out hinv hdet)
      (hasDeterminingSeries_deformedAppellId q u) (PowerSeries.inv_mul_cancel _ h0)
  mul_comm f g := DeformedQAppellElem.ext
    (deformedUmbralMul_comm hq.out hu.out f.isAppell g.isAppell)

/-- Underlying sequence of the group identity `1` is `deformedAppellId u`. -/
@[simp, grind =] theorem DeformedQAppellElem.one_seq (K : Type*) [Field K] (q u : K)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    (1 : DeformedQAppellElem K q u).seq = deformedAppellId u := rfl

/-- Underlying sequence of a group product `f * g` is `deformedUmbralMul u f.seq g.seq`. -/
@[simp, grind =] theorem DeformedQAppellElem.mul_seq {K : Type*} [Field K] {q u : K}
    (f g : DeformedQAppellElem K q u)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    (f * g).seq = deformedUmbralMul u f.seq g.seq := rfl

/-- Underlying sequence of a group inverse `f⁻¹`. -/
@[simp, grind =] theorem DeformedQAppellElem.inv_seq {K : Type*} [Field K] {q u : K}
    (f : DeformedQAppellElem K q u)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    (f⁻¹).seq = deformedQAppellPoly q u (seqOfQEGF q (qEGF q fun n ↦ (f.seq n).eval 0)⁻¹) := rfl

/-- Zeroth integer umbral power $f^0 = I$. -/
theorem DeformedQAppellElem.zpow_zero_seq {K : Type*} [Field K] {q u : K}
    (f : DeformedQAppellElem K q u)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    (f ^ (0 : ℤ)).seq = deformedAppellId u := by simp

/-- Positive integer umbral power recursion $f^{n+1} = f *_u f^n$. -/
theorem DeformedQAppellElem.zpow_succ_seq {K : Type*} [Field K] {q u : K}
    (f : DeformedQAppellElem K q u) (n : ℕ)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    (f ^ ((n : ℤ) + 1)).seq = deformedUmbralMul u f.seq (f ^ (n : ℤ)).seq := by
  rw [zpow_add_one, mul_comm, DeformedQAppellElem.mul_seq]

/-- Negative integer umbral power recursion $f^{-(n+1)} = f^{-1} *_u f^{-n}$. -/
theorem DeformedQAppellElem.zpow_neg_succ_seq {K : Type*} [Field K] {q u : K}
    (f : DeformedQAppellElem K q u) (n : ℕ)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    (f ^ (-((n : ℤ) + 1))).seq = deformedUmbralMul u (f⁻¹).seq (f ^ (-(n : ℤ))).seq := by
  rw [neg_add, zpow_add, zpow_neg_one, mul_comm, DeformedQAppellElem.mul_seq]

/-- Multiplicative group isomorphism $\mathfrak{A}(q; u) \simeq^* (K\llbracket t \rrbracket)^\times$
sending each $u$-deformed $q$-Appell sequence to its determining unit power series. -/
noncomputable def determiningSeriesMulEquiv (K : Type*) [Field K] (q u : K)
    [hq : Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [hu : NeZero u] :
    DeformedQAppellElem K q u ≃* (PowerSeries K)ˣ where
  toFun f := Units.mk (qEGF q fun n ↦ (f.seq n).eval 0) (qEGF q fun n ↦ (f.seq n).eval 0)⁻¹
    (by
      have h0 := (hasDet_of_isAppell hq.out f.isAppell).2
      rw [mul_comm, PowerSeries.inv_mul_cancel _ h0])
    (by exact PowerSeries.inv_mul_cancel _ (hasDet_of_isAppell hq.out f.isAppell).2)
  invFun U := ⟨deformedQAppellPoly q u (seqOfQEGF q (U : PowerSeries K)), by
    exact (isAppell_iff_hasDet hq.out u _).mpr ⟨(U : PowerSeries K),
      (PowerSeries.isUnit_iff_constantCoeff.mp U.isUnit).ne_zero, fun _ ↦ rfl⟩⟩
  left_inv f := DeformedQAppellElem.ext <| by
    exact funext fun n ↦ ((hasDet_of_isAppell hq.out f.isAppell).1 n).symm
  right_inv U := Units.ext <| by exact detSeries_eq_of_has hq.out (u := u) (fun _ ↦ rfl)
  map_mul' f g := Units.ext <| by
    exact detSeries_eq_of_has hq.out (hasDeterminingSeries_deformedUmbralMul hq.out hu.out
      (hasDet_of_isAppell hq.out f.isAppell).1 (hasDet_of_isAppell hq.out g.isAppell).1)

/-- Underlying power series of `determiningSeriesMulEquiv K q u f`. -/
@[simp, grind =] theorem determiningSeriesMulEquiv_apply_val {K : Type*} [Field K] {q u : K}
    (f : DeformedQAppellElem K q u)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    ((determiningSeriesMulEquiv K q u f : (PowerSeries K)ˣ) : PowerSeries K) =
      qEGF q (fun n ↦ (f.seq n).eval 0) := rfl

/-- Underlying polynomial sequence of `(determiningSeriesMulEquiv K q u).symm U`. -/
@[simp, grind =] theorem determiningSeriesMulEquiv_symm_apply_seq {K : Type*} [Field K] (q u : K)
    (U : (PowerSeries K)ˣ)
    [Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)] [NeZero u] :
    ((determiningSeriesMulEquiv K q u).symm U).seq =
      deformedQAppellPoly q u (seqOfQEGF q (U : PowerSeries K)) := rfl

end GroupAPI

/-- Two-out-of-three theorem for $u$-deformed $q$-Appell sequences: for polynomial sequences
$f, g, h$ with $\deg f_n \le n$ satisfying $f *_u g = h$ (when $[n]_q! \ne 0$ and $u \ne 0$), if
any two of $f, g, h$ satisfy `IsDeformedQAppellSeq q u`, so does the third. -/
theorem deformedUmbralMul_two_of_three {K : Type*} [Field K] {q u : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (hu : u ≠ 0) {f g h : ℕ → Polynomial K}
    (hf_deg : ∀ n : ℕ, (f n).natDegree ≤ n) (hprod : deformedUmbralMul u f g = h) :
    (IsDeformedQAppellSeq q u f ∧ IsDeformedQAppellSeq q u g → IsDeformedQAppellSeq q u h) ∧
      (IsDeformedQAppellSeq q u f ∧ IsDeformedQAppellSeq q u h → IsDeformedQAppellSeq q u g) ∧
      (IsDeformedQAppellSeq q u g ∧ IsDeformedQAppellSeq q u h → IsDeformedQAppellSeq q u f) := by
  let _ : Fact (∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) := ⟨hq⟩
  let _ : NeZero u := ⟨hu⟩
  refine ⟨fun ⟨hf, hg⟩ ↦ hprod ▸ isDeformedQAppellSeq_deformedUmbralMul hq hu hf hg, ?_, ?_⟩
  · rintro ⟨hf, hh⟩
    let F : DeformedQAppellElem K q u := ⟨f, hf⟩
    let H : DeformedQAppellElem K q u := ⟨h, hh⟩
    have hfg' : deformedUmbralMul u f (F⁻¹ * H).seq = h :=
      congrArg DeformedQAppellElem.seq (mul_inv_cancel_left F H)
    exact (deformedUmbralMul_left_cancel hq hu hf (hprod.trans hfg'.symm)) ▸ (F⁻¹ * H).isAppell
  · rintro ⟨hg, hh⟩
    let G : DeformedQAppellElem K q u := ⟨g, hg⟩
    let H : DeformedQAppellElem K q u := ⟨h, hh⟩
    have hf'g : deformedUmbralMul u (H * G⁻¹).seq g = h :=
      congrArg DeformedQAppellElem.seq (inv_mul_cancel_right H G)
    have hf_eq := deformedUmbralMul_right_cancel hq hu hf_deg
      (fun n ↦ (natDegree_of_isDeformedQAppellSeq hq hu (H * G⁻¹).isAppell n).le) hg
      (hprod.trans hf'g.symm)
    exact hf_eq ▸ (H * G⁻¹).isAppell

end Papers.arxiv_2505_22500
