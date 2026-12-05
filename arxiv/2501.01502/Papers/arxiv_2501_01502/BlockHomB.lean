module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Willenborg,
   "Block components of generalized quaternion group codes",
   arXiv:2501.01502 (v1), https://arxiv.org/abs/2501.01502. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2501_01502.BlockMatrices

/-!
# Wedderburn $B$-Block Homomorphisms $\eta_i$ (`arXiv:2501.01502v1`)

This module constructs the four families of $F$-algebra homomorphisms
$\eta_i : F[Q_{4n}] \to_a[F] B_i$ ($0 \le i < t + k$) onto the Wedderburn components associated
with factors of $X^n + 1$ from Section 1 of Nadja Willenborg, *"Block components of generalized
quaternion group codes"* (`arXiv:2501.01502v1`), proves their surjectivity, and evaluates them
on the generators $x, y$ and cyclotomic factor idempotents $e_h(x)$.

For $0 \le i < \mu(n)$ when $-1$ is not a square in $F$ (i.e. $q \equiv 3 \pmod 4$), the
corresponding Wedderburn component $B_i$ is the quadratic field extension $F[y]/(y^2 + 1)$, and
`Papers.arxiv_2501_01502.etaQuadHom` maps $x \mapsto -1$ and $y \mapsto \bar{y} \in F[y]/(y^2 + 1)$.

## Main declarations

- `Papers.arxiv_2501_01502.sqrtNegOne`: chosen square root of $-1$ when `IsSquare (-1 : F)`.
- `Papers.arxiv_2501_01502.normNegOneWitness`: chosen witness $(a, b)$ for
  $a^2 + s a b + b^2 = -1$ over a finite field of odd characteristic.
- `Papers.arxiv_2501_01502.etaProdHom`: $F[Q_{4n}] \to_a[F] F \times F$ for $i < \mu(n)$ when
  `IsSquare (-1 : F)`.
- `Papers.arxiv_2501_01502.etaQuadHom`: $F[Q_{4n}] \to_a[F] F[y]/(y^2 + 1)$ for $i < \mu(n)$
  when `¬ IsSquare (-1 : F)`.
- `Papers.arxiv_2501_01502.etaMatSelfHom`: $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(L_i)$ for
  $\mu(n) \le i < t$.
- `Papers.arxiv_2501_01502.etaMatPairHom`: $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(F(\beta_i))$ for
  $t \le i < t + k$.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1 (lines 312–324, component homomorphisms $\eta_i$):
    `Papers.arxiv_2501_01502.etaProdHom`, `Papers.arxiv_2501_01502.etaQuadHom`,
    `Papers.arxiv_2501_01502.etaMatSelfHom`, `Papers.arxiv_2501_01502.etaMatPairHom`.
-/

public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section BlockHomsB

variable {F : Type*} [Field F]

/-! ### Component B1: $i < \mu(n)$ and `IsSquare (-1 : F)` ($B_i \simeq F \times F$) -/

/-- Chosen square root of $-1$ in $F$ when `IsSquare (-1 : F)`. -/
noncomputable def sqrtNegOne (hq : IsSquare (-1 : F)) : F :=
  Classical.choose hq

theorem sqrtNegOne_sq (hq : IsSquare (-1 : F)) :
    sqrtNegOne hq * sqrtNegOne hq = -1 :=
  (Classical.choose_spec hq).symm

theorem sqrtNegOne_ne_zero (hq : IsSquare (-1 : F)) :
    sqrtNegOne hq ≠ 0 := by
  intro h0
  have h := sqrtNegOne_sq hq
  rw [h0, zero_mul] at h
  simp at h

/-- Component homomorphism $F[Q_{4n}] \to_a[F] F \times F$ for $i < \mu(n)$ when
`IsSquare (-1 : F)`. -/
noncomputable def etaProdHom {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    QGroupAlg F n →ₐ[F] F × F :=
  let ι : F := sqrtNegOne hq
  have hι : ι * ι = -1 := sqrtNegOne_sq hq
  have hodd : Odd n := by
    rcases Nat.even_or_odd n with hev | hodd
    · exfalso; rw [mu_of_even hev] at hi; omega
    · exact hodd
  let cu : (F × F)ˣ :=
    ⟨(-1, -1), (-1, -1), by ext <;> simp, by ext <;> simp⟩
  let xu : (F × F)ˣ :=
    ⟨(ι, -ι), (-ι, ι),
      by ext <;> simp [hι],
      by ext <;> simp [hι]⟩
  have hc : cu ^ (2 * n) = 1 := by
    ext <;> simp [cu, pow_mul]
  have hx : xu ^ 2 = cu ^ n := by
    ext <;> simp [xu, cu, sq, hι, hodd.neg_one_pow]
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    have hinv : cu⁻¹ = cu := Units.ext (by ext <;> simp [cu])
    rw [hinv, mul_comm xu cu, mul_inv_cancel_right]
  qGroupAlgLift hc hx hconj

@[simp]
theorem etaProdHom_qRot {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    etaProdHom S i hi hq (qRot F n) = (-1, -1) :=
  qGroupAlgLift_qRot _ _ _

@[simp]
theorem etaProdHom_qRef {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    etaProdHom S i hi hq (qRef F n) = (sqrtNegOne hq, -sqrtNegOne hq) :=
  qGroupAlgLift_qRef _ _ _

theorem etaProdHom_surjective {n : ℕ} (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k))
    (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F)) :
    Function.Surjective (etaProdHom S i hi hq) := by
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul (by simpa [Nat.cast_mul] using h2n)
  have hι : sqrtNegOne hq * sqrtNegOne hq = -1 := sqrtNegOne_sq hq
  rintro ⟨p, q⟩
  refine ⟨algebraMap F (QGroupAlg F n) ((p + q) / 2) +
    algebraMap F (QGroupAlg F n) (-(p - q) * sqrtNegOne hq / 2) * qRef F n, ?_⟩
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, etaProdHom_qRef]
  ext <;> dsimp [Algebra.algebraMap_eq_smul_one]
  · field_simp [h2]
    linear_combination -(p - q) * hι
  · field_simp [h2]
    linear_combination (p - q) * hι

private lemma aeval_neg_one_genIdemPoly {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n)
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    Polynomial.aeval (-1 : F) (genIdemPoly (2 * n) h) =
      @ite _ (h = S.g i) (Classical.propDecidable _) 1 0 := by
  classical
  have hodd : Odd n := by
    rcases Nat.even_or_odd n with hev | hodd
    · exfalso; rw [mu_of_even hev] at hi; omega
    · exact hodd
  have hi0 : (i : ℕ) = 0 := by rw [mu_of_odd hodd] at hi; omega
  have h0lt : 0 < S.t + S.k := lt_of_lt_of_le (by rw [mu_of_odd hodd]; exact Nat.one_pos)
    (Nat.le_add_right_of_le S.mu_le_t)
  have hieq : i = ⟨0, h0lt⟩ := Fin.ext hi0
  have hgi : S.g i = Polynomial.X + 1 := by rw [hieq]; exact S.g_zero_of_odd hodd h0lt
  have hroot : algebraMap F (SplitField F n) (-1 : F) = rootG S i := by
    have ha := aeval_rootG hn S i
    rw [hgi, map_add, Polynomial.aeval_X, map_one] at ha
    rw [map_neg, map_one]
    exact (eq_neg_of_add_eq_zero_left ha).symm
  have hpow : (-1 : F) ^ (2 * n) = 1 := by rw [pow_mul (-1 : F) 2 n, neg_one_sq, one_pow]
  have hdvd := allFactorsList_dvd_X_pow_sub_one S hh
  by_cases heq : h = S.g i
  · rw [ite_eq_left heq]
    have ha : Polynomial.aeval (-1 : F) h = 0 := by
      rw [heq, hgi]; simp
    exact aeval_genIdemPoly_of_eq_zero (by omega) h2n hdvd hpow ha
  · rw [ite_eq_right heq]
    have ha : Polynomial.aeval (-1 : F) h ≠ 0 := by
      intro ha0; apply heq
      rw [← aeval_rootG_eq_zero_iff hn S i hh, ← hroot, ← algebraMap_aeval, ha0, map_zero]
    exact aeval_genIdemPoly_of_ne_zero (by omega) hdvd hpow ha

theorem etaProdHom_idem {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k))
    (hi : (i : ℕ) < mu n) (hq : IsSquare (-1 : F))
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    etaProdHom S i hi hq (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      @ite _ (h = S.g i) (Classical.propDecidable _) 1 0 := by
  classical
  rw [genIdem_eq_cyclicMk_poly, etaProdHom, qGroupAlgLift_cyclicToQAlg]
  have hpair : Polynomial.aeval ((-1, -1) : F × F) (genIdemPoly (2 * n) h) =
      (Polynomial.aeval (-1 : F) (genIdemPoly (2 * n) h),
       Polynomial.aeval (-1 : F) (genIdemPoly (2 * n) h)) := by
    induction (genIdemPoly (2 * n) h) using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add]; rfl
    | monomial k c =>
      simp only [Polynomial.aeval_monomial]
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
  change Polynomial.aeval ((-1, -1) : F × F) (genIdemPoly (2 * n) h) = _
  rw [hpair, aeval_neg_one_genIdemPoly hn h2n S i hi hh]
  split_ifs <;> rfl

/-! ### Component B2: $i < \mu(n)$ and `¬ IsSquare (-1 : F)` ($B_i \simeq F[y]/(y^2 + 1)$) -/

/-- Component homomorphism $F[Q_{4n}] \to_a[F] F[y]/(y^2 + 1)$ for $i < \mu(n)$ when
`¬ IsSquare (-1 : F)`. -/
noncomputable def etaQuadHom {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) :
    QGroupAlg F n →ₐ[F] QuadNegOneField F :=
  let θ : QuadNegOneField F := AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1)
  have hθ : θ ^ 2 = -1 := by
    have hr : Polynomial.aeval θ ((Polynomial.X : F[X]) ^ 2 + 1) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_add, map_pow, Polynomial.aeval_X, map_one] at hr
    exact eq_neg_of_add_eq_zero_left hr
  have hodd : Odd n := by
    rcases Nat.even_or_odd n with hev | hodd
    · exfalso; rw [mu_of_even hev] at hi; omega
    · exact hodd
  let cu : (QuadNegOneField F)ˣ := ⟨-1, -1, by simp, by simp⟩
  let xu : (QuadNegOneField F)ˣ :=
    ⟨θ, -θ, by rw [mul_neg, ← sq, hθ, neg_neg], by rw [neg_mul, ← sq, hθ, neg_neg]⟩
  have hc : cu ^ (2 * n) = 1 := Units.ext (by
    change (-1 : QuadNegOneField F) ^ (2 * n) = 1; simp)
  have hx : xu ^ 2 = cu ^ n := Units.ext (by
    change θ ^ 2 = (-1 : QuadNegOneField F) ^ n
    rw [hθ, hodd.neg_one_pow])
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    have hinv : cu⁻¹ = cu := Units.ext (by simp [cu])
    rw [hinv, mul_comm xu cu, mul_inv_cancel_right]
  qGroupAlgLift hc hx hconj

@[simp]
theorem etaQuadHom_qRot {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) :
    etaQuadHom S i hi (qRot F n) = -1 :=
  qGroupAlgLift_qRot _ _ _

@[simp]
theorem etaQuadHom_qRef {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) :
    etaQuadHom S i hi (qRef F n) = AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1) :=
  qGroupAlgLift_qRef _ _ _

theorem etaQuadHom_surjective {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) :
    Function.Surjective (etaQuadHom S i hi) := by
  intro z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨Polynomial.aeval (qRef F n) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply (etaQuadHom S i hi) (qRef F n) p,
    etaQuadHom_qRef, AdjoinRoot.aeval_eq]

theorem etaQuadHom_idem {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n)
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    etaQuadHom S i hi (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      @ite _ (h = S.g i) (Classical.propDecidable _) 1 0 := by
  classical
  rw [genIdem_eq_cyclicMk_poly, etaQuadHom, qGroupAlgLift_cyclicToQAlg]
  change Polynomial.aeval (-1 : QuadNegOneField F) (genIdemPoly (2 * n) h) = _
  have h1 : (-1 : QuadNegOneField F) = algebraMap F (QuadNegOneField F) (-1 : F) := by
    rw [map_neg, map_one]
  rw [h1, ← algebraMap_aeval, aeval_neg_one_genIdemPoly hn h2n S i hi hh]
  split_ifs <;> simp

/-! ### Component B3: $\mu(n) \le i < t$ ($B_i \simeq \mathrm{Mat}_2(L_i)$) -/

/-- Chosen witness $(a, b) \in K \times K$ for $a^2 + s a b + b^2 = -1$ over a finite field $K$
of odd characteristic with $s^2 - 4 \neq 0$. -/
noncomputable def normNegOneWitness (K : Type*) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (s : K) (hs : s ^ 2 - 4 ≠ 0) : K × K :=
  ⟨Classical.choose (exists_norm_eq_neg_one_of_finite K h2 s hs),
   Classical.choose (Classical.choose_spec (exists_norm_eq_neg_one_of_finite K h2 s hs))⟩

theorem normNegOneWitness_spec (K : Type*) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (s : K) (hs : s ^ 2 - 4 ≠ 0) :
    (normNegOneWitness K h2 s hs).1 ^ 2 +
      s * (normNegOneWitness K h2 s hs).1 * (normNegOneWitness K h2 s hs).2 +
      (normNegOneWitness K h2 s hs).2 ^ 2 = -1 :=
  Classical.choose_spec (Classical.choose_spec (exists_norm_eq_neg_one_of_finite K h2 s hs))

/-- Component homomorphism $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(L_i)$ for $\mu(n) \le i < t$. -/
noncomputable def etaMatSelfHom [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : (i : ℕ) < S.t) :
    QGroupAlg F n →ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldL S i) :=
  let β : SplitField F n := rootG S i
  have hβ0 : β ≠ 0 := rootG_ne_zero hn S i
  have hβn : β ^ n = -1 := rootG_pow_n hn S i
  have hβ_ne : β ≠ β⁻¹ := rootG_ne_inv_of_not_lt_mu hn h2n S i hi1
  have hmem : β + β⁻¹ ∈ blockFieldL S i := by
    rw [blockFieldL_of_lt_t S i hi1 hi2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let s : blockFieldL S i := ⟨β + β⁻¹, hmem⟩
  have h2F : (2 : F) ≠ 0 := left_ne_zero_of_mul (by simpa [Nat.cast_mul] using h2n)
  have h2L : (2 : blockFieldL S i) ≠ 0 := fun h0 ↦ h2F
    ((algebraMap F (blockFieldL S i)).injective (by rw [map_ofNat, map_zero]; exact h0))
  have hs_ne : s ^ 2 - 4 ≠ 0 := add_inv_sq_sub_four_ne_zero (blockFieldL S i) hβ0 hβ_ne hmem
  have hfinL : Finite (blockFieldL S i) :=
    Finite.of_injective _ (blockFieldL S i).val.injective
  let ab := @normNegOneWitness (blockFieldL S i) _ hfinL h2L s hs_ne
  have hab : ab.1 ^ 2 + s * ab.1 * ab.2 + ab.2 ^ 2 = -1 :=
    @normNegOneWitness_spec (blockFieldL S i) _ hfinL h2L s hs_ne
  let M : Matrix (Fin 2) (Fin 2) (blockFieldL S i) := companionMat s
  let Y : Matrix (Fin 2) (Fin 2) (blockFieldL S i) := skewCompMat ab.1 ab.2 s
  have hM_det : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by simp [M]
  have hY_det : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 ≠ 0 := by
    simp only [Y, skewCompMat_apply, ↓reduceIte, one_ne_zero]
    have heq : ab.1 * -ab.1 - ab.2 * (ab.1 * s + ab.2) =
        -(ab.1 ^ 2 + s * ab.1 * ab.2 + ab.2 ^ 2) := by ring
    rw [heq, hab, neg_neg]
    exact one_ne_zero
  let cu := unitOfDetNeZero M hM_det
  let xu := unitOfDetNeZero Y hY_det
  have hP_det : (eigMat β) 0 0 * (eigMat β) 1 1 - (eigMat β) 0 1 * (eigMat β) 1 0 ≠ 0 := by
    simp only [eigMat_apply, ↓reduceIte, one_ne_zero, one_mul]
    intro h; apply hβ_ne; linear_combination -h
  let Pu := unitOfDetNeZero (eigMat β) hP_det
  let Pinv : Matrix (Fin 2) (Fin 2) (SplitField F n) := ↑(Pu⁻¹)
  have hPPinv : eigMat β * Pinv = 1 := Pu.mul_inv
  have hMn : M ^ n = -1 := by
    ext r c
    have hmap : ((M ^ n) r c).1 = ((companionMat (β + β⁻¹)) ^ n) r c := by
      have h1 := matrix_map_pow (blockFieldL S i).val M n
      have h2 : M.map (blockFieldL S i).val = companionMat (β + β⁻¹) := by
        ext r' c'; fin_cases r' <;> fin_cases c' <;> rfl
      rw [h2] at h1
      exact congrFun (congrFun h1 r) c
    have hconjP : (companionMat (β + β⁻¹)) ^ n * eigMat β = -eigMat β := by
      rw [companionMat_pow_mul_eigMat hβ0 n, hβn, inv_pow, hβn, inv_neg, inv_one]
      ext r' c'; fin_cases r' <;> fin_cases c' <;> simp [Matrix.mul_apply]
    have hmulP := congrArg (· * Pinv) hconjP
    change ((companionMat (β + β⁻¹)) ^ n * eigMat β) * Pinv = (-eigMat β) * Pinv at hmulP
    rw [mul_assoc, hPPinv, mul_one, neg_mul, hPPinv] at hmulP
    change ((M ^ n) r c).1 = ((-1 : Matrix (Fin 2) (Fin 2) (blockFieldL S i)) r c).1
    rw [hmap, hmulP]
    fin_cases r <;> fin_cases c <;> simp
  have hc : cu ^ (2 * n) = 1 := Units.ext (by
    change M ^ (2 * n) = 1
    rw [pow_mul' M 2 n, hMn, neg_one_sq])
  have hY2 : Y ^ 2 = -1 := by
    have hab1 : ab.1 * ab.1 + ab.2 * (ab.1 * s + ab.2) = -1 := by linear_combination hab
    have hab2 : (ab.1 * s + ab.2) * ab.2 + ab.1 * ab.1 = -1 := by linear_combination hab
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [sq, Y, Matrix.mul_apply, hab1, hab2]
    all_goals ring
  have hx : xu ^ 2 = cu ^ n := Units.ext (by
    change Y ^ 2 = M ^ n
    rw [hY2, hMn])
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc]
    apply Units.ext
    change M * Y * M = Y
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [M, Y, Matrix.mul_apply] <;> ring
  qGroupAlgLift hc hx hconj

@[simp]
theorem etaMatSelfHom_qRot [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k))
    (hi1 : ¬ (i : ℕ) < mu n) (hi2 : (i : ℕ) < S.t) :
    etaMatSelfHom hn h2n S i hi1 hi2 (qRot F n) =
      companionMat ⟨rootG S i + (rootG S i)⁻¹, by
        rw [blockFieldL_of_lt_t S i hi1 hi2]
        exact IntermediateField.mem_adjoin_simple_self F _⟩ :=
  qGroupAlgLift_qRot _ _ _

private lemma skewCompMat_surj_basis {K : Type*} [Field K] (s a b : K)
    (hs : s ^ 2 - 4 ≠ 0) (hab : a ^ 2 + s * a * b + b ^ 2 = -1) :
    let M : Matrix (Fin 2) (Fin 2) K := companionMat s
    let Y : Matrix (Fin 2) (Fin 2) K := skewCompMat a b s
    let A1 : Matrix (Fin 2) (Fin 2) K := Y - diagMat a a * 1 - diagMat b b * M
    let A2 : Matrix (Fin 2) (Fin 2) K :=
      Y * M + diagMat b b * 1 - diagMat (a + b * s) (a + b * s) * M
    let u : K := a * s + 2 * b
    let v : K := 2 * a + b * s
    let w : K := -a * s - (s ^ 2 - 2) * b
    let e10 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 0 then 1 else 0
    let e11 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 1 then 1 else 0
    let e01 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 1 then 1 else 0
    diagMat (s ^ 2 - 4)⁻¹ (s ^ 2 - 4)⁻¹ * (diagMat w w * A1 + diagMat v v * A2) = e10 ∧
    diagMat (s ^ 2 - 4)⁻¹ (s ^ 2 - 4)⁻¹ * (diagMat (-v) (-v) * A1 + diagMat u u * A2) = e11 ∧
    M + e10 - diagMat s s * e11 = e01 := by
  dsimp only
  set u : K := a * s + 2 * b
  set v : K := 2 * a + b * s
  set w : K := -a * s - (s ^ 2 - 2) * b
  set A1 : Matrix (Fin 2) (Fin 2) K :=
    skewCompMat a b s - diagMat a a * 1 - diagMat b b * companionMat s
  set A2 : Matrix (Fin 2) (Fin 2) K :=
    skewCompMat a b s * companionMat s + diagMat b b * 1 -
      diagMat (a + b * s) (a + b * s) * companionMat s
  have hA1 : A1 = Matrix.of fun r c => if r = 1 then (if c = 0 then u else -v) else 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A1, Matrix.mul_apply, u, v] <;> ring
  have hA2 : A2 = Matrix.of fun r c => if r = 1 then (if c = 0 then v else w) else 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A2, Matrix.mul_apply, v, w] <;> ring
  have hmul : (s ^ 2 - 4)⁻¹ * (s ^ 2 - 4) = 1 := inv_mul_cancel₀ hs
  have huw : (s ^ 2 - 4)⁻¹ * (w * u + v * v) = 1 := by
    have h1 : w * u + v * v = s ^ 2 - 4 := by
      dsimp only [u, v, w]; linear_combination -(s ^ 2 - 4) * hab
    rw [h1, hmul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA1, hA2]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [-mul_eq_zero, Matrix.mul_apply]
    · linear_combination huw
    · ring
  · rw [hA1, hA2]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [-mul_eq_zero, Matrix.mul_apply]
    · ring
    · linear_combination huw
  · ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]

theorem etaMatSelfHom_surjective [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi1 : ¬ (i : ℕ) < mu n) (hi2 : (i : ℕ) < S.t) :
    Function.Surjective (etaMatSelfHom hn h2n S i hi1 hi2) := by
  let φ := etaMatSelfHom hn h2n S i hi1 hi2
  let K := blockFieldL S i
  let β : SplitField F n := rootG S i
  have hβ0 : β ≠ 0 := rootG_ne_zero hn S i
  have hβ_ne : β ≠ β⁻¹ := rootG_ne_inv_of_not_lt_mu hn h2n S i hi1
  have hmem : β + β⁻¹ ∈ K := by
    dsimp only [K]; rw [blockFieldL_of_lt_t S i hi1 hi2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let s : K := ⟨β + β⁻¹, hmem⟩
  have h2F : (2 : F) ≠ 0 := left_ne_zero_of_mul (by simpa [Nat.cast_mul] using h2n)
  have h2L : (2 : K) ≠ 0 := fun h0 ↦ h2F
    ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h0))
  have hs_ne : s ^ 2 - 4 ≠ 0 := add_inv_sq_sub_four_ne_zero K hβ0 hβ_ne hmem
  have hfinL : Finite K := Finite.of_injective _ K.val.injective
  let ab := @normNegOneWitness K _ hfinL h2L s hs_ne
  have hab : ab.1 ^ 2 + s * ab.1 * ab.2 + ab.2 ^ 2 = -1 :=
    @normNegOneWitness_spec K _ hfinL h2L s hs_ne
  let M : Matrix (Fin 2) (Fin 2) K := companionMat s
  let Y : Matrix (Fin 2) (Fin 2) K := skewCompMat ab.1 ab.2 s
  have hφ_x : φ (qRot F n) = M := qGroupAlgLift_qRot _ _ _
  have hφ_y : φ (qRef F n) = Y := qGroupAlgLift_qRef _ _ _
  have hM2n : M ^ (2 * n) = 1 := by
    rw [← hφ_x, ← map_pow, qRot_pow_two_mul, map_one]
  let Minv : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun r c => if r = 0 then (if c = 0 then s else -1) else (if c = 0 then 1 else 0)
  have hMinv : M * Minv = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [M, Minv, Matrix.mul_apply]
  have hMpow_inv : M ^ (2 * n - 1) = Minv := by
    have h1 : M ^ (2 * n - 1) * M = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hM2n]
    calc M ^ (2 * n - 1) = M ^ (2 * n - 1) * (M * Minv) := by rw [hMinv, mul_one]
      _ = (M ^ (2 * n - 1) * M) * Minv := (mul_assoc _ _ _).symm
      _ = Minv := by rw [h1, one_mul]
  have hdiag_s : diagMat s s ∈ φ.range := by
    refine ⟨qRot F n + (qRot F n) ^ (2 * n - 1), ?_⟩
    change φ _ = _
    rw [map_add, map_pow, hφ_x, hMpow_inv]
    ext r c; fin_cases r <;> fin_cases c <;> simp [M, Minv]
  have hdiag : ∀ c : K, diagMat c c ∈ φ.range := fun c ↦ by
    obtain ⟨p, hp⟩ := exists_aeval_eq_of_eq_adjoin K (β + β⁻¹)
      (blockFieldL_of_lt_t S i hi1 hi2) s rfl c
    obtain ⟨w, hw⟩ := hdiag_s
    change φ w = diagMat s s at hw
    refine ⟨Polynomial.aeval w p, ?_⟩
    change φ _ = _
    rw [← Polynomial.aeval_algHom_apply _ w p, hw, aeval_diagMat, hp]
  have hM_mem : M ∈ φ.range := ⟨qRot F n, hφ_x⟩
  have hY_mem : Y ∈ φ.range := ⟨qRef F n, hφ_y⟩
  obtain ⟨he10_eq, he11_eq, he01_eq⟩ := skewCompMat_surj_basis s ab.1 ab.2 hs_ne hab
  let e00 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 0 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 1 then 1 else 0
  have hA1 : Y - diagMat ab.1 ab.1 * 1 - diagMat ab.2 ab.2 * M ∈ φ.range :=
    φ.range.sub_mem (φ.range.sub_mem hY_mem (φ.range.mul_mem (hdiag _) φ.range.one_mem))
      (φ.range.mul_mem (hdiag _) hM_mem)
  have hA2 : Y * M + diagMat ab.2 ab.2 * 1 -
      diagMat (ab.1 + ab.2 * s) (ab.1 + ab.2 * s) * M ∈ φ.range :=
    φ.range.sub_mem (φ.range.add_mem (φ.range.mul_mem hY_mem hM_mem)
      (φ.range.mul_mem (hdiag _) φ.range.one_mem)) (φ.range.mul_mem (hdiag _) hM_mem)
  have he10 : e10 ∈ φ.range := by
    dsimp only [e10]; rw [← he10_eq]
    exact φ.range.mul_mem (hdiag _)
      (φ.range.add_mem (φ.range.mul_mem (hdiag _) hA1) (φ.range.mul_mem (hdiag _) hA2))
  have he11 : e11 ∈ φ.range := by
    dsimp only [e11]; rw [← he11_eq]
    exact φ.range.mul_mem (hdiag _)
      (φ.range.add_mem (φ.range.mul_mem (hdiag _) hA1) (φ.range.mul_mem (hdiag _) hA2))
  have he00 : e00 ∈ φ.range := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) K) - e11 = e00 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [e00, e11]
    rw [← heq]; exact φ.range.sub_mem φ.range.one_mem he11
  have he01 : e01 ∈ φ.range := by
    dsimp only [e01]; rw [← he01_eq]
    exact φ.range.sub_mem (φ.range.add_mem hM_mem he10) (φ.range.mul_mem (hdiag _) he11)
  intro N
  rw [mat_eq_sum_units N]
  exact φ.range.add_mem
    (φ.range.add_mem
      (φ.range.add_mem (φ.range.mul_mem (hdiag _) he00) (φ.range.mul_mem (hdiag _) he01))
      (φ.range.mul_mem (hdiag _) he10))
    (φ.range.mul_mem (hdiag _) he11)

theorem etaMatSelfHom_idem [Finite F] {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k))
    (hi1 : ¬ (i : ℕ) < mu n) (hi2 : (i : ℕ) < S.t)
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    etaMatSelfHom hn h2n S i hi1 hi2 (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      @ite _ (h = S.g i) (Classical.propDecidable _) 1 0 := by
  rw [genIdem_eq_cyclicMk_poly, etaMatSelfHom, qGroupAlgLift_cyclicToQAlg]
  have hβn := rootG_pow_n hn S i
  have hβ2n : (rootG S i) ^ (2 * n) = 1 := by rw [pow_mul' _ 2 n, hβn, neg_one_sq]
  have hself : reciprocal (S.g i) = S.g i := S.g_selfReciprocal i hi2
  exact aeval_companionMat_genIdemPoly hn h2n (blockFieldL S i) (rootG_ne_zero hn S i)
    hβ2n (rootG_ne_inv_of_not_lt_mu hn h2n S i hi1) _
    (allFactorsList_dvd_X_pow_sub_one S hh)
    (aeval_rootG_eq_zero_iff hn S i hh)
    (by rw [aeval_rootG_inv_eq_zero_iff hn S i hh, hself])

/-! ### Component B4: $t \le i < t + k$ ($B_i \simeq \mathrm{Mat}_2(F(\beta_i))$) -/

/-- Component homomorphism $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(F(\beta_i))$ for $t \le i < t + k$. -/
noncomputable def etaMatPairHom {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi2 : S.t ≤ (i : ℕ)) :
    QGroupAlg F n →ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldL S i) :=
  let βE : SplitField F n := rootG S i
  have hβ0 : βE ≠ 0 := rootG_ne_zero hn S i
  have hβn : βE ^ n = -1 := rootG_pow_n hn S i
  have hmem : βE ∈ blockFieldL S i := by
    rw [blockFieldL_of_t_le S i hi2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let β : blockFieldL S i := ⟨βE, hmem⟩
  have hβ_ne0 : β ≠ 0 := fun h ↦ hβ0 (congrArg Subtype.val h)
  have hβ_pown : β ^ n = -1 := Subtype.ext hβn
  let D : Matrix (Fin 2) (Fin 2) (blockFieldL S i) := diagMat β β⁻¹
  let Y : Matrix (Fin 2) (Fin 2) (blockFieldL S i) := skewSwapMat (blockFieldL S i)
  have hD_det : D 0 0 * D 1 1 - D 0 1 * D 1 0 ≠ 0 := by
    simp [D, mul_inv_cancel₀ hβ_ne0]
  have hY_det : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 ≠ 0 := by simp [Y]
  let cu := unitOfDetNeZero D hD_det
  let xu := unitOfDetNeZero Y hY_det
  have hD_pow : ∀ m : ℕ, D ^ m = diagMat (β ^ m) ((β⁻¹) ^ m) := fun m ↦ by
    induction m with
    | zero => ext r c; fin_cases r <;> fin_cases c <;> simp [D]
    | succ m ih =>
      rw [pow_succ, ih]
      ext r c; fin_cases r <;> fin_cases c <;> simp [D, Matrix.mul_apply, pow_succ]
  have hDn : D ^ n = -1 := by
    rw [hD_pow, hβ_pown, inv_pow, hβ_pown, inv_neg, inv_one]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  have hc : cu ^ (2 * n) = 1 := Units.ext (by
    change D ^ (2 * n) = 1; rw [pow_mul' D 2 n, hDn, neg_one_sq])
  have hY2 : Y ^ 2 = -1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [sq, Y, Matrix.mul_apply]
  have hx : xu ^ 2 = cu ^ n := Units.ext (by
    change Y ^ 2 = D ^ n; rw [hY2, hDn])
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc]
    apply Units.ext
    change D * Y * D = Y
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [D, Y, Matrix.mul_apply, mul_inv_cancel₀ hβ_ne0, inv_mul_cancel₀ hβ_ne0]
  qGroupAlgLift hc hx hconj

@[simp]
theorem etaMatPairHom_qRot {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi2 : S.t ≤ (i : ℕ)) :
    etaMatPairHom hn S i hi2 (qRot F n) =
      diagMat ⟨rootG S i, by
        rw [blockFieldL_of_t_le S i hi2]
        exact IntermediateField.mem_adjoin_simple_self F _⟩
        (⟨rootG S i, by
          rw [blockFieldL_of_t_le S i hi2]
          exact IntermediateField.mem_adjoin_simple_self F _⟩ : blockFieldL S i)⁻¹ :=
  qGroupAlgLift_qRot _ _ _

@[simp]
theorem etaMatPairHom_qRef {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi2 : S.t ≤ (i : ℕ)) :
    etaMatPairHom hn S i hi2 (qRef F n) = skewSwapMat (blockFieldL S i) :=
  qGroupAlgLift_qRef _ _ _

theorem etaMatPairHom_surjective {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi2 : S.t ≤ (i : ℕ)) :
    Function.Surjective (etaMatPairHom hn S i hi2) := by
  let φ := etaMatPairHom hn S i hi2
  let K := blockFieldL S i
  let βE : SplitField F n := rootG S i
  have hβ0 : βE ≠ 0 := rootG_ne_zero hn S i
  have hmem : βE ∈ K := by
    dsimp only [K]; rw [blockFieldL_of_t_le S i hi2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let β : K := ⟨βE, hmem⟩
  let D : Matrix (Fin 2) (Fin 2) K := diagMat β β⁻¹
  let Y : Matrix (Fin 2) (Fin 2) K := skewSwapMat K
  have hφ_x : φ (qRot F n) = D := qGroupAlgLift_qRot _ _ _
  have hφ_y : φ (qRef F n) = Y := qGroupAlgLift_qRef _ _ _
  have hg0 : (S.g i).coeff 0 ≠ 0 := g_coeff_zero_ne_zero hn S i
  have hne := g_ne_reciprocal_g_of_t_le hn h2n S i hi2
  obtain ⟨u, v, huv⟩ := isCoprime_of_monic_irreducible_ne
    (monic_reciprocal hg0) (irreducible_reciprocal (S.g_irreducible i) hg0)
    (S.g_monic i) (S.g_irreducible i) hne
  let ePoly : F[X] := u * reciprocal (S.g i)
  have he_β : Polynomial.aeval β ePoly = 1 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval β ePoly) = K.val 1
    rw [intermediateField_val_aeval, map_one]
    have h1 := congrArg (Polynomial.aeval βE) huv
    rw [map_add, map_mul, map_mul, aeval_rootG hn S i, mul_zero, add_zero, map_one] at h1
    change Polynomial.aeval βE (u * reciprocal (S.g i)) = 1
    rw [map_mul]
    exact h1
  have he_βinv : Polynomial.aeval β⁻¹ ePoly = 0 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval β⁻¹ ePoly) = K.val 0
    rw [intermediateField_val_aeval, IntermediateField.coe_inv, map_zero]
    have hrec : Polynomial.aeval βE⁻¹ (reciprocal (S.g i)) = 0 := by
      rw [aeval_reciprocal_eq_zero_iff hg0 (inv_ne_zero hβ0), inv_inv, aeval_rootG hn S i]
    change Polynomial.aeval βE⁻¹ (u * reciprocal (S.g i)) = 0
    rw [map_mul, hrec, mul_zero]
  have hdiag : ∀ c : K, diagMat c 0 ∈ φ.range := fun c ↦ by
    obtain ⟨p, hp⟩ := exists_aeval_eq_of_eq_adjoin K βE (blockFieldL_of_t_le S i hi2) β rfl c
    refine ⟨Polynomial.aeval (qRot F n) (p * ePoly), ?_⟩
    change φ _ = _
    rw [← Polynomial.aeval_algHom_apply _ (qRot F n) (p * ePoly), hφ_x, aeval_diagMat,
      map_mul _ p ePoly, map_mul _ p ePoly, hp, he_β, mul_one, he_βinv, mul_zero]
  have hY_mem : Y ∈ φ.range := ⟨qRef F n, hφ_y⟩
  intro N
  have hN : N = diagMat (N 0 0) 0 - diagMat (N 0 1) 0 * Y +
      Y * diagMat (N 1 0) 0 - Y * diagMat (N 1 1) 0 * Y := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Y, Matrix.mul_apply]
  rw [hN]
  exact φ.range.sub_mem
    (φ.range.add_mem
      (φ.range.sub_mem (hdiag _) (φ.range.mul_mem (hdiag _) hY_mem))
      (φ.range.mul_mem hY_mem (hdiag _)))
    (φ.range.mul_mem (φ.range.mul_mem hY_mem (hdiag _)) hY_mem)

theorem etaMatPairHom_idem {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi2 : S.t ≤ (i : ℕ))
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    etaMatPairHom hn S i hi2 (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      diagMat (@ite _ (h = S.g i) (Classical.propDecidable _) 1 0)
        (@ite _ (h = reciprocal (S.g i)) (Classical.propDecidable _) 1 0) := by
  rw [genIdem_eq_cyclicMk_poly, etaMatPairHom, qGroupAlgLift_cyclicToQAlg]
  have hβn := rootG_pow_n hn S i
  have hβ2n : (rootG S i) ^ (2 * n) = 1 := by rw [pow_mul' _ 2 n, hβn, neg_one_sq]
  exact aeval_diagMat_genIdemPoly hn h2n (blockFieldL S i) hβ2n _
    (allFactorsList_dvd_X_pow_sub_one S hh)
    (aeval_rootG_eq_zero_iff hn S i hh)
    (aeval_rootG_inv_eq_zero_iff hn S i hh)


end BlockHomsB

end Papers.arxiv_2501_01502
