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
# Wedderburn $A$-Block Homomorphisms $\tau_j$ (`arXiv:2501.01502v1`)

This module constructs the three families of $F$-algebra homomorphisms
$\tau_j : F[Q_{4n}] \to_a[F] A_j$ ($0 \le j < r + s$) onto the Wedderburn components associated
with factors of $X^n - 1$ from Section 1 of Nadja Willenborg, *"Block components of generalized
quaternion group codes"* (`arXiv:2501.01502v1`), proves their surjectivity, and evaluates them
on the generators $x, y$ and cyclotomic factor idempotents $e_h(x)$.

## Main declarations

- `Papers.arxiv_2501_01502.rootCoeffA`: root $\pm 1 \in F$ for $j < \delta(n)$.
- `Papers.arxiv_2501_01502.tauProdHom`: $F[Q_{4n}] \to_a[F] F \times F$ for $j < \delta(n)$.
- `Papers.arxiv_2501_01502.tauMatSelfHom`: $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(F_j)$ for
  $\delta(n) \le j < r$.
- `Papers.arxiv_2501_01502.tauMatPairHom`: $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(F(\alpha_j))$ for
  $r \le j < r + s$.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1 (lines 312–318, component homomorphisms $\tau_j$):
    `Papers.arxiv_2501_01502.tauProdHom`, `Papers.arxiv_2501_01502.tauMatSelfHom`,
    `Papers.arxiv_2501_01502.tauMatPairHom`.
-/

public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section BlockHomsA

variable {F : Type*} [Field F]

/-! ### Component A1: $j < \delta(n)$ ($A_j \simeq F \times F$) -/

/-- Root $\pm 1 \in F$ associated to a linear factor $f_j$ for $j < \delta(n)$. -/
def rootCoeffA {n : ℕ} (j : Fin n) : F :=
  if (j : ℕ) = 0 then 1 else -1

private lemma algebraMap_rootCoeffA {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    algebraMap F (SplitField F n) (rootCoeffA j) = rootF S j := by
  by_cases hj0 : (j : ℕ) = 0
  · have hjeq : j = ⟨0, lt_of_lt_of_le (delta_pos n) (Nat.le_add_right_of_le S.delta_le_r)⟩ :=
      Fin.ext hj0
    have hf := S.f_zero
    rw [← hjeq] at hf
    have ha := aeval_rootF hn S j
    rw [hf, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at ha
    rw [rootCoeffA, ite_eq_left hj0, map_one, ha]
  · rcases Nat.even_or_odd n with hev | hodd
    · have hj1 : (j : ℕ) = 1 := by
        have := delta_le_two n; omega
      have h1lt : 1 < S.r + S.s := by omega
      have hjeq : j = ⟨1, h1lt⟩ := Fin.ext hj1
      have hf := S.f_one_of_even hev h1lt
      rw [← hjeq] at hf
      have ha := aeval_rootF hn S j
      rw [hf, map_add, Polynomial.aeval_X, map_one] at ha
      rw [rootCoeffA, ite_eq_right hj0, map_neg, map_one]
      exact (eq_neg_of_add_eq_zero_left ha).symm
    · exfalso
      rw [delta_of_odd hodd] at hj
      omega

/-- Component homomorphism $F[Q_{4n}] \to_a[F] F \times F$ for $j < \delta(n)$. -/
noncomputable def tauProdHom {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    QGroupAlg F n →ₐ[F] F × F :=
  let a : F := rootCoeffA j
  have ha_sq : a ^ 2 = 1 := by
    dsimp [a, rootCoeffA]; split_ifs <;> ring
  have ha_pow : a ^ n = 1 := by
    by_cases hj0 : (j : ℕ) = 0
    · dsimp [a, rootCoeffA]; rw [ite_eq_left hj0, one_pow]
    · rcases Nat.even_or_odd n with hev | hodd
      · dsimp [a, rootCoeffA]; rw [ite_eq_right hj0, hev.neg_one_pow]
      · exfalso; rw [delta_of_odd hodd] at hj; omega
  let cu : (F × F)ˣ :=
    ⟨(a, a), (a, a), by ext <;> simpa [sq] using ha_sq, by ext <;> simpa [sq] using ha_sq⟩
  let xu : (F × F)ˣ :=
    ⟨(1, -1), (1, -1), by ext <;> simp, by ext <;> simp⟩
  have hc : cu ^ (2 * n) = 1 := by
    ext <;> simp [cu, pow_mul, ha_sq]
  have hx : xu ^ 2 = cu ^ n := by
    ext <;> simp [xu, cu, sq, ha_pow]
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    have hinv : cu⁻¹ = cu := Units.ext (by ext <;> simp [cu])
    rw [hinv, mul_comm xu cu, mul_inv_cancel_right]
  qGroupAlgLift hc hx hconj

@[simp]
theorem tauProdHom_qRot {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    tauProdHom S j hj (qRot F n) = (rootCoeffA j, rootCoeffA j) :=
  qGroupAlgLift_qRot _ _ _

@[simp]
theorem tauProdHom_qRef {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    tauProdHom S j hj (qRef F n) = (1, -1) :=
  qGroupAlgLift_qRef _ _ _

theorem tauProdHom_surjective {n : ℕ} (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) :
    Function.Surjective (tauProdHom S j hj) := by
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul (by simpa [Nat.cast_mul] using h2n)
  rintro ⟨p, q⟩
  refine ⟨algebraMap F (QGroupAlg F n) ((p + q) / 2) +
    algebraMap F (QGroupAlg F n) ((p - q) / 2) * qRef F n, ?_⟩
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, tauProdHom_qRef]
  ext <;> dsimp [Algebra.algebraMap_eq_smul_one] <;> field_simp [h2] <;> ring

private lemma tauProdHom_cyclicToQAlg {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n) (p : F[X]) :
    tauProdHom S j hj (cyclicToQAlg F n (cyclicMk F (2 * n) p)) =
      (Polynomial.aeval (rootCoeffA j) p, Polynomial.aeval (rootCoeffA j) p) := by
  rw [tauProdHom, qGroupAlgLift_cyclicToQAlg]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add]; rfl
  | monomial k c =>
    simp only [Polynomial.aeval_monomial]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

theorem tauProdHom_idem {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj : (j : ℕ) < delta n)
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    tauProdHom S j hj (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      @ite _ (h = S.f j) (Classical.propDecidable _) 1 0 := by
  classical
  rw [genIdem_eq_cyclicMk_poly, tauProdHom_cyclicToQAlg]
  have hdvd := allFactorsList_dvd_X_pow_sub_one S hh
  have hpow : (rootCoeffA j : F) ^ (2 * n) = 1 := by
    dsimp [rootCoeffA]; split_ifs <;> simp [pow_mul]
  by_cases heq : h = S.f j
  · rw [ite_eq_left heq]
    have ha : Polynomial.aeval (rootCoeffA j : F) h = 0 := by
      apply (algebraMap F (SplitField F n)).injective
      rw [algebraMap_aeval, algebraMap_rootCoeffA hn S j hj, map_zero,
        (aeval_rootF_eq_zero_iff hn S j hh).mpr heq]
    rw [aeval_genIdemPoly_of_eq_zero (by omega) h2n hdvd hpow ha]
    rfl
  · rw [ite_eq_right heq]
    have ha : Polynomial.aeval (rootCoeffA j : F) h ≠ 0 := by
      intro ha0
      apply heq
      rw [← aeval_rootF_eq_zero_iff hn S j hh, ← algebraMap_rootCoeffA hn S j hj,
        ← algebraMap_aeval, ha0, map_zero]
    rw [aeval_genIdemPoly_of_ne_zero (by omega) hdvd hpow ha]
    rfl

/-! ### Component A2: $\delta(n) \le j < r$ ($A_j \simeq \mathrm{Mat}_2(F_j)$) -/

/-- Component homomorphism $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(F_j)$ for $\delta(n) \le j < r$. -/
noncomputable def tauMatSelfHom {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s))
    (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    QGroupAlg F n →ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldF S j) :=
  let α : SplitField F n := rootF S j
  have hα0 : α ≠ 0 := rootF_ne_zero hn S j
  have hαn : α ^ n = 1 := rootF_pow_n hn S j
  have hα_ne : α ≠ α⁻¹ := rootF_ne_inv_of_not_lt_delta hn h2n S j hj1
  have hmem : α + α⁻¹ ∈ blockFieldF S j := by
    rw [blockFieldF_of_lt_r S j hj1 hj2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let s : blockFieldF S j := ⟨α + α⁻¹, hmem⟩
  let M : Matrix (Fin 2) (Fin 2) (blockFieldF S j) := companionMat s
  let Y : Matrix (Fin 2) (Fin 2) (blockFieldF S j) := swapMat (blockFieldF S j)
  have hM_det : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by simp [M]
  have hY_det : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 ≠ 0 := by simp [Y]
  let cu := unitOfDetNeZero M hM_det
  let xu := unitOfDetNeZero Y hY_det
  have hP_det : (eigMat α) 0 0 * (eigMat α) 1 1 - (eigMat α) 0 1 * (eigMat α) 1 0 ≠ 0 := by
    simp only [eigMat_apply, ↓reduceIte, one_ne_zero, one_mul]
    intro h; apply hα_ne; linear_combination -h
  let Pu := unitOfDetNeZero (eigMat α) hP_det
  let Pinv : Matrix (Fin 2) (Fin 2) (SplitField F n) := ↑(Pu⁻¹)
  have hPPinv : eigMat α * Pinv = 1 := Pu.mul_inv
  have hMn : M ^ n = 1 := by
    ext r c
    have hmap : ((M ^ n) r c).1 = ((companionMat (α + α⁻¹)) ^ n) r c := by
      have h1 := matrix_map_pow (blockFieldF S j).val M n
      have h2 : M.map (blockFieldF S j).val = companionMat (α + α⁻¹) := by
        ext r' c'; fin_cases r' <;> fin_cases c' <;> rfl
      rw [h2] at h1
      exact congrFun (congrFun h1 r) c
    have hconjP : (companionMat (α + α⁻¹)) ^ n * eigMat α = eigMat α := by
      rw [companionMat_pow_mul_eigMat hα0 n, hαn, inv_pow, hαn, inv_one]
      ext r' c'; fin_cases r' <;> fin_cases c' <;> simp [Matrix.mul_apply]
    have hmulP := congrArg (· * Pinv) hconjP
    change ((companionMat (α + α⁻¹)) ^ n * eigMat α) * Pinv = eigMat α * Pinv at hmulP
    rw [mul_assoc, hPPinv, mul_one] at hmulP
    change ((M ^ n) r c).1 = ((1 : Matrix (Fin 2) (Fin 2) (blockFieldF S j)) r c).1
    rw [hmap, hmulP]
    fin_cases r <;> fin_cases c <;> rfl
  have hc : cu ^ (2 * n) = 1 := Units.ext (by
    change M ^ (2 * n) = 1
    rw [pow_mul' M 2 n, hMn, one_pow])
  have hY2 : Y ^ 2 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [sq, Y, Matrix.mul_apply]
  have hx : xu ^ 2 = cu ^ n := Units.ext (by
    change Y ^ 2 = M ^ n
    rw [hY2, hMn])
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc]
    apply Units.ext
    change M * Y * M = Y
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [M, Y, Matrix.mul_apply]
  qGroupAlgLift hc hx hconj

@[simp]
theorem tauMatSelfHom_qRot {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s))
    (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    tauMatSelfHom hn h2n S j hj1 hj2 (qRot F n) =
      companionMat ⟨rootF S j + (rootF S j)⁻¹, by
        rw [blockFieldF_of_lt_r S j hj1 hj2]
        exact IntermediateField.mem_adjoin_simple_self F _⟩ :=
  qGroupAlgLift_qRot _ _ _

@[simp]
theorem tauMatSelfHom_qRef {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s))
    (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    tauMatSelfHom hn h2n S j hj1 hj2 (qRef F n) = swapMat (blockFieldF S j) :=
  qGroupAlgLift_qRef _ _ _

private lemma companionMat_surj_basis {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : s ^ 2 - 4 ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) K := companionMat s
    let Y : Matrix (Fin 2) (Fin 2) K := swapMat K
    let e11 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 1 then 1 else 0
    let e01 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 1 then 1 else 0
    diagMat (s ^ 2 - 4)⁻¹ (s ^ 2 - 4)⁻¹ *
      (diagMat s s * (M + Y) - diagMat 2 2 * (1 + Y * M)) = e11 ∧
    diagMat 2⁻¹ 2⁻¹ * (M + Y - diagMat s s * e11) = e01 := by
  dsimp only
  have hmul : (s ^ 2 - 4)⁻¹ * (s ^ 2 - 4) = 1 := inv_mul_cancel₀ hs
  have hmul2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  constructor
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [-mul_eq_zero, Matrix.mul_apply, Matrix.one_apply]
    · ring
    · linear_combination hmul
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [-mul_eq_zero, Matrix.mul_apply]
    linear_combination hmul2

theorem tauMatSelfHom_surjective {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s))
    (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    Function.Surjective (tauMatSelfHom hn h2n S j hj1 hj2) := by
  let φ := tauMatSelfHom hn h2n S j hj1 hj2
  let K := blockFieldF S j
  let α : SplitField F n := rootF S j
  have hα0 : α ≠ 0 := rootF_ne_zero hn S j
  have hα_ne : α ≠ α⁻¹ := rootF_ne_inv_of_not_lt_delta hn h2n S j hj1
  have hmem : α + α⁻¹ ∈ K := by
    dsimp only [K]; rw [blockFieldF_of_lt_r S j hj1 hj2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let s : K := ⟨α + α⁻¹, hmem⟩
  let M : Matrix (Fin 2) (Fin 2) K := companionMat s
  let Y : Matrix (Fin 2) (Fin 2) K := swapMat K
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
    obtain ⟨p, hp⟩ := exists_aeval_eq_of_eq_adjoin K (α + α⁻¹)
      (blockFieldF_of_lt_r S j hj1 hj2) s rfl c
    obtain ⟨w, hw⟩ := hdiag_s
    change φ w = diagMat s s at hw
    refine ⟨Polynomial.aeval w p, ?_⟩
    change φ _ = _
    rw [← Polynomial.aeval_algHom_apply _ w p, hw, aeval_diagMat, hp]
  have hM_mem : M ∈ φ.range := ⟨qRot F n, hφ_x⟩
  have hY_mem : Y ∈ φ.range := ⟨qRef F n, hφ_y⟩
  have h2F : (2 : F) ≠ 0 := left_ne_zero_of_mul (by simpa [Nat.cast_mul] using h2n)
  have h2K : (2 : K) ≠ 0 := fun h0 ↦ h2F
    ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h0))
  have hs_ne : s ^ 2 - 4 ≠ 0 := add_inv_sq_sub_four_ne_zero K hα0 hα_ne hmem
  obtain ⟨he11_eq, he01_eq⟩ := companionMat_surj_basis h2K s hs_ne
  let e00 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 0 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 1 then 1 else 0
  have he11 : e11 ∈ φ.range := by
    dsimp only [e11]; rw [← he11_eq]
    exact φ.range.mul_mem (hdiag _)
      (φ.range.sub_mem (φ.range.mul_mem (hdiag s) (φ.range.add_mem hM_mem hY_mem))
        (φ.range.mul_mem (hdiag 2)
          (φ.range.add_mem φ.range.one_mem (φ.range.mul_mem hY_mem hM_mem))))
  have he00 : e00 ∈ φ.range := by
    have heq : (1 : Matrix (Fin 2) (Fin 2) K) - e11 = e00 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [e00, e11]
    rw [← heq]; exact φ.range.sub_mem φ.range.one_mem he11
  have he01 : e01 ∈ φ.range := by
    dsimp only [e01]; rw [← he01_eq]
    exact φ.range.mul_mem (hdiag _)
      (φ.range.sub_mem (φ.range.add_mem hM_mem hY_mem) (φ.range.mul_mem (hdiag s) he11))
  have he10 : e10 ∈ φ.range := by
    have heq : Y - e01 = e10 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [e10, e01, Y]
    rw [← heq]; exact φ.range.sub_mem hY_mem he01
  intro N
  rw [mat_eq_sum_units N]
  exact φ.range.add_mem
    (φ.range.add_mem
      (φ.range.add_mem (φ.range.mul_mem (hdiag _) he00) (φ.range.mul_mem (hdiag _) he01))
      (φ.range.mul_mem (hdiag _) he10))
    (φ.range.mul_mem (hdiag _) he11)

theorem tauMatSelfHom_idem {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s))
    (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r)
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    tauMatSelfHom hn h2n S j hj1 hj2 (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      @ite _ (h = S.f j) (Classical.propDecidable _) 1 0 := by
  rw [genIdem_eq_cyclicMk_poly, tauMatSelfHom, qGroupAlgLift_cyclicToQAlg]
  have hαn := rootF_pow_n hn S j
  have hα2n : (rootF S j) ^ (2 * n) = 1 := by rw [pow_mul' _ 2 n, hαn, one_pow]
  have hself : reciprocal (S.f j) = S.f j := S.f_selfReciprocal j hj2
  exact aeval_companionMat_genIdemPoly hn h2n (blockFieldF S j) (rootF_ne_zero hn S j)
    hα2n (rootF_ne_inv_of_not_lt_delta hn h2n S j hj1) _
    (allFactorsList_dvd_X_pow_sub_one S hh)
    (aeval_rootF_eq_zero_iff hn S j hh)
    (by rw [aeval_rootF_inv_eq_zero_iff hn S j hh, hself])

/-! ### Component A3: $r \le j < r + s$ ($A_j \simeq \mathrm{Mat}_2(F(\alpha_j))$) -/

/-- Component homomorphism $F[Q_{4n}] \to_a[F] \mathrm{Mat}_2(F(\alpha_j))$ for
$r \le j < r + s$. -/
noncomputable def tauMatPairHom {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj2 : S.r ≤ (j : ℕ)) :
    QGroupAlg F n →ₐ[F] Matrix (Fin 2) (Fin 2) (blockFieldF S j) :=
  let αE : SplitField F n := rootF S j
  have hα0 : αE ≠ 0 := rootF_ne_zero hn S j
  have hαn : αE ^ n = 1 := rootF_pow_n hn S j
  have hmem : αE ∈ blockFieldF S j := by
    rw [blockFieldF_of_r_le S j hj2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let α : blockFieldF S j := ⟨αE, hmem⟩
  have hα_ne0 : α ≠ 0 := fun h ↦ hα0 (congrArg Subtype.val h)
  have hα_pown : α ^ n = 1 := Subtype.ext hαn
  let D : Matrix (Fin 2) (Fin 2) (blockFieldF S j) := diagMat α α⁻¹
  let Y : Matrix (Fin 2) (Fin 2) (blockFieldF S j) := swapMat (blockFieldF S j)
  have hD_det : D 0 0 * D 1 1 - D 0 1 * D 1 0 ≠ 0 := by
    simp [D, mul_inv_cancel₀ hα_ne0]
  have hY_det : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 ≠ 0 := by simp [Y]
  let cu := unitOfDetNeZero D hD_det
  let xu := unitOfDetNeZero Y hY_det
  have hD_pow : ∀ m : ℕ, D ^ m = diagMat (α ^ m) ((α⁻¹) ^ m) := fun m ↦ by
    induction m with
    | zero => ext r c; fin_cases r <;> fin_cases c <;> simp [D]
    | succ m ih =>
      rw [pow_succ, ih]
      ext r c; fin_cases r <;> fin_cases c <;> simp [D, Matrix.mul_apply, pow_succ]
  have hDn : D ^ n = 1 := by
    rw [hD_pow, hα_pown, inv_pow, hα_pown, inv_one]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  have hc : cu ^ (2 * n) = 1 := Units.ext (by
    change D ^ (2 * n) = 1; rw [pow_mul' D 2 n, hDn, one_pow])
  have hY2 : Y ^ 2 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [sq, Y, Matrix.mul_apply]
  have hx : xu ^ 2 = cu ^ n := Units.ext (by
    change Y ^ 2 = D ^ n; rw [hY2, hDn])
  have hconj : xu * cu * xu⁻¹ = cu⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc]
    apply Units.ext
    change D * Y * D = Y
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [D, Y, Matrix.mul_apply, mul_inv_cancel₀ hα_ne0, inv_mul_cancel₀ hα_ne0]
  qGroupAlgLift hc hx hconj

@[simp]
theorem tauMatPairHom_qRot {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj2 : S.r ≤ (j : ℕ)) :
    tauMatPairHom hn S j hj2 (qRot F n) =
      diagMat ⟨rootF S j, by
        rw [blockFieldF_of_r_le S j hj2]
        exact IntermediateField.mem_adjoin_simple_self F _⟩
        (⟨rootF S j, by
          rw [blockFieldF_of_r_le S j hj2]
          exact IntermediateField.mem_adjoin_simple_self F _⟩ : blockFieldF S j)⁻¹ :=
  qGroupAlgLift_qRot _ _ _

@[simp]
theorem tauMatPairHom_qRef {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj2 : S.r ≤ (j : ℕ)) :
    tauMatPairHom hn S j hj2 (qRef F n) = swapMat (blockFieldF S j) :=
  qGroupAlgLift_qRef _ _ _

theorem tauMatPairHom_surjective {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj2 : S.r ≤ (j : ℕ)) :
    Function.Surjective (tauMatPairHom hn S j hj2) := by
  let φ := tauMatPairHom hn S j hj2
  let K := blockFieldF S j
  let αE : SplitField F n := rootF S j
  have hα0 : αE ≠ 0 := rootF_ne_zero hn S j
  have hmem : αE ∈ K := by
    dsimp only [K]; rw [blockFieldF_of_r_le S j hj2]
    exact IntermediateField.mem_adjoin_simple_self F _
  let α : K := ⟨αE, hmem⟩
  let D : Matrix (Fin 2) (Fin 2) K := diagMat α α⁻¹
  let Y : Matrix (Fin 2) (Fin 2) K := swapMat K
  have hφ_x : φ (qRot F n) = D := qGroupAlgLift_qRot _ _ _
  have hφ_y : φ (qRef F n) = Y := qGroupAlgLift_qRef _ _ _
  have hf0 : (S.f j).coeff 0 ≠ 0 := f_coeff_zero_ne_zero hn S j
  have hne := f_ne_reciprocal_f_of_r_le hn h2n S j hj2
  obtain ⟨u, v, huv⟩ := isCoprime_of_monic_irreducible_ne
    (monic_reciprocal hf0) (irreducible_reciprocal (S.f_irreducible j) hf0)
    (S.f_monic j) (S.f_irreducible j) hne
  let ePoly : F[X] := u * reciprocal (S.f j)
  have he_α : Polynomial.aeval α ePoly = 1 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval α ePoly) = K.val 1
    rw [intermediateField_val_aeval, map_one]
    have h1 := congrArg (Polynomial.aeval αE) huv
    rw [map_add, map_mul, map_mul, aeval_rootF hn S j, mul_zero, add_zero, map_one] at h1
    change Polynomial.aeval αE (u * reciprocal (S.f j)) = 1
    rw [map_mul]
    exact h1
  have he_αinv : Polynomial.aeval α⁻¹ ePoly = 0 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval α⁻¹ ePoly) = K.val 0
    rw [intermediateField_val_aeval, IntermediateField.coe_inv, map_zero]
    have hrec : Polynomial.aeval αE⁻¹ (reciprocal (S.f j)) = 0 := by
      rw [aeval_reciprocal_eq_zero_iff hf0 (inv_ne_zero hα0), inv_inv, aeval_rootF hn S j]
    change Polynomial.aeval αE⁻¹ (u * reciprocal (S.f j)) = 0
    rw [map_mul, hrec, mul_zero]
  have hdiag : ∀ c : K, diagMat c 0 ∈ φ.range := fun c ↦ by
    obtain ⟨p, hp⟩ := exists_aeval_eq_of_eq_adjoin K αE (blockFieldF_of_r_le S j hj2) α rfl c
    refine ⟨Polynomial.aeval (qRot F n) (p * ePoly), ?_⟩
    change φ _ = _
    rw [← Polynomial.aeval_algHom_apply _ (qRot F n) (p * ePoly), hφ_x, aeval_diagMat,
      map_mul _ p ePoly, map_mul _ p ePoly, hp, he_α, mul_one, he_αinv, mul_zero]
  have hY_mem : Y ∈ φ.range := ⟨qRef F n, hφ_y⟩
  intro N
  have hN : N = diagMat (N 0 0) 0 + diagMat (N 0 1) 0 * Y +
      Y * diagMat (N 1 0) 0 + Y * diagMat (N 1 1) 0 * Y := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Y, Matrix.mul_apply]
  rw [hN]
  exact φ.range.add_mem
    (φ.range.add_mem
      (φ.range.add_mem (hdiag _) (φ.range.mul_mem (hdiag _) hY_mem))
      (φ.range.mul_mem hY_mem (hdiag _)))
    (φ.range.mul_mem (φ.range.mul_mem hY_mem (hdiag _)) hY_mem)

theorem tauMatPairHom_idem {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj2 : S.r ≤ (j : ℕ))
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    tauMatPairHom hn S j hj2 (cyclicToQAlg F n (genIdem F (2 * n) h)) =
      diagMat (@ite _ (h = S.f j) (Classical.propDecidable _) 1 0)
        (@ite _ (h = reciprocal (S.f j)) (Classical.propDecidable _) 1 0) := by
  rw [genIdem_eq_cyclicMk_poly, tauMatPairHom, qGroupAlgLift_cyclicToQAlg]
  have hαn := rootF_pow_n hn S j
  have hα2n : (rootF S j) ^ (2 * n) = 1 := by rw [pow_mul' _ 2 n, hαn, one_pow]
  exact aeval_diagMat_genIdemPoly hn h2n (blockFieldF S j) hα2n _
    (allFactorsList_dvd_X_pow_sub_one S hh)
    (aeval_rootF_eq_zero_iff hn S j hh)
    (aeval_rootF_inv_eq_zero_iff hn S j hh)


end BlockHomsA

end Papers.arxiv_2501_01502
