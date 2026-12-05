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


public import Papers.arxiv_2501_01502.GroupAlgebra
public import Mathlib.Data.Matrix.Basic

/-!
# Normal-Form $2 \times 2$ Matrices for Wedderburn Blocks (`arXiv:2501.01502v1`)

This module defines the $2 \times 2$ matrix normal forms (`companionMat`, `swapMat`,
`skewSwapMat`, `skewCompMat`, `diagMat`), finite-field quadratic norm solvability
(`exists_norm_eq_neg_one_of_finite`), and cyclotomic idempotent evaluation identities on
companion and diagonal $2 \times 2$ matrices used by the component homomorphisms $\tau_j$ and
$\eta_i$ in Section 1 of Nadja Willenborg, *"Block components of generalized quaternion group
codes"* (`arXiv:2501.01502v1`).

## Main declarations

- `Papers.arxiv_2501_01502.companionMat`, `Papers.arxiv_2501_01502.swapMat`,
  `Papers.arxiv_2501_01502.skewSwapMat`, `Papers.arxiv_2501_01502.skewCompMat`,
  `Papers.arxiv_2501_01502.diagMat`: $2 \times 2$ matrix normal forms for the Wedderburn blocks.
- `Papers.arxiv_2501_01502.aeval_diagMat`: polynomial evaluation on diagonal $2 \times 2$
  matrices.
- `Papers.arxiv_2501_01502.exists_norm_eq_neg_one_of_finite`: solvability of
  $a^2 + s a b + b^2 = -1$ over finite fields of odd characteristic when $s^2 - 4 \neq 0$.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1 (lines 312–324, $2 \times 2$ matrix representations for $A_j$ and $B_i$):
    `Papers.arxiv_2501_01502.companionMat`, `Papers.arxiv_2501_01502.swapMat`,
    `Papers.arxiv_2501_01502.skewSwapMat`, `Papers.arxiv_2501_01502.skewCompMat`,
    `Papers.arxiv_2501_01502.diagMat`.
-/

public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section BlockMatrices

variable {F : Type*} [Field F]

/-- Promotes a $2 \times 2$ matrix with nonzero determinant $M_{0,0} M_{1,1} - M_{0,1} M_{1,0}$ to
a unit in $\mathrm{Mat}_2(K)^\times$ via the explicit adjugate formula. -/
@[expose] noncomputable def unitOfDetNeZero {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := M
  inv := (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ •
    Matrix.of fun r c =>
      if r = 0 then (if c = 0 then M 1 1 else -M 0 1)
      else (if c = 0 then -M 1 0 else M 0 0)
  val_inv := by
    have hmul : (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
        (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ = 1 := mul_inv_cancel₀ hdet
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hmul
    · ring
    · ring
    · linear_combination hmul
  inv_val := by
    have hmul : (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
        (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ = 1 := mul_inv_cancel₀ hdet
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hmul
    · ring
    · ring
    · linear_combination hmul

/-- Companion matrix $\begin{pmatrix} 0 & 1 \\ -1 & s \end{pmatrix}$ of $X^2 - s X + 1$. -/
@[expose] def companionMat {K : Type*} [Ring K] (s : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c => if r = 0 then (if c = 0 then 0 else 1) else (if c = 0 then -1 else s)

@[simp]
theorem companionMat_apply {K : Type*} [Ring K] (s : K) (r c : Fin 2) :
    companionMat s r c = if r = 0 then (if c = 0 then 0 else 1) else (if c = 0 then -1 else s) :=
  rfl

/-- Swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] def swapMat (K : Type*) [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c => if r = c then 0 else 1

@[simp]
theorem swapMat_apply (K : Type*) [Ring K] (r c : Fin 2) :
    swapMat K r c = if r = c then 0 else 1 := rfl

/-- Skew-swap matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] def skewSwapMat (K : Type*) [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c => if r = 0 then (if c = 0 then 0 else -1) else (if c = 0 then 1 else 0)

@[simp]
theorem skewSwapMat_apply (K : Type*) [Ring K] (r c : Fin 2) :
    skewSwapMat K r c = if r = 0 then (if c = 0 then 0 else -1) else (if c = 0 then 1 else 0) :=
  rfl

/-- Skew-companion matrix $\begin{pmatrix} a & b \\ a s + b & -a \end{pmatrix}$ representing $y$. -/
@[expose] def skewCompMat {K : Type*} [Ring K] (a b s : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c =>
    if r = 0 then (if c = 0 then a else b)
    else (if c = 0 then a * s + b else -a)

@[simp]
theorem skewCompMat_apply {K : Type*} [Ring K] (a b s : K) (r c : Fin 2) :
    skewCompMat a b s r c =
      if r = 0 then (if c = 0 then a else b) else (if c = 0 then a * s + b else -a) := rfl

/-- Diagonal $2 \times 2$ matrix $\mathrm{diag}(a, b)$. -/
@[expose] def diagMat {K : Type*} [Ring K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c => if r = c then (if r = 0 then a else b) else 0

@[simp]
theorem diagMat_apply {K : Type*} [Ring K] (a b : K) (r c : Fin 2) :
    diagMat a b r c = if r = c then (if r = 0 then a else b) else 0 := rfl

/-- Eigenbasis matrix $\begin{pmatrix} 1 & 1 \\ \alpha & \alpha^{-1} \end{pmatrix}$. -/
@[expose] def eigMat {K : Type*} [Field K] (α : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c => if r = 0 then 1 else (if c = 0 then α else α⁻¹)

@[simp]
theorem eigMat_apply {K : Type*} [Field K] (α : K) (r c : Fin 2) :
    eigMat α r c = if r = 0 then 1 else (if c = 0 then α else α⁻¹) := rfl

lemma matrix_map_pow {R S F₀ : Type*} [Semiring R] [Semiring S]
    [FunLike F₀ R S] [RingHomClass F₀ R S] (f : F₀)
    (M : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    (M ^ k).map f = (M.map f) ^ k := by
  induction k with
  | zero =>
    ext r c; fin_cases r <;> fin_cases c <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, map_add, map_mul]

private lemma matrix_map_aeval {K L : Type*} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (f : K →ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) K) (p : F[X]) :
    (Polynomial.aeval M p).map f = Polynomial.aeval (M.map f) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, ← ih₁, ← ih₂]
    ext r c; simp
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, ← matrix_map_pow f]
    ext r c'
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes]

private lemma companionMat_mul_eigMat {K : Type*} [Field K] {α : K} (hα : α ≠ 0) :
    companionMat (α + α⁻¹) * eigMat α = eigMat α * diagMat α α⁻¹ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [eigMat, Matrix.mul_apply]
  · field_simp [hα]; ring
  · field_simp [hα]; ring

lemma companionMat_pow_mul_eigMat {K : Type*} [Field K] {α : K} (hα : α ≠ 0) (m : ℕ) :
    (companionMat (α + α⁻¹)) ^ m * eigMat α = eigMat α * diagMat (α ^ m) ((α⁻¹) ^ m) := by
  induction m with
  | zero =>
    ext r c
    fin_cases r <;> fin_cases c <;> simp [eigMat, Matrix.mul_apply]
  | succ m ih =>
    calc (companionMat (α + α⁻¹)) ^ (m + 1) * eigMat α
        = (companionMat (α + α⁻¹)) ^ m * (companionMat (α + α⁻¹) * eigMat α) := by
          rw [pow_succ, mul_assoc]
      _ = (companionMat (α + α⁻¹)) ^ m * (eigMat α * diagMat α α⁻¹) := by
          rw [companionMat_mul_eigMat hα]
      _ = ((companionMat (α + α⁻¹)) ^ m * eigMat α) * diagMat α α⁻¹ := by
          rw [mul_assoc]
      _ = (eigMat α * diagMat (α ^ m) ((α⁻¹) ^ m)) * diagMat α α⁻¹ := by
          rw [ih]
      _ = eigMat α * (diagMat (α ^ m) ((α⁻¹) ^ m) * diagMat α α⁻¹) := by
          rw [mul_assoc]
      _ = eigMat α * diagMat (α ^ (m + 1)) ((α⁻¹) ^ (m + 1)) := by
          congr 1
          ext r c
          fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, pow_succ]

private lemma aeval_companionMat_mul_eigMat {K : Type*} [Field K] [Algebra F K]
    {α : K} (hα : α ≠ 0) (p : F[X]) :
    Polynomial.aeval (companionMat (α + α⁻¹)) p * eigMat α =
      eigMat α * diagMat (Polynomial.aeval α p) (Polynomial.aeval α⁻¹ p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, add_mul, ih₁, ih₂, map_add, map_add, ← mul_add]
    congr 1
    ext r c; fin_cases r <;> fin_cases c <;> simp
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    rw [companionMat_pow_mul_eigMat hα k, ← mul_smul_comm]
    congr 1
    ext r c; fin_cases r <;> fin_cases c <;> simp [Algebra.smul_def]

/-- Polynomial evaluation on a $2 \times 2$ diagonal matrix $\mathrm{diag}(a, b)$. -/
theorem aeval_diagMat {K : Type*} [Field K] [Algebra F K] (a b : K) (p : F[X]) :
    Polynomial.aeval (diagMat a b) p = diagMat (Polynomial.aeval a p) (Polynomial.aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, map_add, map_add]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  | monomial k c =>
    have hpow : (diagMat a b) ^ k = diagMat (a ^ k) (b ^ k) := by
      induction k with
      | zero => ext r c; fin_cases r <;> fin_cases c <;> simp
      | succ k ihk =>
        rw [pow_succ, ihk]
        ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, pow_succ]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, hpow]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Algebra.smul_def]

lemma intermediateField_val_aeval {E : Type*} [Field E] [Algebra F E]
    (K : IntermediateField F E) (x : K) (p : F[X]) :
    K.val (Polynomial.aeval x p) = Polynomial.aeval (x : E) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    rfl

lemma algebraMap_aeval {A : Type*} [Ring A] [Algebra F A] (c : F) (p : F[X]) :
    algebraMap F A (Polynomial.aeval c p) = Polynomial.aeval (algebraMap F A c) p :=
  (Polynomial.aeval_algebraMap_apply A c p).symm

/-- Over a finite field $K$ of odd characteristic, $a^2 + s a b + b^2 = -1$ has a solution
$(a, b) \in K \times K$ whenever $s^2 - 4 \neq 0$. -/
theorem exists_norm_eq_neg_one_of_finite (K : Type*) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (s : K) (hs : s ^ 2 - 4 ≠ 0) :
    ∃ a b : K, a ^ 2 + s * a * b + b ^ 2 = -1 := by
  let _ := Fintype.ofFinite K
  have hrc : ringChar K ≠ 2 := by
    intro h0
    have : CharP K 2 := ringChar.of_eq h0
    exact h2 (by exact_mod_cast CharP.cast_eq_zero K 2)
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  let d : K := 1 - s ^ 2 / 4
  have hd : d ≠ 0 := by
    intro hd0
    apply hs
    dsimp [d] at hd0
    field_simp [h4] at hd0
    linear_combination -hd0
  have hf2 : ((Polynomial.X : K[X]) ^ 2 + 1).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  have hg2 : (Polynomial.C d * (Polynomial.X : K[X]) ^ 2).degree = 2 := by
    rw [Polynomial.degree_C_mul hd]
    simp
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic hf2 hg2
    (FiniteField.odd_card_of_char_ne_two hrc)
  refine ⟨u - s / 2 * v, v, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, d] at huv
  field_simp [h2, h4] at huv ⊢
  linear_combination huv

lemma exists_aeval_eq_of_eq_adjoin {E : Type*} [Field E] [Algebra F E]
    [FiniteDimensional F E] (L : IntermediateField F E) (x : E) (hL : L = F⟮x⟯)
    (s : L) (hs : s.1 = x) (c : L) :
    ∃ p : F[X], Polynomial.aeval s p = c := by
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) x)
  let c' : F⟮x⟯ := ⟨c.1, hL ▸ c.2⟩
  obtain ⟨p, _, hp⟩ := pb.exists_eq_aeval c'
  refine ⟨p, Subtype.ext ?_⟩
  change L.val (Polynomial.aeval s p) = L.val c
  rw [intermediateField_val_aeval, hs]
  have hp' := congrArg F⟮x⟯.val hp
  rw [intermediateField_val_aeval, IntermediateField.adjoin.powerBasis_gen] at hp'
  exact hp'.symm

lemma add_inv_sq_sub_four_ne_zero {E : Type*} [Field E] [Algebra F E]
    (K : IntermediateField F E) {α : E} (hα0 : α ≠ 0) (hα_ne : α ≠ α⁻¹)
    (hmem : α + α⁻¹ ∈ K) :
    (⟨α + α⁻¹, hmem⟩ : K) ^ 2 - 4 ≠ 0 := by
  intro hs0
  have hv := congrArg K.val hs0
  rw [map_sub, map_pow, map_ofNat, map_zero] at hv
  have hsE : (α + α⁻¹) ^ 2 - 4 = 0 := hv
  have hinv_mul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
  have hsq : (α - α⁻¹) ^ 2 = 0 := by linear_combination hsE - 4 * hinv_mul
  exact hα_ne (sub_eq_zero.mp (mul_self_eq_zero.mp (by rw [← sq]; exact hsq)))

lemma mat_eq_sum_units {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    let e00 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 0 then 1 else 0
    let e01 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 0 ∧ c = 1 then 1 else 0
    let e10 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 0 then 1 else 0
    let e11 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => if r = 1 ∧ c = 1 then 1 else 0
    M = diagMat (M 0 0) (M 0 0) * e00 + diagMat (M 0 1) (M 0 1) * e01 +
      diagMat (M 1 0) (M 1 0) * e10 + diagMat (M 1 1) (M 1 1) * e11 := by
  intro e00 e01 e10 e11
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [e00, e01, e10, e11, Matrix.mul_apply]

lemma isCoprime_of_monic_irreducible_ne {p q : F[X]}
    (hp_mon : p.Monic) (hp_irr : Irreducible p)
    (hq_mon : q.Monic) (hq_irr : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]
  rcases hp_irr.dvd_iff.mp (EuclideanDomain.gcd_dvd_left p q) with hu | hassoc
  · exact hu
  · exfalso
    have hq_dvd : p ∣ q := dvd_trans hassoc.dvd (EuclideanDomain.gcd_dvd_right p q)
    rcases hq_irr.dvd_iff.mp hq_dvd with hu' | hassoc'
    · exact hp_irr.not_isUnit hu'
    · exact hne (Polynomial.eq_of_monic_of_associated hq_mon hp_mon hassoc').symm

lemma qGroupAlgLift_cyclicToQAlg {A : Type*} [Ring A] [Algebra F A] {n : ℕ}
    {c x : Aˣ} (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹)
    (p : F[X]) :
    qGroupAlgLift hc hx hconj (cyclicToQAlg F n (cyclicMk F (2 * n) p)) =
      Polynomial.aeval (c : A) p := by
  rw [cyclicToQAlg_cyclicMk]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow,
      qGroupAlgLift_qRot]

/-- Representative polynomial $\frac{X h'(X)}{m} \cdot \frac{X^m - 1}{h(X)} \in F[X]$ lifting the
generating idempotent `genIdem F m h`. -/
@[expose] noncomputable def genIdemPoly (m : ℕ) (h : F[X]) : F[X] :=
  Polynomial.C (m : F)⁻¹ * (Polynomial.X * h.derivative) * ((Polynomial.X ^ m - 1) / h)

lemma genIdem_eq_cyclicMk_poly (m : ℕ) (h : F[X]) :
    genIdem F m h = cyclicMk F m (genIdemPoly m h) := rfl

lemma aeval_genIdemPoly_of_eq_zero {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0) {h : F[X]} (hh : h ∣ Polynomial.X ^ m - 1)
    {α : E} (hαm : α ^ m = 1) (hαh : Polynomial.aeval α h = 0) :
    Polynomial.aeval α (genIdemPoly m h) = 1 := by
  have hev := evalCyclicQuot_genIdem_of_aeval_eq_zero hm hmF hh hαm hαh
  rw [genIdem_eq_cyclicMk_poly, evalCyclicQuot_cyclicMk] at hev
  exact hev

lemma aeval_genIdemPoly_of_ne_zero {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} (hm : 0 < m) {h : F[X]} (hh : h ∣ Polynomial.X ^ m - 1)
    {α : E} (hαm : α ^ m = 1) (hαh : Polynomial.aeval α h ≠ 0) :
    Polynomial.aeval α (genIdemPoly m h) = 0 := by
  have hev := evalCyclicQuot_genIdem_of_aeval_ne_zero hm hh hαm hαh
  rw [genIdem_eq_cyclicMk_poly, evalCyclicQuot_cyclicMk] at hev
  exact hev

lemma aeval_companionMat_genIdemPoly {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (K : IntermediateField F (SplitField F n)) {α : SplitField F n}
    (hα0 : α ≠ 0) (hα2n : α ^ (2 * n) = 1) (hα_ne : α ≠ α⁻¹) (hmem : α + α⁻¹ ∈ K)
    {f h : F[X]} (hdvd : h ∣ Polynomial.X ^ (2 * n) - 1)
    (hroot : Polynomial.aeval α h = 0 ↔ h = f)
    (hroot_inv : Polynomial.aeval α⁻¹ h = 0 ↔ h = f) :
    Polynomial.aeval (companionMat (⟨α + α⁻¹, hmem⟩ : K)) (genIdemPoly (2 * n) h) =
      @ite _ (h = f) (Classical.propDecidable _) 1 0 := by
  classical
  let s : K := ⟨α + α⁻¹, hmem⟩
  let M : Matrix (Fin 2) (Fin 2) K := companionMat s
  let p := genIdemPoly (2 * n) h
  have hP_det : (eigMat α) 0 0 * (eigMat α) 1 1 - (eigMat α) 0 1 * (eigMat α) 1 0 ≠ 0 := by
    simp only [eigMat, Matrix.of_apply, ↓reduceIte, one_ne_zero, one_mul]
    intro h0; apply hα_ne; linear_combination -h0
  let Pu := unitOfDetNeZero (eigMat α) hP_det
  let Pinv : Matrix (Fin 2) (Fin 2) (SplitField F n) := ↑(Pu⁻¹)
  have hPPinv : eigMat α * Pinv = 1 := Pu.mul_inv
  have hαinv2n : (α⁻¹) ^ (2 * n) = 1 := by rw [inv_pow, hα2n, inv_one]
  have hdiag_eq : diagMat (Polynomial.aeval α p) (Polynomial.aeval α⁻¹ p) =
      if h = f then 1 else 0 := by
    by_cases heq : h = f
    · rw [ite_eq_left heq]
      rw [aeval_genIdemPoly_of_eq_zero (by omega) h2n hdvd hα2n (hroot.mpr heq),
        aeval_genIdemPoly_of_eq_zero (by omega) h2n hdvd hαinv2n (hroot_inv.mpr heq)]
      ext r c; fin_cases r <;> fin_cases c <;> simp
    · rw [ite_eq_right heq]
      rw [aeval_genIdemPoly_of_ne_zero (by omega) hdvd hα2n (fun h0 ↦ heq (hroot.mp h0)),
        aeval_genIdemPoly_of_ne_zero (by omega) hdvd hαinv2n (fun h0 ↦ heq (hroot_inv.mp h0))]
      ext r c; fin_cases r <;> fin_cases c <;> simp
  have hconj := aeval_companionMat_mul_eigMat hα0 p
  rw [hdiag_eq] at hconj
  have hE : Polynomial.aeval (companionMat (α + α⁻¹)) p = if h = f then 1 else 0 := by
    have hm := congrArg (· * Pinv) hconj
    change (Polynomial.aeval (companionMat (α + α⁻¹)) p * eigMat α) * Pinv =
      (eigMat α * if h = f then 1 else 0) * Pinv at hm
    rw [mul_assoc, hPPinv, mul_one] at hm
    by_cases heq : h = f
    · rw [ite_eq_left heq] at hm ⊢
      rwa [mul_one, hPPinv] at hm
    · rw [ite_eq_right heq] at hm ⊢
      rwa [mul_zero, zero_mul] at hm
  have hM_map : M.map K.toSubalgebra.val = companionMat (α + α⁻¹) := by
    ext r c; fin_cases r <;> fin_cases c <;> rfl
  have hmap : (Polynomial.aeval M p).map K.toSubalgebra.val =
      Polynomial.aeval (companionMat (α + α⁻¹)) p := by
    rw [matrix_map_aeval K.toSubalgebra.val M p, hM_map]
  by_cases heq : h = f
  · rw [ite_eq_left heq] at hE ⊢
    ext r c
    have hrc := congrFun (congrFun hmap r) c
    simp only [Matrix.map_apply, Subalgebra.coe_val] at hrc
    change ((Polynomial.aeval M p) r c).1 = ((1 : Matrix (Fin 2) (Fin 2) K) r c).1
    rw [hrc, hE]
    fin_cases r <;> fin_cases c <;> rfl
  · rw [ite_eq_right heq] at hE ⊢
    ext r c
    have hrc := congrFun (congrFun hmap r) c
    simp only [Matrix.map_apply, Subalgebra.coe_val] at hrc
    change ((Polynomial.aeval M p) r c).1 = 0
    rw [hrc, hE]
    rfl

lemma aeval_diagMat_genIdemPoly {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (K : IntermediateField F (SplitField F n)) {αE : SplitField F n}
    (hα2n : αE ^ (2 * n) = 1) (hmem : αE ∈ K)
    {f₁ f₂ h : F[X]} (hdvd : h ∣ Polynomial.X ^ (2 * n) - 1)
    (hroot1 : Polynomial.aeval αE h = 0 ↔ h = f₁)
    (hroot2 : Polynomial.aeval αE⁻¹ h = 0 ↔ h = f₂) :
    Polynomial.aeval (diagMat (⟨αE, hmem⟩ : K) (⟨αE, hmem⟩ : K)⁻¹) (genIdemPoly (2 * n) h) =
      diagMat (@ite _ (h = f₁) (Classical.propDecidable _) 1 0)
        (@ite _ (h = f₂) (Classical.propDecidable _) 1 0) := by
  classical
  rw [aeval_diagMat]
  let α : K := ⟨αE, hmem⟩
  have hα2n' : α ^ (2 * n) = 1 := Subtype.ext (by change αE ^ (2 * n) = 1; exact hα2n)
  have hαinv2n : (α⁻¹) ^ (2 * n) = 1 := by rw [inv_pow, hα2n', inv_one]
  have ha1 : Polynomial.aeval α h = 0 ↔ h = f₁ := by
    rw [← hroot1, Subtype.ext_iff]
    change K.val (Polynomial.aeval α h) = 0 ↔ _
    rw [intermediateField_val_aeval]
  have ha2 : Polynomial.aeval α⁻¹ h = 0 ↔ h = f₂ := by
    rw [← hroot2, Subtype.ext_iff]
    change K.val (Polynomial.aeval α⁻¹ h) = 0 ↔ _
    rw [intermediateField_val_aeval, IntermediateField.coe_inv]
  congr 1
  · by_cases heq : h = f₁
    · rw [ite_eq_left heq]
      exact aeval_genIdemPoly_of_eq_zero (by omega) h2n hdvd hα2n' (ha1.mpr heq)
    · rw [ite_eq_right heq]
      exact aeval_genIdemPoly_of_ne_zero (by omega) hdvd hα2n' (fun h0 ↦ heq (ha1.mp h0))
  · by_cases heq : h = f₂
    · rw [ite_eq_left heq]
      exact aeval_genIdemPoly_of_eq_zero (by omega) h2n hdvd hαinv2n (ha2.mpr heq)
    · rw [ite_eq_right heq]
      exact aeval_genIdemPoly_of_ne_zero (by omega) hdvd hαinv2n (fun h0 ↦ heq (ha2.mp h0))


end BlockMatrices

end Papers.arxiv_2501_01502
