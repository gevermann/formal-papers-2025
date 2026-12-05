module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.MultivarExpStar
public import Papers.arxiv_2512_23100.ImpulseAndKMOC
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Quantization vs. Interaction Picture and Background Star-Logarithm

Formalization of `\App{INTCD}` (commutativity of quantization and interaction picture for quadratic
Moyal and harmonic Wick Hamiltonians, plus the quartic Moyal counterexample) and `\App{BFT}`
(formal star-logarithm versus pointwise logarithm discrepancy) from Joon-Hwi Kim, *Phase Space
Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean axioms.

## Main declarations

- `moyalTensorOver`, `wickTensorOver`, `liftConstLinear`
- `app_intcd_classical_limit`, `deformedHamVecField_constLinear_eq_coeffwise`,
  `fuzzyFlow_liftConstLinear_eq_of_comm`
- `fuzzyFlow_moyal_quadratic_eq`, `fuzzyFlow_wick_harmonic_eq`,
  `fuzzyFlow_moyal_quartic_ne_classical`
- `formalLogOneAdd`, `formalLog`, `coeff_le_three_formalLog_formalExp`,
  `coeff_le_three_explog_star_eq`
- `toPointwiseStar`, `pointwiseSymbolExp`, `explog_wick_discrepancy`
-/

public section

namespace Papers.arxiv_2512_23100

private theorem algebraMap_rat_eq_map {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B]
    [Algebra R B] [Algebra ℚ B] (q : ℚ) :
    algebraMap R B (algebraMap ℚ R q) = algebraMap ℚ B q :=
  DFunLike.congr_fun
    (RingHom.ext_rat ((algebraMap R B).comp (algebraMap ℚ R)) (algebraMap ℚ B)) q

private theorem coeff_pow_eq_zero_of_lt {B : Type*} [Ring B] {u : PowerSeries B}
    (hu : PowerSeries.constantCoeff u = 0) : ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (u ^ k) = 0
  | 0, _, hnk => (Nat.not_lt_zero _ hnk).elim
  | k + 1, n, hnk => by
    rw [pow_succ', PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h0 : ij.1 = 0
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hu, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hu (k := k) (n := ij.2) (by omega), mul_zero]

private theorem coeff_pow_self_of_constantCoeff_zero {B : Type*} [Ring B] {f : PowerSeries B}
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ n : ℕ, PowerSeries.coeff n (f ^ n) = PowerSeries.coeff 1 f ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (n, 1)]
    · rw [coeff_pow_self_of_constantCoeff_zero hf n, pow_succ]
    · rintro ⟨a, _ | b⟩ hmem hne
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hf]
      · rw [Finset.mem_antidiagonal] at hmem
        by_cases ha : a < n
        · rw [coeff_pow_eq_zero_of_lt hf ha, zero_mul]
        · exact (hne (Prod.ext (by omega) (by omega))).elim
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim

/-! ### 1. `\App{INTCD}`: Quantization vs. Interaction Picture -/

section InteractionPictureCD

/-- Antisymmetric Moyal tensor `W_Moyal = ![![0, α], ![-α, 0]]` on `Fin 2` over `R`. -/
def moyalTensorOver (R : Type*) [CommRing R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, α], ![-α, 0]]
/-- Normal-ordered Wick tensor `W_Wick = ![![0, 1], ![0, 0]]` on `Fin 2` over `R`. -/
def wickTensorOver (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![0, 0]]
theorem moyalTensorOver_def (R : Type*) [CommRing R] (α : R) :
    moyalTensorOver R α = Matrix.of ![![0, α], ![-α, 0]] := by rfl
theorem wickTensorOver_def (R : Type*) [CommRing R] :
    wickTensorOver R = Matrix.of ![![0, 1], ![0, 0]] := by rfl

open scoped Matrix in
/-- Antisymmetry `(moyalTensorOver R α)ᵀ = -moyalTensorOver R α`. -/
theorem moyalTensorOver_transpose {R : Type*} [CommRing R] (α : R) :
    (moyalTensorOver R α)ᵀ = -moyalTensorOver R α := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [moyalTensorOver]

/-- Coefficientwise `constLinear` lifting `PowerSeries P →ₗ[R] PowerSeries (FormalStarSeries c)`. -/
noncomputable def liftConstLinear {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] :
    PowerSeries P →ₗ[R] PowerSeries (FormalStarSeries c) where
  toFun p := PowerSeries.mk fun n ↦ FormalStarSeries.constLinear c (PowerSeries.coeff n p)
  map_add' _ _ := PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_mk]
  map_smul' _ _ := PowerSeries.ext fun n ↦ by simp [PowerSeries.coeff_mk]

@[simp, grind =] theorem coeff_liftConstLinear {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] (p : PowerSeries P)
    (n : ℕ) : PowerSeries.coeff n (liftConstLinear c p) =
      FormalStarSeries.constLinear c (PowerSeries.coeff n p) := by
  change PowerSeries.coeff n (PowerSeries.mk fun n ↦ FormalStarSeries.constLinear c
    (PowerSeries.coeff n p)) = _; rw [PowerSeries.coeff_mk]

private theorem liftConstLinear_C {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] (a : P) :
    liftConstLinear c (PowerSeries.C a) = PowerSeries.C (FormalStarSeries.constLinear c a) := by
  refine PowerSeries.ext fun n ↦ ?_; rcases n with _ | n <;> simp [PowerSeries.coeff_C]

/-- `\eqref{intlimit.app}`: `ħ → 0` classical limit of quantum interaction picture. -/
theorem app_intcd_classical_limit {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] (κ : R)
    (H₀star : PowerSeries (FormalStarSeries c)) (hH₀ : PowerSeries.constantCoeff H₀star = 0)
    (ψ : PowerSeries (FormalStarSeries c)) :
    PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P)
      (fuzzyFlow c κ H₀star hH₀ ψ) =
      classicalFlow (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ)
        (eikonalCl c H₀star) (constantCoeff_eikonalCl c hH₀)
        (PowerSeries.map (FormalStarSeries.evalZero c : FormalStarSeries c →+* P) ψ) := by
  have hcl : ∀ g (hg : PowerSeries.constantCoeff g = 0) g' (hg' : PowerSeries.constantCoeff g' = 0),
      g = g' → classicalFlow (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ) g hg =
      classicalFlow (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ) g' hg' :=
    fun _ _ _ _ h ↦ by cases h; rfl
  rw [map_evalZero_fuzzyFlow c κ H₀star hH₀ ψ,
    hcl _ _ (eikonalCl c H₀star) (constantCoeff_eikonalCl c hH₀) (eikonalCl_def c H₀star).symm]

/-- Exact-ordering criterion for `deformedHamVecField c κ (constLinear c H₀)`. -/
theorem deformedHamVecField_constLinear_eq_coeffwise {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]
    (κ : R) (H₀ : P) (hcomm : ∀ (m : ℕ) (b : P), m ≠ 1 → c m H₀ b = c m b H₀)
    (f : FormalStarSeries c) (n : ℕ) :
    ((deformedHamVecField c κ (FormalStarSeries.constLinear c H₀) :
        Module.End R (FormalStarSeries c)) f).coeff n =
      hamVecField (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ) H₀ (f.coeff n) := by
  have hm : FormalStarSeries.formalParam c * (deformedHamVecField c κ
        (FormalStarSeries.constLinear c H₀) : Module.End R (FormalStarSeries c)) f =
      FormalStarSeries.formalParam c * ⟨PowerSeries.mk fun m ↦
        κ • FormalStarSeries.starPoissonBracket c H₀ (f.coeff m)⟩ := by
    rw [deformedHamVecField_apply c κ, FormalStarSeries.formalParam_mul_deformedPoissonBracket]
    refine FormalStarSeries.ext_coeff fun m ↦ ?_
    rw [FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_mul,
      FormalStarSeries.coeff_mul]
    have hL : (∑ i ∈ Finset.antidiagonal m, ∑ j ∈ Finset.antidiagonal i.2,
          c i.1 ((FormalStarSeries.constLinear c H₀).coeff j.1) (f.coeff j.2)) =
        ∑ i ∈ Finset.antidiagonal m, c i.1 H₀ (f.coeff i.2) := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single (0, i.2)]
      · simp [FormalStarSeries.coeff_zero_constLinear]
      · rintro ⟨_ | a, b⟩ hj hne
        · rw [Finset.mem_antidiagonal, zero_add] at hj; exact (hne (Prod.ext rfl hj)).elim
        · simp [FormalStarSeries.coeff_succ_constLinear]
      · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (zero_add i.2))).elim
    have hR : (∑ i ∈ Finset.antidiagonal m, ∑ j ∈ Finset.antidiagonal i.2,
          c i.1 (f.coeff j.1) ((FormalStarSeries.constLinear c H₀).coeff j.2)) =
        ∑ i ∈ Finset.antidiagonal m, c i.1 (f.coeff i.2) H₀ := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single (i.2, 0)]
      · simp [FormalStarSeries.coeff_zero_constLinear]
      · rintro ⟨a, _ | b⟩ hj hne
        · rw [Finset.mem_antidiagonal, add_zero] at hj; exact (hne (Prod.ext hj rfl)).elim
        · simp [FormalStarSeries.coeff_succ_constLinear]
      · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (add_zero i.2))).elim
    rw [hL, hR, ← Finset.sum_sub_distrib]
    rcases m with _ | m
    · simp [hcomm 0 (f.coeff 0) (by decide)]
    · rw [Finset.sum_eq_single (1, m), FormalStarSeries.coeff_succ_formalParam_mul]
      · simp [FormalStarSeries.coeff_mk m]
      · rintro ⟨d1, d2⟩ hd hne; rw [Finset.mem_antidiagonal] at hd
        rw [hcomm d1 (f.coeff d2) (fun h1 ↦ hne (Prod.ext h1 (by omega))), sub_self]
      · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (by omega))).elim
  simpa [hamVecField_apply, FormalStarSeries.coeff_mk] using
    congrArg (fun x : FormalStarSeries c ↦ x.coeff n)
      (FormalStarSeries.formalParam_mul_injective hm)

/-- Exact-ordering condition makes `fuzzyFlow` agree with `liftConstLinear` of `classicalFlow`. -/
theorem fuzzyFlow_liftConstLinear_eq_of_comm {R P : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]
    (κ : R) (H₀ : PowerSeries P) (hH₀ : PowerSeries.constantCoeff H₀ = 0)
    (hcomm : ∀ k (m : ℕ) (b : P), m ≠ 1 →
      c m (PowerSeries.coeff k H₀) b = c m b (PowerSeries.coeff k H₀))
    (p : PowerSeries P) :
    fuzzyFlow c κ (liftConstLinear c H₀)
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_liftConstLinear,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hH₀, map_zero]) (liftConstLinear c p) =
      liftConstLinear c (classicalFlow
        (isPoissonBracket_smul (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ)
        H₀ hH₀ p) := by
  let hB := isPoissonBracket_smul (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ
  let coeffHom (k : ℕ) : FormalStarSeries c →+ P :=
    AddMonoidHom.mk' (fun f : FormalStarSeries c ↦ f.coeff k) (FormalStarSeries.coeff_add k)
  have hd_step : ∀ ψ : PowerSeries P,
    (seriesDeriv (deformedHamDerivSeq c κ (liftConstLinear c H₀)) :
        Module.End R (PowerSeries (FormalStarSeries c))) (liftConstLinear c ψ) =
      liftConstLinear c ((seriesDeriv (hamDerivSeq hB H₀) : Module.End R (PowerSeries P)) ψ) := by
    intro ψ; refine PowerSeries.ext fun n ↦ FormalStarSeries.ext_coeff fun k ↦ ?_
    rw [coeff_seriesDeriv, coeff_liftConstLinear, coeff_seriesDeriv,
      FormalStarSeries.coeff_constLinear]
    change coeffHom k (∑ ij ∈ Finset.antidiagonal n, _) = _
    rw [map_sum (coeffHom k)]; dsimp only [coeffHom, AddMonoidHom.mk'_apply]
    split_ifs with hk0
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [deformedHamDerivSeq_apply, coeff_liftConstLinear, coeff_liftConstLinear,
        hamDerivSeq_apply]
      change ((deformedHamVecField c κ (FormalStarSeries.constLinear c (PowerSeries.coeff ij.1 H₀))
        : Module.End R (FormalStarSeries c)) _).coeff k = _
      rw [deformedHamVecField_constLinear_eq_coeffwise c κ _ (hcomm ij.1), hk0,
        FormalStarSeries.coeff_constLinear, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        hamVecField_apply]
    · exact Finset.sum_eq_zero fun ij _ ↦ by
        rw [deformedHamDerivSeq_apply, coeff_liftConstLinear, coeff_liftConstLinear]
        change ((deformedHamVecField c κ
            (FormalStarSeries.constLinear c (PowerSeries.coeff ij.1 H₀))
            : Module.End R (FormalStarSeries c)) _).coeff k = 0
        rw [deformedHamVecField_constLinear_eq_coeffwise c κ _ (hcomm ij.1),
          FormalStarSeries.coeff_constLinear, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, map_zero]
  have hpow : ∀ (j : ℕ) (ψ : PowerSeries P),
      ((seriesDeriv (deformedHamDerivSeq c κ (liftConstLinear c H₀)) :
          Module.End R (PowerSeries (FormalStarSeries c))) ^ j) (liftConstLinear c ψ) =
        liftConstLinear c (((seriesDeriv (hamDerivSeq hB H₀) : Module.End R (PowerSeries P)) ^ j) ψ)
          := fun j ψ ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hd_step, pow_succ', mul_apply_eq_comp]
  refine PowerSeries.ext fun n ↦ FormalStarSeries.ext_coeff fun k ↦ ?_
  rw [coeff_fuzzyFlow, coeff_liftConstLinear, coeff_classicalFlow,
    FormalStarSeries.coeff_constLinear]
  change coeffHom k (∑ j ∈ Finset.range (n + 1), _) = _
  rw [map_sum (coeffHom k)]; dsimp only [coeffHom, AddMonoidHom.mk'_apply]
  split_ifs with hk0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change FormalStarSeries.coeff k (algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • _) = _
    rw [hpow j p, FormalStarSeries.coeff_smul, coeff_liftConstLinear,
      FormalStarSeries.coeff_constLinear, hk0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · exact Finset.sum_eq_zero fun j _ ↦ by
      change FormalStarSeries.coeff k (algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ • _) = 0
      rw [hpow j p, FormalStarSeries.coeff_smul, coeff_liftConstLinear,
        FormalStarSeries.coeff_constLinear, ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, smul_zero]

private theorem iterDeriv_pderiv_eq_zero_of_totalDegree_lt {R ι : Type*} [CommRing R] :
    ∀ {m : ℕ} (I : Fin m → ι) {p : MvPolynomial ι R}, p.totalDegree < m →
      LinearMap.iterDeriv (MvPolynomial.pderiv (R := R)) I p = 0
  | 0, _, _, hp => (Nat.not_lt_zero _ hp).elim
  | m + 1, I, p, hp => by
    rw [LinearMap.iterDeriv_succ_apply]
    have hswap : ∀ {r : ℕ} (J : Fin r → ι) (a : MvPolynomial ι R),
        MvPolynomial.pderiv (I 0) (LinearMap.iterDeriv (MvPolynomial.pderiv (R := R)) J a) =
          LinearMap.iterDeriv (MvPolynomial.pderiv (R := R)) J (MvPolynomial.pderiv (I 0) a) := by
      intro r J a; induction r with
      | zero => simp
      | succ r ihr => rw [LinearMap.iterDeriv_succ_apply, MvPolynomial.pderiv_comm, ihr,
          LinearMap.iterDeriv_succ_apply]
    rw [hswap]
    rcases Nat.eq_zero_or_pos p.totalDegree with hp0 | _
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0, MvPolynomial.pderiv_C]; exact map_zero _
    · exact iterDeriv_pderiv_eq_zero_of_totalDegree_lt (fun k ↦ I k.succ)
        (by have := MvPolynomial.totalDegree_pderiv_le (I 0) p; omega)

private theorem wick_coeffs_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    LinearMap.multivarExpStarCoeffs (MvPolynomial.pderiv (R := R) (σ := Fin 2)) (wickTensorOver R) =
      LinearMap.expBidiffCoeffs (MvPolynomial.pderiv (R := R) (0 : Fin 2))
        (MvPolynomial.pderiv 1) 1 0 := by
  rw [wickTensorOver_def]
  have hD : ![MvPolynomial.pderiv (R := R) (0 : Fin 2), MvPolynomial.pderiv 1] =
      MvPolynomial.pderiv := by ext i : 1; fin_cases i <;> rfl
  simpa [hD] using LinearMap.multivarExpStarCoeffs_finTwo
    (MvPolynomial.pderiv (R := R) (0 : Fin 2)) (MvPolynomial.pderiv 1)
    (MvPolynomial.pderiv_comm 0 1) 1 0

/-- `\App{INTCD}` commutativity for quadratic `H₀` in Moyal quantization. -/
theorem fuzzyFlow_moyal_quadratic_eq {R : Type*} [CommRing R] [Algebra ℚ R] (α κ : R)
    (H₀ : PowerSeries (MvPolynomial (Fin 2) R)) (hH₀ : PowerSeries.constantCoeff H₀ = 0)
    (hdeg : ∀ k : ℕ, (PowerSeries.coeff k H₀).totalDegree ≤ 2)
    (p : PowerSeries (MvPolynomial (Fin 2) R)) :
    let c := LinearMap.multivarExpStarCoeffs (MvPolynomial.pderiv (R := R) (σ := Fin 2))
      (moyalTensorOver R α)
    fuzzyFlow c κ (liftConstLinear c H₀)
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_liftConstLinear,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hH₀, map_zero]) (liftConstLinear c p) =
      liftConstLinear c (classicalFlow
        (isPoissonBracket_smul (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ)
        H₀ hH₀ p) := by
  intro c; refine fuzzyFlow_liftConstLinear_eq_of_comm c κ H₀ hH₀ (fun k m b hm ↦ ?_) p
  rcases m with _ | _ | _ | m
  · simp [c, mul_comm]
  · exact (hm rfl).elim
  · exact sub_eq_zero.mp (LinearMap.multivarExpStarCoeffs_skew_even _ (moyalTensorOver_transpose α)
      1 (PowerSeries.coeff k H₀) b)
  · have hm3 : (PowerSeries.coeff k H₀).totalDegree < m + 3 := by have := hdeg k; omega
    simp only [c, LinearMap.multivarExpStarCoeffs_apply_apply]
    rw [smul_eq_zero_of_right _ (Fintype.sum_eq_zero _ fun I ↦ Fintype.sum_eq_zero _ fun J ↦ by
      rw [iterDeriv_pderiv_eq_zero_of_totalDegree_lt I hm3, zero_mul, smul_zero]),
      smul_eq_zero_of_right _ (Fintype.sum_eq_zero _ fun I ↦ Fintype.sum_eq_zero _ fun J ↦ by
      rw [iterDeriv_pderiv_eq_zero_of_totalDegree_lt J hm3, mul_zero, smul_zero])]

/-- `\App{INTCD}` commutativity for harmonic `H₀ = ω • (X 0 * X 1)` in Wick quantization. -/
theorem fuzzyFlow_wick_harmonic_eq {R : Type*} [CommRing R] [Algebra ℚ R] (ω κ : R)
    (p : PowerSeries (MvPolynomial (Fin 2) R)) :
    let c := LinearMap.multivarExpStarCoeffs (MvPolynomial.pderiv (R := R) (σ := Fin 2))
      (wickTensorOver R)
    let H₀ : PowerSeries (MvPolynomial (Fin 2) R) :=
      PowerSeries.X * PowerSeries.C (ω • (MvPolynomial.X 0 * MvPolynomial.X 1))
    fuzzyFlow c κ (liftConstLinear c H₀)
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_liftConstLinear,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [H₀]) (liftConstLinear c p) =
      liftConstLinear c (classicalFlow
        (isPoissonBracket_smul (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) κ)
        H₀ (by simp [H₀]) p) := by
  intro c H₀
  refine fuzzyFlow_liftConstLinear_eq_of_comm c κ H₀ (by simp [H₀]) (fun k m b hm ↦ ?_) p
  rcases m with _ | _ | m
  · simp [c, mul_comm]
  · exact (hm rfl).elim
  · rw [show c = LinearMap.expBidiffCoeffs (MvPolynomial.pderiv (R := R) (0 : Fin 2))
      (MvPolynomial.pderiv 1) 1 0 from wick_coeffs_eq R]
    rcases k with _ | _ | k
    · simp [H₀]
    · simp only [H₀, PowerSeries.coeff_mul_C, PowerSeries.coeff_X, ↓reduceIte, one_mul,
        LinearMap.expBidiffCoeffs_apply_apply]
      have h02 : (MvPolynomial.pderiv (R := R) (0 : Fin 2))^[m + 2]
          (ω • (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; simp [Function.iterate_fixed]
      have h12 : (MvPolynomial.pderiv (R := R) (1 : Fin 2))^[m + 2]
          (ω • (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; simp [Function.iterate_fixed]
      rw [Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ by
        rw [Finset.mem_antidiagonal] at hij; rcases j with _ | j
        · dsimp only; rw [show i = m + 2 by omega]
          simp only [Function.iterate_zero_apply]; rw [h02, zero_mul, smul_zero]
        · simp [zero_pow (Nat.succ_ne_zero j)],
        Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ by
        rw [Finset.mem_antidiagonal] at hij; rcases j with _ | j
        · dsimp only; rw [show i = m + 2 by omega]
          simp only [Function.iterate_zero_apply]; rw [h12, mul_zero, smul_zero]
        · simp [zero_pow (Nat.succ_ne_zero j)]]
    · simp [H₀, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]

/-- Non-commutativity counterexample `\eqref{intx}` in `\App{INTCD}`: `X 0 ^ 4` vs `X 1 ^ 3`. -/
theorem fuzzyFlow_moyal_quartic_ne_classical :
    let c := LinearMap.multivarExpStarCoeffs (MvPolynomial.pderiv (R := ℂ) (σ := Fin 2))
      (moyalTensorOver ℂ (Complex.I / 2))
    let H₀ : PowerSeries (MvPolynomial (Fin 2) ℂ) :=
      PowerSeries.X * PowerSeries.C (MvPolynomial.X 0 ^ 4)
    let f : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 3
    ((deformedHamVecField c (-Complex.I) (FormalStarSeries.constLinear c (MvPolynomial.X 0 ^ 4)) :
        Module.End ℂ (FormalStarSeries c)) (FormalStarSeries.constLinear c f)).coeff 2 =
      -6 * MvPolynomial.X 0 ∧
    fuzzyFlow c (-Complex.I) (liftConstLinear c H₀)
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_liftConstLinear,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [H₀])
            (liftConstLinear c (PowerSeries.C f)) ≠
      liftConstLinear c (classicalFlow (isPoissonBracket_smul
        (FormalStarSeries.isPoissonBracket_starPoissonBracket (c := c)) (-Complex.I))
        H₀ (by simp [H₀]) (PowerSeries.C f)) := by
  intro c H₀ f
  have hc_eq : c = LinearMap.expBidiffCoeffs (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2))
      (MvPolynomial.pderiv 1) (Complex.I / 2) (-Complex.I / 2) := by
    dsimp only [c]; rw [moyalTensorOver_def]
    have hD : ![MvPolynomial.pderiv (R := ℂ) (0 : Fin 2), MvPolynomial.pderiv 1] =
        MvPolynomial.pderiv := by ext i : 1; fin_cases i <;> rfl
    simpa [hD, neg_div] using LinearMap.multivarExpStarCoeffs_finTwo
      (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2)) (MvPolynomial.pderiv 1)
      (MvPolynomial.pderiv_comm 0 1) (Complex.I / 2) (-Complex.I / 2)
  have hdp : ∀ (i : Fin 2) (n : ℕ), MvPolynomial.pderiv (R := ℂ) i (MvPolynomial.X i ^ n) =
      MvPolynomial.C (n : ℂ) * MvPolynomial.X i ^ (n - 1) := fun i n ↦ by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, ← MvPolynomial.C_eq_natCast]
  have hdx3 : (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2))^[3] (MvPolynomial.X 0 ^ 4) =
      24 * MvPolynomial.X 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    simp only [hdp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    rw [show (4 - 1 : ℕ) = 3 by rfl, show (3 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl,
      pow_one]
    simp only [Nat.cast_ofNat, ← MvPolynomial.C_mul, ← mul_assoc]
    norm_num
    exact map_ofNat (MvPolynomial.C (R := ℂ) (σ := Fin 2)) 24
  have hdy3 : (MvPolynomial.pderiv (R := ℂ) (1 : Fin 2))^[3] f = 6 := by
    dsimp only [f]; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [hdp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    rw [show (3 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl, show (1 - 1 : ℕ) = 0 by rfl,
      pow_zero, mul_one]
    simp only [Nat.cast_ofNat, ← MvPolynomial.C_mul]; norm_num
    exact map_ofNat (MvPolynomial.C (R := ℂ) (σ := Fin 2)) 6
  have hd0y : ∀ k, (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2))^[k + 1] f = 0 := fun k ↦ by
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne
      (by decide), mul_zero, Function.iterate_fixed (map_zero _) k]
  have hd1x : ∀ k, (MvPolynomial.pderiv (R := ℂ) (1 : Fin 2))^[k + 1] (MvPolynomial.X 0 ^ 4) = 0 :=
    fun k ↦ by rw [Function.iterate_succ_apply, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by decide), mul_zero, Function.iterate_fixed (map_zero _) k]
  have hcoeff2 : ((deformedHamVecField c (-Complex.I) (FormalStarSeries.constLinear c
        (MvPolynomial.X 0 ^ 4)) : Module.End ℂ (FormalStarSeries c))
      (FormalStarSeries.constLinear c f)).coeff 2 = -6 * MvPolynomial.X 0 := by
    have hm := congrArg (fun x : FormalStarSeries c ↦ x.coeff 3)
      (FormalStarSeries.formalParam_mul_deformedPoissonBracket (c := c) (-Complex.I)
        (FormalStarSeries.constLinear c (MvPolynomial.X 0 ^ 4)) (FormalStarSeries.constLinear c f))
    rw [FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_smul,
      FormalStarSeries.coeff_sub] at hm
    have hmul : ∀ a b : MvPolynomial (Fin 2) ℂ,
        (FormalStarSeries.constLinear c a * FormalStarSeries.constLinear c b).coeff 3 =
          c 3 a b := by
      intro a b; rw [FormalStarSeries.coeff_mul, Finset.sum_eq_single (3, 0)]
      · simp [FormalStarSeries.coeff_zero_constLinear]
      · rintro ⟨_, _⟩ hi hne; rw [Finset.mem_antidiagonal] at hi
        exact Finset.sum_eq_zero fun ⟨j1, j2⟩ hj ↦ by
          rw [Finset.mem_antidiagonal] at hj; rcases j1 with _ | j1 <;> rcases j2 with _ | j2
          · exact (hne (Prod.ext (by omega) (by omega))).elim
          all_goals simp [FormalStarSeries.coeff_succ_constLinear]
      · exact fun hn ↦ (hn (Finset.mem_antidiagonal.mpr (add_zero 3))).elim
    have hiter0 : ∀ (i : Fin 2) (k : ℕ), (MvPolynomial.pderiv (R := ℂ) i)^[k] 0 = 0 := fun i k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    have hcomm : Function.Commute (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2))
        (MvPolynomial.pderiv (R := ℂ) (1 : Fin 2)) :=
      fun g ↦ MvPolynomial.pderiv_comm (R := ℂ) (0 : Fin 2) (1 : Fin 2) g
    have hd01f : ∀ k m, (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2))^[k + 1]
        ((MvPolynomial.pderiv (R := ℂ) (1 : Fin 2))^[m] f) = 0 := fun k m ↦ by
      rw [(hcomm.iterate_left (k + 1)).iterate_right m f, hd0y k, hiter0]
    rw [deformedHamVecField_apply c, hm, hmul, hmul, hc_eq, LinearMap.expBidiffCoeffs_apply_apply,
      LinearMap.expBidiffCoeffs_apply_apply,
      show Finset.antidiagonal 3 = {(3, 0), (2, 1), (1, 2), (0, 3)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hd01f, hd0y, hd1x, hdx3, hdy3, hiter0, Function.iterate_zero_apply, mul_zero,
      zero_mul, smul_zero, add_zero, zero_add, mul_one, Nat.factorial, Nat.cast_mul, Nat.cast_one,
      pow_zero]
    have hscal : (-Complex.I) • (((algebraMap ℚ ℂ (↑(Nat.succ 2) * ↑(Nat.succ 1))⁻¹ *
        (Complex.I / 2) ^ 3) •
          (24 * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) * 6) -
        ((algebraMap ℚ ℂ (1 * (↑(Nat.succ 2) * ↑(Nat.succ 1)))⁻¹ *
          (-Complex.I / 2) ^ 3) •
          (6 * (24 * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)))))) =
      (-6 : ℂ) • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
      have hc : (-Complex.I) * ((algebraMap ℚ ℂ (↑(Nat.succ 2) * ↑(Nat.succ 1))⁻¹ *
          (Complex.I / 2) ^ 3) * (24 * 6) -
          (algebraMap ℚ ℂ (1 * (↑(Nat.succ 2) * ↑(Nat.succ 1)))⁻¹ *
          (-Complex.I / 2) ^ 3) * (6 * 24)) = (-6 : ℂ) := by
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        have hnegI3 : (-Complex.I) ^ 3 = Complex.I := by rw [neg_pow, hI3]; ring
        norm_num [div_pow, hI3, hnegI3]
        linear_combination -6 * Complex.I_sq
      calc _ = ((-Complex.I) * ((algebraMap ℚ ℂ (↑(Nat.succ 2) * ↑(Nat.succ 1))⁻¹ *
              (Complex.I / 2) ^ 3) * (24 * 6) -
              (algebraMap ℚ ℂ (1 * (↑(Nat.succ 2) * ↑(Nat.succ 1)))⁻¹ *
              (-Complex.I / 2) ^ 3) * (6 * 24))) •
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
            simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_mul, map_neg,
              map_ofNat]
            ring
        _ = (-6 : ℂ) • (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by rw [hc]
    rw [hscal, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_ofNat]
  refine ⟨hcoeff2, fun heq ↦ ?_⟩
  have h1 := congrArg (fun ψ ↦ (PowerSeries.coeff 1 ψ).coeff 2) heq
  rw [liftConstLinear_C, fuzzyFlow_def, coeff_one_expSeriesDeriv_C, deformedHamDerivSeq_apply,
    coeff_liftConstLinear, show PowerSeries.coeff 1 H₀ = MvPolynomial.X 0 ^ 4 by simp [H₀],
    hcoeff2, coeff_liftConstLinear, FormalStarSeries.coeff_constLinear] at h1
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h1
  have hc := congrArg (MvPolynomial.eval ![1, 0]) h1
  simp at hc

end InteractionPictureCD

/-! ### 2. `\App{BFT}`: `log^⋆` vs. Pointwise `log` -/

section BackgroundLog

/-- Formal logarithm `log(1 + u) = ∑_{k ≥ 1} (-1)^{k+1} u^k / k` in `PowerSeries A`. -/
noncomputable def formalLogOneAdd {A : Type*} [Ring A] [Algebra ℚ A] (u : PowerSeries A) :
    PowerSeries A :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Icc 1 n,
    algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) / k) * PowerSeries.coeff n (u ^ k)
/-- Formal logarithm `log(f) = log(1 + (f - 1))` in `PowerSeries A`. -/
noncomputable def formalLog {A : Type*} [Ring A] [Algebra ℚ A] (f : PowerSeries A) :
    PowerSeries A := formalLogOneAdd (f - 1)
theorem formalLog_def {A : Type*} [Ring A] [Algebra ℚ A] (f : PowerSeries A) :
    formalLog f = formalLogOneAdd (f - 1) := by rfl

@[simp, grind =] theorem coeff_formalLog {A : Type*} [Ring A] [Algebra ℚ A]
    (f : PowerSeries A) (n : ℕ) : PowerSeries.coeff n (formalLog f) = ∑ k ∈ Finset.Icc 1 n,
      algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) / k) * PowerSeries.coeff n ((f - 1) ^ k) := by
  dsimp only [formalLog, formalLogOneAdd]; rw [PowerSeries.coeff_mk]

@[grind =] theorem coeff_two_formalLog {A : Type*} [Ring A] [Algebra ℚ A] (f : PowerSeries A)
    (hf : PowerSeries.constantCoeff f = 1) : PowerSeries.coeff 2 (formalLog f) =
      PowerSeries.coeff 2 f - algebraMap ℚ A (2 : ℚ)⁻¹ * PowerSeries.coeff 1 f ^ 2 := by
  rw [coeff_formalLog, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    pow_one, pow_two (f - 1), PowerSeries.coeff_mul,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show PowerSeries.coeff 0 (f - 1) = 0 by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, hf, sub_self],
    show PowerSeries.coeff 1 (f - 1) = PowerSeries.coeff 1 f by simp,
    show PowerSeries.coeff 2 (f - 1) = PowerSeries.coeff 2 f by simp]
  simp only [zero_mul, mul_zero, add_zero, zero_add,
    show (-1 : ℚ) ^ (1 + 1) / (1 : ℕ) = 1 by norm_num,
    show (-1 : ℚ) ^ (2 + 1) / (2 : ℕ) = -(2 : ℚ)⁻¹ by norm_num, map_one, one_mul, map_neg,
    neg_mul, sub_eq_add_neg, pow_two]

/-- Third-order inverse identity `formalLog (formalExp y) = y` (`\eqref{explog.a}`). -/
theorem coeff_le_three_formalLog_formalExp {A : Type*} [Ring A] [Algebra ℚ A] (y : PowerSeries A)
    (hy : PowerSeries.constantCoeff y = 0) {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (formalLog (PowerSeries.formalExp y)) = PowerSeries.coeff k y := by
  let u := PowerSeries.formalExp y - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have h1c : PowerSeries.coeff 1 (1 : PowerSeries A) = 0 := by simp
  have h2c : PowerSeries.coeff 2 (1 : PowerSeries A) = 0 := by simp
  have h3c : PowerSeries.coeff 3 (1 : PowerSeries A) = 0 := by simp
  have he1 : PowerSeries.coeff 1 u = PowerSeries.coeff 1 y := by
    rw [map_sub, h1c, sub_zero, PowerSeries.coeff_formalExp, show Finset.range 2 = {0, 1} by decide,
      Finset.sum_pair (by decide)]; simp
  have he2 : PowerSeries.coeff 2 u = PowerSeries.coeff 2 y +
      (2 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 2 := by
    rw [map_sub, h2c, sub_zero, PowerSeries.coeff_formalExp,
      show Finset.range 3 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), pow_zero, pow_one, h2c, mul_zero, zero_add,
      Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
      coeff_pow_self_of_constantCoeff_zero hy 2, show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat,
      ← Algebra.smul_def, add_comm]
  have he3 : PowerSeries.coeff 3 u = PowerSeries.coeff 3 y +
      (2 : ℚ)⁻¹ • (PowerSeries.coeff 1 y * PowerSeries.coeff 2 y +
        PowerSeries.coeff 2 y * PowerSeries.coeff 1 y) +
      (6 : ℚ)⁻¹ • (PowerSeries.coeff 1 y ^ 3) := by
    rw [map_sub, h3c, sub_zero, PowerSeries.coeff_formalExp,
      show Finset.range 4 = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), pow_zero, pow_one, h3c,
      mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
      coeff_pow_self_of_constantCoeff_zero hy 3, pow_two y, PowerSeries.coeff_mul,
      show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, hy, zero_mul, mul_zero, zero_add, add_zero,
      show Nat.factorial 2 = 2 by rfl, show Nat.factorial 3 = 6 by rfl, Nat.cast_ofNat,
      ← Algebra.smul_def, add_assoc]
  rcases k with _ | _ | _ | _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hy]
  · simp [Finset.Icc_self, show PowerSeries.coeff 1 (PowerSeries.formalExp y - 1) =
      PowerSeries.coeff 1 y from he1]
  · rw [coeff_two_formalLog _ (by simp), ← Algebra.smul_def,
      show PowerSeries.coeff 2 (PowerSeries.formalExp y) = PowerSeries.coeff 2 u by simp [u],
      show PowerSeries.coeff 1 (PowerSeries.formalExp y) = PowerSeries.coeff 1 u by simp [u],
      he2, he1, add_sub_cancel_right]
  · rw [coeff_formalLog, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), pow_one, show PowerSeries.formalExp y - 1 = u from rfl,
      coeff_pow_self_of_constantCoeff_zero hu0 3, pow_two u, PowerSeries.coeff_mul,
      show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, hu0, zero_mul, mul_zero, zero_add, add_zero,
      he1, he2, he3, show (-1 : ℚ) ^ (1 + 1) / (1 : ℕ) = 1 by norm_num,
      show (-1 : ℚ) ^ (2 + 1) / (2 : ℕ) = -(2 : ℚ)⁻¹ by norm_num,
      show (-1 : ℚ) ^ (3 + 1) / (3 : ℕ) = (3 : ℚ)⁻¹ by norm_num, map_one, one_mul, map_neg,
      neg_mul, ← Algebra.smul_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      ← pow_succ', ← pow_succ, show (2 + 1 : ℕ) = 3 by rfl, smul_neg, smul_zero, add_zero,
      zero_add, smul_smul]
    have hkill : (6 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 3 +
        -(((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) • PowerSeries.coeff 1 y ^ 3) +
        (3 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 3 = 0 := by
      rw [← neg_smul, ← add_smul, ← add_smul]; norm_num
    rw [show PowerSeries.coeff 3 y +
        ((2 : ℚ)⁻¹ • (PowerSeries.coeff 1 y * PowerSeries.coeff 2 y) +
          (2 : ℚ)⁻¹ • (PowerSeries.coeff 2 y * PowerSeries.coeff 1 y)) +
        (6 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 3 +
        (-((2 : ℚ)⁻¹ • (PowerSeries.coeff 1 y * PowerSeries.coeff 2 y)) +
          -(((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) • PowerSeries.coeff 1 y ^ 3) +
          (-((2 : ℚ)⁻¹ • (PowerSeries.coeff 2 y * PowerSeries.coeff 1 y)) +
            -(((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) • PowerSeries.coeff 1 y ^ 3)) +
          (3 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 3) =
      PowerSeries.coeff 3 y + ((6 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 3 +
        -(((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) • PowerSeries.coeff 1 y ^ 3) +
        (3 : ℚ)⁻¹ • PowerSeries.coeff 1 y ^ 3) by
      simp only [add_smul]; abel, hkill, add_zero]
  · omega

/-- Star-logarithm identity `\eqref{explog.a}` through order 3: `iħ log^⋆ Q⁻¹(Ŝ) = χ^⋆`. -/
theorem coeff_le_three_explog_star_eq {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)] {κ : R}
    (hκ : IsUnit κ) (χstar : PowerSeries (FormalStarSeries c))
    (hχ : PowerSeries.constantCoeff χstar = 0) {k : ℕ} (hk : k ≤ 3) :
    PowerSeries.coeff k (PowerSeries.C (kmocScaleInv c hκ) *
        formalLog (scatteringStarExp c κ χstar)) =
      PowerSeries.coeff k (PowerSeries.map (ofRegular (c := c) :
        FormalStarSeries c →+* FormalLaurentStar c) χstar) := by
  rw [PowerSeries.coeff_C_mul, scatteringStarExp_def,
    coeff_le_three_formalLog_formalExp _ (constantCoeff_scaledEikonal_of_eq_zero κ hχ) hk,
    ← PowerSeries.coeff_C_mul, scaledEikonal_def, ← kmocScale_def, ← mul_assoc, ← map_mul,
    kmocScale_inv_mul c hκ, map_one, one_mul]

/-- Pointwise symbol map `FormalStarSeries c →ₗ[R] FormalStarSeries (classicalStarCoeffs R P)`. -/
noncomputable def toPointwiseStar {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) :
    FormalStarSeries c →ₗ[R] FormalStarSeries (LinearMap.classicalStarCoeffs R P) where
  toFun f := ⟨f.toPowerSeries⟩
  map_add' _ _ := FormalStarSeries.ext_coeff fun n ↦ by simp
  map_smul' _ _ := FormalStarSeries.ext_coeff fun n ↦ by simp

@[simp, grind =] theorem toPointwiseStar_apply {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) (f : FormalStarSeries c) :
    toPointwiseStar c f = ⟨f.toPowerSeries⟩ := by rfl

/-- Pointwise symbol series of `exp^⋆((κ/ħ) χ^⋆)` in `PowerSeries (FormalLaurentStar c₀)`. -/
noncomputable def pointwiseSymbolExp {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P]
    [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]
    (κ : R) (χstar : PowerSeries (FormalStarSeries c)) :
    PowerSeries (FormalLaurentStar (LinearMap.classicalStarCoeffs R P)) :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ •
    (kmocScale (LinearMap.classicalStarCoeffs R P) κ ^ k *
      ofRegular (toPointwiseStar c (PowerSeries.coeff n (χstar ^ k))))

@[simp, grind =] theorem coeff_pointwiseSymbolExp {R P : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing P] [Algebra R P] (c : ℕ → P →ₗ[R] P →ₗ[R] P) [Fact (LinearMap.IsStarProductCoeffs c)]
    (κ : R) (χstar : PowerSeries (FormalStarSeries c)) (n : ℕ) :
    PowerSeries.coeff n (pointwiseSymbolExp c κ χstar) = ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ •
        (kmocScale (LinearMap.classicalStarCoeffs R P) κ ^ k *
          ofRegular (toPointwiseStar c (PowerSeries.coeff n (χstar ^ k)))) := by
  dsimp only [pointwiseSymbolExp]; rw [PowerSeries.coeff_mk]

/-- Non-commutativity of `log` and pointwise expectation (`\App{BFT}`, `\eqref{explog.a}`). -/
theorem explog_wick_discrepancy :
    let c := LinearMap.multivarExpStarCoeffs (MvPolynomial.pderiv (R := ℂ) (σ := Fin 2))
      (wickTensorOver ℂ)
    let c₀ := LinearMap.classicalStarCoeffs ℂ (MvPolynomial (Fin 2) ℂ)
    let χ₁ : FormalStarSeries c :=
      FormalStarSeries.constLinear c (MvPolynomial.X 0 * MvPolynomial.X 1)
    let χstar : PowerSeries (FormalStarSeries c) := PowerSeries.X * PowerSeries.C χ₁
    let hκ : IsUnit (-Complex.I) := isUnit_iff_ne_zero.mpr (by simp)
    PowerSeries.C (kmocScaleInv c₀ hκ) * formalLog (pointwiseSymbolExp c (-Complex.I) χstar) ≠
      PowerSeries.map (ofRegular (c := c₀) : FormalStarSeries c₀ →+* FormalLaurentStar c₀)
        (PowerSeries.mk fun n ↦ toPointwiseStar c (PowerSeries.coeff n χstar)) := by
  intro c c₀ χ₁ χstar hκ heq
  have hχ : PowerSeries.constantCoeff χstar = 0 := by simp [χstar]
  have hχ1 : PowerSeries.coeff 1 χstar = χ₁ := by simp [χstar, PowerSeries.coeff_mul_C]
  have hχ2 : PowerSeries.coeff 2 χstar = 0 := by
    simp [χstar, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]
  have hχ₁_sq : (χ₁ ^ 2).coeff 1 = MvPolynomial.X 1 * MvPolynomial.X 0 := by
    rw [pow_two, FormalStarSeries.coeff_mul, show Finset.antidiagonal 1 = {(1, 0), (0, 1)} by
      decide, Finset.sum_pair (by decide), show Finset.antidiagonal 0 = {(0, 0)} by decide,
      Finset.sum_singleton]
    simp only [χ₁, FormalStarSeries.coeff_constLinear, ↓reduceIte]
    rw [show c = LinearMap.expBidiffCoeffs (MvPolynomial.pderiv (R := ℂ) (0 : Fin 2))
      (MvPolynomial.pderiv 1) 1 0 from wick_coeffs_eq ℂ,
      LinearMap.expBidiffCoeffs_apply_apply, show Finset.antidiagonal 1 = {(1, 0), (0, 1)}
      by decide, Finset.sum_pair (by decide)]
    simp
  have hcS0 : PowerSeries.constantCoeff (pointwiseSymbolExp c (-Complex.I) χstar) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pointwiseSymbolExp, Finset.range_one,
      Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, pow_zero,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_one,
      toPointwiseStar_apply, show (⟨(1 : FormalStarSeries c).toPowerSeries⟩ : FormalStarSeries c₀) =
        1 from FormalStarSeries.ext_coeff fun n ↦ by
        rw [FormalStarSeries.coeff_mk n]; simp [FormalStarSeries.coeff_one], map_one]
  have hS1 : PowerSeries.coeff 1 (pointwiseSymbolExp c (-Complex.I) χstar) =
      FormalLaurentStar.mk (1, (-Complex.I) • toPointwiseStar c χ₁) := by
    rw [coeff_pointwiseSymbolExp, show Finset.range 2 = {0, 1} by decide,
      Finset.sum_pair (by decide), pow_zero χstar, pow_zero, pow_one, pow_one]
    simp only [show PowerSeries.coeff 1 (1 : PowerSeries (FormalStarSeries c)) = 0 by simp,
      map_zero, mul_zero, smul_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
      one_smul, hχ1]
    rw [kmocScale_def, (Algebra.commute_algebraMap_left (-Complex.I) _).eq, mul_assoc,
      ← Algebra.smul_def, ← AlgHom.map_smul_of_tower, ← pow_one (invFormalParam :
        FormalLaurentStar c₀), invFormalParam_pow_mul_ofRegular]
  have hS2 : PowerSeries.coeff 2 (pointwiseSymbolExp c (-Complex.I) χstar) =
      FormalLaurentStar.mk (2, (-(algebraMap ℚ ℂ (2 : ℚ)⁻¹)) • toPointwiseStar c (χ₁ ^ 2)) := by
    rw [coeff_pointwiseSymbolExp, show Finset.range 3 = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), pow_zero χstar, pow_zero,
      pow_one, pow_one]
    simp only [show PowerSeries.coeff 2 (1 : PowerSeries (FormalStarSeries c)) = 0 by simp,
      map_zero, mul_zero, smul_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
      hχ2]
    rw [coeff_pow_self_of_constantCoeff_zero hχ 2, hχ1,
      show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat, kmocScale_def,
      (Algebra.commute_algebraMap_left (-Complex.I) _).mul_pow, ← map_pow, mul_assoc,
      ← Algebra.smul_def, smul_smul,
      show algebraMap ℚ ℂ (2 : ℚ)⁻¹ * (-Complex.I) ^ 2 = -(algebraMap ℚ ℂ (2 : ℚ)⁻¹) by
        rw [neg_sq, Complex.I_sq]; norm_num,
      ← mul_smul_comm, ← AlgHom.map_smul_of_tower, invFormalParam_pow_mul_ofRegular]
  have h2 := congrArg (kmocScale c₀ (-Complex.I) * PowerSeries.coeff 2 ·) heq
  rw [PowerSeries.coeff_map, RingHom.coe_coe, PowerSeries.coeff_mk, hχ2, map_zero, map_zero,
    mul_zero, PowerSeries.coeff_C_mul, ← mul_assoc, kmocScale_mul_inv c₀ hκ, one_mul,
    coeff_two_formalLog _ hcS0, hS1, hS2, show FormalLaurentStar.mk (1,
      (-Complex.I) • toPointwiseStar c χ₁) ^ 2 = FormalLaurentStar.mk (1 + 1,
        -(toPointwiseStar c χ₁ * toPointwiseStar c χ₁)) by
      rw [pow_two, FormalLaurentStar.mk_mul, smul_mul_smul_comm, mul_neg, neg_mul, neg_neg,
        Complex.I_mul_I, neg_one_smul]] at h2
  have hG0 := congrArg (ofRegular (FormalStarSeries.formalParam c₀ ^ 2) * ·) h2
  rw [mul_zero, mul_sub, ← invFormalParam_pow_mul_ofRegular 2,
    ← invFormalParam_pow_mul_ofRegular (1 + 1), ← mul_assoc (ofRegular _),
    show ofRegular (FormalStarSeries.formalParam c₀ ^ 2) * (invFormalParam :
        FormalLaurentStar c₀) ^ 2 = 1 by
      rw [pow_two, pow_two, map_mul, mul_assoc, ← mul_assoc _ invFormalParam,
        ofRegular_formalParam_mul_invFormalParam, one_mul,
          ofRegular_formalParam_mul_invFormalParam],
    one_mul, ← algebraMap_rat_eq_map (R := ℂ) (B := FormalLaurentStar c₀),
    ← Algebra.smul_def (R := ℂ), mul_smul_comm, ← mul_assoc (ofRegular _),
    show ofRegular (FormalStarSeries.formalParam c₀ ^ 2) * (invFormalParam :
        FormalLaurentStar c₀) ^ (1 + 1) = 1 by
      rw [show (1 + 1 : ℕ) = 2 by rfl, pow_two, pow_two, map_mul, mul_assoc,
        ← mul_assoc _ invFormalParam, ofRegular_formalParam_mul_invFormalParam, one_mul,
        ofRegular_formalParam_mul_invFormalParam],
    one_mul, map_neg, smul_neg, sub_neg_eq_add, ← map_smul (ofRegular (c := c₀)),
    ← map_add (ofRegular (c := c₀)), ← map_zero (ofRegular (c := c₀))] at hG0
  have h1 := congrArg (fun g : FormalStarSeries c₀ ↦ g.coeff 1) (ofRegular_injective hG0)
  have hpt : (toPointwiseStar c χ₁ * toPointwiseStar c χ₁ : FormalStarSeries c₀).coeff 1 = 0 := by
    rw [FormalStarSeries.coeff_mul, show Finset.antidiagonal 1 = {(1, 0), (0, 1)} by decide,
      Finset.sum_pair (by decide), show Finset.antidiagonal 0 = {(0, 0)} by decide,
      Finset.sum_singleton]
    simp only [LinearMap.classicalStarCoeffs_succ, LinearMap.zero_apply, zero_add]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rcases j with ⟨j1, j2⟩
      rw [Finset.mem_antidiagonal] at hj
      rcases j1 with _ | j1 <;> rcases j2 with _ | j2
      · omega
      · simp [χ₁]
      · simp [χ₁]
      · omega
  have hz0 : FormalStarSeries.coeff 1 (0 : FormalStarSeries c₀) = 0 := by
    rw [← zero_smul ℂ (0 : FormalStarSeries c₀), FormalStarSeries.coeff_smul, zero_smul]
  have hpt2 : (toPointwiseStar c (χ₁ ^ 2)).coeff 1 = (χ₁ ^ 2).coeff 1 := by
    rw [FormalStarSeries.coeff_def, FormalStarSeries.coeff_def, toPointwiseStar_apply]
  rw [FormalStarSeries.coeff_add, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_smul, hpt,
    smul_zero, add_zero, hpt2, hz0] at h1
  rcases smul_eq_zero.mp h1 with hz | hmv
  · exact neg_ne_zero.mpr (by simp) hz
  · have hc := congrArg (MvPolynomial.eval ![1, 1]) hmv; rw [hχ₁_sq] at hc; simp at hc

end BackgroundLog

end Papers.arxiv_2512_23100
