module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana, Hunduma
   Legesse Geleta, "Bounded Composition Operators on Hilbert Space of Complex-Valued Harmonic
   Functions", arXiv:2503.10162 (v1), https://arxiv.org/abs/2503.10162. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10162.Defs

/-!
# Isometric Composition Operators on $H_h^2(\mathbb{D})$

Formalizes the monomial composition identity and Theorem 3.1 of Gebrehana and Geleta
(`arXiv:2503.10162v1`, `main.tex:199-265`) under standard Lean axioms, including the sharp Möbius
involution characterization ($C_{\phi_a}$ is an isometry iff $a = 0$) and explicit counterexample
at $a = 1/2$.

## Main declarations

* `Papers.arxiv_2503_10162.isometry_compOp_monomial`, `norm_compOp_monomial`: monomial symbols
  $\phi(z) = z^k$ ($k \ge 1$) induce isometric composition operators on $H_h^2(\mathbb{D})$.
* `Papers.arxiv_2503_10162.isometry_compOp_rotation`, `norm_compOp_rotation`: Theorem 3.1 (i),
  rotations $\phi(z) = e^{i\theta} z$ ($\theta \in \mathbb{R}$) induce isometries.
* `Papers.arxiv_2503_10162.isometry_compOp_weightedMonomial_iff`: Theorem 3.1 (ii), weighted
  monomials $\phi(z) = \alpha z^k$ ($k \ge 1$, $|\alpha| \le 1$) induce isometries iff
  $|\alpha| = 1$.
* `Papers.arxiv_2503_10162.mobiusDisk`, `differentiableOn_mobiusDisk`, `mapsTo_mobiusDisk`,
  `isometry_compOp_mobiusDisk_zero`, `isometry_compOp_mobiusDisk_iff`,
  `norm_compOp_mobiusDisk_half_sq`, `not_isometry_compOp_mobiusDisk_half`,
  `not_forall_isometry_compOp_mobiusDisk`: Theorem 3.1 (iii) for Möbius disk involutions
  $\phi_a(z) = (a - z)/(1 - \bar{a} z)$ ($a \in \mathbb{D}$), including the concrete
  counterexample at $a = 1/2$.

## Source correspondence

In `main.tex` (`arXiv:2503.10162v1`):
- Monomial composition (`main.tex:199-212`): `differentiableOn_monomial`, `mapsTo_monomial`,
  `isometry_compOp_monomial`, `norm_compOp_monomial`.
- Theorem 3.1 (i) (`main.tex:217, 224-232`): `isometry_compOp_rotation`, `norm_compOp_rotation`.
- Theorem 3.1 (ii) (`main.tex:218, 233-241`): `norm_compOp_weightedMonomial_sq`,
  `isometry_compOp_weightedMonomial_iff`.
- Theorem 3.1 (iii) (`main.tex:219, 242-264`): `mobiusDisk`, `differentiableOn_mobiusDisk`,
  `mapsTo_mobiusDisk`, `isometry_compOp_mobiusDisk_zero`, `isometry_compOp_mobiusDisk_iff`,
  `norm_compOp_mobiusDisk_half_sq`, `not_isometry_compOp_mobiusDisk_half`,
  `not_forall_isometry_compOp_mobiusDisk`.

## Formalization notes

In Theorem 3.1 (iii) (`main.tex:219, 242-264`), the Möbius involution
$\phi_a(z) = (a - z)/(1 - \bar{a} z)$ ($a \in \mathbb{D}$) induces an isometry on
$H_h^2(\mathbb{D})$ if and only if $a = 0$. For $a = 1/2$ and $f(z) = 1 + z$,
$\|f\|_{H_h^2(\mathbb{D})}^2 = 2$ whereas $\|C_{\phi_{1/2}} f\|_{H_h^2(\mathbb{D})}^2 = 3$
(because $1$ and $\phi_a$ are orthogonal in $H^2(\mathbb{D})$ only when $\phi_a(0) = a = 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10162

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate Real

/-! ### 1. Monomial and Weighted Monomial Composition Operators -/

/-- The weighted monomial $\phi(z) = \alpha z^k$ is complex-differentiable on $\mathbb{D}$. -/
theorem differentiableOn_weightedMonomial (α : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ α * z ^ k) (Metric.ball (0 : ℂ) 1) :=
  ((differentiable_const α).mul (differentiable_id.pow k)).differentiableOn

/-- For $|\alpha| \le 1$ and $k \ge 1$, $\phi(z) = \alpha z^k$ maps $\mathbb{D}$ into itself. -/
theorem mapsTo_weightedMonomial {α : ℂ} (hα : ‖α‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    Set.MapsTo (fun z : ℂ ↦ α * z ^ k) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  have hzk : ‖z‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  calc ‖α * z ^ k‖
      = ‖α‖ * ‖z‖ ^ k := by rw [norm_mul, norm_pow]
    _ ≤ 1 * ‖z‖ ^ k := mul_le_mul_of_nonneg_right hα (pow_nonneg (norm_nonneg z) k)
    _ = ‖z‖ ^ k := one_mul _
    _ < 1 := hzk

/-- The monomial $\phi(z) = z^k$ is complex-differentiable on $\mathbb{D}$. -/
theorem differentiableOn_monomial (k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) (Metric.ball (0 : ℂ) 1) :=
  (differentiable_id.pow k).differentiableOn

/-- For $k \ge 1$, the monomial $\phi(z) = z^k$ maps $\mathbb{D}$ into itself. -/
theorem mapsTo_monomial {k : ℕ} (hk : 1 ≤ k) :
    Set.MapsTo (fun z : ℂ ↦ z ^ k) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by omega)

private def weightedMonomialCoeffs (α : ℂ) (k : ℕ) (x : TauCeti.HardySpace) (m : ℕ) : ℂ :=
  if k ∣ m then TauCeti.hardyBasis.repr x (m / k) * α ^ (m / k) else 0

private lemma weightedMonomialCoeffs_mul_right (α : ℂ) {k : ℕ} (hk : 1 ≤ k)
    (x : TauCeti.HardySpace) (n : ℕ) :
    weightedMonomialCoeffs α k x (n * k) = TauCeti.hardyBasis.repr x n * α ^ n := by
  have hk0 : 0 < k := by omega
  simp [weightedMonomialCoeffs, Nat.mul_div_cancel n hk0]

private lemma sum_range_mul_norm_weightedMonomialCoeffs_sq {α : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (x : TauCeti.HardySpace) (N : ℕ) :
    ∑ m ∈ Finset.range (N * k), ‖weightedMonomialCoeffs α k x m‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖TauCeti.hardyBasis.repr x n * α ^ n‖ ^ 2 := by
  have hk0 : 0 < k := by omega
  symm
  refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n * k) ?_ ?_ ?_ ?_
  · intro n hn _
    exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hn) hk0)
  · intro n₁ _ _ n₂ _ _ h
    exact Nat.mul_right_cancel hk0 h
  · intro m hm hfm
    have hdiv : k ∣ m := by
      by_contra hndiv
      apply hfm
      simp [weightedMonomialCoeffs, hndiv]
    refine ⟨m / k, Finset.mem_range.mpr ?_, ?_, Nat.div_mul_cancel hdiv⟩
    · exact (Nat.div_lt_iff_lt_mul hk0).mpr (Finset.mem_range.mp hm)
    · intro h0
      apply hfm
      simp only [weightedMonomialCoeffs, hdiv, ↓reduceIte]
      exact h0
  · intro n _ _
    rw [weightedMonomialCoeffs_mul_right α hk]

private lemma summable_norm_weightedMonomialCoeffs_sq {α : ℂ} (hα : ‖α‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (x : TauCeti.HardySpace) :
    Summable fun m : ℕ ↦ ‖weightedMonomialCoeffs α k x m‖ ^ 2 := by
  have hx_sum : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr x n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num)
  refine summable_of_sum_range_le (c := ∑' n : ℕ, ‖TauCeti.hardyBasis.repr x n‖ ^ 2)
    (fun m ↦ sq_nonneg _) fun M ↦ ?_
  have hM : M ≤ M * k := Nat.le_mul_of_pos_right M (by omega)
  calc ∑ m ∈ Finset.range M, ‖weightedMonomialCoeffs α k x m‖ ^ 2
      ≤ ∑ m ∈ Finset.range (M * k), ‖weightedMonomialCoeffs α k x m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
          (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ n ∈ Finset.range M, ‖TauCeti.hardyBasis.repr x n * α ^ n‖ ^ 2 :=
        sum_range_mul_norm_weightedMonomialCoeffs_sq hk x M
    _ ≤ ∑ n ∈ Finset.range M, ‖TauCeti.hardyBasis.repr x n‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_pow, mul_pow]
        have hpow : (‖α‖ ^ n) ^ 2 ≤ 1 :=
          pow_le_one₀ (pow_nonneg (norm_nonneg α) n)
            (pow_le_one₀ (norm_nonneg α) hα)
        nlinarith [sq_nonneg ‖TauCeti.hardyBasis.repr x n‖]
    _ ≤ ∑' n : ℕ, ‖TauCeti.hardyBasis.repr x n‖ ^ 2 :=
        hx_sum.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)

private lemma hardySpace_eq_of_eqOn_diskFunction {x y : TauCeti.HardySpace}
    (h : Set.EqOn x.diskFunction y.diskFunction (Metric.ball (0 : ℂ) 1)) : x = y := by
  refine sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y,
    TauCeti.HardySpace.diskFunction_add _ _ hz1,
    TauCeti.HardySpace.diskFunction_smul]
  simp [h hz]

private lemma norm_compHardySpace_weightedMonomial_sq {α : ℂ} (hα : ‖α‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (x : TauCeti.HardySpace) :
    ‖compHardySpace (differentiableOn_weightedMonomial α k) (mapsTo_weightedMonomial hα hk) x‖ ^ 2 =
      ∑' n : ℕ, ‖α‖ ^ (2 * n) * ‖TauCeti.hardyBasis.repr x n‖ ^ 2 := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by omega)
  let c := weightedMonomialCoeffs α k x
  have hc_sq : Summable fun m : ℕ ↦ ‖c m‖ ^ 2 :=
    summable_norm_weightedMonomialCoeffs_sq hα hk x
  have hc_lp : Memℓp c 2 := memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc_sq)
  let y : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hy_repr : ∀ m : ℕ, TauCeti.hardyBasis.repr y m = c m := fun m ↦
    congrFun (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply ⟨c, hc_lp⟩)) m
  have htend_mul : Tendsto (fun N : ℕ ↦ N * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_right n hk0)⟩
  have hcomp_eq : compHardySpace (differentiableOn_weightedMonomial α k)
      (mapsTo_weightedMonomial hα hk) x = y := by
    refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφz : α * z ^ k ∈ Metric.ball (0 : ℂ) 1 := mapsTo_weightedMonomial hα hk hz
    have hφz1 : ‖α * z ^ k‖ < 1 := mem_ball_zero_iff.mp hφz
    rw [diskFunction_compHardySpace _ _ _ hz]
    have hy_tendsto : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N * k), c m * z ^ m)
        atTop (𝓝 (y.diskFunction z)) := by
      have hhas := y.hasSum_diskFunction hz1
      simp_rw [← TauCeti.hardyBasis_repr, hy_repr] at hhas
      exact hhas.tendsto_sum_nat.comp htend_mul
    have hx_tendsto : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, TauCeti.hardyBasis.repr x n * (α * z ^ k) ^ n)
        atTop (𝓝 (x.diskFunction (α * z ^ k))) := by
      have hhas := x.hasSum_diskFunction hφz1
      simp_rw [← TauCeti.hardyBasis_repr] at hhas
      exact hhas.tendsto_sum_nat
    have heq_sum : (fun N : ℕ ↦ ∑ m ∈ Finset.range (N * k), c m * z ^ m) =
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, TauCeti.hardyBasis.repr x n * (α * z ^ k) ^ n) := by
      ext N
      have hbij : ∑ m ∈ Finset.range (N * k), c m * z ^ m =
          ∑ n ∈ Finset.range N, (TauCeti.hardyBasis.repr x n * α ^ n) * z ^ (n * k) := by
        symm
        refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n * k) ?_ ?_ ?_ ?_
        · intro n hn _
          exact Finset.mem_range.mpr
            (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hn) hk0)
        · intro n₁ _ _ n₂ _ _ h
          exact Nat.mul_right_cancel hk0 h
        · intro m hm hfm
          have hdiv : k ∣ m := by
            by_contra hndiv
            apply hfm
            simp [c, weightedMonomialCoeffs, hndiv]
          refine ⟨m / k, Finset.mem_range.mpr ?_, ?_, Nat.div_mul_cancel hdiv⟩
          · exact (Nat.div_lt_iff_lt_mul hk0).mpr (Finset.mem_range.mp hm)
          · intro h0
            apply hfm
            simp only [c, weightedMonomialCoeffs, hdiv, ↓reduceIte]
            rw [Nat.div_mul_cancel hdiv] at h0
            exact h0
        · intro n _ _
          simp [c, weightedMonomialCoeffs_mul_right α hk]
      rw [hbij]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm k n]
      ring
    rw [heq_sum] at hy_tendsto
    exact tendsto_nhds_unique hx_tendsto hy_tendsto
  rw [hcomp_eq]
  have hy_norm : ‖y‖ ^ 2 = ∑' m : ℕ, ‖c m‖ ^ 2 := by
    have htsum := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      hy_repr] at htsum
    exact htsum
  rw [hy_norm]
  have hx_sum : Summable fun n : ℕ ↦ ‖α‖ ^ (2 * n) * ‖TauCeti.hardyBasis.repr x n‖ ^ 2 := by
    have h0 : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr x n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have hpow : ‖α‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg α) hα
    nlinarith [sq_nonneg ‖TauCeti.hardyBasis.repr x n‖]
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N * k), ‖c m‖ ^ 2)
      atTop (𝓝 (∑' m : ℕ, ‖c m‖ ^ 2)) :=
    hc_sq.hasSum.tendsto_sum_nat.comp htend_mul
  have ht2 : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖α‖ ^ (2 * n) * ‖TauCeti.hardyBasis.repr x n‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, ‖α‖ ^ (2 * n) * ‖TauCeti.hardyBasis.repr x n‖ ^ 2)) :=
    hx_sum.hasSum.tendsto_sum_nat
  have heq_norm_sum : (fun N : ℕ ↦ ∑ m ∈ Finset.range (N * k), ‖c m‖ ^ 2) =
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖α‖ ^ (2 * n) * ‖TauCeti.hardyBasis.repr x n‖ ^ 2) := by
    ext N
    rw [sum_range_mul_norm_weightedMonomialCoeffs_sq hk x N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm n 2]
    ring
  rw [heq_norm_sum] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Coefficient norm identity for weighted monomial composition $\phi(z) = \alpha z^k$:
$\|C_\phi f\|_{H_h^2(\mathbb{D})}^2 = \sum_{n=0}^\infty |\alpha|^{2n}(|a_n|^2 + |b_n|^2)$. -/
theorem norm_compOp_weightedMonomial_sq {α : ℂ} (hα : ‖α‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (f : HarmonicHardySpace) :
    ‖compOp (differentiableOn_weightedMonomial α k) (mapsTo_weightedMonomial hα hk) f‖ ^ 2 =
      ∑' n : ℕ, ‖α‖ ^ (2 * n) * (‖holoCoeff f n‖ ^ 2 + ‖antiHoloCoeff f n‖ ^ 2) := by
  have h1 : Summable fun n : ℕ ↦ ‖α‖ ^ (2 * n) * ‖holoCoeff f n‖ ^ 2 := by
    have h0 : Summable fun n : ℕ ↦ ‖holoCoeff f n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, holoCoeff_def] using
        (lp.memℓp (TauCeti.hardyBasis.repr (holoPart f))).summable (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have hpow : ‖α‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg α) hα
    nlinarith [sq_nonneg ‖holoCoeff f n‖]
  have h2 : Summable fun n : ℕ ↦ ‖α‖ ^ (2 * n) * ‖antiHoloCoeff f n‖ ^ 2 := by
    have h0 : Summable fun n : ℕ ↦ ‖antiHoloCoeff f n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, antiHoloCoeff_def] using
        (lp.memℓp (TauCeti.hardyBasis.repr (antiHoloPart f))).summable (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have hpow : ‖α‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg α) hα
    nlinarith [sq_nonneg ‖antiHoloCoeff f n‖]
  rw [norm_sq_eq, holoPart_compOp, antiHoloPart_compOp,
    norm_compHardySpace_weightedMonomial_sq hα hk (holoPart f),
    norm_compHardySpace_weightedMonomial_sq hα hk (antiHoloPart f)]
  simp_rw [← holoCoeff_def, ← antiHoloCoeff_def]
  rw [← h1.tsum_add h2]
  refine tsum_congr fun n ↦ by ring

/-- Action of $C_{\alpha z^k}$ on the first coordinate basis function $e_1(z) = z$. -/
theorem compOp_weightedMonomial_basis_one {α : ℂ} (hα : ‖α‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    compOp (differentiableOn_weightedMonomial α k) (mapsTo_weightedMonomial hα hk)
      (ofPair (TauCeti.hardyBasis 1) 0) =
      ofPair (α • TauCeti.hardyBasis k) 0 := by
  apply harmonicHardySpace_ext
  · rw [holoPart_compOp, holoPart_ofPair, holoPart_ofPair]
    refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    rw [diskFunction_compHardySpace _ _ _ hz,
      TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_hardyBasis]
    simp
  · rw [antiHoloPart_compOp, antiHoloPart_ofPair, antiHoloPart_ofPair, map_zero]

/-- Monomial composition (`main.tex:199-212`): for $k \ge 1$, $\phi(z) = z^k$ induces an
isometry on $H_h^2(\mathbb{D})$. -/
theorem norm_compOp_monomial {k : ℕ} (hk : 1 ≤ k) (f : HarmonicHardySpace) :
    ‖compOp (differentiableOn_monomial k) (mapsTo_monomial hk) f‖ = ‖f‖ := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hsq : ‖compOp (differentiableOn_monomial k) (mapsTo_monomial hk) f‖ ^ 2 = ‖f‖ ^ 2 := by
    have heq : compOp (differentiableOn_monomial k) (mapsTo_monomial hk) f =
        compOp (differentiableOn_weightedMonomial 1 k) (mapsTo_weightedMonomial h1 hk) f := by
      apply harmonicHardySpace_ext <;>
        refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
      · simp only [holoPart_compOp, diskFunction_compHardySpace _ _ _ hz, one_mul]
      · simp only [antiHoloPart_compOp, diskFunction_compHardySpace _ _ _ hz, one_mul]
    rw [heq, norm_compOp_weightedMonomial_sq h1 hk f, norm_sq_eq_tsum]
    simp
  have hA := norm_nonneg (compOp (differentiableOn_monomial k) (mapsTo_monomial hk) f)
  have hB := norm_nonneg f
  nlinarith [sq_nonneg (‖f‖ - ‖compOp (differentiableOn_monomial k) (mapsTo_monomial hk) f‖)]

/-- Monomial composition (`main.tex:199-212`): `compOp` for $\phi(z) = z^k$ ($k \ge 1$) is an
`Isometry`. -/
theorem isometry_compOp_monomial {k : ℕ} (hk : 1 ≤ k) :
    Isometry (compOp (differentiableOn_monomial k) (mapsTo_monomial hk)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_compOp_monomial hk)

/-! ### 2. Theorem 3.1: Isometric Composition Operators -/

/-- The rotation $\phi(z) = e^{i\theta} z$ ($\theta \in \mathbb{R}$) is complex-differentiable on
$\mathbb{D}$. -/
theorem differentiableOn_rotation (θ : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * θ) * z) (Metric.ball (0 : ℂ) 1) :=
  ((differentiable_const _).mul differentiable_id).differentiableOn

/-- The rotation $\phi(z) = e^{i\theta} z$ ($\theta \in \mathbb{R}$) maps $\mathbb{D}$ into
itself. -/
theorem mapsTo_rotation (θ : ℝ) :
    Set.MapsTo (fun z : ℂ ↦ Complex.exp (Complex.I * θ) * z)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact hz

/-- Theorem 3.1 (i) (`main.tex:217, 224-232`): rotation $\phi(z) = e^{i\theta} z$ induces an
isometry on $H_h^2(\mathbb{D})$. -/
theorem norm_compOp_rotation (θ : ℝ) (f : HarmonicHardySpace) :
    ‖compOp (differentiableOn_rotation θ) (mapsTo_rotation θ) f‖ = ‖f‖ := by
  let α : ℂ := Complex.exp (Complex.I * θ)
  have hα : ‖α‖ ≤ 1 := by simp [α, Complex.norm_exp_I_mul_ofReal]
  have heq : compOp (differentiableOn_rotation θ) (mapsTo_rotation θ) f =
      compOp (differentiableOn_weightedMonomial α 1) (mapsTo_weightedMonomial hα le_rfl) f := by
    apply harmonicHardySpace_ext <;>
      refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    · simp only [holoPart_compOp, diskFunction_compHardySpace _ _ _ hz, α, pow_one]
    · simp only [antiHoloPart_compOp, diskFunction_compHardySpace _ _ _ hz, α, pow_one]
  have hsq : ‖compOp (differentiableOn_rotation θ) (mapsTo_rotation θ) f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [heq, norm_compOp_weightedMonomial_sq hα le_rfl f, norm_sq_eq_tsum]
    simp [α, Complex.norm_exp_I_mul_ofReal]
  have hA := norm_nonneg (compOp (differentiableOn_rotation θ) (mapsTo_rotation θ) f)
  have hB := norm_nonneg f
  nlinarith [sq_nonneg (‖f‖ - ‖compOp (differentiableOn_rotation θ) (mapsTo_rotation θ) f‖)]

/-- Theorem 3.1 (i): `compOp` for $\phi(z) = e^{i\theta} z$ is an `Isometry`. -/
theorem isometry_compOp_rotation (θ : ℝ) :
    Isometry (compOp (differentiableOn_rotation θ) (mapsTo_rotation θ)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_compOp_rotation θ)

/-- Theorem 3.1 (ii) (`main.tex:218, 233-241`): for $|\alpha| \le 1$ and $k \ge 1$, the weighted
monomial $\phi(z) = \alpha z^k$ induces an isometry on $H_h^2(\mathbb{D})$ if and only if
$|\alpha| = 1$. -/
theorem isometry_compOp_weightedMonomial_iff {α : ℂ} (hα : ‖α‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    Isometry (compOp (differentiableOn_weightedMonomial α k) (mapsTo_weightedMonomial hα hk)) ↔
      ‖α‖ = 1 := by
  constructor
  · intro hiso
    have hnorm := (AddMonoidHomClass.isometry_iff_norm _).mp hiso
      (ofPair (TauCeti.hardyBasis 1) 0)
    rw [compOp_weightedMonomial_basis_one hα hk] at hnorm
    have hsq : ‖ofPair (α • TauCeti.hardyBasis k) 0‖ ^ 2 =
        ‖ofPair (TauCeti.hardyBasis 1) 0‖ ^ 2 := by
      rw [hnorm]
    simp only [norm_sq_eq, holoPart_ofPair, antiHoloPart_ofPair, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_smul,
      TauCeti.hardyBasis.orthonormal.1 1, TauCeti.hardyBasis.orthonormal.1 k, mul_one,
      one_pow] at hsq
    nlinarith [norm_nonneg α, sq_nonneg (1 - ‖α‖)]
  · intro hα1
    refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
    have hsq : ‖compOp (differentiableOn_weightedMonomial α k)
        (mapsTo_weightedMonomial hα hk) f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_compOp_weightedMonomial_sq hα hk f, norm_sq_eq_tsum]
      simp [hα1]
    have hA := norm_nonneg
      (compOp (differentiableOn_weightedMonomial α k) (mapsTo_weightedMonomial hα hk) f)
    have hB := norm_nonneg f
    nlinarith [sq_nonneg (‖f‖ -
      ‖compOp (differentiableOn_weightedMonomial α k) (mapsTo_weightedMonomial hα hk) f‖)]

/-- The Möbius disk involution $\phi_a(z) = \frac{a - z}{1 - \bar{a} z}$. -/
def mobiusDisk (a z : ℂ) : ℂ :=
  (a - z) / (1 - starRingEnd ℂ a * z)

theorem mobiusDisk_def (a z : ℂ) :
    mobiusDisk a z = (a - z) / (1 - starRingEnd ℂ a * z) := by
  simp only [mobiusDisk]

@[simp]
theorem mobiusDisk_apply (a z : ℂ) :
    mobiusDisk a z = (a - z) / (1 - starRingEnd ℂ a * z) := by
  simp only [mobiusDisk]

private lemma mobiusDisk_denom_ne_zero {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  rw [mem_ball_zero_iff] at ha hz
  intro h0
  have heq : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖starRingEnd ℂ a * z‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg a, norm_nonneg z]

/-- For $a \in \mathbb{D}$, $\phi_a(z) = \frac{a - z}{1 - \bar{a} z}$ is complex-differentiable
on $\mathbb{D}$. -/
theorem differentiableOn_mobiusDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (mobiusDisk a) (Metric.ball (0 : ℂ) 1) := by
  have heq : mobiusDisk a = fun z ↦ (a - z) / (1 - starRingEnd ℂ a * z) := by
    ext z; exact mobiusDisk_apply a z
  rw [heq]
  exact ((differentiable_const a).sub differentiable_id).differentiableOn.div
    ((differentiable_const 1).sub
      ((differentiable_const (starRingEnd ℂ a)).mul differentiable_id)).differentiableOn
    (fun z hz ↦ mobiusDisk_denom_ne_zero ha hz)

/-- For $a \in \mathbb{D}$, $\phi_a(z) = \frac{a - z}{1 - \bar{a} z}$ is analytic on
$\mathbb{D}$. -/
theorem analyticOnNhd_mobiusDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (mobiusDisk a) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_mobiusDisk ha).analyticOnNhd Metric.isOpen_ball

/-- For $a \in \mathbb{D}$, $\phi_a(z) = \frac{a - z}{1 - \bar{a} z}$ maps $\mathbb{D}$ into
itself. -/
theorem mapsTo_mobiusDisk {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    Set.MapsTo (mobiusDisk a) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 := mobiusDisk_denom_ne_zero ha hz
  rw [mem_ball_zero_iff] at ha hz ⊢
  rw [mobiusDisk_apply, norm_div]
  have hid : ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖a - z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact mul_pos ha2 hz2
  have hlt_sq : ‖a - z‖ ^ 2 < ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by linarith
  have hlt : ‖a - z‖ < ‖1 - starRingEnd ℂ a * z‖ := by
    nlinarith [norm_nonneg (a - z), norm_nonneg (1 - starRingEnd ℂ a * z),
      sq_nonneg (‖1 - starRingEnd ℂ a * z‖ - ‖a - z‖)]
  exact (div_lt_one (norm_pos_iff.mpr hden_ne)).mpr hlt

/-- Theorem 3.1 (iii) at $a = 0$: $\phi_0(z) = -z$ induces an isometry on
$H_h^2(\mathbb{D})$. -/
theorem isometry_compOp_mobiusDisk_zero :
    Isometry (compOp (differentiableOn_mobiusDisk (Metric.mem_ball_self zero_lt_one))
      (mapsTo_mobiusDisk (Metric.mem_ball_self zero_lt_one))) := by
  have hm1 : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  have heq : compOp (differentiableOn_mobiusDisk (Metric.mem_ball_self zero_lt_one))
      (mapsTo_mobiusDisk (Metric.mem_ball_self zero_lt_one)) f =
      compOp (differentiableOn_weightedMonomial (-1) 1) (mapsTo_weightedMonomial hm1 le_rfl) f := by
    apply harmonicHardySpace_ext <;>
      refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    · simp [holoPart_compOp, diskFunction_compHardySpace _ _ _ hz, mobiusDisk]
    · simp [antiHoloPart_compOp, diskFunction_compHardySpace _ _ _ hz, mobiusDisk]
  have hsq : ‖compOp (differentiableOn_mobiusDisk (Metric.mem_ball_self zero_lt_one))
      (mapsTo_mobiusDisk (Metric.mem_ball_self zero_lt_one)) f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [heq, norm_compOp_weightedMonomial_sq hm1 le_rfl f, norm_sq_eq_tsum]
    simp
  have hA := norm_nonneg (compOp (differentiableOn_mobiusDisk (Metric.mem_ball_self zero_lt_one))
    (mapsTo_mobiusDisk (Metric.mem_ball_self zero_lt_one)) f)
  have hB := norm_nonneg f
  nlinarith [sq_nonneg (‖f‖ -
    ‖compOp (differentiableOn_mobiusDisk (Metric.mem_ball_self zero_lt_one))
      (mapsTo_mobiusDisk (Metric.mem_ball_self zero_lt_one)) f‖)]

private lemma hardyBasis_zero_eq_reproducingKernel :
    TauCeti.hardyBasis 0 =
      TauCeti.HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ := by
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [TauCeti.hardyBasis.repr_self, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
  cases n with
  | zero => simp
  | succ n => simp

private lemma norm_sq_hardyBasis_zero_add_smul (c : ℂ) (u : TauCeti.HardySpace) :
    ‖TauCeti.hardyBasis 0 + c • u‖ ^ 2 =
      1 + 2 * (c * u.diskFunction 0).re + ‖c‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), TauCeti.hardyBasis.orthonormal.1 0, one_pow, norm_smul, mul_pow,
    inner_smul_right, hardyBasis_zero_eq_reproducingKernel,
    TauCeti.HardySpace.inner_reproducingKernel]
  simp only [RCLike.re_to_complex]

/-- Complete characterization for Theorem 3.1 (iii): for $a \in \mathbb{D}$, $C_{\phi_a}$ is an
isometry on $H_h^2(\mathbb{D})$ if and only if $a = 0$. -/
theorem isometry_compOp_mobiusDisk_iff {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    Isometry (compOp (differentiableOn_mobiusDisk ha) (mapsTo_mobiusDisk ha)) ↔ a = 0 := by
  constructor
  · intro hiso
    have hnorm := (AddMonoidHomClass.isometry_iff_norm _).mp hiso
    let C := compHardySpace (differentiableOn_mobiusDisk ha) (mapsTo_mobiusDisk ha)
    have hC0 : C (TauCeti.hardyBasis 0) = TauCeti.hardyBasis 0 := by
      refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
      simp [C, diskFunction_compHardySpace _ _ _ hz, TauCeti.HardySpace.diskFunction_hardyBasis]
    have hC1_zero : (C (TauCeti.hardyBasis 1)).diskFunction 0 = a := by
      rw [diskFunction_compHardySpace _ _ _ (Metric.mem_ball_self zero_lt_one),
        TauCeti.HardySpace.diskFunction_hardyBasis]
      simp [mobiusDisk]
    have h1 := hnorm (ofPair (TauCeti.hardyBasis 1) 0)
    have h1_sq : ‖C (TauCeti.hardyBasis 1)‖ ^ 2 = 1 := by
      have hsq : ‖compOp (differentiableOn_mobiusDisk ha) (mapsTo_mobiusDisk ha)
          (ofPair (TauCeti.hardyBasis 1) 0)‖ ^ 2 =
          ‖ofPair (TauCeti.hardyBasis 1) 0‖ ^ 2 := by rw [h1]
      simpa [norm_sq_eq, C, TauCeti.hardyBasis.orthonormal.1 1] using hsq
    have h2 := hnorm (ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0)
    have h2_sq : ‖TauCeti.hardyBasis 0 + C (TauCeti.hardyBasis 1)‖ ^ 2 =
        ‖TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1‖ ^ 2 := by
      have hsq : ‖compOp (differentiableOn_mobiusDisk ha) (mapsTo_mobiusDisk ha)
          (ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0)‖ ^ 2 =
          ‖ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0‖ ^ 2 := by rw [h2]
      simpa [norm_sq_eq, C, map_add, hC0] using hsq
    have h3 := hnorm (ofPair (TauCeti.hardyBasis 0 + Complex.I • TauCeti.hardyBasis 1) 0)
    have h3_sq : ‖TauCeti.hardyBasis 0 + Complex.I • C (TauCeti.hardyBasis 1)‖ ^ 2 =
        ‖TauCeti.hardyBasis 0 + Complex.I • TauCeti.hardyBasis 1‖ ^ 2 := by
      have hsq : ‖compOp (differentiableOn_mobiusDisk ha) (mapsTo_mobiusDisk ha)
          (ofPair (TauCeti.hardyBasis 0 + Complex.I • TauCeti.hardyBasis 1) 0)‖ ^ 2 =
          ‖ofPair (TauCeti.hardyBasis 0 + Complex.I • TauCeti.hardyBasis 1) 0‖ ^ 2 := by rw [h3]
      simpa [norm_sq_eq, C, map_add, map_smul, hC0] using hsq
    have hlhs2 := norm_sq_hardyBasis_zero_add_smul 1 (C (TauCeti.hardyBasis 1))
    have hrhs2 := norm_sq_hardyBasis_zero_add_smul 1 (TauCeti.hardyBasis 1)
    simp only [one_smul, one_mul, hC1_zero, h1_sq, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_one, TauCeti.hardyBasis.orthonormal.1 1, norm_one, one_pow,
      Complex.zero_re] at hlhs2 hrhs2
    have hlhs3 := norm_sq_hardyBasis_zero_add_smul Complex.I (C (TauCeti.hardyBasis 1))
    have hrhs3 := norm_sq_hardyBasis_zero_add_smul Complex.I (TauCeti.hardyBasis 1)
    simp only [hC1_zero, h1_sq, TauCeti.HardySpace.diskFunction_hardyBasis, pow_one,
      TauCeti.hardyBasis.orthonormal.1 1, Complex.norm_I, one_pow, mul_one, mul_zero,
      Complex.zero_re, Complex.I_mul_re] at hlhs3 hrhs3
    apply Complex.ext
    · rw [Complex.zero_re]; linarith
    · rw [Complex.zero_im]; linarith
  · rintro rfl
    exact isometry_compOp_mobiusDisk_zero

/-- The point $a = 1/2$ lies in the open unit disc $\mathbb{D}$. -/
theorem half_mem_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  norm_num

/-- Norm squared of the test function $f(z) = 1 + z$ in $H_h^2(\mathbb{D})$ is $2$. -/
theorem norm_basis_zero_add_one_sq :
    ‖ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0‖ ^ 2 = 2 := by
  have h := norm_sq_hardyBasis_zero_add_smul 1 (TauCeti.hardyBasis 1)
  simp only [one_smul, one_mul, TauCeti.HardySpace.diskFunction_hardyBasis, pow_one,
    TauCeti.hardyBasis.orthonormal.1 1, norm_one, one_pow, Complex.zero_re] at h
  simp only [norm_sq_eq, holoPart_ofPair, antiHoloPart_ofPair, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  linarith

/-- Counterexample to Theorem 3.1 (iii) (`main.tex:219`): for $a = 1/2$ and $f(z) = 1 + z$,
$\|C_{\phi_{1/2}} f\|_{H_h^2(\mathbb{D})}^2 = 3 \neq 2 = \|f\|_{H_h^2(\mathbb{D})}^2$. -/
theorem norm_compOp_mobiusDisk_half_sq :
    ‖compOp (differentiableOn_mobiusDisk half_mem_ball) (mapsTo_mobiusDisk half_mem_ball)
      (ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0)‖ ^ 2 = 3 := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), half_mem_ball⟩
  let y : TauCeti.HardySpace :=
    (3 : ℂ) • TauCeti.hardyBasis 0 + (-(3 / 2 : ℂ)) • TauCeti.HardySpace.reproducingKernel w
  have hcomp_eq : compHardySpace (differentiableOn_mobiusDisk half_mem_ball)
      (mapsTo_mobiusDisk half_mem_ball) (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) = y := by
    refine hardySpace_eq_of_eqOn_diskFunction fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφz : mobiusDisk (1 / 2 : ℂ) z ∈ Metric.ball (0 : ℂ) 1 :=
      mapsTo_mobiusDisk half_mem_ball hz
    have hφz1 : ‖mobiusDisk (1 / 2 : ℂ) z‖ < 1 := mem_ball_zero_iff.mp hφz
    have hden : 1 - (1 / 2 : ℂ) * z ≠ 0 := by
      have hd := mobiusDisk_denom_ne_zero half_mem_ball hz
      simpa [Complex.conj_ofNat] using hd
    have hden2 : 2 - z ≠ 0 := by
      intro h0
      apply hden
      rw [sub_eq_zero] at h0
      rw [← h0]
      norm_num
    rw [diskFunction_compHardySpace _ _ _ hz,
      TauCeti.HardySpace.diskFunction_add _ _ hφz1,
      TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_hardyBasis]
    dsimp only [y]
    rw [TauCeti.HardySpace.diskFunction_add _ _ hz1,
      TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_reproducingKernel (w := w) hz1]
    simp only [pow_zero, pow_one, mobiusDisk_apply, w, map_div₀, map_one, map_ofNat]
    field_simp [hden2]
    ring
  have hkw_e0 : ⟪TauCeti.HardySpace.reproducingKernel w, TauCeti.hardyBasis 0⟫_ℂ = 1 := by
    rw [TauCeti.HardySpace.inner_reproducingKernel,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
  have he0_kw : ⟪TauCeti.hardyBasis 0, TauCeti.HardySpace.reproducingKernel w⟫_ℂ = 1 := by
    rw [← inner_conj_symm, hkw_e0, map_one]
  have hkw_sq : ‖TauCeti.HardySpace.reproducingKernel w‖ ^ 2 = 4 / 3 := by
    rw [TauCeti.HardySpace.norm_reproducingKernel_sq]
    norm_num [w]
  have hy_sq : ‖y‖ ^ 2 = 3 := by
    dsimp only [y]
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, mul_pow, mul_pow,
      TauCeti.hardyBasis.orthonormal.1 0, hkw_sq,
      inner_smul_left, inner_smul_right, he0_kw]
    norm_num
  rw [norm_sq_eq, holoPart_compOp, antiHoloPart_compOp, holoPart_ofPair, antiHoloPart_ofPair,
    hcomp_eq, hy_sq]
  simp

/-- Counterexample to Theorem 3.1 (iii): $C_{\phi_{1/2}}$ is not an isometry on
$H_h^2(\mathbb{D})$. -/
theorem not_isometry_compOp_mobiusDisk_half :
    ¬ Isometry (compOp (differentiableOn_mobiusDisk half_mem_ball)
      (mapsTo_mobiusDisk half_mem_ball)) := by
  intro hiso
  have hnorm := (AddMonoidHomClass.isometry_iff_norm _).mp hiso
    (ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0)
  have hsq : ‖compOp (differentiableOn_mobiusDisk half_mem_ball)
      (mapsTo_mobiusDisk half_mem_ball)
      (ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0)‖ ^ 2 =
      ‖ofPair (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1) 0‖ ^ 2 := by rw [hnorm]
  rw [norm_compOp_mobiusDisk_half_sq, norm_basis_zero_add_one_sq] at hsq
  norm_num at hsq

/-- Explicit negation of the unguarded statement claiming that every Möbius disk involution
induces an isometry on $H_h^2(\mathbb{D})$. -/
theorem not_forall_isometry_compOp_mobiusDisk :
    ¬ ∀ (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1),
      Isometry (compOp (differentiableOn_mobiusDisk ha) (mapsTo_mobiusDisk ha)) :=
  fun hall ↦ not_isometry_compOp_mobiusDisk_half (hall (1 / 2 : ℂ) half_mem_ball)

end Papers.arxiv_2503_10162
