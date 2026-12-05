module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_09661.DiracAlgebra
public import Papers.arxiv_2504_09661.OnsagerIdentities

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Vergeles's Dirac-Algebra Solution: All-Orders Trace, Eigenvalues & Thermodynamic Limit

Formalization of Subsections 8.2.4 and 8.3–8.4 (`chapter:7`, lines 6077–6379) of "Ising 100:
review of solutions" (`arXiv:2504.09661v1`), completing Vergeles's Dirac-algebra derivation of
Onsager's exact free energy and critical coupling from `DiracAlgebra.lean`:

1. **Fermionic CAR algebra & all-orders trace formula** (Subsec. 8.2.4, eqs. 6077–6157):
   normalized creation/annihilation operators, counterexample to the commutator typo at eq. (6113),
   idempotency $(c_i^\dagger c_i)^2 = c_i^\dagger c_i$, and an all-orders proof of
   $\mathrm{Tr}\exp(\sum_i (z_i c_i^\dagger c_i - \frac{1}{2} z_i)) = \prod_i 2\cosh(z_i/2)$.
2. **Single-bond and single-row spinor conjugation** (Subsec. 8.3, eqs. 6171–6218): elementary
   conjugation of $\gamma_x, \gamma_{x+e}, \gamma_z$ and exact finite-strip row conjugation.
3. **Row Fourier block, unitarity, vertical product & 2D eigenvalues** (Subsec. 8.3, eqs.
   6254–6312): $a_p, b_p, c_p$, unitarity of $B_p$, finite vertical product $\mathscr{O}_{p;n,j}$,
   and $\rho_{p,q} = \eta_{p,q}/\overline{\eta_{p,q}}$.
4. **Logarithmic double integral, Onsager free energy & critical point** (Subsec. 8.4, eqs.
   6315–6378): $\eta_{p,q} = (1-\alpha e^{-ip})(1-\beta_p e^{-iq})$, rigorous vanishing of
   $\iint \ln\|\eta_{p,q}\|\,dq\,dp = 0$ off criticality, equivalence to `onsagerFreeEnergy θ θ`
   in hyperbolic and $\tanh\theta$ forms, and $\sin\psi_c = \cos\psi_c = 1/\sqrt{2}$,
   $\tanh H_c = \sqrt{2} - 1$.

## Formalization notes (`arXiv:2504.09661v1`)
- Eq. (6108) omits $1/\sqrt{2}$; eq. (6113) prints $[c_k, c_{k'}^\dagger] = \delta_{kk'}$ instead
  of the anticommutator (`fermion_commutator_counterexample`).
- Eq. (6331) prints an extraneous $e^{-iq}$ in the numerator of $\beta_p$.
- Eq. (6353) prints $2 - 4\sin\psi\cos\psi(\cos p + \cos q)$, canceling the missing factor of $2$
  in $\sin(2\psi) = 2\sinh(2\theta)/\cosh^2(2\theta)$ at L6357.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Real QuantumInformation
open scoped Matrix

/-! ### 1. Fermionic CAR Algebra & All-Orders Trace Formula (Subsection 8.2.4) -/

/-- Canonical anticommutation relations (CAR) for $k$ fermionic operator pairs $(c_i, c_i^\dagger)$
on `QubitSpace k`. -/
structure IsFermionicCAR {k : ℕ}
    (c cdag : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k)) : Prop where
  anticomm_cdag : ∀ i j : Fin k, c i * cdag j + cdag j * c i = if i = j then 1 else 0
  anticomm_c : ∀ i j : Fin k, c i * c j + c j * c i = 0
  anticomm_dag : ∀ i j : Fin k, cdag i * cdag j + cdag j * cdag i = 0

/-- Normalized fermionic creation operator $c_i^\dagger = \frac{1}{\sqrt{2}} \sum_x v_x^{(i)}
\gamma_x$ (correcting the omitted $1/\sqrt{2}$ in eq. 6108 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesFermionCreate {k : ℕ} (v : Fin k → (Fin (2 * k) → ℂ)) (i : Fin k) :
    QubitSpace k →ₗ[ℂ] QubitSpace k :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ∑ x : Fin (2 * k), v i x • kaufmanGamma k x

/-- Normalized fermionic annihilation operator $c_i = \frac{1}{\sqrt{2}} \sum_x \overline{v_x^{(i)}}
\gamma_x$. -/
noncomputable def vergelesFermionAnnihilate {k : ℕ} (v : Fin k → (Fin (2 * k) → ℂ)) (i : Fin k) :
    QubitSpace k →ₗ[ℂ] QubitSpace k :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ∑ x : Fin (2 * k), starRingEnd ℂ (v i x) • kaufmanGamma k x

/-- Orthonormal paired eigenvectors (eq. 6082) yield operators satisfying `IsFermionicCAR`. -/
theorem vergelesFermion_isCAR {k : ℕ} (v : Fin k → (Fin (2 * k) → ℂ))
    (hdot : ∀ i j : Fin k, ∑ x : Fin (2 * k), v i x * v j x = 0)
    (horth : ∀ i j : Fin k, ∑ x : Fin (2 * k), starRingEnd ℂ (v i x) * v j x =
      if i = j then 1 else 0) :
    IsFermionicCAR (vergelesFermionAnnihilate v) (vergelesFermionCreate v) := by
  have hlin : ∀ a b : Fin (2 * k) → ℂ,
      (∑ x, a x • kaufmanGamma k x) * (∑ y, b y • kaufmanGamma k y) +
      (∑ y, b y • kaufmanGamma k y) * (∑ x, a x • kaufmanGamma k x) =
      ((2 : ℂ) * ∑ x, a x * b x) • (1 : QubitSpace k →ₗ[ℂ] QubitSpace k) := fun a b ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (f := fun y x ↦ (b y * a x) • _), ← Finset.sum_add_distrib]
    have hinner : ∀ x : Fin (2 * k),
        (∑ y, (a x * b y) • (kaufmanGamma k x * kaufmanGamma k y)) +
        (∑ y, (b y * a x) • (kaufmanGamma k y * kaufmanGamma k x)) =
        ((2 : ℂ) * (a x * b x)) • 1 := fun x ↦ by
      rw [← Finset.sum_add_distrib]
      trans ∑ y : Fin (2 * k), if x = y then ((2 : ℂ) * (a x * b x)) • 1 else 0
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_comm (b y) (a x), ← smul_add, kaufmanGamma_anticomm]
        split_ifs with hxy <;> [subst hxy; skip] <;> simp [smul_smul, mul_comm]
      · simp
    simp_rw [hinner, ← Finset.sum_smul]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
    have hrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hne]; exact hrt.symm
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · unfold vergelesFermionAnnihilate vergelesFermionCreate
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, hlin, horth, smul_smul]
    split_ifs <;> simp [hsq2]
  · unfold vergelesFermionAnnihilate
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, hlin,
      show ∑ x, starRingEnd ℂ (v i x) * starRingEnd ℂ (v j x) = 0 by
        simpa [map_sum, map_mul] using congrArg (starRingEnd ℂ) (hdot i j)]; simp
  · unfold vergelesFermionCreate
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, hlin, hdot]; simp

/-- Concrete counterexample to the commutator typo $[c_k, c_{k'}^\dagger] = \delta_{kk'}$ at
eq. (6113) of `arXiv:2504.09661v1`. -/
theorem fermion_commutator_counterexample :
    ∃ (c cdag : Fin 1 → (QubitSpace 1 →ₗ[ℂ] QubitSpace 1)),
      IsFermionicCAR c cdag ∧ c 0 * cdag 0 - cdag 0 * c 0 ≠ 1 := by
  let v : Fin 1 → (Fin 2 → ℂ) := fun _ x ↦
    if x = 0 then (Real.sqrt 2 : ℂ)⁻¹ else I * (Real.sqrt 2 : ℂ)⁻¹
  have hrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hdot : ∀ i j : Fin 1, ∑ x : Fin 2, v i x * v j x = 0 := fun _ _ ↦ by
    rw [Fin.sum_univ_two]; simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * Complex.I_mul_I
  have horth : ∀ i j : Fin 1, ∑ x : Fin 2, starRingEnd ℂ (v i x) * v j x =
      if i = j then 1 else 0 := fun i j ↦ by
    cases Subsingleton.elim i j; rw [Fin.sum_univ_two]
    simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, map_mul, Complex.conj_I,
      map_inv₀, Complex.conj_ofReal]
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]; linear_combination -Complex.I_mul_I - hrt
  refine ⟨vergelesFermionAnnihilate v, vergelesFermionCreate v,
    vergelesFermion_isCAR v hdot horth, fun heq ↦ ?_⟩
  have htr := congrArg (LinearMap.trace ℂ (QubitSpace 1)) heq
  rw [map_sub, LinearMap.trace_mul_comm ℂ (vergelesFermionCreate v 0), sub_self,
    trace_one_qubitSpace] at htr; norm_num at htr

/-- Idempotency of the fermionic number operator $(c_i^\dagger c_i)^2 = c_i^\dagger c_i$
(L6142 of `arXiv:2504.09661v1`). -/
theorem fermion_numOp_sq {k : ℕ} {c cdag : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k)}
    (hcar : IsFermionicCAR c cdag) (i : Fin k) :
    (cdag i * c i) * (cdag i * c i) = cdag i * c i := by
  have hcdag2 : cdag i * cdag i = 0 :=
    (smul_eq_zero.mp (by rw [two_smul]; exact hcar.anticomm_dag i i :
      (2 : ℂ) • (cdag i * cdag i) = 0)).resolve_left (by norm_num)
  have hanti : c i * cdag i = 1 - cdag i * c i :=
    eq_sub_of_add_eq (by simpa using hcar.anticomm_cdag i i)
  calc (cdag i * c i) * (cdag i * c i) = cdag i * (1 - cdag i * c i) * c i := by
        rw [← hanti]; simp [mul_assoc]
    _ = cdag i * c i - (cdag i * cdag i) * (c i * c i) := by
        rw [mul_sub, sub_mul, mul_one]; simp [mul_assoc]
    _ = cdag i * c i := by rw [hcdag2, zero_mul, sub_zero]

private lemma fermion_numOp_comm {k : ℕ} {c cdag : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k)}
    (hcar : IsFermionicCAR c cdag) (i j : Fin k) :
    Commute (cdag i * c i) (cdag j * c j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · rw [Commute, SemiconjBy]
    have hc1 : c i * cdag j = -(cdag j * c i) :=
      eq_neg_of_add_eq_zero_left (by simpa [hij] using hcar.anticomm_cdag i j)
    have hc2 := eq_neg_of_add_eq_zero_left (hcar.anticomm_dag i j)
    have hc3 := eq_neg_of_add_eq_zero_left (hcar.anticomm_c i j)
    have hc4 : cdag i * c j = -(c j * cdag i) :=
      eq_neg_of_add_eq_zero_right (by simpa [Ne.symm hij] using hcar.anticomm_cdag j i)
    calc (cdag i * c i) * (cdag j * c j)
        = -(cdag i * cdag j * (c i * c j)) := by
            rw [mul_assoc, ← mul_assoc (c i), hc1]; simp [mul_assoc]
      _ = -(cdag j * (cdag i * c j) * c i) := by rw [hc2, hc3]; simp [mul_assoc]
      _ = (cdag j * c j) * (cdag i * c i) := by rw [hc4]; simp [mul_assoc]

private lemma exp_idempotent_shifted {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (z : ℂ) {e : 𝔸} (he : e * e = e) :
    NormedSpace.exp (z • e - (z / 2) • (1 : 𝔸)) =
      Complex.cosh (z / 2) • (1 : 𝔸) + Complex.sinh (z / 2) • ((2 : ℂ) • e - 1) := by
  have he1 : e * ((1 : 𝔸) - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h1e_e : ((1 : 𝔸) - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h1e_idem : ((1 : 𝔸) - e) * ((1 : 𝔸) - e) = 1 - e := by rw [sub_mul, one_mul, he1, sub_zero]
  have hcomm : Commute ((z / 2) • e) ((-(z / 2)) • ((1 : 𝔸) - e)) := by
    rw [Commute, SemiconjBy]; simp only [smul_mul_smul_comm, he1, h1e_e, smul_zero]
  have hexp_idem : ∀ (w : ℂ) (q : 𝔸), q * q = q →
      NormedSpace.exp (w • q) = (1 - q) + Complex.exp w • q := fun w q hq ↦ by
    have hqp : ∀ n : ℕ, (w • q) ^ (n + 1) = (w ^ (n + 1)) • q := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, smul_mul_smul_comm, hq, ← pow_succ]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hs1 := NormedSpace.expSeries_summable' (𝕂 := ℂ) w
    have hs2 := NormedSpace.expSeries_summable' (𝕂 := ℂ) (w • q)
    rw [← hs2.sum_add_tsum_nat_add 1, ← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      add_smul]
    rw [show (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • (w • q) ^ (k + 1)) =
        (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • w ^ (k + 1)) • q by
      simp_rw [hqp, ← smul_assoc]; exact ((summable_nat_add_iff 1).mpr hs1).tsum_smul_const q]; abel
  rw [show z • e - (z / 2) • (1 : 𝔸) = (z / 2) • e + (-(z / 2)) • ((1 : 𝔸) - e) by
        simp only [smul_sub]; match_scalars <;> ring,
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _),
    hexp_idem (z / 2) e he, hexp_idem (-(z / 2)) (1 - e) h1e_idem,
    show (1 : 𝔸) - (1 - e) = e by abel,
    add_mul, mul_add, mul_add, h1e_e, mul_smul_comm, h1e_idem, smul_mul_assoc, he,
    smul_mul_smul_comm, he1, smul_zero, zero_add, add_zero]
  simp only [Complex.cosh, Complex.sinh, smul_sub, smul_smul]; match_scalars <;> ring

/-- **All-orders fermionic trace formula** (eq. 6156 of `arXiv:2504.09661v1`, proven rigorously
to all orders, upgrading the paper's 7th-order check):
$$\mathrm{Tr}\exp\Bigl(\sum_{i=0}^{k-1} (z_i c_i^\dagger c_i - \tfrac{1}{2} z_i)\Bigr) =
  \prod_{i=0}^{k-1} 2 \cosh(z_i / 2).$$ -/
theorem trace_exp_fermion_all_orders {k : ℕ}
    {c cdag : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k)}
    (hcar : IsFermionicCAR c cdag) (z : Fin k → ℂ) :
    LinearMap.trace ℂ (QubitSpace k)
      (NormedSpace.exp (∑ i : Fin k,
        (z i • (cdag i * c i) -
          (z i / 2) • (1 : QubitSpace k →ₗ[ℂ] QubitSpace k)).toContinuousLinearMap)).toLinearMap =
      ∏ i : Fin k, (2 * Complex.cosh (z i / 2)) := by
  classical
  let N : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k) := fun i ↦ cdag i * c i
  let P : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k) := fun i ↦ (2 : ℂ) • N i - 1
  let A : Fin k → (QubitSpace k →L[ℂ] QubitSpace k) :=
    fun i ↦ (z i • N i - (z i / 2) • (1 : QubitSpace k →ₗ[ℂ] QubitSpace k)).toContinuousLinearMap
  have hA_comm : ∀ i j : Fin k, Commute (A i) (A j) := fun i j ↦
    ContinuousLinearMap.ext fun ψ ↦ LinearMap.congr_fun
      ((((fermion_numOp_comm hcar i j).smul_left _).smul_right _).sub_right
        ((Commute.one_right _).smul_right _) |>.sub_left
        ((((Commute.one_left _).smul_left _).smul_right _).sub_right
          (((Commute.one_left _).smul_left _).smul_right _))).eq ψ
  have hexp_sum : NormedSpace.exp (∑ i : Fin k, A i) =
      ((List.finRange k).map fun i ↦ NormedSpace.exp (A i)).prod := by
    have hgen : ∀ l : List (Fin k),
        NormedSpace.exp (l.map A).sum = (l.map fun i ↦ NormedSpace.exp (A i)).prod := fun l ↦ by
      induction l with
      | nil => simp
      | cons i tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih]
        refine clm_exp_add_of_commute (by
          clear ih; induction tl with
          | nil => exact Commute.zero_right _
          | cons j tl' ih' => rw [List.map_cons, List.sum_cons]; exact (hA_comm i j).add_right ih')
    rw [← show (List.finRange k).toFinset = Finset.univ by ext i; simp,
      List.sum_toFinset A (List.nodup_finRange k), hgen]
  have hsingle : ∀ i : Fin k, NormedSpace.exp (A i) =
      (Complex.cosh (z i / 2) • (1 : QubitSpace k →ₗ[ℂ] QubitSpace k) +
        Complex.sinh (z i / 2) • P i).toContinuousLinearMap := fun i ↦ by
    have hNi : (N i).toContinuousLinearMap * (N i).toContinuousLinearMap =
        (N i).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun ψ ↦ LinearMap.congr_fun (fermion_numOp_sq hcar i) ψ
    rw [show A i = z i • (N i).toContinuousLinearMap - (z i / 2) • 1 from
        ContinuousLinearMap.ext fun _ ↦ by simp [A], exp_idempotent_shifted (z i) hNi]
    exact ContinuousLinearMap.ext fun _ ↦ by simp [P]
  have hprod_toLin : (NormedSpace.exp (∑ i : Fin k, A i)).toLinearMap =
      ((List.finRange k).map fun i ↦
        Complex.cosh (z i / 2) • (1 : QubitSpace k →ₗ[ℂ] QubitSpace k) +
          Complex.sinh (z i / 2) • P i).prod := by
    have hclm : ∀ l : List (QubitSpace k →ₗ[ℂ] QubitSpace k),
        (l.map LinearMap.toContinuousLinearMap).prod.toLinearMap = l.prod := fun l ↦ by
      induction l with
      | nil => exact LinearMap.ext fun _ ↦ rfl
      | cons hd tl ih =>
        rw [List.map_cons, List.prod_cons, List.prod_cons]
        exact LinearMap.ext fun ψ ↦ congrArg hd (LinearMap.congr_fun ih ψ)
    rw [hexp_sum]; simp_rw [hsingle]; rw [← hclm, List.map_map]; rfl
  have htr_nonempty : ∀ S : Finset (Fin k), S.Nonempty →
      LinearMap.trace ℂ (QubitSpace k) ((((List.finRange k).filter (· ∈ S)).map P).prod) = 0 := by
    intro S ⟨j, hjS⟩
    let T : QubitSpace k →ₗ[ℂ] QubitSpace k := c j + cdag j
    have hc2 : c j * c j = 0 := (smul_eq_zero.mp (by rw [two_smul]; exact hcar.anticomm_c j j :
      (2 : ℂ) • (c j * c j) = 0)).resolve_left (by norm_num)
    have hcdag2 : cdag j * cdag j = 0 :=
      (smul_eq_zero.mp (by rw [two_smul]; exact hcar.anticomm_dag j j :
        (2 : ℂ) • (cdag j * cdag j) = 0)).resolve_left (by norm_num)
    have ha : c j * cdag j + cdag j * c j = 1 := by simpa using hcar.anticomm_cdag j j
    have hanti : c j * cdag j = 1 - cdag j * c j := eq_sub_of_add_eq ha
    have hT2 : T * T = 1 := by
      calc (c j + cdag j) * (c j + cdag j)
          = c j * c j + (c j * cdag j + cdag j * c j) + cdag j * cdag j := by
              rw [add_mul, mul_add, mul_add]; abel
        _ = 1 := by rw [hc2, hcdag2, ha, zero_add, add_zero]
    have hTP_self : T * P j = -(P j * T) := by
      have hTN : T * N j = c j := by
        rw [add_mul, ← mul_assoc, hanti, ← mul_assoc, hcdag2, zero_mul, add_zero, sub_mul,
          one_mul, mul_assoc, hc2, mul_zero, sub_zero]
      have hNT : N j * T = cdag j := by
        rw [mul_add, mul_assoc, hc2, mul_zero, zero_add, mul_assoc, hanti, mul_sub, mul_one,
          ← mul_assoc, hcdag2, zero_mul, sub_zero]
      have hsum_TN : T * N j + N j * T = T := by rw [hTN, hNT]
      simp only [P, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      calc (2 : ℂ) • (T * N j) - T = (2 : ℂ) • (T * N j) - (T * N j + N j * T) := by rw [hsum_TN]
        _ = -((2 : ℂ) • (N j * T) - (T * N j + N j * T)) := by rw [two_smul, two_smul]; abel
        _ = -((2 : ℂ) • (N j * T) - T) := by rw [hsum_TN]
    have hTP_ne : ∀ i : Fin k, i ≠ j → Commute T (P i) := fun i hij ↦ by
      have h1 : c j * cdag i = -(cdag i * c j) :=
        eq_neg_of_add_eq_zero_left (by simpa [Ne.symm hij] using hcar.anticomm_cdag j i)
      have h2 := eq_neg_of_add_eq_zero_left (hcar.anticomm_c j i)
      have h3 := eq_neg_of_add_eq_zero_left (hcar.anticomm_dag j i)
      have h4 : cdag j * c i = -(c i * cdag j) :=
        eq_neg_of_add_eq_zero_right (by simpa [hij] using hcar.anticomm_cdag i j)
      have hcN : Commute (c j) (N i) := by
        rw [Commute, SemiconjBy]; dsimp only [N]
        rw [← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg, mul_assoc]
      have hdN : Commute (cdag j) (N i) := by
        rw [Commute, SemiconjBy]; dsimp only [N]
        rw [← mul_assoc, h3, neg_mul, mul_assoc, h4, mul_neg, neg_neg, mul_assoc]
      exact ((hcN.add_left hdN).smul_right (2 : ℂ)).sub_right (Commute.one_right T)
    have hT_anti_list : ∀ l : List (Fin k), l.Nodup → j ∈ l →
        T * (l.map P).prod = -((l.map P).prod * T) := fun l ↦ by
      induction l with
      | nil => intro _ hj; simp at hj
      | cons a tl ih =>
        intro hnd hj; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hj with rfl | hjtl
        · have hcomm_tl : Commute T (tl.map P).prod := Commute.list_prod_right _ _ fun Q hQ ↦ by
            rcases List.mem_map.mp hQ with ⟨i, hi, rfl⟩
            exact hTP_ne i fun h ↦ hnd.1 (h ▸ hi)
          rw [← mul_assoc, hTP_self, neg_mul, mul_assoc, hcomm_tl.eq, mul_assoc]
        · rw [← mul_assoc, (hTP_ne a fun h ↦ hnd.1 (h ▸ hjtl)).eq, mul_assoc,
            ih hnd.2 hjtl, mul_neg, mul_assoc]
    let Q := (((List.finRange k).filter (· ∈ S)).map P).prod
    have hTQ : T * Q = -(Q * T) := hT_anti_list _ ((List.nodup_finRange k).filter _)
      (List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hjS]⟩)
    have htr : LinearMap.trace ℂ (QubitSpace k) Q = -LinearMap.trace ℂ (QubitSpace k) Q := by
      calc LinearMap.trace ℂ (QubitSpace k) Q
          = -LinearMap.trace ℂ (QubitSpace k) (T * (Q * T)) := by
              rw [← map_neg, ← mul_neg, ← hTQ, ← mul_assoc, hT2, one_mul]
        _ = -LinearMap.trace ℂ (QubitSpace k) Q := by
              rw [LinearMap.trace_mul_comm ℂ T (Q * T), mul_assoc, hT2, mul_one]
    linear_combination (1 / 2 : ℂ) * htr
  rw [hprod_toLin, list_prod_add_smul (fun i ↦ Complex.cosh (z i / 2))
    (fun i ↦ Complex.sinh (z i / 2)) P (List.finRange k) (List.nodup_finRange k), map_sum,
    show (List.finRange k).toFinset = Finset.univ by ext i; simp, Finset.powerset_univ,
    Finset.sum_eq_single (∅ : Finset (Fin k))]
  · rw [Finset.sdiff_empty, Finset.prod_empty, mul_one,
      show (List.finRange k).filter (fun x ↦ decide (x ∈ (∅ : Finset (Fin k)))) = [] by
        rw [List.filter_eq_nil_iff]; simp,
      List.map_nil, List.prod_nil, map_smul, smul_eq_mul, trace_one_qubitSpace,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  · intro S _ hSne
    rw [map_smul, smul_eq_mul, htr_nonempty S (Finset.nonempty_iff_ne_empty.mpr hSne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Eigenvalue form of the all-orders fermionic trace formula (eq. 6157 of `arXiv:2504.09661v1`). -/
theorem trace_exp_fermion_log_rho {k : ℕ}
    {c cdag : Fin k → (QubitSpace k →ₗ[ℂ] QubitSpace k)}
    (hcar : IsFermionicCAR c cdag) (ρ : Fin k → ℂ) :
    LinearMap.trace ℂ (QubitSpace k)
      (NormedSpace.exp (∑ i : Fin k,
        (Complex.log (ρ i) • (cdag i * c i) -
          (Complex.log (ρ i) / 2) •
            (1 : QubitSpace k →ₗ[ℂ] QubitSpace k)).toContinuousLinearMap)).toLinearMap =
      ∏ i : Fin k,
        (Complex.exp (Complex.log (ρ i) / 2) + Complex.exp (-(Complex.log (ρ i) / 2))) := by
  rw [trace_exp_fermion_all_orders hcar (fun i ↦ Complex.log (ρ i))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.cosh]; ring

/-! ### 2. Single-Bond & Single-Row Spinor Conjugation (Subsection 8.3, eqs. 6171–6218) -/

/-- Single-bond spinor conjugation on the first endpoint $\gamma_x$ (eq. 6174 of
`arXiv:2504.09661v1`). -/
theorem vergelesBondRot_conj_first {k : ℕ} {x y : Fin (2 * k)} (hxy : x ≠ y) (θ : ℝ) :
    kaufmanPlaneRot k x y (-(vergelesPsi θ : ℂ)) * kaufmanGamma k x * vergelesBondRot k x y θ =
      (Real.cos (vergelesPsi θ) : ℂ) • kaufmanGamma k x +
        (Real.sin (vergelesPsi θ) : ℂ) • kaufmanGamma k y := by
  rw [vergelesBondRot_eq_kaufmanPlaneRot]
  have h := kaufmanPlaneRot_conj_first hxy (-(vergelesPsi θ : ℂ))
  rwa [neg_neg, Complex.cos_neg, Complex.sin_neg, neg_smul, sub_neg_eq_add,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h

/-- Single-bond spinor conjugation on the second endpoint $\gamma_y$ (eq. 6180 of
`arXiv:2504.09661v1`). -/
theorem vergelesBondRot_conj_second {k : ℕ} {x y : Fin (2 * k)} (hxy : x ≠ y) (θ : ℝ) :
    kaufmanPlaneRot k x y (-(vergelesPsi θ : ℂ)) * kaufmanGamma k y * vergelesBondRot k x y θ =
      (Real.cos (vergelesPsi θ) : ℂ) • kaufmanGamma k y -
        (Real.sin (vergelesPsi θ) : ℂ) • kaufmanGamma k x := by
  rw [vergelesBondRot_eq_kaufmanPlaneRot]
  have h := kaufmanPlaneRot_conj_second hxy (-(vergelesPsi θ : ℂ))
  rwa [neg_neg, Complex.cos_neg, Complex.sin_neg, neg_smul, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, add_comm, ← sub_eq_add_neg] at h

/-- Single-bond spinor conjugation fixes every generator $\gamma_z$ with $z \ne x, y$
(eq. 6185 of `arXiv:2504.09661v1`). -/
theorem vergelesBondRot_conj_other {k : ℕ} {x y z : Fin (2 * k)} (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (θ : ℝ) :
    kaufmanPlaneRot k x y (-(vergelesPsi θ : ℂ)) * kaufmanGamma k z * vergelesBondRot k x y θ =
      kaufmanGamma k z := by
  rw [vergelesBondRot_eq_kaufmanPlaneRot]
  have h := kaufmanPlaneRot_conj_other hxy hzx hzy (-(vergelesPsi θ : ℂ))
  rwa [neg_neg] at h

/-- Single-cell spinor factor $U_j = V_j H_j$ at column $j$ of a horizontal strip. -/
noncomputable def vergelesCellOp {k L : ℕ} (bot : Fin (L + 1) → Fin (2 * k))
    (top : Fin L → Fin (2 * k)) (θ : ℝ) (j : Fin L) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  vergelesBondRot k (bot j.castSucc) (top j) θ *
    vergelesBondRot k (bot j.castSucc) (bot j.succ) θ

/-- Inverse/adjoint of `vergelesCellOp` for distinct endpoints. -/
noncomputable def vergelesCellOpAdj {k L : ℕ} (bot : Fin (L + 1) → Fin (2 * k))
    (top : Fin L → Fin (2 * k)) (θ : ℝ) (j : Fin L) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  kaufmanPlaneRot k (bot j.castSucc) (bot j.succ) (-(vergelesPsi θ : ℂ)) *
    kaufmanPlaneRot k (bot j.castSucc) (top j) (-(vergelesPsi θ : ℂ))

/-- Single-row Vergeles spinor product $\mathscr{U}^{(n)} = \prod_{j=0}^{L-1} U_j$ on a finite
strip of $L$ cells (eq. 5942 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesRowOp {k L : ℕ} (bot : Fin (L + 1) → Fin (2 * k))
    (top : Fin L → Fin (2 * k)) (θ : ℝ) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  ((List.finRange L).map (vergelesCellOp bot top θ)).prod

/-- Adjoint/inverse single-row Vergeles spinor product $\mathscr{U}^{(n)\dagger}$. -/
noncomputable def vergelesRowOpAdj {k L : ℕ} (bot : Fin (L + 1) → Fin (2 * k))
    (top : Fin L → Fin (2 * k)) (θ : ℝ) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  ((List.finRange L).reverse.map (vergelesCellOpAdj bot top θ)).prod

private lemma mul_conj_assoc {M : Type*} [Semigroup M] (a b x c d : M) :
    (a * b) * x * (c * d) = a * (b * x * c) * d := by simp [mul_assoc]

private lemma vergelesCellOp_conj_other {k L : ℕ} {bot : Fin (L + 1) → Fin (2 * k)}
    {top : Fin L → Fin (2 * k)} (hbot : Function.Injective bot)
    (hdisj : ∀ a b, bot a ≠ top b) (θ : ℝ) (j : Fin L) {z : Fin (2 * k)}
    (hz1 : z ≠ bot j.castSucc) (hz2 : z ≠ bot j.succ) (hz3 : z ≠ top j) :
    vergelesCellOpAdj bot top θ j * kaufmanGamma k z * vergelesCellOp bot top θ j =
      kaufmanGamma k z := by
  have hbt := hdisj j.castSucc j; have hbb := hbot.ne (Fin.castSucc_lt_succ (i := j)).ne
  unfold vergelesCellOpAdj vergelesCellOp
  rw [mul_conj_assoc, vergelesBondRot_conj_other hbt hz1 hz3,
    vergelesBondRot_conj_other hbb hz1 hz2]

private lemma vergelesCellList_conj_fixed {k L : ℕ} {bot : Fin (L + 1) → Fin (2 * k)}
    {top : Fin L → Fin (2 * k)} (hbot : Function.Injective bot)
    (hdisj : ∀ a b, bot a ≠ top b) (θ : ℝ) (l : List (Fin L)) (z : Fin (2 * k))
    (hz : ∀ i ∈ l, z ≠ bot i.castSucc ∧ z ≠ bot i.succ ∧ z ≠ top i) :
    (l.reverse.map (vergelesCellOpAdj bot top θ)).prod * kaufmanGamma k z *
      (l.map (vergelesCellOp bot top θ)).prod = kaufmanGamma k z := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := hz a List.mem_cons_self
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one]
    rw [mul_conj_assoc, vergelesCellOp_conj_other hbot hdisj θ a ha.1 ha.2.1 ha.2.2]
    exact ih fun i hi ↦ hz i (List.mem_cons_of_mem a hi)

private lemma vergelesCellOp_conj_bot_here {k L : ℕ} {bot : Fin (L + 1) → Fin (2 * k)}
    {top : Fin L → Fin (2 * k)} (hbot : Function.Injective bot)
    (hdisj : ∀ a b, bot a ≠ top b) (θ : ℝ) (j : Fin L) :
    vergelesCellOpAdj bot top θ j * kaufmanGamma k (bot j.castSucc) *
        vergelesCellOp bot top θ j =
      (Real.cos (vergelesPsi θ) ^ 2 : ℂ) • kaufmanGamma k (bot j.castSucc) +
        (Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ) : ℂ) • kaufmanGamma k (bot j.succ) +
        (Real.sin (vergelesPsi θ) : ℂ) • kaufmanGamma k (top j) := by
  have hbt := hdisj j.castSucc j; have hbb := hbot.ne (Fin.castSucc_lt_succ (i := j)).ne
  have htb := (hdisj j.succ j).symm; unfold vergelesCellOpAdj vergelesCellOp
  rw [mul_conj_assoc, vergelesBondRot_conj_first hbt, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, vergelesBondRot_conj_first hbb,
    vergelesBondRot_conj_other hbb hbt.symm htb, smul_add, smul_smul, smul_smul]
  congr 2 <;> [skip; congr 1] <;> ring

private lemma finRange_take_lt {L m : ℕ} {i : Fin L} (hi : i ∈ (List.finRange L).take m) :
    i.val < m := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
  have : t < m := by simp at ht; omega
  simpa [List.getElem_take, List.getElem_finRange]

private lemma finRange_drop_ge {L m : ℕ} {i : Fin L} (hi : i ∈ (List.finRange L).drop m) :
    m ≤ i.val := by
  obtain ⟨t, _, rfl⟩ := List.mem_iff_getElem.mp hi
  simp [List.getElem_drop, List.getElem_finRange]

private lemma finRange_drop_eq_cons {L m : ℕ} (hm : m < L) :
    (List.finRange L).drop m = ⟨m, hm⟩ :: (List.finRange L).drop (m + 1) := by
  have h := (List.cons_getElem_drop_succ (l := List.finRange L) (n := m) (h := by simp [hm])).symm
  rwa [List.getElem_finRange] at h

private lemma finRange_split {L m : ℕ} (hm : m < L) :
    List.finRange L = (List.finRange L).take m ++ [⟨m, hm⟩] ++ (List.finRange L).drop (m + 1) := by
  conv_lhs => rw [← List.take_append_drop m (List.finRange L), finRange_drop_eq_cons hm]
  simp

private lemma vergelesRowSuffix_conj_bot {k L : ℕ} {bot : Fin (L + 1) → Fin (2 * k)}
    {top : Fin L → Fin (2 * k)} (hbot : Function.Injective bot)
    (htop : Function.Injective top) (hdisj : ∀ a b, bot a ≠ top b) (θ : ℝ) :
    ∀ (r m : ℕ) (hm : m + r = L),
      let suf : List (Fin L) := (List.finRange L).drop m
      (suf.reverse.map (vergelesCellOpAdj bot top θ)).prod *
        kaufmanGamma k (bot ⟨m, by omega⟩) * (suf.map (vergelesCellOp bot top θ)).prod =
      (∑ t : Fin r,
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ t.val *
          Real.cos (vergelesPsi θ) ^ 2 : ℝ) : ℂ) • kaufmanGamma k (bot ⟨m + t.val, by omega⟩)) +
      (∑ t : Fin r,
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ t.val *
          Real.sin (vergelesPsi θ) : ℝ) : ℂ) • kaufmanGamma k (top ⟨m + t.val, by omega⟩)) +
      (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ r : ℝ) : ℂ) •
        kaufmanGamma k (bot ⟨L, by omega⟩) := by
  intro r; induction r with
  | zero =>
    intro m hm; obtain rfl : m = L := by omega
    dsimp only; rw [List.drop_eq_nil_of_le (by simp)]; simp
  | succ r ih =>
    intro m hm; have hmL : m < L := by omega
    let j : Fin L := ⟨m, hmL⟩
    have hf1 := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).drop (m + 1))
      (bot j.castSucc) fun i hi ↦ have := finRange_drop_ge hi
        ⟨hbot.ne (by simp [Fin.ext_iff, j]; omega),
          hbot.ne (by simp [Fin.ext_iff, j]; omega), hdisj _ _⟩
    have hf2 := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).drop (m + 1))
      (top j) fun i hi ↦ have := finRange_drop_ge hi
        ⟨(hdisj _ _).symm, (hdisj _ _).symm, htop.ne (by simp [Fin.ext_iff, j]; omega)⟩
    have hj_cs : j.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    have hj_sc : j.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
    dsimp only; rw [finRange_drop_eq_cons hmL]
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one]
    rw [mul_conj_assoc, ← hj_cs, vergelesCellOp_conj_bot_here hbot hdisj θ j]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hf1, hf2]
    rw [hj_cs, hj_sc, ih (m + 1) (by omega), smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero, smul_smul,
      Complex.ofReal_pow, Complex.ofReal_mul]
    set s : ℂ := (Real.sin (vergelesPsi θ) : ℂ)
    set c : ℂ := (Real.cos (vergelesPsi θ) : ℂ)
    have hb : ∀ t : Fin r, (s * c * ((s * c) ^ t.val * c ^ 2)) •
        kaufmanGamma k (bot ⟨m + 1 + t.val, by omega⟩) = ((s * c) ^ (t.val + 1) * c ^ 2) •
        kaufmanGamma k (bot ⟨m + (t.val + 1), by omega⟩) := fun t ↦ by
      rw [show (⟨m + 1 + t.val, by omega⟩ : Fin (L + 1)) = ⟨m + (t.val + 1), by omega⟩ from
        Fin.ext (by dsimp; omega)]; congr 1; ring
    have ht : ∀ t : Fin r, (s * c * ((s * c) ^ t.val * s)) •
        kaufmanGamma k (top ⟨m + 1 + t.val, by omega⟩) = ((s * c) ^ (t.val + 1) * s) •
        kaufmanGamma k (top ⟨m + (t.val + 1), by omega⟩) := fun t ↦ by
      rw [show (⟨m + 1 + t.val, by omega⟩ : Fin L) = ⟨m + (t.val + 1), by omega⟩ from
        Fin.ext (by dsimp; omega)]; congr 1; ring
    simp_rw [hb, ht]
    rw [show (⟨m, hmL⟩ : Fin L) = j from rfl,
      show s * c * (s * c) ^ r = (s * c) ^ (r + 1) by rw [pow_succ']]; abel

/-- **Exact single-row conjugation of a bottom-row generator $\gamma_{m, n}$** (eqs. 6194, 6200,
6201 of `arXiv:2504.09661v1`). -/
theorem vergelesRowOp_conj_bot {k L : ℕ} {bot : Fin (L + 1) → Fin (2 * k)}
    {top : Fin L → Fin (2 * k)} (hbot : Function.Injective bot)
    (htop : Function.Injective top) (hdisj : ∀ a b, bot a ≠ top b) (θ : ℝ)
    {m : ℕ} (hm0 : 0 < m) (hmL : m < L) :
    vergelesRowOpAdj bot top θ * kaufmanGamma k (bot ⟨m, by omega⟩) *
        vergelesRowOp bot top θ =
      (-(Real.sin (vergelesPsi θ) : ℂ)) • kaufmanGamma k (bot ⟨m - 1, by omega⟩) +
      (∑ t : Fin (L - m),
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ t.val *
          Real.cos (vergelesPsi θ) ^ 3 : ℝ) : ℂ) • kaufmanGamma k (bot ⟨m + t.val, by omega⟩)) +
      (∑ t : Fin (L - m),
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ (t.val + 1) : ℝ) : ℂ) •
          kaufmanGamma k (top ⟨m + t.val, by omega⟩)) +
      ((Real.cos (vergelesPsi θ) *
        (Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ (L - m) : ℝ) : ℂ) •
        kaufmanGamma k (bot ⟨L, by omega⟩) := by
  let jPrev : Fin L := ⟨m - 1, by omega⟩
  have hsplit : List.finRange L =
      (List.finRange L).take (m - 1) ++ [jPrev] ++ (List.finRange L).drop m := by
    simpa [jPrev, show m - 1 + 1 = m by omega] using finRange_split (L := L) (m := m - 1) (by omega)
  have hpre := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).take (m - 1))
    (bot ⟨m, by omega⟩) fun i hi ↦ have := finRange_take_lt hi
      ⟨hbot.ne (by simp [Fin.ext_iff]; omega), hbot.ne (by simp [Fin.ext_iff]; omega), hdisj _ _⟩
  have hfix_left := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).drop m)
    (bot ⟨m - 1, by omega⟩) fun i hi ↦ have := finRange_drop_ge hi
      ⟨hbot.ne (by simp [Fin.ext_iff]; omega), hbot.ne (by simp [Fin.ext_iff]; omega), hdisj _ _⟩
  have hcell_prev : vergelesCellOpAdj bot top θ jPrev * kaufmanGamma k (bot ⟨m, by omega⟩) *
        vergelesCellOp bot top θ jPrev =
      (Real.cos (vergelesPsi θ) : ℂ) • kaufmanGamma k (bot ⟨m, by omega⟩) -
        (Real.sin (vergelesPsi θ) : ℂ) • kaufmanGamma k (bot ⟨m - 1, by omega⟩) := by
    have hbt := hdisj jPrev.castSucc jPrev
    have hbb := hbot.ne (Fin.castSucc_lt_succ (i := jPrev)).ne
    have hj_sc : jPrev.succ = ⟨m, by omega⟩ := Fin.ext (by simp [jPrev]; omega)
    have hj_cs : jPrev.castSucc = ⟨m - 1, by omega⟩ := Fin.ext rfl
    unfold vergelesCellOpAdj vergelesCellOp; rw [← hj_sc, ← hj_cs, mul_conj_assoc,
      vergelesBondRot_conj_other hbt hbb.symm (hdisj _ _), vergelesBondRot_conj_second hbb]
  unfold vergelesRowOpAdj vergelesRowOp; rw [hsplit]
  simp only [List.reverse_append, List.map_append, List.prod_append, List.reverse_singleton,
    List.map_singleton, List.prod_singleton]
  rw [mul_conj_assoc, mul_conj_assoc, hpre, hcell_prev, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hfix_left,
    vergelesRowSuffix_conj_bot hbot htop hdisj θ (L - m) m (by omega)]
  simp only [smul_add, Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow, neg_smul]
  set s : ℂ := (Real.sin (vergelesPsi θ) : ℂ); set c : ℂ := (Real.cos (vergelesPsi θ) : ℂ)
  simp_rw [show ∀ t : Fin (L - m), c * ((s * c) ^ t.val * c ^ 2) = (s * c) ^ t.val * c ^ 3 by
      intro _; ring,
    show ∀ t : Fin (L - m), c * ((s * c) ^ t.val * s) = (s * c) ^ (t.val + 1) by intro _; ring]
  abel

/-- **Exact single-row conjugation of a top-row generator $\gamma_{m, n+1}$** (eqs. 6215–6217 of
`arXiv:2504.09661v1`). -/
theorem vergelesRowOp_conj_top {k L : ℕ} {bot : Fin (L + 1) → Fin (2 * k)}
    {top : Fin L → Fin (2 * k)} (hbot : Function.Injective bot)
    (htop : Function.Injective top) (hdisj : ∀ a b, bot a ≠ top b) (θ : ℝ)
    {m : ℕ} (hmL : m < L) :
    vergelesRowOpAdj bot top θ * kaufmanGamma k (top ⟨m, hmL⟩) *
        vergelesRowOp bot top θ =
      (Real.cos (vergelesPsi θ) : ℂ) • kaufmanGamma k (top ⟨m, hmL⟩) -
      (∑ t : Fin (L - m),
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ (t.val + 1) : ℝ) : ℂ) •
          kaufmanGamma k (bot ⟨m + t.val, by omega⟩)) -
      (∑ t : Fin (L - 1 - m),
        ((Real.sin (vergelesPsi θ) ^ 3 *
          (Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ t.val : ℝ) : ℂ) •
          kaufmanGamma k (top ⟨m + 1 + t.val, by omega⟩)) -
      ((Real.sin (vergelesPsi θ) ^ 2 *
        (Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ (L - 1 - m) : ℝ) : ℂ) •
        kaufmanGamma k (bot ⟨L, by omega⟩) := by
  let j : Fin L := ⟨m, hmL⟩
  have hpre := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).take m) (top j)
    fun i hi ↦ have := finRange_take_lt hi
      ⟨(hdisj _ _).symm, (hdisj _ _).symm, htop.ne (by simp [Fin.ext_iff, j]; omega)⟩
  have hfix_top := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).drop (m + 1))
    (top j) fun i hi ↦ have := finRange_drop_ge hi
      ⟨(hdisj _ _).symm, (hdisj _ _).symm, htop.ne (by simp [Fin.ext_iff, j]; omega)⟩
  have hfix_bot := vergelesCellList_conj_fixed hbot hdisj θ ((List.finRange L).drop (m + 1))
    (bot j.castSucc) fun i hi ↦ have := finRange_drop_ge hi
      ⟨hbot.ne (by simp [Fin.ext_iff, j]; omega),
        hbot.ne (by simp [Fin.ext_iff, j]; omega), hdisj _ _⟩
  have hcell_j : vergelesCellOpAdj bot top θ j * kaufmanGamma k (top j) *
        vergelesCellOp bot top θ j =
      (Real.cos (vergelesPsi θ) : ℂ) • kaufmanGamma k (top j) -
        (Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ) : ℂ) •
          kaufmanGamma k (bot j.castSucc) -
        (Real.sin (vergelesPsi θ) ^ 2 : ℂ) • kaufmanGamma k (bot j.succ) := by
    have hbt := hdisj j.castSucc j; have hbb := hbot.ne (Fin.castSucc_lt_succ (i := j)).ne
    have htb := (hdisj j.succ j).symm; unfold vergelesCellOpAdj vergelesCellOp
    rw [mul_conj_assoc, vergelesBondRot_conj_second hbt, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, vergelesBondRot_conj_other hbb hbt.symm htb,
      vergelesBondRot_conj_first hbb, smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub]
    congr 2; ring
  have hj_sc : j.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
  have hj_cs : j.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
  have hsum_split : (∑ t : Fin (L - m),
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ (t.val + 1) : ℝ) : ℂ) •
          kaufmanGamma k (bot ⟨m + t.val, by omega⟩)) =
      ((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ) : ℝ) : ℂ) •
        kaufmanGamma k (bot ⟨m, by omega⟩) +
      ∑ t : Fin (L - 1 - m),
        (((Real.sin (vergelesPsi θ) * Real.cos (vergelesPsi θ)) ^ (t.val + 2) : ℝ) : ℂ) •
          kaufmanGamma k (bot ⟨m + 1 + t.val, by omega⟩) := by
    let e : Fin (L - 1 - m + 1) ≃ Fin (L - m) := finCongr (by omega)
    rw [← e.sum_comp, Fin.sum_univ_succ]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, zero_add, pow_one,
      add_zero]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (⟨m + (t.val + 1), by omega⟩ : Fin (L + 1)) = ⟨m + 1 + t.val, by omega⟩ from
      Fin.ext (by dsimp; omega)]
  unfold vergelesRowOpAdj vergelesRowOp; rw [finRange_split hmL]
  simp only [List.reverse_append, List.map_append, List.prod_append, List.reverse_singleton,
    List.map_singleton, List.prod_singleton]
  rw [mul_conj_assoc, mul_conj_assoc, hpre, hcell_j, mul_sub, sub_mul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    hfix_top, hfix_bot, hj_sc,
    vergelesRowSuffix_conj_bot hbot htop hdisj θ (L - 1 - m) (m + 1) (by omega), hsum_split]
  simp only [smul_add, Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow, hj_cs]
  set s : ℂ := (Real.sin (vergelesPsi θ) : ℂ); set c : ℂ := (Real.cos (vergelesPsi θ) : ℂ)
  simp_rw [show ∀ t : Fin (L - 1 - m), s ^ 2 * ((s * c) ^ t.val * c ^ 2) = (s * c) ^ (t.val + 2) by
      intro _; ring,
    show ∀ t : Fin (L - 1 - m), s ^ 2 * ((s * c) ^ t.val * s) = s ^ 3 * (s * c) ^ t.val by
      intro _; ring]
  rw [show (⟨m, hmL⟩ : Fin L) = j from rfl]; abel

/-! ### 3. Row Fourier Block, Unitarity, Vertical Product & 2D Eigenvalues (Subsection 8.3) -/

/-- Row Fourier block entry $a_p = (\cos\psi - e^{-ip}\sin\psi) / (1 - e^{ip}\sin\psi\cos\psi)$
(eq. 6271 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesAp (ψ p : ℝ) : ℂ :=
  ((Real.cos ψ : ℂ) - Complex.exp (-(p : ℂ) * I) * (Real.sin ψ : ℂ)) /
    (1 - Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ))

/-- Row Fourier block entry $b_p = (\sin\psi\cos\psi) / (1 - e^{ip}\sin\psi\cos\psi)$
(eq. 6272 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesBp (ψ p : ℝ) : ℂ :=
  ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) /
    (1 - Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ))

/-- Row Fourier block entry $c_p = (\cos\psi - e^{ip}\sin\psi) / (1 - e^{ip}\sin\psi\cos\psi)$
(eq. 6273 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesCp (ψ p : ℝ) : ℂ :=
  ((Real.cos ψ : ℂ) - Complex.exp ((p : ℂ) * I) * (Real.sin ψ : ℂ)) /
    (1 - Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ))

/-- $2 \times 2$ row Fourier transfer block $\begin{pmatrix} a_p & b_p \\ -b_p & c_p \end{pmatrix}$
(eq. 6259 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesRowBlock (ψ p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![vergelesAp ψ p, vergelesBp ψ p; -vergelesBp ψ p, vergelesCp ψ p]

private lemma norm_exp_mul_sin_cos_le_half (ψ p : ℝ) :
    ‖Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)‖ ≤ 1 / 2 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    show Real.sin ψ * Real.cos ψ = Real.sin (2 * ψ) / 2 by rw [Real.sin_two_mul]; ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [Real.abs_sin_le_one (2 * ψ)]

/-- The common row-Fourier denominator $1 - e^{ip}\sin\psi\cos\psi$ never vanishes. -/
theorem vergelesRowDenom_ne_zero (ψ p : ℝ) :
    1 - Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) ≠ 0 := fun h ↦ by
  have hn := congrArg norm (sub_eq_zero.mp h).symm; rw [norm_one] at hn
  linarith [norm_exp_mul_sin_cos_le_half ψ p]

private lemma exp_neg_mul_exp_ofReal_I (x : ℝ) :
    Complex.exp (-((x : ℂ) * I)) * Complex.exp ((x : ℂ) * I) = 1 := by
  rw [← Complex.exp_add]; simp

/-- Fourier sum of the bottom-to-bottom bulk row matrix elements equals $a_p$ (eq. 6271). -/
theorem vergelesRowFourier_hasSum_ap (ψ p : ℝ) :
    HasSum (fun m : ℕ ↦
        (((Real.sin ψ * Real.cos ψ) ^ m * Real.cos ψ ^ 3 : ℝ) : ℂ) *
          Complex.exp (((m : ℝ) * p : ℝ) * I))
      (vergelesAp ψ p + (Real.sin ψ : ℂ) * Complex.exp (-(p : ℂ) * I)) := by
  let r : ℂ := Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
  have hr : ‖r‖ < 1 := lt_of_le_of_lt (norm_exp_mul_sin_cos_le_half ψ p) (by norm_num)
  rw [show (fun m : ℕ ↦ (((Real.sin ψ * Real.cos ψ) ^ m * Real.cos ψ ^ 3 : ℝ) : ℂ) *
        Complex.exp (((m : ℝ) * p : ℝ) * I)) = fun m : ℕ ↦ ((Real.cos ψ : ℂ) ^ 3) * r ^ m by
      ext m; simp only [r, mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [show (m : ℂ) * ((p : ℂ) * I) = ((m : ℂ) * (p : ℂ)) * I by ring]; ring]
  have hsum := (hasSum_geometric_of_norm_lt_one hr).mul_left ((Real.cos ψ : ℂ) ^ 3)
  have hval : (Real.cos ψ : ℂ) ^ 3 * (1 - r)⁻¹ =
      vergelesAp ψ p + (Real.sin ψ : ℂ) * Complex.exp (-(p : ℂ) * I) := by
    have hd : 1 - r ≠ 0 := vergelesRowDenom_ne_zero ψ p
    have hpyth : (Real.sin ψ : ℂ) ^ 2 + (Real.cos ψ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq ψ
    unfold vergelesAp; change _ = _ / (1 - r) + _; field_simp [hd]
    simp only [r, Complex.ofReal_mul]
    linear_combination (Real.cos ψ : ℂ) * hpyth +
      (Real.sin ψ : ℂ) ^ 2 * (Real.cos ψ : ℂ) * exp_neg_mul_exp_ofReal_I p
  rwa [hval] at hsum

/-- Fourier sum of the bottom-to-top bulk row matrix elements equals $b_p$ (eq. 6272). -/
theorem vergelesRowFourier_hasSum_bp (ψ p : ℝ) :
    HasSum (fun m : ℕ ↦
        (((Real.sin ψ * Real.cos ψ) ^ (m + 1) : ℝ) : ℂ) *
          Complex.exp (((m : ℝ) * p : ℝ) * I))
      (vergelesBp ψ p) := by
  let r : ℂ := Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
  have hr : ‖r‖ < 1 := lt_of_le_of_lt (norm_exp_mul_sin_cos_le_half ψ p) (by norm_num)
  rw [show (fun m : ℕ ↦ (((Real.sin ψ * Real.cos ψ) ^ (m + 1) : ℝ) : ℂ) *
        Complex.exp (((m : ℝ) * p : ℝ) * I)) =
      fun m : ℕ ↦ ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) * r ^ m by
      ext m; simp only [r, mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [show (m : ℂ) * ((p : ℂ) * I) = ((m : ℂ) * (p : ℂ)) * I by ring, pow_succ']; ring]
  simpa [vergelesBp, r, div_eq_mul_inv] using
    (hasSum_geometric_of_norm_lt_one hr).mul_left ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)

/-- Fourier sum of the top-to-top bulk row matrix elements equals $c_p$ (eq. 6273). -/
theorem vergelesRowFourier_hasSum_cp (ψ p : ℝ) :
    HasSum (fun m : ℕ ↦
        ((-(Real.sin ψ ^ 3 * (Real.sin ψ * Real.cos ψ) ^ m) : ℝ) : ℂ) *
          Complex.exp ((((m + 1 : ℕ) : ℝ) * p : ℝ) * I))
      (vergelesCp ψ p - (Real.cos ψ : ℂ)) := by
  let r : ℂ := Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
  have hr : ‖r‖ < 1 := lt_of_le_of_lt (norm_exp_mul_sin_cos_le_half ψ p) (by norm_num)
  rw [show (fun m : ℕ ↦ ((-(Real.sin ψ ^ 3 * (Real.sin ψ * Real.cos ψ) ^ m) : ℝ) : ℂ) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * p : ℝ) * I)) =
      fun m : ℕ ↦ (-(Real.sin ψ : ℂ) ^ 3 * Complex.exp ((p : ℂ) * I)) * r ^ m by
      ext m; simp only [r, mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [show ((m : ℂ) + 1) * (p : ℂ) * I = (p : ℂ) * I + (m : ℂ) * ((p : ℂ) * I) by ring,
        Complex.exp_add]; ring]
  have hsum := (hasSum_geometric_of_norm_lt_one hr).mul_left
    (-(Real.sin ψ : ℂ) ^ 3 * Complex.exp ((p : ℂ) * I))
  have hval : (-(Real.sin ψ : ℂ) ^ 3 * Complex.exp ((p : ℂ) * I)) * (1 - r)⁻¹ =
      vergelesCp ψ p - (Real.cos ψ : ℂ) := by
    have hd : 1 - r ≠ 0 := vergelesRowDenom_ne_zero ψ p
    have hpyth : (Real.sin ψ : ℂ) ^ 2 + (Real.cos ψ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq ψ
    unfold vergelesCp; change _ = _ / (1 - r) - _; field_simp [hd]
    simp only [r, Complex.ofReal_mul]
    linear_combination -Complex.exp ((p : ℂ) * I) * (Real.sin ψ : ℂ) * hpyth
  rwa [hval] at hsum

private lemma conj_exp_ofReal_mul_I (x : ℝ) :
    starRingEnd ℂ (Complex.exp ((x : ℂ) * I)) = Complex.exp (-((x : ℂ) * I)) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

private lemma conj_exp_neg_ofReal_mul_I (x : ℝ) :
    starRingEnd ℂ (Complex.exp (-(x : ℂ) * I)) = Complex.exp ((x : ℂ) * I) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

private lemma vergelesRowDenom_conj_ne_zero (ψ p : ℝ) :
    1 - Complex.exp (-((p : ℂ) * I)) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) ≠ 0 := by
  simpa [neg_mul] using vergelesRowDenom_ne_zero ψ (-p)

/-- First unitarity relation $a_p \overline{a_p} + b_p \overline{b_p} = 1$ (eqs. 6282–6284). -/
theorem vergelesAp_mul_conj_add_vergelesBp (ψ p : ℝ) :
    vergelesAp ψ p * starRingEnd ℂ (vergelesAp ψ p) +
      vergelesBp ψ p * starRingEnd ℂ (vergelesBp ψ p) = 1 := by
  unfold vergelesAp vergelesBp
  have hpyth : (Real.cos ψ : ℂ) ^ 2 + (Real.sin ψ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ψ
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, conj_exp_neg_ofReal_mul_I,
    conj_exp_ofReal_mul_I]
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
    div_eq_one_iff_eq (mul_ne_zero (vergelesRowDenom_ne_zero ψ p)
      (vergelesRowDenom_conj_ne_zero ψ p))]
  simp only [Complex.ofReal_mul, neg_mul]
  linear_combination hpyth +
    ((Real.sin ψ : ℂ) ^ 2 - (Real.sin ψ : ℂ) ^ 2 * (Real.cos ψ : ℂ) ^ 2) *
      exp_neg_mul_exp_ofReal_I p

/-- Second unitarity relation $c_p \overline{c_p} + b_p \overline{b_p} = 1$ (eqs. 6285–6288). -/
theorem vergelesCp_mul_conj_add_vergelesBp (ψ p : ℝ) :
    vergelesCp ψ p * starRingEnd ℂ (vergelesCp ψ p) +
      vergelesBp ψ p * starRingEnd ℂ (vergelesBp ψ p) = 1 := by
  unfold vergelesCp vergelesBp
  have hpyth : (Real.cos ψ : ℂ) ^ 2 + (Real.sin ψ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ψ
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, conj_exp_ofReal_mul_I]
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
    div_eq_one_iff_eq (mul_ne_zero (vergelesRowDenom_ne_zero ψ p)
      (vergelesRowDenom_conj_ne_zero ψ p))]
  simp only [Complex.ofReal_mul]
  linear_combination hpyth +
    ((Real.sin ψ : ℂ) ^ 2 - (Real.sin ψ : ℂ) ^ 2 * (Real.cos ψ : ℂ) ^ 2) *
      exp_neg_mul_exp_ofReal_I p

/-- Off-diagonal orthogonality relations (eq. 6289 of `arXiv:2504.09661v1`). -/
theorem vergelesRowBlock_offdiag_orthog (ψ p : ℝ) :
    -starRingEnd ℂ (vergelesAp ψ p) * vergelesBp ψ p +
        vergelesCp ψ p * starRingEnd ℂ (vergelesBp ψ p) = 0 ∧
      -starRingEnd ℂ (vergelesCp ψ p) * vergelesBp ψ p +
        vergelesAp ψ p * starRingEnd ℂ (vergelesBp ψ p) = 0 := by
  unfold vergelesAp vergelesBp vergelesCp
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, conj_exp_neg_ofReal_mul_I,
    conj_exp_ofReal_mul_I]
  simp only [neg_mul]; constructor <;> ring

/-- Unitarity of the $2 \times 2$ row Fourier block $B_p$. -/
theorem vergelesRowBlock_unitary (ψ p : ℝ) :
    (vergelesRowBlock ψ p)ᴴ * vergelesRowBlock ψ p = 1 ∧
      vergelesRowBlock ψ p * (vergelesRowBlock ψ p)ᴴ = 1 := by
  have ha := vergelesAp_mul_conj_add_vergelesBp ψ p
  have hc := vergelesCp_mul_conj_add_vergelesBp ψ p
  obtain ⟨ho1, _⟩ := vergelesRowBlock_offdiag_orthog ψ p
  have h1 : (vergelesRowBlock ψ p)ᴴ * vergelesRowBlock ψ p = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [vergelesRowBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination ha
    · linear_combination -ho1
    · have h10 := congrArg (starRingEnd ℂ) ho1
      simp only [map_add, map_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        map_zero] at h10
      linear_combination -h10
    · linear_combination hc
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Embedding a $2 \times 2$ block $B = \begin{pmatrix} a & b \\ -b & c \end{pmatrix}$ at adjacent
row indices `(n, n + 1)` of an `(L + 1) × (L + 1)` matrix (eq. 6259). -/
def vergelesVertEmbed (L : ℕ) (a b c : ℂ) (n : Fin L) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = n.castSucc ∧ j = n.castSucc then a
    else if i = n.castSucc ∧ j = n.succ then b
    else if i = n.succ ∧ j = n.castSucc then -b
    else if i = n.succ ∧ j = n.succ then c
    else if i = j then 1
    else 0

/-- Ordered vertical product $\mathscr{O}_p = \prod_{n=0}^{L-1} \mathscr{O}_p^{(n)}$ (eq. 6294). -/
def vergelesVertProd (L : ℕ) (a b c : ℂ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  ((List.finRange L).map (vergelesVertEmbed L a b c)).prod

private lemma vecMul_vergelesVertEmbed (L : ℕ) (a b c : ℂ) (n : Fin L)
    (v : Fin (L + 1) → ℂ) (j : Fin (L + 1)) :
    (v ᵥ* vergelesVertEmbed L a b c n) j =
      if j = n.castSucc then v n.castSucc * a + v n.succ * (-b)
      else if j = n.succ then v n.castSucc * b + v n.succ * c
      else v j := by
  have hne : n.castSucc ≠ n.succ := (Fin.castSucc_lt_succ (i := n)).ne
  simp only [Matrix.vecMul, dotProduct, vergelesVertEmbed, Matrix.of_apply]
  split_ifs with hj1 hj2
  · subst hj1
    rw [Finset.sum_eq_add n.castSucc n.succ hne (fun _ _ ⟨h1, h2⟩ ↦ by simp [h1, h2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hne.symm]
  · subst hj2
    rw [Finset.sum_eq_add n.castSucc n.succ hne (fun _ _ ⟨h1, h2⟩ ↦ by simp [h1, h2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hne.symm]
  · rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [hj1, hj2, h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hj1, hj2]

/-- **Exact finite vertical matrix product entries** (eqs. 6298–6304 of `arXiv:2504.09661v1`). -/
theorem vergelesVertProd_apply (L : ℕ) (a b c : ℂ) {n : ℕ} (hn0 : 0 < n) (hnL : n < L)
    (j : Fin (L + 1)) :
    vergelesVertProd L a b c ⟨n, by omega⟩ j =
      if j.val + 1 < n then 0
      else if j.val + 1 = n then -b
      else if j.val < L then c * b ^ (j.val - n) * a
      else c * b ^ (L - n) := by
  have hprefix : ∀ (k : ℕ) (_hk : k ≤ L) (j : Fin (L + 1)),
      ((List.finRange L).take k |>.map (vergelesVertEmbed L a b c)).prod ⟨n, by omega⟩ j =
        if k < n then (if j.val = n then 1 else 0)
        else if j.val + 1 < n then 0
        else if j.val + 1 = n then -b
        else if j.val < k then c * b ^ (j.val - n) * a
        else if j.val = k then c * b ^ (k - n)
        else 0 := by
    intro k; induction k with
    | zero =>
      intro _ j
      simp only [List.take_zero, List.map_nil, List.prod_nil, Matrix.one_apply, hn0, ↓reduceIte,
        Fin.ext_iff, eq_comm]
    | succ k ih =>
      intro hk j; have hkL : k < L := by omega
      have htake : (List.finRange L).take (k + 1) = (List.finRange L).take k ++ [⟨k, hkL⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hkL])]; simp
      rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      change ((((List.finRange L).take k |>.map (vergelesVertEmbed L a b c)).prod ⟨n, by omega⟩) ᵥ*
        vergelesVertEmbed L a b c ⟨k, hkL⟩) j = _
      rw [vecMul_vergelesVertEmbed]
      have ih_cs := ih (by omega) (⟨k, hkL⟩ : Fin L).castSucc
      have ih_sc := ih (by omega) (⟨k, hkL⟩ : Fin L).succ
      have ih_j := ih (by omega) j
      simp only [Fin.val_castSucc, Fin.val_succ] at ih_cs ih_sc
      by_cases hj1 : j = (⟨k, hkL⟩ : Fin L).castSucc
      · simp only [hj1, ↓reduceIte]; rw [ih_cs, ih_sc]
        by_cases hkn : k + 1 < n
        · simp [hkn, show k < n by omega, show k ≠ n by omega, show k + 1 ≠ n by omega]
        · by_cases hkeq : k + 1 = n
          · simp [show k < n by omega, show k ≠ n by omega, hkeq]
          · simp [hkn, show ¬(k < n) by omega, show ¬(k + 1 = n) by omega,
              show ¬(k + 1 + 1 < n) by omega, show ¬(k + 1 + 1 = n) by omega]
      · simp only [hj1, ↓reduceIte]
        by_cases hj2 : j = (⟨k, hkL⟩ : Fin L).succ
        · simp only [hj2, ↓reduceIte]; rw [ih_cs, ih_sc]
          by_cases hkn : k + 1 < n
          · simp [hkn, show k < n by omega, show k ≠ n by omega, show k + 1 ≠ n by omega]
          · by_cases hkeq : k + 1 = n
            · simp [show k < n by omega, show k ≠ n by omega, hkeq]
            · simp only [Fin.val_succ, hkn, show ¬(k < n) by omega, show ¬(k + 1 = n) by omega,
                show ¬(k + 1 + 1 < n) by omega, show ¬(k + 1 + 1 = n) by omega,
                show ¬(k + 1 < k) by omega, show ¬(k + 1 = k) by omega, lt_irrefl, ↓reduceIte,
                zero_mul, add_zero, show k + 1 - n = (k - n) + 1 by omega, pow_succ]; ring
        · simp only [hj2, ↓reduceIte]; rw [ih_j]
          have : j.val ≠ k := fun h ↦ hj1 (Fin.ext h)
          have : j.val ≠ k + 1 := fun h ↦ hj2 (Fin.ext h)
          split_ifs <;> first | rfl | omega
  have hL := hprefix L le_rfl j; rw [show (List.finRange L).take L = List.finRange L by simp] at hL
  unfold vergelesVertProd; rw [hL]; simp only [show ¬(L < n) by omega, ↓reduceIte]
  have := j.isLt; split_ifs <;> first | rfl | omega

/-- Vergeles spectral factor $\eta_{p,q} = 1 - (e^{-iq} + e^{-ip})\sin\psi\cos\psi$ (eq. 6311). -/
noncomputable def vergelesEta (ψ p q : ℝ) : ℂ :=
  1 - (Complex.exp (-(q : ℂ) * I) + Complex.exp (-(p : ℂ) * I)) *
    ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)

/-- Definitional formula for `vergelesEta`. -/
theorem vergelesEta_def (ψ p q : ℝ) :
    vergelesEta ψ p q =
      1 - (Complex.exp (-(q : ℂ) * I) + Complex.exp (-(p : ℂ) * I)) *
        ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) := by rfl

/-- 2D Fourier eigenvalue $\rho_{p,q} = (a_p c_p + b_p^2 - e^{-iq} b_p)/(1 - e^{iq} b_p)$
(eq. 6309 of `arXiv:2504.09661v1`). -/
noncomputable def vergelesRho (ψ p q : ℝ) : ℂ :=
  (vergelesAp ψ p * vergelesCp ψ p + vergelesBp ψ p ^ 2 -
      Complex.exp (-(q : ℂ) * I) * vergelesBp ψ p) /
    (1 - Complex.exp ((q : ℂ) * I) * vergelesBp ψ p)

/-- Off criticality ($|\sin(2\psi)| < 1$), $\|b_p\| < 1$ uniformly in $p \in \mathbb{R}$. -/
theorem vergelesBp_norm_lt_one {ψ : ℝ} (hψ : |Real.sin (2 * ψ)| < 1) (p : ℝ) :
    ‖vergelesBp ψ p‖ < 1 := by
  have hsc : |Real.sin ψ * Real.cos ψ| < 1 / 2 := by
    rw [show Real.sin ψ * Real.cos ψ = Real.sin (2 * ψ) / 2 by rw [Real.sin_two_mul]; ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hden_ge : 1 - |Real.sin ψ * Real.cos ψ| ≤
      ‖1 - Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ)
      (Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ))
    rwa [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at htri
  unfold vergelesBp; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_lt_one (by linarith)]; linarith

/-- Off criticality, the vertical Fourier geometric series sums to $\rho_{p,q}$ (eqs. 6307–6309). -/
theorem vergelesVertFourier_hasSum {ψ : ℝ} (hψ : |Real.sin (2 * ψ)| < 1) (p q : ℝ) :
    HasSum (fun n' : ℕ ↦
        vergelesCp ψ p * vergelesBp ψ p ^ n' * vergelesAp ψ p *
          Complex.exp (((n' : ℝ) * q : ℝ) * I))
      (vergelesRho ψ p q + vergelesBp ψ p * Complex.exp (-(q : ℂ) * I)) := by
  let r : ℂ := Complex.exp ((q : ℂ) * I) * vergelesBp ψ p
  have hr : ‖r‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact vergelesBp_norm_lt_one hψ p
  rw [show (fun n' : ℕ ↦ vergelesCp ψ p * vergelesBp ψ p ^ n' * vergelesAp ψ p *
        Complex.exp (((n' : ℝ) * q : ℝ) * I)) =
      fun n' : ℕ ↦ (vergelesAp ψ p * vergelesCp ψ p) * r ^ n' by
      ext n'; simp only [r, mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [show (n' : ℂ) * ((q : ℂ) * I) = ((n' : ℂ) * (q : ℂ)) * I by ring]; ring]
  have hsum := (hasSum_geometric_of_norm_lt_one hr).mul_left (vergelesAp ψ p * vergelesCp ψ p)
  have hval : (vergelesAp ψ p * vergelesCp ψ p) * (1 - r)⁻¹ =
      vergelesRho ψ p q + vergelesBp ψ p * Complex.exp (-(q : ℂ) * I) := by
    have hd : 1 - r ≠ 0 := fun h ↦ by
      rw [(sub_eq_zero.mp h).symm, norm_one] at hr; exact lt_irrefl 1 hr
    unfold vergelesRho; change _ = _ / (1 - r) + _; field_simp [hd]
    simp only [r]; linear_combination vergelesBp ψ p ^ 2 * exp_neg_mul_exp_ofReal_I q
  rwa [hval] at hsum

/-- **Exact 2D Fourier eigenvalue identity** (eq. 6309 of `arXiv:2504.09661v1`):
$\rho_{p,q} = \eta_{p,q} / \overline{\eta_{p,q}}$ away from spectral zeros ($\eta_{p,q} \ne 0$). -/
theorem vergelesRho_eq_eta_div_conj {ψ p q : ℝ} (hη : vergelesEta ψ p q ≠ 0) :
    vergelesRho ψ p q = vergelesEta ψ p q / starRingEnd ℂ (vergelesEta ψ p q) := by
  have hη_conj : starRingEnd ℂ (vergelesEta ψ p q) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hη
  let d : ℂ := 1 - Complex.exp ((p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
  let dbar : ℂ := 1 - Complex.exp (-(p : ℂ) * I) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
  have hd : d ≠ 0 := vergelesRowDenom_ne_zero ψ p
  have hpyth : (Real.cos ψ : ℂ) ^ 2 + (Real.sin ψ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ψ
  have habc : vergelesAp ψ p * vergelesCp ψ p + vergelesBp ψ p ^ 2 = dbar / d := by
    unfold vergelesAp vergelesBp vergelesCp
    change (_ / d) * (_ / d) + (_ / d) ^ 2 = dbar / d; field_simp [hd]
    simp only [d, dbar, Complex.ofReal_mul, neg_mul]
    linear_combination hpyth +
      ((Real.sin ψ : ℂ) ^ 2 - (Real.sin ψ : ℂ) ^ 2 * (Real.cos ψ : ℂ) ^ 2) *
        exp_neg_mul_exp_ofReal_I p
  have hconj_eta : starRingEnd ℂ (vergelesEta ψ p q) =
      1 - (Complex.exp ((q : ℂ) * I) + Complex.exp ((p : ℂ) * I)) *
        ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) := by
    rw [vergelesEta_def]
    simp only [map_sub, map_one, map_mul, map_add, Complex.conj_ofReal, conj_exp_neg_ofReal_mul_I]
  have hnum : vergelesAp ψ p * vergelesCp ψ p + vergelesBp ψ p ^ 2 -
      Complex.exp (-(q : ℂ) * I) * vergelesBp ψ p = vergelesEta ψ p q / d := by
    rw [habc, vergelesEta_def]; unfold vergelesBp
    change dbar / d - Complex.exp (-(q : ℂ) * I) * (((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) / d) = _
    field_simp [hd]; simp only [dbar]; ring
  have hden : 1 - Complex.exp ((q : ℂ) * I) * vergelesBp ψ p =
      starRingEnd ℂ (vergelesEta ψ p q) / d := by
    rw [hconj_eta]; unfold vergelesBp
    change 1 - Complex.exp ((q : ℂ) * I) * (((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) / d) = _
    field_simp [hd]; simp only [d]; ring
  unfold vergelesRho; rw [hnum, hden]; field_simp [hd, hη_conj]

/-- Off criticality ($|\sin(2\psi)| < 1$), $\eta_{p,q} \ne 0$ for all $p, q \in \mathbb{R}$. -/
theorem vergelesEta_ne_zero_of_abs_sin_lt_one {ψ : ℝ} (hψ : |Real.sin (2 * ψ)| < 1)
    (p q : ℝ) : vergelesEta ψ p q ≠ 0 := by
  have hsc : |Real.sin ψ * Real.cos ψ| < 1 / 2 := by
    rw [show Real.sin ψ * Real.cos ψ = Real.sin (2 * ψ) / 2 by rw [Real.sin_two_mul]; ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-(x : ℂ) * I)‖ = 1 := fun x ↦ by
    simpa using Complex.norm_exp_ofReal_mul_I (-x)
  have hprod_lt :
      ‖(Complex.exp (-(q : ℂ) * I) + Complex.exp (-(p : ℂ) * I)) *
          ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)‖ < 1 := by
    have hsum : ‖Complex.exp (-(q : ℂ) * I) + Complex.exp (-(p : ℂ) * I)‖ ≤ 2 := by
      calc ‖Complex.exp (-(q : ℂ) * I) + Complex.exp (-(p : ℂ) * I)‖
          ≤ ‖Complex.exp (-(q : ℂ) * I)‖ + ‖Complex.exp (-(p : ℂ) * I)‖ := norm_add_le _ _
        _ = 2 := by rw [hexp_norm q, hexp_norm p]; norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (-(q : ℂ) * I) + Complex.exp (-(p : ℂ) * I)‖ *
          |Real.sin ψ * Real.cos ψ|
        ≤ 2 * |Real.sin ψ * Real.cos ψ| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ < 1 := by linarith
  intro h
  rw [vergelesEta_def] at h
  have hn := congrArg norm (sub_eq_zero.mp h).symm
  rw [norm_one] at hn
  linarith

/-- Off criticality ($|\sin(2\psi)| < 1$), $\rho_{p,q} = \eta_{p,q} / \overline{\eta_{p,q}}$
for all $p, q \in \mathbb{R}$. -/
theorem vergelesRho_eq_eta_div_conj_of_abs_sin_lt_one {ψ : ℝ} (hψ : |Real.sin (2 * ψ)| < 1)
    (p q : ℝ) :
    vergelesRho ψ p q = vergelesEta ψ p q / starRingEnd ℂ (vergelesEta ψ p q) :=
  vergelesRho_eq_eta_div_conj (vergelesEta_ne_zero_of_abs_sin_lt_one hψ p q)

/-! ### 4. Factorization of $\eta_{p,q}$, Onsager Free Energy & Critical Point (Subsection 8.4) -/

/-- First factorization coefficient $\alpha = \frac{1}{2} \sin(2\psi)$ (eq. 6331). -/
noncomputable def vergelesAlpha (ψ : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin (2 * ψ)

/-- Second factorization coefficient $\beta_p = \sin(2\psi) / (2 - \sin(2\psi) e^{-ip})$
(correcting the extraneous $e^{-iq}$ factor in the numerator of eq. 6331 of
`arXiv:2504.09661v1`). -/
noncomputable def vergelesBeta (ψ p : ℝ) : ℂ :=
  (Real.sin (2 * ψ) : ℂ) / (2 - (Real.sin (2 * ψ) : ℂ) * Complex.exp (-(p : ℂ) * I))

private lemma norm_exp_neg_ofReal_mul_I (x : ℝ) : ‖Complex.exp (-(x : ℂ) * I)‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (-x)

/-- Exact factorization $\eta_{p,q} = (1 - \alpha e^{-ip})(1 - \beta_p e^{-iq})$
(eqs. 6329–6330). -/
theorem vergelesEta_factorization (ψ p q : ℝ) :
    vergelesEta ψ p q =
      (1 - (vergelesAlpha ψ : ℂ) * Complex.exp (-(p : ℂ) * I)) *
        (1 - vergelesBeta ψ p * Complex.exp (-(q : ℂ) * I)) := by
  let D : ℂ := 2 - (Real.sin (2 * ψ) : ℂ) * Complex.exp (-(p : ℂ) * I)
  have hD : D ≠ 0 := fun h ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_ofReal_mul_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    linarith [Real.abs_sin_le_one (2 * ψ)]
  have hsc : ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ) = (Real.sin (2 * ψ) : ℂ) / 2 := by
    exact_mod_cast (show Real.sin ψ * Real.cos ψ = Real.sin (2 * ψ) / 2 by
      rw [Real.sin_two_mul]; ring)
  rw [vergelesEta_def, hsc]; unfold vergelesAlpha vergelesBeta
  change _ = (1 - ((1 / 2 : ℝ) * Real.sin (2 * ψ) : ℝ) * Complex.exp (-(p : ℂ) * I)) *
    (1 - ((Real.sin (2 * ψ) : ℂ) / D) * Complex.exp (-(q : ℂ) * I))
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hD]; simp only [D]; ring

/-- Off criticality ($|\sin(2\psi)| < 1$), $\|\beta_p\| < 1$ uniformly in $p \in \mathbb{R}$. -/
theorem vergelesBeta_norm_lt_one {ψ : ℝ} (hψ : |Real.sin (2 * ψ)| < 1) (p : ℝ) :
    ‖vergelesBeta ψ p‖ < 1 := by
  have hden_ge : 2 - |Real.sin (2 * ψ)| ≤
      ‖(2 : ℂ) - (Real.sin (2 * ψ) : ℂ) * Complex.exp (-(p : ℂ) * I)‖ := by
    have htri := norm_sub_norm_le (2 : ℂ) ((Real.sin (2 * ψ) : ℂ) * Complex.exp (-(p : ℂ) * I))
    rwa [show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_neg_ofReal_mul_I, mul_one] at htri
  unfold vergelesBeta; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_lt_one (by linarith)]; linarith

private lemma continuous_log_one_sub_mul_exp {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous fun t : ℝ ↦ Complex.log (1 - z * Complex.exp (-(t : ℂ) * I)) :=
  Continuous.clog (by fun_prop) fun t ↦ by
    have hw : ‖-z * Complex.exp (-(t : ℂ) * I)‖ < 1 := by
      rwa [norm_mul, norm_neg, norm_exp_neg_ofReal_mul_I, mul_one]
    convert Complex.mem_slitPlane_of_norm_lt_one hw using 1; ring

private lemma integral_exp_neg_nat_mul_I (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (-((m : ℂ) * (t : ℂ) * I)) = 0 := by
  let c : ℂ := -((m : ℂ) * I)
  have hc : c ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero)
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (-((m : ℂ) * (t : ℂ) * I))) t := fun t _ ↦ by
    have h3 := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp).div_const c
    have h4 : Complex.exp (c * (t : ℂ)) * (c * 1) / c =
        Complex.exp (-((m : ℂ) * (t : ℂ) * I)) := by
      rw [mul_one, mul_div_cancel_right₀ _ hc]; congr 1; simp only [c]; ring
    exact h4 ▸ h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_eq_zero]
  have hmul : Complex.exp (c * (Real.pi : ℂ)) =
      Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) * Complex.exp ((-m : ℤ) * (2 * Real.pi * I)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [c, Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg]; ring
  rw [hmul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Complex logarithmic mean-value vanishing on the unit circle: for $\|z\| < 1$,
$\int_{-\pi}^{\pi} \log(1 - z e^{-it})\,dt = 0$. -/
theorem integral_log_one_sub_mul_exp_neg_I {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ t in (-Real.pi)..Real.pi, Complex.log (1 - z * Complex.exp (-(t : ℂ) * I)) = 0 := by
  have htaylor_zero : ∀ n : ℕ,
      ∫ t in (-Real.pi)..Real.pi,
        Complex.logTaylor (n + 1) (-z * Complex.exp (-(t : ℂ) * I)) = 0 := fun n ↦ by
    induction n with
    | zero => simp [Complex.logTaylor]
    | succ n ih =>
      simp only [Complex.logTaylor, Finset.sum_range_succ] at ih ⊢
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ih, zero_add]
      rw [show (fun t : ℝ ↦ (-1 : ℂ) ^ (n + 1 + 1) *
              (-z * Complex.exp (-(t : ℂ) * I)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) =
          fun t : ℝ ↦ (((-1 : ℂ) ^ (n + 1 + 1) * (-z) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) *
            Complex.exp (-(((n + 1 : ℕ) : ℂ) * (t : ℂ) * I)) by
        ext t; rw [mul_pow, ← Complex.exp_nat_mul,
          show ((n + 1 : ℕ) : ℂ) * (-(t : ℂ) * I) = -(((n + 1 : ℕ) : ℂ) * (t : ℂ) * I) by ring]
        ring,
        intervalIntegral.integral_const_mul, integral_exp_neg_nat_mul_I (n + 1) (by omega),
        mul_zero]
  have hbound : ∀ n : ℕ,
      ‖∫ t in (-Real.pi)..Real.pi, Complex.log (1 - z * Complex.exp (-(t : ℂ) * I))‖ ≤
        (‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ / (n + 1)) * (2 * Real.pi) := fun n ↦ by
    rw [show ∫ t in (-Real.pi)..Real.pi, Complex.log (1 - z * Complex.exp (-(t : ℂ) * I)) =
        ∫ t in (-Real.pi)..Real.pi, (Complex.log (1 + (-z * Complex.exp (-(t : ℂ) * I))) -
          Complex.logTaylor (n + 1) (-z * Complex.exp (-(t : ℂ) * I))) by
      simp_rw [show ∀ t : ℝ, 1 + (-z * Complex.exp (-(t : ℂ) * I)) =
        1 - z * Complex.exp (-(t : ℂ) * I) from fun t ↦ by ring]
      have hlogT_cont : Continuous fun t : ℝ ↦
          Complex.logTaylor (n + 1) (-z * Complex.exp (-(t : ℂ) * I)) := by
        change Continuous fun t : ℝ ↦
          ∑ j ∈ Finset.range (n + 1), (-1) ^ (j + 1) * (-z * Complex.exp (-(t : ℂ) * I)) ^ j / j
        fun_prop
      rw [intervalIntegral.integral_sub ((continuous_log_one_sub_mul_exp hz).intervalIntegrable _ _)
        (hlogT_cont.intervalIntegrable _ _),
        htaylor_zero n, sub_zero]]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (C := ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ / (n + 1)) fun t _ ↦ by
        have hw : ‖-z * Complex.exp (-(t : ℂ) * I)‖ = ‖z‖ := by
          rw [norm_mul, norm_neg, norm_exp_neg_ofReal_mul_I, mul_one]
        have hb := Complex.norm_log_sub_logTaylor_le n (z := -z * Complex.exp (-(t : ℂ) * I))
          (by rwa [hw])
        rwa [hw] at hb
    rwa [show |Real.pi - -Real.pi| = 2 * Real.pi by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]] at hle
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ / ((n : ℝ) + 1)) * (2 * Real.pi))
      Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp
      (Filter.tendsto_add_atTop_nat 1)
    have _h1 : 0 < 1 - ‖z‖ := by linarith
    refine squeeze_zero (g := fun n : ℕ ↦ ‖z‖ ^ (n + 1) * ((1 - ‖z‖)⁻¹ * (2 * Real.pi)))
      (fun n ↦ by positivity) (fun n ↦ ?_)
      (by simpa using hpow.mul_const ((1 - ‖z‖)⁻¹ * (2 * Real.pi)))
    have hdiv : ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ / ((n : ℝ) + 1) ≤ ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc _ ≤ (‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = _ := by ring
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' htend hbound) (norm_nonneg _))

/-- Real log-modulus mean-value vanishing on the unit circle: for $\|z\| < 1$,
$\int_{-\pi}^{\pi} \ln\|1 - z e^{-it}\|\,dt = 0$. -/
theorem integral_log_norm_one_sub_mul_exp_neg_I {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ t in (-Real.pi)..Real.pi, Real.log ‖1 - z * Complex.exp (-(t : ℂ) * I)‖ = 0 := by
  have hcomp := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume)
    ((continuous_log_one_sub_mul_exp hz).intervalIntegrable (-Real.pi) Real.pi)
  have hre : (∫ t in (-Real.pi)..Real.pi,
      Complex.log (1 - z * Complex.exp (-(t : ℂ) * I))).re =
      ∫ t in (-Real.pi)..Real.pi, Real.log ‖1 - z * Complex.exp (-(t : ℂ) * I)‖ := by
    simpa [Complex.log_re] using hcomp.symm
  rw [← hre, integral_log_one_sub_mul_exp_neg_I hz, Complex.zero_re]

/-- **Rigorous vanishing of the Vergeles denominator integral** (eq. 6338): off criticality
($|\sin(2\psi)| < 1$), $\int_{-\pi}^{\pi}\int_{-\pi}^{\pi} \ln\|\eta_{p,q}\|\,dq\,dp = 0$. -/
theorem doubleIntegral_log_norm_vergelesEta_eq_zero {ψ : ℝ} (hψ : |Real.sin (2 * ψ)| < 1) :
    ∫ p in (-Real.pi)..Real.pi, ∫ q in (-Real.pi)..Real.pi,
      Real.log ‖vergelesEta ψ p q‖ = 0 := by
  have hα : ‖(vergelesAlpha ψ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, vergelesAlpha, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hne_of_lt : ∀ (w : ℂ) (t : ℝ), ‖w‖ < 1 → 1 - w * Complex.exp (-(t : ℂ) * I) ≠ 0 :=
    fun w t hw h ↦ by
      have hn := congrArg norm (sub_eq_zero.mp h).symm
      rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one, norm_one] at hn; linarith
  have hinner : ∀ p : ℝ,
      ∫ q in (-Real.pi)..Real.pi, Real.log ‖vergelesEta ψ p q‖ =
        (2 * Real.pi) * Real.log ‖1 - (vergelesAlpha ψ : ℂ) * Complex.exp (-(p : ℂ) * I)‖ := by
    intro p; have hβ := vergelesBeta_norm_lt_one hψ p
    simp_rw [vergelesEta_factorization, norm_mul,
      fun q ↦ Real.log_mul (norm_ne_zero_iff.mpr (hne_of_lt _ p hα))
        (norm_ne_zero_iff.mpr (hne_of_lt _ q hβ))]
    have hcont : Continuous fun q : ℝ ↦
        Real.log ‖1 - vergelesBeta ψ p * Complex.exp (-(q : ℂ) * I)‖ :=
      Continuous.log (by fun_prop) fun q ↦ norm_ne_zero_iff.mpr (hne_of_lt _ q hβ)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _),
      integral_log_norm_one_sub_mul_exp_neg_I hβ, add_zero, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_log_norm_one_sub_mul_exp_neg_I hα, mul_zero]

/-- Exact real part $\mathrm{Re}(\eta_{p,q} + \overline{\eta_{p,q}}) =
2 - \sin(2\psi)(\cos p + \cos q)$ (eq. 6370; correcting the factor $4$ at eq. 6353). -/
theorem vergelesEta_add_conj_re (ψ p q : ℝ) :
    (vergelesEta ψ p q + starRingEnd ℂ (vergelesEta ψ p q)).re =
      2 - Real.sin (2 * ψ) * (Real.cos p + Real.cos q) := by
  rw [Complex.add_re, Complex.conj_re, vergelesEta_def]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have hcos : ∀ x : ℝ, (Complex.exp (-(x : ℂ) * I)).re = Real.cos x := fun x ↦ by
    rw [show -(x : ℂ) * I = (-(x : ℂ)) * I from rfl, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  rw [hcos q, hcos p, Real.sin_two_mul]; ring

/-- Off criticality ($|\sinh(2\theta)| \ne 1$), $|\sin(2\psi(\theta))| < 1$. -/
theorem abs_sin_two_vergelesPsi_lt_one {θ : ℝ} (hcrit : |Real.sinh (2 * θ)| ≠ 1) :
    |Real.sin (2 * vergelesPsi θ)| < 1 := by
  rw [sin_two_vergelesPsi, abs_div, abs_mul, abs_of_pos two_pos,
    abs_of_pos (sq_pos_of_pos (Real.cosh_pos (2 * θ))),
    div_lt_one (sq_pos_of_pos (Real.cosh_pos (2 * θ)))]
  have hsq := Real.cosh_sq_sub_sinh_sq (2 * θ)
  have hpos : 0 < (|Real.sinh (2 * θ)| - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hcrit)
  nlinarith [sq_abs (Real.sinh (2 * θ))]

/-- Exact algebraic bridge:
$2 \cosh^2(2\theta) \cdot \mathrm{Re}(\eta_{p,q} + \overline{\eta_{p,q}}) =
4 \cdot \mathrm{onsagerIntegrandHyp}(\theta, \theta, p, q)$. -/
theorem two_cosh_sq_mul_vergelesEta_add_conj (θ p q : ℝ) :
    2 * Real.cosh (2 * θ) ^ 2 *
        (vergelesEta (vergelesPsi θ) p q +
          starRingEnd ℂ (vergelesEta (vergelesPsi θ) p q)).re =
      4 * onsagerIntegrandHyp θ θ p q := by
  rw [vergelesEta_add_conj_re, sin_two_vergelesPsi, onsagerIntegrandHyp_def]
  have hc : Real.cosh (2 * θ) ≠ 0 := (Real.cosh_pos (2 * θ)).ne'; field_simp [hc]; ring

private lemma integral_neg_pi_pi_eq_zero_two_pi {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ x in (-Real.pi)..Real.pi, f x = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hf.intervalIntegral_add_eq (-Real.pi) 0

/-- **Vergeles's free-energy integral reduces identically to Onsager's exact free energy**
(eqs. 6321–6354 of `arXiv:2504.09661v1`). -/
theorem vergelesFreeEnergy_eq_onsagerFreeEnergy {θ : ℝ} (hcrit : |Real.sinh (2 * θ)| ≠ 1) :
    (1 / (8 * Real.pi ^ 2)) *
        ∫ p in (-Real.pi)..Real.pi, ∫ q in (-Real.pi)..Real.pi,
          Real.log (2 * Real.cosh (2 * θ) ^ 2 *
            ((vergelesEta (vergelesPsi θ) p q +
              starRingEnd ℂ (vergelesEta (vergelesPsi θ) p q)).re /
              ‖vergelesEta (vergelesPsi θ) p q‖)) =
      onsagerFreeEnergy θ θ ∧
    (1 / (8 * Real.pi ^ 2)) *
        ∫ p in (-Real.pi)..Real.pi, ∫ q in (-Real.pi)..Real.pi,
          Real.log (2 * Real.cosh (2 * θ) ^ 2 *
            (vergelesEta (vergelesPsi θ) p q +
              starRingEnd ℂ (vergelesEta (vergelesPsi θ) p q)).re) =
      onsagerFreeEnergy θ θ := by
  have hψ := abs_sin_two_vergelesPsi_lt_one hcrit
  have hcrit2 : |Real.sinh (2 * θ)| * |Real.sinh (2 * θ)| ≠ 1 := fun h ↦
    hcrit (by nlinarith [abs_nonneg (Real.sinh (2 * θ))])
  have hη_ne : ∀ p q : ℝ, vergelesEta (vergelesPsi θ) p q ≠ 0 :=
    vergelesEta_ne_zero_of_abs_sin_lt_one hψ
  have hcont_hyp2 : Continuous (Function.uncurry fun p q : ℝ ↦
      Real.log (onsagerIntegrandHyp θ θ p q)) := by
    refine Continuous.log ?_ fun x ↦ (onsagerIntegrandHyp_pos_of_ne_critical hcrit2 x.1 x.2).ne'
    rw [show (fun x : ℝ × ℝ ↦ onsagerIntegrandHyp θ θ x.1 x.2) =
        fun x ↦ Real.cosh (2 * θ) * Real.cosh (2 * θ) - Real.sinh (2 * θ) * Real.cos x.1 -
          Real.sinh (2 * θ) * Real.cos x.2 by ext x; exact onsagerIntegrandHyp_def θ θ x.1 x.2]
    fun_prop
  have hsecond : (1 / (8 * Real.pi ^ 2)) *
        ∫ p in (-Real.pi)..Real.pi, ∫ q in (-Real.pi)..Real.pi,
          Real.log (2 * Real.cosh (2 * θ) ^ 2 *
            (vergelesEta (vergelesPsi θ) p q +
              starRingEnd ℂ (vergelesEta (vergelesPsi θ) p q)).re) =
      onsagerFreeEnergy θ θ := by
    simp_rw [two_cosh_sq_mul_vergelesEta_add_conj,
      fun p q ↦ Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
        (onsagerIntegrandHyp_pos_of_ne_critical hcrit2 p q).ne']
    have hinner : ∀ p : ℝ,
        ∫ q in (-Real.pi)..Real.pi, (Real.log 4 + Real.log (onsagerIntegrandHyp θ θ p q)) =
          (2 * Real.pi) * Real.log 4 +
            ∫ q in (0 : ℝ)..(2 * Real.pi), Real.log (onsagerIntegrandHyp θ θ p q) := fun p ↦ by
      have hcq : Continuous fun q : ℝ ↦ Real.log (onsagerIntegrandHyp θ θ p q) :=
        hcont_hyp2.comp (Continuous.prodMk_right p)
      rw [intervalIntegral.integral_add intervalIntegrable_const (hcq.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul,
        integral_neg_pi_pi_eq_zero_two_pi fun q ↦ by
          simp only [onsagerIntegrandHyp_def, Real.cos_add_two_pi]]; ring
    simp_rw [hinner]
    have hco := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hcont_hyp2 (0 : ℝ) (2 * Real.pi)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hco.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      integral_neg_pi_pi_eq_zero_two_pi fun p ↦ intervalIntegral.integral_congr fun q _ ↦ by
        simp only [onsagerIntegrandHyp_def, Real.cos_add_two_pi],
      onsagerFreeEnergy_def,
      show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
    have hpi := Real.pi_ne_zero; field_simp [hpi]; ring
  refine ⟨?_, hsecond⟩
  let F : ℝ → ℝ → ℝ := fun p q ↦ Real.log (2 * Real.cosh (2 * θ) ^ 2 *
    (vergelesEta (vergelesPsi θ) p q + starRingEnd ℂ (vergelesEta (vergelesPsi θ) p q)).re)
  let G : ℝ → ℝ → ℝ := fun p q ↦ Real.log ‖vergelesEta (vergelesPsi θ) p q‖
  have hsplit : ∀ p q : ℝ, Real.log (2 * Real.cosh (2 * θ) ^ 2 *
        ((vergelesEta (vergelesPsi θ) p q +
          starRingEnd ℂ (vergelesEta (vergelesPsi θ) p q)).re /
          ‖vergelesEta (vergelesPsi θ) p q‖)) = F p q - G p q := fun p q ↦ by
    rw [mul_div_assoc', Real.log_div (by
        rw [two_cosh_sq_mul_vergelesEta_add_conj]
        linarith [onsagerIntegrandHyp_pos_of_ne_critical hcrit2 p q])
      (norm_ne_zero_iff.mpr (hη_ne p q))]
  have hnum2 : Continuous (Function.uncurry F) := by
    have heq : Function.uncurry F =
        fun x : ℝ × ℝ ↦ Real.log 4 + Real.log (onsagerIntegrandHyp θ θ x.1 x.2) := by
      ext ⟨p, q⟩
      simp only [Function.uncurry_apply_pair, F, two_cosh_sq_mul_vergelesEta_add_conj]
      exact Real.log_mul (by norm_num) (onsagerIntegrandHyp_pos_of_ne_critical hcrit2 p q).ne'
    rw [heq]; exact continuous_const.add hcont_hyp2
  have hden2 : Continuous (Function.uncurry G) :=
    Continuous.log (by unfold vergelesEta; fun_prop) fun x ↦ norm_ne_zero_iff.mpr (hη_ne x.1 x.2)
  have hsub_inner : ∀ p : ℝ, (∫ q in (-Real.pi)..Real.pi, (F p q - G p q)) =
      (∫ q in (-Real.pi)..Real.pi, F p q) - ∫ q in (-Real.pi)..Real.pi, G p q := fun p ↦
    intervalIntegral.integral_sub
      ((hnum2.comp (Continuous.prodMk_right p)).intervalIntegrable _ _)
      ((hden2.comp (Continuous.prodMk_right p)).intervalIntegrable _ _)
  simp_rw [hsplit, hsub_inner]
  rw [intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hnum2 _ _).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hden2 _ _).intervalIntegrable _ _),
    doubleIntegral_log_norm_vergelesEta_eq_zero hψ, sub_zero, hsecond]

/-- Exact $\tanh\theta$ representation of Onsager's free energy on $[-\pi, \pi]^2$ (eq. 6360). -/
theorem vergelesFreeEnergy_tanh_form {θ : ℝ} (hcrit : |Real.sinh (2 * θ)| ≠ 1) :
    onsagerFreeEnergy θ θ =
      Real.log 2 - Real.log (1 - Real.tanh θ ^ 2) +
        (1 / (8 * Real.pi ^ 2)) *
          ∫ p in (-Real.pi)..Real.pi, ∫ q in (-Real.pi)..Real.pi,
            Real.log ((1 + Real.tanh θ ^ 2) ^ 2 -
              2 * Real.tanh θ * (1 - Real.tanh θ ^ 2) * (Real.cos p + Real.cos q)) := by
  have hcrit2 : |Real.sinh (2 * θ)| * |Real.sinh (2 * θ)| ≠ 1 := fun h ↦
    hcrit (by nlinarith [abs_nonneg (Real.sinh (2 * θ))])
  rw [onsagerFreeEnergy_eq_tanh hcrit2]
  simp_rw [show ∀ p q, onsagerIntegrandTanh (Real.tanh θ) (Real.tanh θ) p q =
      (1 + Real.tanh θ ^ 2) ^ 2 -
        2 * Real.tanh θ * (1 - Real.tanh θ ^ 2) * (Real.cos p + Real.cos q) from
      fun p q ↦ by rw [onsagerIntegrandTanh_def]; ring,
    fun p ↦ (integral_neg_pi_pi_eq_zero_two_pi (f := fun q ↦ Real.log ((1 + Real.tanh θ ^ 2) ^ 2 -
      2 * Real.tanh θ * (1 - Real.tanh θ ^ 2) * (Real.cos p + Real.cos q)))
      fun q ↦ by simp [Real.cos_add_two_pi]).symm]
  rw [← integral_neg_pi_pi_eq_zero_two_pi (f := fun p ↦ ∫ q in (-Real.pi)..Real.pi,
      Real.log ((1 + Real.tanh θ ^ 2) ^ 2 -
        2 * Real.tanh θ * (1 - Real.tanh θ ^ 2) * (Real.cos p + Real.cos q)))
    fun p ↦ intervalIntegral.integral_congr fun q _ ↦ by simp [Real.cos_add_two_pi]]
  congr 1; have hc := Real.cosh_pos θ
  have hsub : 1 - Real.tanh θ ^ 2 = (Real.cosh θ ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne']; nlinarith [Real.cosh_sq_sub_sinh_sq θ]
  rw [hsub, Real.log_inv, sub_neg_eq_add,
    show 2 * Real.cosh θ * Real.cosh θ = 2 * Real.cosh θ ^ 2 by ring,
    Real.log_mul (by norm_num) (sq_pos_of_pos hc).ne']

/-- **Critical singularity characterization** (eqs. 6369–6372 of `arXiv:2504.09661v1`):
for $\psi \in (0, \pi/2)$, $\mathrm{Re}(\eta_{p,q} + \overline{\eta_{p,q}}) = 0$ iff
$\sin\psi = \cos\psi = 1/\sqrt{2}$ and $\cos p = \cos q = 1$. -/
theorem vergelesEta_add_conj_eq_zero_iff {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 2)
    (p q : ℝ) :
    (vergelesEta ψ p q + starRingEnd ℂ (vergelesEta ψ p q)).re = 0 ↔
      Real.sin ψ = 1 / Real.sqrt 2 ∧ Real.cos ψ = 1 / Real.sqrt 2 ∧
        Real.cos p = 1 ∧ Real.cos q = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ1⟩
  have hpyth := Real.sin_sq_add_cos_sq ψ
  have h2sc_le : 2 * Real.sin ψ * Real.cos ψ ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin ψ - Real.cos ψ)]
  have h2sc_pos : 0 < 2 * Real.sin ψ * Real.cos ψ := by positivity
  rw [vergelesEta_add_conj_re, Real.sin_two_mul]; constructor
  · intro h0
    have hcp := Real.cos_le_one p; have hcq := Real.cos_le_one q
    have h2sc_eq : 2 * Real.sin ψ * Real.cos ψ = 1 := by nlinarith
    have hsc_eq : Real.sin ψ = Real.cos ψ := by nlinarith [sq_nonneg (Real.sin ψ - Real.cos ψ)]
    have hrt : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsin_val : Real.sin ψ = 1 / Real.sqrt 2 := by
      have : 0 < 1 / Real.sqrt 2 := by positivity
      nlinarith
    exact ⟨hsin_val, hsc_eq.symm.trans hsin_val, by nlinarith, by nlinarith⟩
  · rintro ⟨hsin, hcos, hcp, hcq⟩; rw [hsin, hcos, hcp, hcq]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]; nlinarith

/-- At Onsager's critical coupling $\theta = H_c$, $\sin\psi(H_c) = \cos\psi(H_c) = 1/\sqrt{2}$
(eq. 6371 of `arXiv:2504.09661v1`). -/
theorem vergelesPsi_criticalCoupling :
    Real.sin (vergelesPsi criticalCoupling) = 1 / Real.sqrt 2 ∧
      Real.cos (vergelesPsi criticalCoupling) = 1 / Real.sqrt 2 := by
  have hsh := sinh_two_criticalCoupling
  have hch_sq : Real.cosh (2 * criticalCoupling) ^ 2 = 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (2 * criticalCoupling), hsh]
  have hch : Real.cosh (2 * criticalCoupling) = Real.sqrt 2 := by
    have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.cosh_pos (2 * criticalCoupling), Real.sqrt_nonneg 2]
  rw [sin_vergelesPsi, cos_vergelesPsi, hsh, hch]; exact ⟨rfl, rfl⟩

/-- Critical-temperature formula $\tanh H_c = (1 - \cos\psi_c)/\sin\psi_c = \sqrt{2} - 1$
(eq. 6377 of `arXiv:2504.09661v1`). -/
theorem tanh_criticalCoupling_eq_vergeles :
    Real.tanh criticalCoupling =
        (1 - Real.cos (vergelesPsi criticalCoupling)) /
          Real.sin (vergelesPsi criticalCoupling) ∧
      (1 - Real.cos (vergelesPsi criticalCoupling)) /
        Real.sin (vergelesPsi criticalCoupling) = Real.sqrt 2 - 1 := by
  have h1 := (one_sub_cos_div_sin_vergelesPsi criticalCoupling_pos.ne').symm
  exact ⟨h1, h1.symm.trans tanh_criticalCoupling⟩

end Papers.arxiv_2504_09661
