module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.FloquetConjugate

/-!
# Floquet Intertwining Identities for Periodic Jacobi and Momentum Operators

Proves that under the $q$-periodic Floquet transform $\mathcal{F}_q : \ell^2(\mathbb{Z})
\xrightarrow{\sim} \mathcal{H}_q$, a $q$-periodic Jacobi operator $\mathfrak{J}_{a,b}$ and its
momentum operator $A_a = i[\mathfrak{J}_{a,b}, X]$ are unitarily equivalent to the direct
integrals $\int^\oplus_{[0,1)} \mathfrak{J}_q(\theta)\,d\theta$ and
$\int^\oplus_{[0,1)} A_q(\theta)\,d\theta$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Appendix A:
  `jacobiOperator_eq_floquetConjugate`.
- Appendix B:
  `momentumOperator_eq_floquetConjugate`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Basis-Vector Determination and Trigonometric Action on Fourier Modes -/

/-- Two bounded linear operators on $\ell^2(\mathbb{Z}; \mathbb{C})$ that agree on all
Kronecker delta basis vectors $\delta_n$ are equal. -/
theorem clm_eq_of_single {T₁ T₂ : L2Z →L[ℂ] L2Z}
    (h : ∀ n : ℤ, T₁ (lp.single 2 n (1 : ℂ)) = T₂ (lp.single 2 n (1 : ℂ))) :
    T₁ = T₂ := by
  ext1 ϕ
  have hsum : HasSum (fun n : ℤ ↦ ϕ n • lp.single 2 n (1 : ℂ)) ϕ := by
    have h0 := lp.hasSum_single ENNReal.ofNat_ne_top ϕ
    refine h0.congr_fun fun n ↦ ?_
    ext m
    simp [lp.coeFn_single, Pi.single_apply]
  have h1 : HasSum (fun n : ℤ ↦ T₁ (ϕ n • lp.single 2 n (1 : ℂ))) (T₁ ϕ) :=
    T₁.hasSum hsum
  have h2 : HasSum (fun n : ℤ ↦ T₂ (ϕ n • lp.single 2 n (1 : ℂ))) (T₂ ϕ) :=
    T₂.hasSum hsum
  have heq : (fun n : ℤ ↦ T₁ (ϕ n • lp.single 2 n (1 : ℂ))) =
      (fun n : ℤ ↦ T₂ (ϕ n • lp.single 2 n (1 : ℂ))) := by
    ext n
    simp only [map_smul, h n]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma fourier_one_coe (θ : ℝ) :
    (@fourier 1 1) (θ : AddCircle (1 : ℝ)) = floquetPhase θ := by
  rw [fourier_coe_apply]
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, floquetPhase_def]
  congr 1; ring

private lemma fourier_neg_one_coe (θ : ℝ) :
    (@fourier 1 (-1)) (θ : AddCircle (1 : ℝ)) = floquetPhase (-θ) := by
  rw [fourier_coe_apply]
  simp only [Int.cast_neg, Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one, div_one,
    floquetPhase_def]
  congr 1; ring

private lemma periodicMulL2_fourierLp_of_trig {f : ℝ → ℂ} (hmeas : Measurable f)
    (hper : Function.Periodic f 1) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖f θ‖ ≤ C)
    (c₀ c₁ c₂ : ℂ) (hf : ∀ θ : ℝ, f θ = c₀ + c₁ * floquetPhase θ + c₂ * floquetPhase (-θ))
    (p : ℤ) :
    periodicMulL2 hmeas hper hC hbdd (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)) =
      c₀ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)) +
      c₁ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p)) +
      c₂ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p)) := by
  ext1
  have hm := memLp_periodic_mul hmeas hper hbdd (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p))
  filter_upwards [MemLp.coeFn_toLp hm,
    Lp.coeFn_add (c₀ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)) +
      c₁ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p)))
      (c₂ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p))),
    Lp.coeFn_add (c₀ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)))
      (c₁ • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p))),
    Lp.coeFn_smul c₀ (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)),
    Lp.coeFn_smul c₁ (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p)),
    Lp.coeFn_smul c₂ (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p)),
    coeFn_fourierLp (T := (1 : ℝ)) (p := 2) (-p),
    coeFn_fourierLp (T := (1 : ℝ)) (p := 2) (1 - p),
    coeFn_fourierLp (T := (1 : ℝ)) (p := 2) (-1 - p)] with
    t hml hadd1 hadd2 hsm0 hsm1 hsm2 hf0 hf1 hf2
  rw [periodicMulL2_apply, hml, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsm0, hsm1, hsm2]
  simp only [Pi.smul_apply, smul_eq_mul, hf0, hf1, hf2]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [Function.Periodic.lift_coe, hf θ, ← fourier_one_coe θ, ← fourier_neg_one_coe θ]
  have ha1 : (@fourier 1 (1 - p)) (θ : AddCircle (1 : ℝ)) =
      (@fourier 1 1) (θ : AddCircle (1 : ℝ)) * (@fourier 1 (-p)) (θ : AddCircle (1 : ℝ)) := by
    have h1p : (1 - p : ℤ) = 1 + -p := by ring
    rw [h1p, fourier_add]
  have ha2 : (@fourier 1 (-1 - p)) (θ : AddCircle (1 : ℝ)) =
      (@fourier 1 (-1)) (θ : AddCircle (1 : ℝ)) * (@fourier 1 (-p)) (θ : AddCircle (1 : ℝ)) := by
    have h1p : (-1 - p : ℤ) = -1 + -p := by ring
    rw [h1p, fourier_add]
  rw [ha1, ha2]
  ring

private lemma floquetConjugate_single_of_trig {q : ℕ} (hq : 0 < q)
    (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C)
    (j : Fin q) (p : ℤ) (c₀ c₁ c₂ : Fin q → ℂ)
    (hentry : ∀ (k : Fin q) (θ : ℝ),
      M θ k j = c₀ k + c₁ k * floquetPhase θ + c₂ k * floquetPhase (-θ)) :
    floquetConjugate hq M hmeas hper hC hbdd
        (lp.single 2 ((j.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) =
      ∑ k : Fin q,
        (c₀ k • lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         c₁ k • lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ) +
         c₂ k • lp.single 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ)) := by
  simp only [floquetConjugate_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    floquetTransform_single hq j p]
  have hfib :
      fiberwiseOp M hmeas hper hC hbdd
          (WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) j
            (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)))) =
        ∑ k : Fin q,
          (c₀ k • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k
              (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p))) +
           c₁ k • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k
              (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p))) +
           c₂ k • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k
              (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p)))) := by
    ext k : 1
    rw [fiberwiseOp_ofLp_apply]
    change ∑ j' : Fin q,
      periodicMulL2 (hmeas k j') (fun θ ↦ congrFun (congrFun (hper θ) k) j') hC
        (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) k j').trans (hbdd θ))
        (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) j
          (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)) j') =
      (∑ k' : Fin q,
        (c₀ k' • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k'
            (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p))) +
         c₁ k' • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k'
            (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p))) +
         c₂ k' • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k'
            (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p))))).ofLp k
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
      have hp := periodicMulL2_fourierLp_of_trig (hmeas k j)
        (fun θ ↦ congrFun (congrFun (hper θ) k) j) hC
        (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) k j).trans (hbdd θ))
        (c₀ k) (c₁ k) (c₂ k) (hentry k) p
      rw [hp]
      have hrhs :
          (∑ k' : Fin q,
            (c₀ k' • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k'
                (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p))) +
             c₁ k' • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k'
                (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p))) +
             c₂ k' • WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k'
                (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p))))).ofLp k =
          c₀ k • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)) +
          c₁ k • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (1 - p)) +
          c₂ k • (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-1 - p)) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          simp [Ne.symm hk']
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      exact hrhs.symm
    · intro j' _ hj'
      rw [Pi.single_eq_of_ne hj', map_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hfib, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1p : (1 - p : ℤ) = -(p - 1) := by ring
  have h2p : (-1 - p : ℤ) = -(p + 1) := by ring
  simp only [map_add, map_smul, h1p, h2p, floquetTransform_symm_single_fourierLp hq k]

/-! ### Exact Floquet Intertwining for $\mathfrak{J}_{a,b}$ and $A_a$ -/

private lemma periodic_shift_eq {a b : LInftyReal} {q : ℕ} (hp : isPeriodic q a b)
    (m : ℤ) (p : ℤ) : a (m + p * (q : ℤ)) = a m ∧ b (m + p * (q : ℤ)) = b m := by
  induction p using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep := hp.2 (m + (n : ℤ) * (q : ℤ))
    have hidx : m + ((n : ℤ) + 1) * (q : ℤ) = m + (n : ℤ) * (q : ℤ) + (q : ℤ) := by ring
    rw [hidx]
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩
  | pred n ih =>
    have hstep := hp.2 (m + (-(n : ℤ) - 1) * (q : ℤ))
    have hidx : m + (-(n : ℤ) - 1) * (q : ℤ) + (q : ℤ) = m + -(n : ℤ) * (q : ℤ) := by ring
    rw [hidx] at hstep
    exact ⟨hstep.1.symm.trans ih.1, hstep.2.symm.trans ih.2⟩

/-- Floquet decomposition of a $q$-periodic Jacobi operator:
$\mathfrak{J}_{a,b} = \mathcal{F}_q^{-1} (\int^\oplus_{[0,1)} \mathfrak{J}_q(\theta)\,d\theta)
\mathcal{F}_q$. -/
theorem jacobiOperator_eq_floquetConjugate {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (hp : isPeriodic q a b) :
    JacobiOperator.jacobiOperator a b =
      floquetConjugate hq (floquetMatrix q a b) (measurable_floquetMatrix q a b)
        (periodic_floquetMatrix q a b)
        (by positivity) (norm_floquetMatrix_le q a b) := by
  refine clm_eq_of_single fun n ↦ ?_
  obtain ⟨⟨j, p⟩, rfl⟩ := (periodModEquiv hq).surjective n
  rw [periodModEquiv_apply]
  let k_prev : Fin q := ⟨(j.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
  let k_next : Fin q := ⟨(j.1 + 1) % q, Nat.mod_lt _ hq⟩
  have hprev_iff (k : Fin q) : (k.1 + 1) % q = j.1 ↔ k = k_prev := by
    constructor
    · intro h
      ext; simp only [k_prev]
      have hk : k.1 < q := k.2
      have h1 : (k.1 + 1 + (q - 1)) % q = (j.1 + (q - 1)) % q := by
        rw [Nat.add_mod (k.1 + 1), h, Nat.add_mod_mod]
      have hsum : k.1 + 1 + (q - 1) = k.1 + q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk] at h1
      exact h1
    · intro h; subst h; simp only [k_prev]
      have hj : j.1 < q := j.2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j.1 + (q - 1) + 1 = j.1 + q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hnext_iff (k : Fin q) : (j.1 + 1) % q = k.1 ↔ k = k_next :=
    ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  let c₀ : Fin q → ℂ := fun k ↦
    (if k = j then (b (j.1 : ℤ) : ℂ) else 0) +
    (if k = k_prev ∧ k.1 + 1 ≠ q then (a (k.1 : ℤ) : ℂ) else 0) +
    (if k = k_next ∧ j.1 + 1 ≠ q then (a (j.1 : ℤ) : ℂ) else 0)
  let c₁ : Fin q → ℂ := fun k ↦
    if k = k_prev ∧ k.1 + 1 = q then (a (k.1 : ℤ) : ℂ) else 0
  let c₂ : Fin q → ℂ := fun k ↦
    if k = k_next ∧ j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) else 0
  have hentry (k : Fin q) (θ : ℝ) :
      floquetMatrix q a b θ k j = c₀ k + c₁ k * floquetPhase θ + c₂ k * floquetPhase (-θ) := by
    simp only [floquetMatrix_apply, hprev_iff k, hnext_iff k, c₀, c₁, c₂]
    have hb_eq : (if k = j then (b (k.1 : ℤ) : ℂ) else 0) =
        if k = j then (b (j.1 : ℤ) : ℂ) else 0 := by
      by_cases h : k = j <;> simp [h]
    have hprev_eq :
        (if k = k_prev then (a (k.1 : ℤ) : ℂ) * (if k.1 + 1 = q then floquetPhase θ else 1)
          else 0) =
        (if k = k_prev ∧ k.1 + 1 ≠ q then (a (k.1 : ℤ) : ℂ) else 0) +
          (if k = k_prev ∧ k.1 + 1 = q then (a (k.1 : ℤ) : ℂ) else 0) * floquetPhase θ := by
      by_cases h1 : k = k_prev
      · subst h1; by_cases h2 : k_prev.1 + 1 = q <;> simp [h2]
      · simp [h1]
    have hnext_eq :
        (if k = k_next then (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
          else 0) =
        (if k = k_next ∧ j.1 + 1 ≠ q then (a (j.1 : ℤ) : ℂ) else 0) +
          (if k = k_next ∧ j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) else 0) * floquetPhase (-θ) := by
      by_cases h1 : k = k_next
      · subst h1; by_cases h2 : j.1 + 1 = q <;> simp [h2]
      · simp [h1]
    linear_combination hb_eq + hprev_eq + hnext_eq
  rw [floquetConjugate_single_of_trig hq (floquetMatrix q a b) _ _ _ _ j p c₀ c₁ c₂ hentry]
  have hprev_term :
      (∑ k : Fin q,
        ((if k = k_prev ∧ k.1 + 1 ≠ q then (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_prev ∧ k.1 + 1 = q then (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ))) =
      (a ((j.1 : ℤ) + p * (q : ℤ) - 1) : ℂ) •
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((j.1 : ℤ) + p * (q : ℤ) - 1) (1 : ℂ)) := by
    rw [Finset.sum_eq_single k_prev]
    · by_cases hq1 : k_prev.1 + 1 = q
      · simp only [hq1, ne_eq, not_true_eq_false, and_false, zero_smul, and_self, ↓reduceIte,
          zero_add]
        have hidx : (k_prev.1 : ℤ) + (p - 1) * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) - 1 := by
          have hk_eq : (k_prev.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hq1
          have hj0 : j.1 = 0 := by
            have h := (hprev_iff k_prev).2 rfl
            rw [hq1, Nat.mod_self] at h
            exact h.symm
          simp only [hj0, CharP.cast_eq_zero, zero_add]
          linarith
        have hcoeff : a (k_prev.1 : ℤ) = a ((j.1 : ℤ) + p * (q : ℤ) - 1) := by
          rw [← hidx, ← (periodic_shift_eq hp (k_prev.1 : ℤ) (p - 1)).1]
        rw [hidx, hcoeff]
      · simp only [hq1, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false, zero_smul,
          add_zero]
        have hidx : (k_prev.1 : ℤ) + p * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) - 1 := by
          have h := (hprev_iff k_prev).2 rfl
          have hklt : k_prev.1 + 1 < q := by omega
          rw [Nat.mod_eq_of_lt hklt] at h
          have hk_eq : (k_prev.1 : ℤ) + 1 = (j.1 : ℤ) := by exact_mod_cast h
          linarith
        have hcoeff : a (k_prev.1 : ℤ) = a ((j.1 : ℤ) + p * (q : ℤ) - 1) := by
          rw [← hidx, ← (periodic_shift_eq hp (k_prev.1 : ℤ) p).1]
        rw [hidx, hcoeff]
    · intro k _ hk
      simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ k_prev) hmem
  have hnext_term :
      (∑ k : Fin q,
        ((if k = k_next ∧ j.1 + 1 ≠ q then (a (j.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_next ∧ j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ))) =
      (a ((j.1 : ℤ) + p * (q : ℤ)) : ℂ) •
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((j.1 : ℤ) + p * (q : ℤ) + 1) (1 : ℂ)) := by
    rw [Finset.sum_eq_single k_next]
    · by_cases hjq : j.1 + 1 = q
      · simp only [hjq, ne_eq, not_true_eq_false, and_false, zero_smul, and_self, ↓reduceIte,
          zero_add]
        have hidx : (k_next.1 : ℤ) + (p + 1) * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) + 1 := by
          have hk0 : (k_next.1 : ℤ) = 0 := by simp [k_next, hjq]
          have hj_eq : (j.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hjq
          rw [hk0]; linarith
        rw [hidx, (periodic_shift_eq hp (j.1 : ℤ) p).1]
      · simp only [hjq, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false, zero_smul,
          add_zero]
        have hidx : (k_next.1 : ℤ) + p * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) + 1 := by
          have hjlt : j.1 + 1 < q := by omega
          have hk_eq : (k_next.1 : ℤ) = (j.1 : ℤ) + 1 := by
            simp only [k_next, Nat.mod_eq_of_lt hjlt, Nat.cast_add, Nat.cast_one]
          rw [hk_eq]; ring
        rw [hidx, (periodic_shift_eq hp (j.1 : ℤ) p).1]
    · intro k _ hk
      simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ k_next) hmem
  have hdiag_term :
      (∑ k : Fin q,
        (if k = j then (b (j.1 : ℤ) : ℂ) else 0) •
          lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) =
      (b ((j.1 : ℤ) + p * (q : ℤ)) : ℂ) •
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((j.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) := by
    rw [Finset.sum_eq_single j]
    · simp [(periodic_shift_eq hp (j.1 : ℤ) p).2]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hrhs_split :
      (∑ k : Fin q,
        (c₀ k • lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         c₁ k • lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ) +
         c₂ k • lp.single 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ))) =
      (∑ k : Fin q,
        (if k = j then (b (j.1 : ℤ) : ℂ) else 0) •
          lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) +
      (∑ k : Fin q,
        ((if k = k_prev ∧ k.1 + 1 ≠ q then (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_prev ∧ k.1 + 1 = q then (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ))) +
      (∑ k : Fin q,
        ((if k = k_next ∧ j.1 + 1 ≠ q then (a (j.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_next ∧ j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) else 0) •
            (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c₀, c₁, c₂, add_smul]
    abel
  rw [hrhs_split, hdiag_term, hprev_term, hnext_term]
  ext m
  simp only [JacobiOperator.jacobiOperator_apply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single,
    Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h1 : m + 1 = (j.1 : ℤ) + p * (q : ℤ) ↔ m = (j.1 : ℤ) + p * (q : ℤ) - 1 := by omega
  have h2 : m - 1 = (j.1 : ℤ) + p * (q : ℤ) ↔ m = (j.1 : ℤ) + p * (q : ℤ) + 1 := by omega
  simp only [h1, h2]
  split_ifs <;> subst_vars <;> first | omega | ring_nf

/-- Floquet decomposition of the momentum operator $A_a = i[\mathfrak{J}_{a,b}, X]$
(`Appendix B`):
$A_a = \mathcal{F}_q^{-1} (\int^\oplus_{[0,1)} A_q(\theta)\,d\theta) \mathcal{F}_q$. -/
theorem momentumOperator_eq_floquetConjugate {q : ℕ} (hq : 0 < q) {a : LInftyReal}
    (ha : isPeriodic q a a) :
    momentumOperator a =
      floquetConjugate hq (momentumMatrix q a) (measurable_momentumMatrix q a)
        (periodic_momentumMatrix q a)
        (by positivity) (norm_momentumMatrix_le q a) := by
  refine clm_eq_of_single fun n ↦ ?_
  obtain ⟨⟨j, p⟩, rfl⟩ := (periodModEquiv hq).surjective n
  rw [periodModEquiv_apply]
  let k_prev : Fin q := ⟨(j.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
  let k_next : Fin q := ⟨(j.1 + 1) % q, Nat.mod_lt _ hq⟩
  have hprev_iff (k : Fin q) : (k.1 + 1) % q = j.1 ↔ k = k_prev := by
    constructor
    · intro h
      ext; simp only [k_prev]
      have hk : k.1 < q := k.2
      have h1 : (k.1 + 1 + (q - 1)) % q = (j.1 + (q - 1)) % q := by
        rw [Nat.add_mod (k.1 + 1), h, Nat.add_mod_mod]
      have hsum : k.1 + 1 + (q - 1) = k.1 + q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk] at h1
      exact h1
    · intro h; subst h; simp only [k_prev]
      have hj : j.1 < q := j.2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j.1 + (q - 1) + 1 = j.1 + q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hnext_iff (k : Fin q) : (j.1 + 1) % q = k.1 ↔ k = k_next :=
    ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  let c₀ : Fin q → ℂ := fun k ↦
    (if k = k_prev ∧ k.1 + 1 ≠ q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) +
    (if k = k_next ∧ j.1 + 1 ≠ q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0)
  let c₁ : Fin q → ℂ := fun k ↦
    if k = k_prev ∧ k.1 + 1 = q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0
  let c₂ : Fin q → ℂ := fun k ↦
    if k = k_next ∧ j.1 + 1 = q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0
  have hentry (k : Fin q) (θ : ℝ) :
      momentumMatrix q a θ k j = c₀ k + c₁ k * floquetPhase θ + c₂ k * floquetPhase (-θ) := by
    simp only [momentumMatrix_apply, hprev_iff k, hnext_iff k, c₀, c₁, c₂]
    have hprev_eq :
        (if k = k_prev then
          Complex.I * (a (k.1 : ℤ) : ℂ) * (if k.1 + 1 = q then floquetPhase θ else 1)
          else 0) =
        (if k = k_prev ∧ k.1 + 1 ≠ q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) +
          (if k = k_prev ∧ k.1 + 1 = q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) *
            floquetPhase θ := by
      by_cases h1 : k = k_prev
      · subst h1; by_cases h2 : k_prev.1 + 1 = q <;> simp [h2]
      · simp [h1]
    have hnext_eq :
        (if k = k_next then
          -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
          else 0) =
        (if k = k_next ∧ j.1 + 1 ≠ q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) +
          (if k = k_next ∧ j.1 + 1 = q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) *
            floquetPhase (-θ) := by
      by_cases h1 : k = k_next
      · subst h1; by_cases h2 : j.1 + 1 = q <;> simp [h2]
      · simp [h1]
    linear_combination hprev_eq + hnext_eq
  rw [floquetConjugate_single_of_trig hq (momentumMatrix q a) _ _ _ _ j p c₀ c₁ c₂ hentry]
  have hprev_term :
      (∑ k : Fin q,
        ((if k = k_prev ∧ k.1 + 1 ≠ q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_prev ∧ k.1 + 1 = q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ))) =
      (Complex.I * (a ((j.1 : ℤ) + p * (q : ℤ) - 1) : ℂ)) •
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((j.1 : ℤ) + p * (q : ℤ) - 1) (1 : ℂ)) := by
    rw [Finset.sum_eq_single k_prev]
    · by_cases hq1 : k_prev.1 + 1 = q
      · simp only [hq1, ne_eq, not_true_eq_false, and_false, zero_smul, and_self, ↓reduceIte,
          zero_add]
        have hidx : (k_prev.1 : ℤ) + (p - 1) * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) - 1 := by
          have hk_eq : (k_prev.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hq1
          have hj0 : j.1 = 0 := by
            have h := (hprev_iff k_prev).2 rfl
            rw [hq1, Nat.mod_self] at h
            exact h.symm
          simp only [hj0, CharP.cast_eq_zero, zero_add]
          linarith
        have hcoeff : a (k_prev.1 : ℤ) = a ((j.1 : ℤ) + p * (q : ℤ) - 1) := by
          rw [← hidx, ← (periodic_shift_eq ha (k_prev.1 : ℤ) (p - 1)).1]
        rw [hidx, hcoeff]
      · simp only [hq1, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false, zero_smul,
          add_zero]
        have hidx : (k_prev.1 : ℤ) + p * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) - 1 := by
          have h := (hprev_iff k_prev).2 rfl
          have hklt : k_prev.1 + 1 < q := by omega
          rw [Nat.mod_eq_of_lt hklt] at h
          have hk_eq : (k_prev.1 : ℤ) + 1 = (j.1 : ℤ) := by exact_mod_cast h
          linarith
        have hcoeff : a (k_prev.1 : ℤ) = a ((j.1 : ℤ) + p * (q : ℤ) - 1) := by
          rw [← hidx, ← (periodic_shift_eq ha (k_prev.1 : ℤ) p).1]
        rw [hidx, hcoeff]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ k_prev) hmem
  have hnext_term :
      (∑ k : Fin q,
        ((if k = k_next ∧ j.1 + 1 ≠ q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_next ∧ j.1 + 1 = q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) •
            lp.single 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ))) =
      (-(Complex.I * (a ((j.1 : ℤ) + p * (q : ℤ)) : ℂ))) •
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((j.1 : ℤ) + p * (q : ℤ) + 1) (1 : ℂ)) := by
    rw [Finset.sum_eq_single k_next]
    · by_cases hjq : j.1 + 1 = q
      · simp only [hjq, ne_eq, not_true_eq_false, and_false, zero_smul, and_self, ↓reduceIte,
          zero_add]
        have hidx : (k_next.1 : ℤ) + (p + 1) * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) + 1 := by
          have hk0 : (k_next.1 : ℤ) = 0 := by simp [k_next, hjq]
          have hj_eq : (j.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hjq
          rw [hk0]; linarith
        rw [hidx, (periodic_shift_eq ha (j.1 : ℤ) p).1]
      · simp only [hjq, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false, zero_smul,
          add_zero]
        have hidx : (k_next.1 : ℤ) + p * (q : ℤ) = (j.1 : ℤ) + p * (q : ℤ) + 1 := by
          have hjlt : j.1 + 1 < q := by omega
          have hk_eq : (k_next.1 : ℤ) = (j.1 : ℤ) + 1 := by
            simp only [k_next, Nat.mod_eq_of_lt hjlt, Nat.cast_add, Nat.cast_one]
          rw [hk_eq]; ring
        rw [hidx, (periodic_shift_eq ha (j.1 : ℤ) p).1]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ k_next) hmem
  have hrhs_split :
      (∑ k : Fin q,
        (c₀ k • lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         c₁ k • lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ) +
         c₂ k • lp.single 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ))) =
      (∑ k : Fin q,
        ((if k = k_prev ∧ k.1 + 1 ≠ q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_prev ∧ k.1 + 1 = q then Complex.I * (a (k.1 : ℤ) : ℂ) else 0) •
            lp.single 2 ((k.1 : ℤ) + (p - 1) * (q : ℤ)) (1 : ℂ))) +
      (∑ k : Fin q,
        ((if k = k_next ∧ j.1 + 1 ≠ q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) •
            lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) +
         (if k = k_next ∧ j.1 + 1 = q then -(Complex.I * (a (j.1 : ℤ) : ℂ)) else 0) •
            (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((k.1 : ℤ) + (p + 1) * (q : ℤ)) (1 : ℂ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c₀, c₁, c₂, add_smul]
    abel
  rw [hrhs_split, hprev_term, hnext_term]
  ext m
  simp only [momentumOperator_apply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single,
    Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h1 : m + 1 = (j.1 : ℤ) + p * (q : ℤ) ↔ m = (j.1 : ℤ) + p * (q : ℤ) - 1 := by omega
  have h2 : m - 1 = (j.1 : ℤ) + p * (q : ℤ) ↔ m = (j.1 : ℤ) + p * (q : ℤ) + 1 := by omega
  simp only [h1, h2]
  split_ifs <;> subst_vars <;> first | omega | ring_nf

end Papers.arxiv_2509_16787
