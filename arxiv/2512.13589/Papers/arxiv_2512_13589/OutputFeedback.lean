module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón, "Reciprocal
   relationship between detectability and observability in a non-uniform setting",
   arXiv:2512.13589v1, https://arxiv.org/abs/2512.13589. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13589.NonUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Observability and Controllability Invariance Under Decaying Feedback

Formalization of Section 4 (Lemmas 1–2,
and Theorem 8) and Section 6.1 (State-Feedback Theorem) of Ignacio Huerta and Pablo Monzón,
*"Reciprocal relationship between
detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`,
`JDE-observability.tex`), together with genuine `Fin 2` non-uniform
non-vacuity witnesses, proved under standard Lean axioms.

## Main declarations

* `hasNonUniformBoundedGrowthWith_add_of_exp_decay`: preservation of non-uniform bounded growth
  under exponentially decaying additive perturbations.
* `hasNonUniformBoundedGrowthWith_sub_mul_of_exp_decay`: preservation of non-uniform bounded
  growth under output-feedback perturbations `A - K * C`.
* `hasNUCOBoundM_outputFeedback_of_isNUCO`, `isNUCO_iff_outputFeedback_isNUCO`: explicit
  `M`-Gramian bounds and invariance of NUCO under exponentially decaying output feedback.
* `hasNonUniformBoundedGrowthWith_adjointMatrix`, `isNUCC_iff_stateFeedback_isNUCC`: adjoint
  non-uniform bounded growth preservation and invariance of NUCC under exponentially decaying
  state feedback.
* `fin_two_outputFeedback_nuco_witness`, `fin_two_stateFeedback_nucc_witness`: genuine `Fin 2`
  non-uniform non-vacuity instantiations.
-/

public section
namespace Papers.arxiv_2512_13589
open Set MeasureTheory intervalIntegral Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Real RealInnerProductSpace

local notation "Mat[" m "," n "]" => Matrix m n ℝ
local notation "EucS[" n "]" => EuclideanSpace ℝ n
local notation "Euc[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) M
local notation "Φ[" A "," t "," s "]" => transitionMatrix A t s
local notation "M[" A "," C "," a "," b "]" => observabilityGramianM A C a b

section BoundedGrowthRobustness

private theorem perturbed_integrand_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A P B : ℝ → Mat[n,n]} {K₀ a ε P₀ p : ℝ} (hK₀ : 0 ≤ K₀) (hP₀ : 0 ≤ P₀) (hεp : ε < p)
    (hΦ : ∀ r τ, ‖Φ[A,r,τ]‖ ≤ K₀ * exp (ε * |τ|) * exp (a * |r - τ|))
    (hP_bd : ∀ t, ‖P t‖ ≤ P₀ * exp (-p * |t|)) (r s t₁ : ℝ) :
    ‖Φ[A,r,s] * P s * Φ[B,s,t₁]‖ ≤ K₀ * P₀ * exp (a * |r - s|) * ‖Φ[B,s,t₁]‖ := by
  have hexp : exp (ε * |s|) * exp (-p * |s|) ≤ 1 := by
    rw [← exp_add, ← exp_zero]; exact exp_le_exp.mpr (by nlinarith [abs_nonneg s])
  have h1 : ‖Φ[A,r,s]‖ * ‖P s‖ ≤ K₀ * P₀ * exp (a * |r - s|) :=
    ((mul_le_mul (hΦ r s) (hP_bd s) (norm_nonneg _) (by positivity)).trans_eq
      (show K₀ * exp (ε * |s|) * exp (a * |r - s|) * (P₀ * exp (-p * |s|)) =
        K₀ * P₀ * exp (a * |r - s|) * (exp (ε * |s|) * exp (-p * |s|)) by ring)).trans <|
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (by positivity)
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

private theorem add_exp_decay_dir {n : Type*} [Fintype n] [DecidableEq n]
    {A P : ℝ → Mat[n,n]} (hA : Continuous A) (hP : Continuous P) {K₀ a ε P₀ p : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε) (hP₀ : 0 ≤ P₀) (hεp : ε < p)
    (hP_bd : ∀ t, ‖P t‖ ≤ P₀ * exp (-p * |t|)) (t₁ d u₀ : ℝ) (hd : d = 1 ∨ d = -1)
    (hu₀ : 0 ≤ u₀) :
    ‖Φ[fun t ↦ A t + P t,t₁ + d * u₀,t₁]‖ ≤
      K₀ * exp (ε * |t₁|) * exp ((a + K₀ * P₀) * u₀) := by
  rw [hasNonUniformBoundedGrowthWith_iff] at hBG; obtain ⟨hK₀, ha, hε, hΦ⟩ := hBG
  let B : ℝ → Mat[n,n] := fun t ↦ A t + P t
  have hB : Continuous B := hA.add hP
  have hΦA := continuous_transitionMatrix hA; have hΦB := continuous_transitionMatrix hB
  let ψ : ℝ → ℝ := fun u ↦ exp (-a * u) * ‖Φ[B,t₁ + d * u,t₁]‖
  have hψ_cont : Continuous ψ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hΦB.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)).norm
  have hd_abs : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hgr : ∀ u ∈ Icc 0 u₀, ψ u ≤ K₀ * exp (ε * |t₁|) + (K₀ * P₀) * ∫ v in (0 : ℝ)..u, ψ v :=
    fun u hu ↦ by
    let r : ℝ := t₁ + d * u
    have hsub := transitionMatrix_sub_transitionMatrix hA hB r t₁
    simp_rw [show ∀ s, B s - A s = P s by intro s; dsimp [B]; abel] at hsub
    let f : ℝ → Mat[n,n] := fun s ↦ Φ[A,r,s] * P s * Φ[B,s,t₁]
    have hf_cont : Continuous f :=
      (((hΦA.comp (continuous_const.prodMk continuous_id)).matrix_mul hP).matrix_mul
        (hΦB.comp (continuous_id.prodMk continuous_const)))
    have hint_le : ‖∫ s in t₁..r, f s‖ ≤ ∫ v in (0 : ℝ)..u, ‖f (t₁ + d * v)‖ := by
      rcases hd with rfl | rfl
      · have hc := intervalIntegral.integral_comp_add_left (fun s ↦ ‖f s‖) t₁ (a := 0) (b := u)
        rw [add_zero] at hc
        exact (intervalIntegral.norm_integral_le_integral_norm
          (by dsimp [r]; linarith [hu.1])).trans_eq (by simpa only [r, one_mul] using hc.symm)
      · have hc := intervalIntegral.integral_comp_sub_left (fun s ↦ ‖f s‖) t₁ (a := 0) (b := u)
        rw [sub_zero] at hc; rw [intervalIntegral.integral_symm r t₁, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm
          (by dsimp [r]; linarith [hu.1])).trans_eq
          (by simpa only [r, neg_one_mul, ← sub_eq_add_neg] using hc.symm)
    have hnorm : ‖Φ[B,r,t₁]‖ ≤ K₀ * exp (ε * |t₁|) * exp (a * u) +
        ∫ v in (0 : ℝ)..u, K₀ * P₀ * exp (a * (u - v)) * ‖Φ[B,t₁ + d * v,t₁]‖ := by
      rw [eq_add_of_sub_eq' hsub]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hru : |r - t₁| = u := by
          dsimp [r]; rw [add_sub_cancel_left, abs_mul, hd_abs, one_mul, abs_of_nonneg hu.1]
        simpa only [hru] using hΦ r t₁
      · refine hint_le.trans (intervalIntegral.integral_mono_on hu.1
          ((hf_cont.comp (continuous_const.add
            (continuous_const.mul continuous_id))).norm.intervalIntegrable (μ := volume) 0 u)
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 u) fun v hv ↦ ?_)
        have hrv : |r - (t₁ + d * v)| = u - v := by
          rw [show r - (t₁ + d * v) = d * (u - v) by dsimp [r]; ring, abs_mul, hd_abs, one_mul,
            abs_of_nonneg (sub_nonneg.mpr hv.2)]
        exact (perturbed_integrand_bound hK₀.le hP₀ hεp hΦ hP_bd r (t₁ + d * v) t₁).trans_eq
          (by rw [hrv])
    have hmul := mul_le_mul_of_nonneg_left hnorm (exp_pos (-a * u)).le
    have hpull : exp (-a * u) *
        ∫ v in (0 : ℝ)..u, K₀ * P₀ * exp (a * (u - v)) * ‖Φ[B,t₁ + d * v,t₁]‖ =
        (K₀ * P₀) * ∫ v in (0 : ℝ)..u, ψ v := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_; dsimp [ψ]
      rw [show exp (-a * u) * (K₀ * P₀ * exp (a * (u - v)) * ‖Φ[B,t₁ + d * v,t₁]‖) =
        K₀ * P₀ * ((exp (-a * u) * exp (a * (u - v))) * ‖Φ[B,t₁ + d * v,t₁]‖) by ring,
        ← exp_add, show -a * u + a * (u - v) = -a * v by ring]
    dsimp [ψ]; rwa [mul_add, hpull, show exp (-a * u) * (K₀ * exp (ε * |t₁|) * exp (a * u)) =
      K₀ * exp (ε * |t₁|) by rw [mul_left_comm, ← exp_add]; simp] at hmul
  have hres := mul_le_mul_of_nonneg_left (TauCeti.le_mul_exp_of_le_add_mul_integral
    hψ_cont.continuousOn (by positivity) hgr u₀ ⟨hu₀, le_rfl⟩) (exp_pos (a * u₀)).le
  dsimp [ψ] at hres
  rwa [sub_zero, ← mul_assoc, ← exp_add, show a * u₀ + -a * u₀ = 0 by ring, exp_zero, one_mul,
    mul_left_comm (exp (a * u₀)), ← exp_add,
    show a * u₀ + K₀ * P₀ * u₀ = (a + K₀ * P₀) * u₀ by ring] at hres

/-- Non-uniform bounded growth is preserved under additive perturbations `P(t)` satisfying
`‖P(t)‖ ≤ P₀ * exp (-p * |t|)` with `ε < p` (hence `0 < p`) and `0 ≤ P₀`. -/
theorem hasNonUniformBoundedGrowthWith_add_of_exp_decay {n : Type*} [Fintype n] [DecidableEq n]
    {A P : ℝ → Mat[n,n]} (hA : Continuous A) (hP : Continuous P) {K₀ a ε P₀ p : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε) (hP₀ : 0 ≤ P₀)
    (hP_bd : ∀ t, ‖P t‖ ≤ P₀ * exp (-p * |t|)) (hεp : ε < p) :
    HasNonUniformBoundedGrowthWith (fun t ↦ A t + P t) K₀ (a + K₀ * P₀) ε := by
  have ⟨hK₀, ha, hε, _⟩ := (hasNonUniformBoundedGrowthWith_iff A K₀ a ε).mp hBG
  refine (hasNonUniformBoundedGrowthWith_iff _ _ _ _).mpr ⟨hK₀, by positivity, hε, fun t₂ t₁ ↦ ?_⟩
  rcases le_total t₁ t₂ with ht | ht
  · simpa only [one_mul, add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr ht)] using
      add_exp_decay_dir hA hP hBG hP₀ hεp hP_bd t₁ 1 (t₂ - t₁) (Or.inl rfl) (sub_nonneg.mpr ht)
  · have h := add_exp_decay_dir hA hP hBG hP₀ hεp hP_bd t₁ (-1) (t₁ - t₂) (Or.inr rfl)
      (sub_nonneg.mpr ht)
    rwa [show t₁ + (-1) * (t₁ - t₂) = t₂ by ring,
      show t₁ - t₂ = |t₂ - t₁| by rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]] at h

/-- Non-uniform bounded growth is preserved under exponentially decaying output-feedback
perturbations `A(t) - K(t) * C(t)` with `γ + ε < δ`. -/
theorem hasNonUniformBoundedGrowthWith_sub_mul_of_exp_decay {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {K : ℝ → Mat[n,m]} (hK : Continuous K) {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {K₀ a ε K_bd C_bd δ γ : ℝ} (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε)
    (hK_bd : 0 ≤ K_bd) (hC_bd : 0 ≤ C_bd)
    (hK_exp : ∀ z, ‖K z‖ ≤ K_bd * exp (-δ * |z|))
    (hC_exp : ∀ z, ‖C z‖ ≤ C_bd * exp (γ * |z|)) (hγεδ : γ + ε < δ) :
    HasNonUniformBoundedGrowthWith (fun t ↦ A t - K t * C t) K₀ (a + K₀ * K_bd * C_bd) ε := by
  have hε : 0 < ε := ((hasNonUniformBoundedGrowthWith_iff A K₀ a ε).mp hBG).2.2.1
  have hP_bd : ∀ z, ‖-(K z * C z)‖ ≤ (K_bd * C_bd) * exp (-(δ - γ) * |z|) := fun z ↦ by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans <| (mul_le_mul (hK_exp z) (hC_exp z) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← exp_add]; congr 2; ring)
  simpa only [Pi.neg_apply, sub_eq_add_neg, mul_assoc] using
    hasNonUniformBoundedGrowthWith_add_of_exp_decay hA (hK.matrix_mul hC).neg hBG
      (mul_nonneg hK_bd hC_bd) hP_bd (by linarith)

end BoundedGrowthRobustness

section OutputFeedbackObservability

private noncomputable def phiBound (K₁ a₁ K_bd C_bd δ ε σ : ℝ) : ℝ :=
  (K₁ * K_bd * C_bd) ^ 2 * exp (2 * (a₁ + δ - ε) * σ) / (4 * (a₁ + δ - ε) ^ 2)

private theorem phiBound_nonneg (K₁ a₁ K_bd C_bd δ ε σ : ℝ) :
    0 ≤ phiBound K₁ a₁ K_bd C_bd δ ε σ := by dsimp [phiBound]; positivity

private theorem exp_sq (x : ℝ) : exp x ^ 2 = exp (2 * x) := by
  rw [← exp_nat_mul, Nat.cast_ofNat]

private theorem eucApply_intervalIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Mat[n,n]) (hf : Continuous f) (a b : ℝ) (v : EucS[n]) :
    eucApply (∫ p in a..b, f p) v = ∫ p in a..b, eucApply (f p) v := by
  let L : Mat[n,n] →L[ℝ] EucS[n] := LinearMap.toContinuousLinearMap
    ⟨⟨fun X ↦ eucApply X v, fun _ _ ↦ eucApply_add_left _ _ _⟩,
      fun _ _ ↦ eucApply_smul_left _ _ _⟩
  exact (L.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private theorem inner_observabilityGramianM_nonneg {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {X : ℝ → Mat[n,n]} (hX : Continuous X) {C : ℝ → Mat[m,n]} (hC : Continuous C)
    (t : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (v : EucS[n]) : 0 ≤ ⟪v, Euc[M[X,C,t,t + σ]] v⟫ := by
  rw [inner_observabilityGramianM hX hC t (t + σ) v]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

private theorem integral_exp_mul_sub_le {α a b : ℝ} (hα : 0 < α) :
    ∫ x in a..b, exp (α * (b - x)) ≤ exp (α * (b - a)) / α := by
  have hc := intervalIntegral.integral_comp_sub_left (fun x ↦ exp (α * x)) b (a := a) (b := b)
  rw [sub_self] at hc
  rw [hc, intervalIntegral.integral_comp_mul_left (fun x ↦ exp x) hα.ne', integral_exp,
    mul_zero, exp_zero, smul_eq_mul, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

private theorem integral_exp_mul_sub_const_le {α t σ : ℝ} (hα : 0 < α) :
    ∫ s in t..(t + σ), exp (α * (s - t)) ≤ exp (α * σ) / α := by
  have hc := intervalIntegral.integral_comp_sub_right (fun x ↦ exp (α * x)) t
    (a := t) (b := t + σ)
  rw [sub_self, add_sub_cancel_left] at hc
  rw [hc, intervalIntegral.integral_comp_mul_left (fun x ↦ exp x) hα.ne', integral_exp,
    mul_zero, exp_zero, smul_eq_mul, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

private theorem duhamel_kc_eucApply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {X₁ X₂ : ℝ → Mat[n,n]} (hX₁ : Continuous X₁) (hX₂ : Continuous X₂)
    {K : ℝ → Mat[n,m]} (hK : Continuous K) {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {c : ℝ} (hc : c = 1 ∨ c = -1) (hdiff : ∀ p, X₂ p - X₁ p = c • (K p * C p))
    (t s : ℝ) (v : EucS[n]) :
    ∫ p in t..s, eucApply (Φ[X₁,s,p] * K p * C p * Φ[X₂,p,t]) v =
      c • eucApply (Φ[X₂,s,t] - Φ[X₁,s,t]) v := by
  have hsub := transitionMatrix_sub_transitionMatrix hX₁ hX₂ s t
  simp_rw [hdiff] at hsub
  have hint : Continuous (fun p ↦ Φ[X₁,s,p] * c • (K p * C p) * Φ[X₂,p,t]) :=
    ((((continuous_transitionMatrix hX₁).comp (continuous_const.prodMk continuous_id)).matrix_mul
      ((hK.matrix_mul hC).const_smul c)).matrix_mul
      ((continuous_transitionMatrix hX₂).comp (continuous_id.prodMk continuous_const)))
  have hev := congrArg (fun X ↦ c • eucApply X v) hsub.symm
  rw [eucApply_intervalIntegral _ hint t s v, ← intervalIntegral.integral_smul] at hev
  refine (intervalIntegral.integral_congr fun p _ ↦ ?_).trans hev
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, eucApply_smul_left, smul_smul,
    show c * c = 1 by rcases hc with rfl | rfl <;> norm_num, one_smul]

private theorem delta_duhamel_bound {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {X₁ X₂ : ℝ → Mat[n,n]} (hX₁ : Continuous X₁) (hX₂ : Continuous X₂)
    {K : ℝ → Mat[n,m]} (hK : Continuous K) {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {K₁ a₁ ε K_bd C_bd δ γ : ℝ} (hBG₁ : HasNonUniformBoundedGrowthWith X₁ K₁ a₁ ε)
    (hK_bd : 0 ≤ K_bd) (hγ : 0 ≤ γ) (hK_exp : ∀ z, ‖K z‖ ≤ K_bd * exp (-δ * |z|))
    (hC_exp : ∀ z, ‖C z‖ ≤ C_bd * exp (γ * |z|)) (hγεδ : γ + ε < δ)
    {t σ c : ℝ} (hσ : 0 ≤ σ) (v : EucS[n]) (hc : c = 1 ∨ c = -1)
    (hdiff : ∀ p, X₂ p - X₁ p = c • (K p * C p)) :
    ∫ s in t..(t + σ), ‖eucApply (C s * (Φ[X₂,s,t] - Φ[X₁,s,t])) v‖ ^ 2 ≤
      phiBound K₁ a₁ K_bd C_bd δ ε σ *
        ∫ p in t..(t + σ), ‖eucApply (C p * Φ[X₂,p,t]) v‖ ^ 2 := by
  rw [hasNonUniformBoundedGrowthWith_iff] at hBG₁; obtain ⟨hK₁, ha₁, _, hΦ₁⟩ := hBG₁
  have hα : 0 < 2 * (a₁ + δ - ε) := by linarith
  have hδε : 0 < δ - ε := by linarith
  have hΦ₁c := continuous_transitionMatrix hX₁; have hΦ₂c := continuous_transitionMatrix hX₂
  have hc_sq : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hc_abs : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hint_eq : ∀ s, ‖eucApply (C s * (Φ[X₂,s,t] - Φ[X₁,s,t])) v‖ ^ 2 =
      ‖eucApply (C s) (∫ p in t..s, eucApply (Φ[X₁,s,p] * K p * C p * Φ[X₂,p,t]) v)‖ ^ 2 :=
    fun s ↦ by
    have he := congrArg (c • ·) (duhamel_kc_eucApply hX₁ hX₂ hK hC hc hdiff t s v)
    rw [smul_smul, hc_sq, one_smul] at he
    rw [eucApply_mul, ← he, eucApply_smul_right, norm_smul, Real.norm_eq_abs, hc_abs, one_mul]
  let w : ℝ → EucS[m] := fun p ↦ eucApply (C p * Φ[X₂,p,t]) v
  have hw : Continuous w := continuous_eucApply.comp
    ((hC.matrix_mul (hΦ₂c.comp (continuous_id.prodMk continuous_const))).prodMk continuous_const)
  let I_w : ℝ := ∫ p in t..(t + σ), ‖w p‖ ^ 2
  have hIw_nn : 0 ≤ I_w := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hpt : ∀ s ∈ Icc t (t + σ), ‖eucApply (C s * (Φ[X₂,s,t] - Φ[X₁,s,t])) v‖ ^ 2 ≤
      ((K₁ * K_bd * C_bd) ^ 2 / (2 * (a₁ + δ - ε)) * I_w) *
        exp (2 * (a₁ + δ - ε) * (s - t)) := fun s hs ↦ by
    rw [hint_eq s]
    have hfun_eq : (fun p ↦ eucApply (Φ[X₁,s,p] * K p * C p * Φ[X₂,p,t]) v) =
        fun p ↦ eucApply (Φ[X₁,s,p] * K p) (w p) := funext fun p ↦ by
      dsimp [w]; rw [Matrix.mul_assoc _ (C p), eucApply_mul]
    have hint_c : Continuous (fun p ↦ eucApply (Φ[X₁,s,p] * K p) (w p)) :=
      continuous_eucApply.comp
        (((hΦ₁c.comp (continuous_const.prodMk continuous_id)).matrix_mul hK).prodMk hw)
    have hnorm_C : ‖eucApply (C s) (∫ p in t..s, eucApply (Φ[X₁,s,p] * K p) (w p))‖ ≤
        ‖C s‖ * ∫ p in t..s, (‖Φ[X₁,s,p]‖ * ‖K p‖) * ‖w p‖ :=
      (norm_eucApply_le _ _).trans <| mul_le_mul_of_nonneg_left
        ((intervalIntegral.norm_integral_le_integral_norm hs.1).trans <|
          intervalIntegral.integral_mono_on hs.1
            (hint_c.norm.intervalIntegrable (μ := volume) t s)
            ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) t s) fun p _ ↦
            (norm_eucApply_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))) (norm_nonneg _)
    have hsq_step : ‖eucApply (C s)
          (∫ p in t..s, eucApply (Φ[X₁,s,p] * K p * C p * Φ[X₂,p,t]) v)‖ ^ 2 ≤
        (‖C s‖ ^ 2 * ∫ p in t..s, (‖Φ[X₁,s,p]‖ * ‖K p‖) ^ 2) * ∫ p in t..s, ‖w p‖ ^ 2 := by
      rw [hfun_eq]
      exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm_C 2).trans_eq (mul_pow _ _ _)).trans <|
        (mul_le_mul_of_nonneg_left (sq_intervalIntegral_mul_le hs.1
          (((hΦ₁c.comp (continuous_const.prodMk continuous_id)).norm.mul hK.norm).continuousOn)
          hw.norm.continuousOn) (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    have hIw_sub : ∫ p in t..s, ‖w p‖ ^ 2 ≤ I_w := by
      have hw2 : Continuous (fun p ↦ ‖w p‖ ^ 2) := by fun_prop
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hw2.intervalIntegrable (μ := volume) t s)
        (hw2.intervalIntegrable (μ := volume) s (t + σ))
      have hrem : 0 ≤ ∫ p in s..(t + σ), ‖w p‖ ^ 2 :=
        intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ sq_nonneg _
      dsimp [I_w]; linarith
    have hΦK_pt : ∀ p ∈ Icc t s, (‖Φ[X₁,s,p]‖ * ‖K p‖) ^ 2 ≤
        (K₁ * K_bd) ^ 2 * exp (-2 * (δ - ε) * |s|) * exp (2 * (a₁ + δ - ε) * (s - p)) :=
      fun p hp ↦ by
      have hsp : |s - p| = s - p := abs_of_nonneg (sub_nonneg.mpr hp.2)
      have habs : |s| ≤ |p| + (s - p) := by
        simpa only [hsp, add_sub_cancel] using abs_add_le p (s - p)
      have hexp : exp (ε * |p|) * exp (-δ * |p|) ≤
          exp (-(δ - ε) * |s|) * exp ((δ - ε) * (s - p)) := by
        rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by nlinarith)
      have hprod : ‖Φ[X₁,s,p]‖ * ‖K p‖ ≤
          (K₁ * K_bd) * exp (-(δ - ε) * |s|) * exp ((a₁ + δ - ε) * (s - p)) :=
        calc ‖Φ[X₁,s,p]‖ * ‖K p‖
            ≤ (K₁ * exp (ε * |p|) * exp (a₁ * (s - p))) * (K_bd * exp (-δ * |p|)) := by
                simpa only [hsp] using
                  mul_le_mul (hΦ₁ s p) (hK_exp p) (norm_nonneg _) (by positivity)
          _ = (K₁ * K_bd) * exp (a₁ * (s - p)) * (exp (ε * |p|) * exp (-δ * |p|)) := by ring
          _ ≤ (K₁ * K_bd) * exp (a₁ * (s - p)) *
                (exp (-(δ - ε) * |s|) * exp ((δ - ε) * (s - p))) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (K₁ * K_bd) * exp (-(δ - ε) * |s|) * exp ((a₁ + δ - ε) * (s - p)) := by
                rw [show (K₁ * K_bd) * exp (a₁ * (s - p)) * (exp (-(δ - ε) * |s|) *
                  exp ((δ - ε) * (s - p))) = (K₁ * K_bd) * exp (-(δ - ε) * |s|) *
                  (exp (a₁ * (s - p)) * exp ((δ - ε) * (s - p))) by ring, ← exp_add]
                congr 2; ring
      refine (pow_le_pow_left₀ (by positivity) hprod 2).trans_eq ?_
      rw [mul_pow, mul_pow, exp_sq, exp_sq,
        show 2 * (-(δ - ε) * |s|) = -2 * (δ - ε) * |s| by ring,
        show 2 * ((a₁ + δ - ε) * (s - p)) = 2 * (a₁ + δ - ε) * (s - p) by ring]
    have hint_ΦK : ∫ p in t..s, (‖Φ[X₁,s,p]‖ * ‖K p‖) ^ 2 ≤
        (K₁ * K_bd) ^ 2 * exp (-2 * (δ - ε) * |s|) *
          (exp (2 * (a₁ + δ - ε) * (s - t)) / (2 * (a₁ + δ - ε))) := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hs.1
        ((((hΦ₁c.comp (continuous_const.prodMk continuous_id)).norm.mul
          hK.norm).pow 2).intervalIntegrable t s)
        ((by fun_prop : Continuous _).intervalIntegrable t s) hΦK_pt
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (integral_exp_mul_sub_le hα) (by positivity))
    have hCs_sq : ‖C s‖ ^ 2 ≤ C_bd ^ 2 * exp (2 * γ * |s|) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hC_exp s) 2).trans_eq <| by
        rw [mul_pow, exp_sq]; congr 2; ring
    have hexp_s : exp (2 * γ * |s|) * exp (-2 * (δ - ε) * |s|) ≤ 1 := by
      rw [← exp_add, ← exp_zero]; exact exp_le_exp.mpr (by nlinarith [abs_nonneg s])
    have hprod_bd : ‖C s‖ ^ 2 * ∫ p in t..s, (‖Φ[X₁,s,p]‖ * ‖K p‖) ^ 2 ≤
        ((K₁ * K_bd * C_bd) ^ 2 / (2 * (a₁ + δ - ε))) * exp (2 * (a₁ + δ - ε) * (s - t)) :=
      ((mul_le_mul hCs_sq hint_ΦK (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _)
        (by positivity)).trans_eq (by ring)).trans <| (mul_le_mul_of_nonneg_left hexp_s
        (by positivity : 0 ≤ (K₁ * K_bd * C_bd) ^ 2 / (2 * (a₁ + δ - ε)) *
          exp (2 * (a₁ + δ - ε) * (s - t)))).trans_eq (mul_one _)
    exact hsq_step.trans ((mul_le_mul hprod_bd hIw_sub
      (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hleft_cont : Continuous (fun s ↦ ‖eucApply (C s * (Φ[X₂,s,t] - Φ[X₁,s,t])) v‖ ^ 2) :=
    (continuous_eucApply.comp ((hC.matrix_mul
      ((hΦ₂c.comp (continuous_id.prodMk continuous_const)).sub
        (hΦ₁c.comp (continuous_id.prodMk continuous_const)))).prodMk continuous_const)).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    (hleft_cont.intervalIntegrable t (t + σ))
    ((by fun_prop : Continuous _).intervalIntegrable t (t + σ)) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  refine (hmono.trans (mul_le_mul_of_nonneg_left (integral_exp_mul_sub_const_le hα)
    (by positivity))).trans_eq ?_
  dsimp [phiBound, I_w, w]; field_simp [hα.ne']; ring

private theorem output_gramian_split {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {X₁ X₂ : ℝ → Mat[n,n]} (hX₁ : Continuous X₁) (hX₂ : Continuous X₂)
    {C : ℝ → Mat[m,n]} (hC : Continuous C) (t : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (v : EucS[n]) :
    ⟪v, Euc[M[X₁,C,t,t + σ]] v⟫ ≤
      -⟪v, Euc[M[X₂,C,t,t + σ]] v⟫ +
        2 * sqrt ⟪v, Euc[M[X₁,C,t,t + σ]] v⟫ * sqrt ⟪v, Euc[M[X₂,C,t,t + σ]] v⟫ +
        ∫ s in t..(t + σ), ‖eucApply (C s * (Φ[X₂,s,t] - Φ[X₁,s,t])) v‖ ^ 2 := by
  let u : ℝ → EucS[m] := fun s ↦ eucApply (C s * Φ[X₁,s,t]) v
  let w : ℝ → EucS[m] := fun s ↦ eucApply (C s * Φ[X₂,s,t]) v
  have hu : Continuous u := continuous_eucApply.comp ((hC.matrix_mul
    ((continuous_transitionMatrix hX₁).comp (continuous_id.prodMk continuous_const))).prodMk
    continuous_const)
  have hw : Continuous w := continuous_eucApply.comp ((hC.matrix_mul
    ((continuous_transitionMatrix hX₂).comp (continuous_id.prodMk continuous_const))).prodMk
    continuous_const)
  have hi_w : IntervalIntegrable (fun s ↦ -(‖w s‖ ^ 2)) volume t (t + σ) :=
    (hw.norm.pow 2).neg.intervalIntegrable t (t + σ)
  have hi_uw : IntervalIntegrable (fun s ↦ 2 * ⟪u s, w s⟫) volume t (t + σ) :=
    ((hu.inner hw).const_mul 2).intervalIntegrable t (t + σ)
  have hi_wu : IntervalIntegrable (fun s ↦ ‖w s - u s‖ ^ 2) volume t (t + σ) :=
    ((hw.sub hu).norm.pow 2).intervalIntegrable t (t + σ)
  have hadd1 := intervalIntegral.integral_add (hi_w.add hi_uw) hi_wu
  have hadd2 := intervalIntegral.integral_add hi_w hi_uw
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hadd2
  have hint_eq : ∫ s in t..(t + σ), ‖u s‖ ^ 2 = -(∫ s in t..(t + σ), ‖w s‖ ^ 2) +
      (2 * ∫ s in t..(t + σ), ⟪u s, w s⟫) + ∫ s in t..(t + σ), ‖w s - u s‖ ^ 2 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ ?_, hadd1, hadd2]
    have hs := norm_sub_sq_real (w s) (u s); rw [real_inner_comm] at hs; linarith
  have hcs : ∫ s in t..(t + σ), ⟪u s, w s⟫ ≤
      sqrt (∫ s in t..(t + σ), ‖u s‖ ^ 2) * sqrt (∫ s in t..(t + σ), ‖w s‖ ^ 2) :=
    (intervalIntegral.integral_mono_on (by linarith) ((hu.inner hw).intervalIntegrable t (t + σ))
      ((hu.norm.mul hw.norm).intervalIntegrable t (t + σ))
      fun s _ ↦ real_inner_le_norm (u s) (w s)).trans
      (intervalIntegral_mul_le_sqrt (by linarith) hu.norm.continuousOn hw.norm.continuousOn)
  have hsub_eq : ∫ s in t..(t + σ), ‖w s - u s‖ ^ 2 =
      ∫ s in t..(t + σ), ‖eucApply (C s * (Φ[X₂,s,t] - Φ[X₁,s,t])) v‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [u, w]; rw [Matrix.mul_sub, eucApply_sub_left]
  rw [inner_observabilityGramianM hX₁ hC t (t + σ) v,
    inner_observabilityGramianM hX₂ hC t (t + σ) v]
  dsimp [u, w] at hint_eq hcs hsub_eq; linarith

private theorem lower_quad_bound {L U φ m : ℝ} (hL : 0 < L) (hU : 0 < U) (hm : 0 ≤ m)
    (hineq : L ≤ (φ - 1) * m + 2 * sqrt U * sqrt m) :
    L ^ 2 / (4 * (U + max 0 (φ - 1) * L)) ≤ m := by
  by_cases hφ1 : φ ≤ 1
  · rw [max_eq_left (by linarith), zero_mul, add_zero]
    have hnonpos : (φ - 1) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hm
    have hsq := pow_le_pow_left₀ hL.le (by linarith : L ≤ 2 * sqrt U * sqrt m) 2
    rw [mul_pow, mul_pow, sq_sqrt hU.le, sq_sqrt hm] at hsq
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · let d : ℝ := φ - 1; have hd : 0 < d := by linarith
    rw [max_eq_right hd.le]
    let x : ℝ := sqrt m; let V : ℝ := U + d * L
    have hsq_ge : V ≤ (d * x + sqrt U) ^ 2 := by
      rw [add_sq, mul_pow, sq_sqrt hU.le]; nlinarith [sq_sqrt hm]
    have hdiff : sqrt V - sqrt U ≤ d * x := by
      linarith [sqrt_le_iff.mpr ⟨by positivity, hsq_ge⟩]
    have hmul : d * L ≤ 2 * sqrt V * (d * x) := by
      nlinarith [mul_self_sqrt (by positivity : 0 ≤ V), mul_self_sqrt hU.le,
        sqrt_le_sqrt (show U ≤ V by dsimp [V]; nlinarith),
        mul_nonneg (show 0 ≤ sqrt V + sqrt U by positivity)
        (show 0 ≤ d * x - (sqrt V - sqrt U) by linarith), mul_nonneg hd.le (sqrt_nonneg m)]
    have hsq := pow_le_pow_left₀ hL.le
      (le_of_mul_le_mul_left (by linarith : d * L ≤ d * (2 * sqrt V * x)) hd) 2
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hm] at hsq
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem upper_quad_bound {U Ψ m : ℝ} (hU : 0 < U) (hΨ : 0 ≤ Ψ) (hm : 0 ≤ m)
    (hineq : m ≤ 2 * sqrt U * sqrt m + Ψ) : m ≤ 4 * (U + Ψ) := by
  let x : ℝ := sqrt m
  have h1 : (x - sqrt U) ^ 2 ≤ sqrt (U + Ψ) ^ 2 := by
    rw [sq_sqrt (by positivity)]; nlinarith [sq_sqrt hm, sq_sqrt hU.le]
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) (by
    linarith [(abs_le_of_sq_le_sq' h1 (sqrt_nonneg _)).2,
      sqrt_le_sqrt (by linarith : U ≤ U + Ψ)] : x ≤ 2 * sqrt (U + Ψ)) 2
  rw [mul_pow, sq_sqrt hm, sq_sqrt (by positivity)] at hsq; linarith

/-- Under non-uniform bounded growth of `A` and exponentially decaying output feedback `K * C`
with `γ + ε < δ`, the closed-loop system `(A - K * C, C)` satisfies non-uniform $M$-observability
bounds whenever `(A, C)` is NUCO. -/
theorem hasNUCOBoundM_outputFeedback_of_isNUCO {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {K : ℝ → Mat[n,m]} (hK : Continuous K) {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {K₀ a ε K_bd C_bd δ γ : ℝ} (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε)
    (hK_bd : 0 ≤ K_bd) (hC_bd : 0 ≤ C_bd) (hγ : 0 ≤ γ)
    (hK_exp : ∀ z, ‖K z‖ ≤ K_bd * exp (-δ * |z|))
    (hC_exp : ∀ z, ‖C z‖ ≤ C_bd * exp (γ * |z|)) (hγεδ : γ + ε < δ)
    (hObs : IsNUCO A C) :
    HasNUCOBoundM (fun t ↦ A t - K t * C t) C := by
  let A' : ℝ → Mat[n,n] := fun t ↦ A t - K t * C t
  have hA' : Continuous A' := hA.sub (hK.matrix_mul hC)
  have hBG' := hasNonUniformBoundedGrowthWith_sub_mul_of_exp_decay hA hK hC hBG hK_bd hC_bd
    hK_exp hC_exp hγεδ
  have hM_obs : HasNUCOBoundM A C :=
    (Iff.mp (isNUCO_iff_hasNUCOBoundM_and_hasNUCOBoundN A C) hObs).1
  rw [hasNUCOBoundM_iff] at hM_obs ⊢
  obtain ⟨ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hb⟩ := hM_obs
  let φ : ℝ → ℝ := phiBound K₀ a K_bd C_bd δ ε
  let ψ : ℝ → ℝ := fun σ ↦ phiBound K₀ (a + K₀ * K_bd * C_bd) K_bd C_bd δ ε σ * ϑ₁ σ
  refine ⟨2 * ν₀ + ν₁, ν₁, by linarith, hν₁,
    fun σ ↦ ϑ₀ σ ^ 2 / (4 * (ϑ₁ σ + max 0 (φ σ - 1) * ϑ₀ σ)),
    fun σ ↦ 4 * (ϑ₁ σ + ψ σ),
    fun σ hσ ↦ div_pos (pow_pos (hϑ₀ σ hσ) 2) (by
      have := hϑ₀ σ hσ; have := hϑ₁ σ hσ; have := phiBound_nonneg K₀ a K_bd C_bd δ ε σ
      positivity),
    fun σ hσ ↦ by
      have := hϑ₁ σ hσ; have := phiBound_nonneg K₀ (a + K₀ * K_bd * C_bd) K_bd C_bd δ ε σ
      dsimp [ψ]; positivity,
    fun t ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, htb⟩ := hb t; refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  have hσ_nn : 0 ≤ σ := (hσ₀.trans_le hσ).le
  have hM_bound := htb σ hσ
  have hsymmA := isSymm_observabilityGramianM hA hC t (t + σ)
  have hsymmA' := isSymm_observabilityGramianM hA' hC t (t + σ)
  refine ⟨(smul_one_le_iff_forall_norm_eq_one hsymmA' _).mpr fun v hv ↦ ?_,
      (le_smul_one_iff_forall_norm_eq_one hsymmA' _).mpr fun v hv ↦ ?_⟩
  · have hm_orig_lo := (smul_one_le_iff_forall_norm_eq_one hsymmA _).mp hM_bound.1 v hv
    have hm_orig_hi := (le_smul_one_iff_forall_norm_eq_one hsymmA _).mp hM_bound.2 v hv
    have hm_tilde_nn := inner_observabilityGramianM_nonneg hA' hC t hσ_nn v
    have hsplit := output_gramian_split hA hA' hC t hσ_nn v
    have hdelta := delta_duhamel_bound hA hA' hK hC hBG hK_bd hγ hK_exp hC_exp hγεδ
      (t := t) (c := -1) hσ_nn v (Or.inr rfl) (fun p ↦ by dsimp [A']; simp [sub_eq_add_neg])
    rw [← inner_observabilityGramianM hA' hC t (t + σ) v] at hdelta
    have hcs_le : sqrt ⟪v, Euc[M[A,C,t,t + σ]] v⟫ * sqrt ⟪v, Euc[M[A',C,t,t + σ]] v⟫ ≤
        sqrt (exp (2 * ν₁ * |t|) * ϑ₁ σ) * sqrt ⟪v, Euc[M[A',C,t,t + σ]] v⟫ :=
      mul_le_mul_of_nonneg_right (sqrt_le_sqrt hm_orig_hi) (sqrt_nonneg _)
    have hquad := lower_quad_bound (φ := φ σ) (mul_pos (exp_pos (-2 * ν₀ * |t|)) (hϑ₀ σ hσ_nn))
      (mul_pos (exp_pos (2 * ν₁ * |t|)) (hϑ₁ σ hσ_nn)) hm_tilde_nn (by linarith)
    have hden_le : 4 * (exp (2 * ν₁ * |t|) * ϑ₁ σ +
          max 0 (φ σ - 1) * (exp (-2 * ν₀ * |t|) * ϑ₀ σ)) ≤
        exp (2 * ν₁ * |t|) * (4 * (ϑ₁ σ + max 0 (φ σ - 1) * ϑ₀ σ)) := by
      have hexp_le1 : exp (-2 * ν₀ * |t|) ≤ exp (2 * ν₁ * |t|) :=
        exp_le_exp.mpr (by nlinarith [abs_nonneg t])
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le1
        (hϑ₀ σ hσ_nn).le) (le_max_left 0 (φ σ - 1))]
    have hden_pos : 0 < 4 * (exp (2 * ν₁ * |t|) * ϑ₁ σ +
        max 0 (φ σ - 1) * (exp (-2 * ν₀ * |t|) * ϑ₀ σ)) := by
      have := hϑ₀ σ hσ_nn; have := hϑ₁ σ hσ_nn; have := le_max_left 0 (φ σ - 1); positivity
    refine (div_le_div_of_nonneg_left (sq_nonneg (exp (-2 * ν₀ * |t|) * ϑ₀ σ))
      hden_pos hden_le |>.trans_eq' ?_).trans hquad
    rw [show exp (-2 * (2 * ν₀ + ν₁) * |t|) = exp (-4 * ν₀ * |t|) / exp (2 * ν₁ * |t|) by
        rw [← exp_sub]; congr 1; ring, div_mul_div_comm,
      show (exp (-2 * ν₀ * |t|) * ϑ₀ σ) ^ 2 = exp (-4 * ν₀ * |t|) * ϑ₀ σ ^ 2 by
        rw [mul_pow, exp_sq]; congr 2; ring]
  · have hm_orig_hi := (le_smul_one_iff_forall_norm_eq_one hsymmA _).mp hM_bound.2 v hv
    have hm_orig_nn := inner_observabilityGramianM_nonneg hA hC t hσ_nn v
    have hm_tilde_nn := inner_observabilityGramianM_nonneg hA' hC t hσ_nn v
    have hsplit := output_gramian_split hA' hA hC t hσ_nn v
    have hdelta := delta_duhamel_bound hA' hA hK hC hBG' hK_bd hγ hK_exp hC_exp hγεδ
      (t := t) (c := 1) hσ_nn v (Or.inl rfl) (fun p ↦ by dsimp [A']; simp)
    rw [← inner_observabilityGramianM hA hC t (t + σ) v] at hdelta
    have hdelta_le : ∫ s in t..(t + σ), ‖eucApply (C s * (Φ[A,s,t] - Φ[A',s,t])) v‖ ^ 2 ≤
        exp (2 * ν₁ * |t|) * ψ σ := hdelta.trans <|
      (mul_le_mul_of_nonneg_left hm_orig_hi (phiBound_nonneg _ _ _ _ _ _ _)).trans_eq
        (by dsimp [ψ]; ring)
    have hcs_le : sqrt ⟪v, Euc[M[A',C,t,t + σ]] v⟫ * sqrt ⟪v, Euc[M[A,C,t,t + σ]] v⟫ ≤
        sqrt (exp (2 * ν₁ * |t|) * ϑ₁ σ) * sqrt ⟪v, Euc[M[A',C,t,t + σ]] v⟫ :=
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm_orig_hi) (sqrt_nonneg _)).trans_eq
        (mul_comm _ _)
    exact (upper_quad_bound (mul_pos (exp_pos (2 * ν₁ * |t|)) (hϑ₁ σ hσ_nn))
      (mul_nonneg (exp_pos _).le (mul_nonneg (phiBound_nonneg _ _ _ _ _ _ _) (hϑ₁ σ hσ_nn).le))
      hm_tilde_nn (by linarith)).trans_eq (by ring)

/-- Non-uniform complete observability (NUCO) is preserved under exponentially decaying
output feedback `A(t) - K(t) * C(t)` with `γ + ε < δ`. -/
theorem isNUCO_iff_outputFeedback_isNUCO {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : ℝ → Mat[n,n]} (hA : Continuous A) {K : ℝ → Mat[n,m]} (hK : Continuous K)
    {C : ℝ → Mat[m,n]} (hC : Continuous C) {K₀ a ε K_bd C_bd δ γ : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε) (hK_bd : 0 ≤ K_bd) (hC_bd : 0 ≤ C_bd)
    (hγ : 0 ≤ γ) (hK_exp : ∀ z, ‖K z‖ ≤ K_bd * exp (-δ * |z|))
    (hC_exp : ∀ z, ‖C z‖ ≤ C_bd * exp (γ * |z|)) (hγεδ : γ + ε < δ) :
    IsNUCO A C ↔ IsNUCO (fun t ↦ A t - K t * C t) C := by
  let A' : ℝ → Mat[n,n] := fun t ↦ A t - K t * C t
  have hA' : Continuous A' := hA.sub (hK.matrix_mul hC)
  have forward : ∀ {X : ℝ → Mat[n,n]} (hX : Continuous X) {K' : ℝ → Mat[n,m]}
      (hK' : Continuous K') {a' : ℝ}, HasNonUniformBoundedGrowthWith X K₀ a' ε →
      (∀ z, ‖K' z‖ ≤ K_bd * exp (-δ * |z|)) → IsNUCO X C → IsNUCO (fun t ↦ X t - K' t * C t) C :=
    fun {X} hX K' hK' a' hBG_X hK'_exp hObs ↦ by
    have hX' : Continuous (fun t ↦ X t - K' t * C t) := hX.sub (hK'.matrix_mul hC)
    have hBG_X' := hasNonUniformBoundedGrowthWith_sub_mul_of_exp_decay hX hK' hC hBG_X hK_bd hC_bd
      hK'_exp hC_exp hγεδ
    have hKal := hasNonUniformKalman_of_hasNonUniformBoundedGrowth
      (Iff.mpr (hasNonUniformBoundedGrowth_iff _) ⟨K₀, a' + K₀ * K_bd * C_bd, ε, hBG_X'⟩)
    have hM := hasNUCOBoundM_outputFeedback_of_isNUCO hX hK' hC hBG_X hK_bd hC_bd hγ hK'_exp
      hC_exp hγεδ hObs
    exact Iff.mpr (isNUCO_iff_hasNUCOBoundM_and_hasNUCOBoundN _ C)
      ⟨hM, hasNUCOBoundN_of_hasNonUniformKalman_of_hasNUCOBoundM hX' hC hKal hM⟩
  refine ⟨forward hA hK hBG hK_exp, fun hObs' ↦ ?_⟩
  have hres := forward hA' hK.neg
    (hasNonUniformBoundedGrowthWith_sub_mul_of_exp_decay hA hK hC hBG hK_bd hC_bd hK_exp
      hC_exp hγεδ) (fun z ↦ by rw [Pi.neg_apply, norm_neg]; exact hK_exp z) hObs'
  rwa [show (fun t ↦ A' t - (-K) t * C t) = A by ext t; dsimp [A']; simp] at hres

end OutputFeedbackObservability

section StateFeedbackControllability

/-- Non-uniform bounded growth passes from `A` to its adjoint `A^a(t) = -A(t)^T` with
parameters `(K₀, a + ε, ε)`. -/
theorem hasNonUniformBoundedGrowthWith_adjointMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) {K₀ a ε : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε) :
    HasNonUniformBoundedGrowthWith (adjointMatrix A) K₀ (a + ε) ε := by
  rw [hasNonUniformBoundedGrowthWith_iff] at hBG ⊢; obtain ⟨hK₀, ha, hε, hΦ⟩ := hBG
  refine ⟨hK₀, add_pos ha hε, hε, fun r τ ↦ ?_⟩
  rw [transitionMatrix_adjointMatrix hA r τ, norm_transpose, abs_sub_comm]
  have hle : |r| ≤ |τ| + |τ - r| := by simpa only [sub_sub_cancel] using abs_sub τ (τ - r)
  calc ‖Φ[A,τ,r]‖ ≤ K₀ * exp (ε * |r|) * exp (a * |τ - r|) := hΦ τ r
    _ ≤ K₀ * exp (ε * (|τ| + |τ - r|)) * exp (a * |τ - r|) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hε.le)) hK₀.le)
        (exp_pos _).le
    _ = K₀ * exp (ε * |τ|) * exp ((a + ε) * |τ - r|) := by
        rw [mul_add, exp_add, show K₀ * (exp (ε * |τ|) * exp (ε * |τ - r|)) * exp (a * |τ - r|) =
          K₀ * exp (ε * |τ|) * (exp (ε * |τ - r|) * exp (a * |τ - r|)) by ring, ← exp_add]
        congr 2; ring

/-- Non-uniform complete controllability (NUCC) is preserved under exponentially decaying
state feedback `A(t) - B(t) * F(t)` with `β_c + ε < ℓ_c`. -/
theorem isNUCC_iff_stateFeedback_isNUCC {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] {A : ℝ → Mat[n,n]} (hA : Continuous A) {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F) {K₀ a ε L_c B_c ℓ_c β_c : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε) (hL_c : 0 ≤ L_c) (hB_c : 0 ≤ B_c)
    (hβ_c : 0 ≤ β_c)
    (hF_exp : ∀ z, ‖(F z)ᵀ‖ ≤ L_c * exp (-ℓ_c * |z|))
    (hB_exp : ∀ z, ‖(B z)ᵀ‖ ≤ B_c * exp (β_c * |z|)) (hβℓ : β_c + ε < ℓ_c) :
    IsNUCC A B ↔ IsNUCC (fun t ↦ A t - B t * F t) B := by
  let A_cl : ℝ → Mat[n,n] := fun t ↦ A t - B t * F t
  have hA_cl : Continuous A_cl := hA.sub (hB.matrix_mul hF)
  have hAdj_eq : adjointMatrix A_cl =
      fun t ↦ adjointMatrix A t - (fun z ↦ (F z)ᵀ) t * adjointMatrix B t := by
    ext t i j; simp [A_cl, adjointMatrix_apply, Matrix.transpose_mul, sub_eq_add_neg, add_comm]
  have hObs_iff := isNUCO_iff_outputFeedback_isNUCO (continuous_adjointMatrix hA)
    hF.matrix_transpose (continuous_adjointMatrix hB)
    (hasNonUniformBoundedGrowthWith_adjointMatrix hA hBG) hL_c hB_c hβ_c hF_exp
    (fun z ↦ by rw [adjointMatrix_apply, norm_neg]; exact hB_exp z) hβℓ
  rw [← hAdj_eq] at hObs_iff
  have h1 : IsNUCO (adjointMatrix A) (adjointMatrix B) ↔ IsNUCC A B := by
    simpa only [adjointMatrix_adjointMatrix] using
      isNUCO_iff_adjoint_isNUCC (continuous_adjointMatrix hA) (adjointMatrix B)
  have h2 : IsNUCO (adjointMatrix A_cl) (adjointMatrix B) ↔ IsNUCC A_cl B := by
    simpa only [adjointMatrix_adjointMatrix] using
      isNUCO_iff_adjoint_isNUCC (continuous_adjointMatrix hA_cl) (adjointMatrix B)
  exact h1.symm.trans (hObs_iff.trans h2)

end StateFeedbackControllability

section FinTwoNonVacuity

private noncomputable def finTwoDiagPlant (t : ℝ) : Mat[Fin 2,Fin 2] :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then -t * sin t else -1

private theorem continuous_finTwoDiagPlant : Continuous finTwoDiagPlant := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [finTwoDiagPlant, Matrix.diagonal_apply] <;>
    split_ifs <;> fun_prop

private theorem norm_eucApply_diagonal_sq (d : Fin 2 → ℝ) (v : EucS[Fin 2]) :
    ‖eucApply (Matrix.diagonal d) v‖ ^ 2 = (d 0 * v 0) ^ 2 + (d 1 * v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [eucApply_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, Real.norm_eq_abs, mul_pow,
    sq_abs]

private theorem norm_diagonal_le {d : Fin 2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h0 : |d 0| ≤ c) (h1 : |d 1| ≤ c) : ‖Matrix.diagonal d‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  have hsq : ‖Euc[Matrix.diagonal d] v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by
    rw [toEuclideanCLM_apply_eq_eucApply, norm_eucApply_diagonal_sq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hd0 : d 0 ^ 2 ≤ c ^ 2 := (sq_abs (d 0)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hd1 : d 1 ^ 2 ≤ c ^ 2 := (sq_abs (d 1)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  simpa only [sqrt_sq (norm_nonneg _), sqrt_sq (mul_nonneg hc (norm_nonneg _))] using
    sqrt_le_sqrt (hsq.trans_eq (mul_pow _ _ _).symm)

private theorem transitionMatrix_finTwoDiagPlant (t s : ℝ) :
    Φ[finTwoDiagPlant,t,s] = Matrix.diagonal fun i : Fin 2 ↦
      if i = 0 then exp (t * cos t - s * cos s + sin s - sin t) else exp (-(t - s)) := by
  let f : ℝ → ℝ := fun r ↦ r * cos r - sin r
  let E₀ : Mat[Fin 2,Fin 2] := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let E₁ : Mat[Fin 2,Fin 2] := Matrix.diagonal fun i ↦ if i = 0 then 0 else 1
  let Y : ℝ → Mat[Fin 2,Fin 2] := fun r ↦ exp (f r) • E₀ + exp (-r) • E₁
  have hY : ∀ r, HasDerivAt Y (finTwoDiagPlant r * Y r) r := fun r ↦ by
    have hf : HasDerivAt f (-r * sin r) r :=
      (((hasDerivAt_id r).mul (Real.hasDerivAt_cos r)).sub (Real.hasDerivAt_sin r)).congr_deriv
        (by simp)
    refine (((Real.hasDerivAt_exp (f r)).comp r hf).smul_const E₀ |>.add
      (((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).smul_const E₁)).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E₀, E₁, Y, finTwoDiagPlant, Matrix.mul_apply, Fin.sum_univ_two]; ring
  let Yinv : Mat[Fin 2,Fin 2] := exp (-f s) • E₀ + exp s • E₁
  have hmul := congrArg (· * Yinv) (eq_transitionMatrix_mul continuous_finTwoDiagPlant hY t s)
  have hYY : Y s * Yinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, Yinv, E₀, E₁, Matrix.mul_apply, Fin.sum_univ_two, ← exp_add]
  rw [Matrix.mul_assoc, hYY, Matrix.mul_one] at hmul
  rw [← hmul]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Y, Yinv, E₀, E₁, Matrix.mul_apply, Fin.sum_univ_two, ← exp_add, f] <;> ring_nf

private theorem abs_phase_diff_le (r τ : ℝ) :
    |r * cos r - τ * cos τ + sin τ - sin r| ≤ 2 + 2 * |τ| + |r - τ| := by
  have heq : r * cos r - τ * cos τ + sin τ - sin r =
      (r - τ) * cos r + τ * (cos r - cos τ) + (sin τ - sin r) := by ring
  have h1 : |(r - τ) * cos r| ≤ |r - τ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one r)
  have h2 : |τ * (cos r - cos τ)| ≤ 2 * |τ| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [Real.abs_cos_le_one r, Real.abs_cos_le_one τ]))
      (abs_nonneg _)
  have h3 : |sin τ - sin r| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one τ, Real.abs_sin_le_one r])
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)).trans (by linarith)

private theorem hasNonUniformBoundedGrowthWith_finTwoDiagPlant :
    HasNonUniformBoundedGrowthWith finTwoDiagPlant (exp 2) 1 2 := by
  rw [hasNonUniformBoundedGrowthWith_iff]
  refine ⟨exp_pos 2, zero_lt_one, two_pos, fun r τ ↦ ?_⟩
  rw [transitionMatrix_finTwoDiagPlant r τ]
  refine norm_diagonal_le (by positivity) ?_ ?_ <;>
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
    rw [abs_of_pos (exp_pos _), ← exp_add, ← exp_add] <;> apply exp_le_exp.mpr
  · exact (le_abs_self _).trans ((abs_phase_diff_le r τ).trans_eq (by ring))
  · linarith [neg_le_abs (r - τ), abs_nonneg τ]

private theorem not_hasKalmanCondition_finTwoDiagPlant :
    ¬ HasKalmanCondition finTwoDiagPlant := by
  rw [hasKalmanCondition_iff]; rintro ⟨α, _, _, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (α (π / 2) / (2 * π))
  let t : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * π
  let s : ℝ := 3 * π / 2 + 2 * (k : ℝ) * π
  have ht_eq : t = ((k + 1 : ℕ) : ℝ) * (2 * π) := by dsimp [t]; ring
  have hs_eq : s = (π / 2 + π) + (k : ℕ) * (2 * π) := by dsimp [s]; ring
  have hts : |t - s| = π / 2 := by
    rw [show t - s = π / 2 by dsimp [t, s]; push_cast; ring, abs_of_pos (half_pos Real.pi_pos)]
  have hphase : t * cos t - s * cos s + sin s - sin t = 2 * ((k + 1 : ℕ) : ℝ) * π - 1 := by
    rw [show cos t = 1 by rw [ht_eq, Real.cos_periodic.nat_mul_eq, Real.cos_zero],
      show sin t = 0 by rw [ht_eq, Real.sin_periodic.nat_mul_eq, Real.sin_zero],
      show cos s = 0 by rw [hs_eq, (Real.cos_periodic.nat_mul k) _, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero],
      show sin s = -1 by rw [hs_eq, (Real.sin_periodic.nat_mul k) _, Real.sin_add_pi,
        Real.sin_pi_div_two]]
    ring
  let e₀ : EucS[Fin 2] := EuclideanSpace.single 0 1
  have hnorm_eq : ‖eucApply Φ[finTwoDiagPlant,t,s] e₀‖ =
      exp (2 * ((k + 1 : ℕ) : ℝ) * π - 1) := by
    rw [transitionMatrix_finTwoDiagPlant t s, hphase, ← sqrt_sq (norm_nonneg _),
      norm_eucApply_diagonal_sq]
    simp only [Fin.isValue, ↓reduceIte, e₀, PiLp.single_apply, one_ne_zero, mul_one, mul_zero]
    norm_num; exact sqrt_sq (exp_pos _).le
  have hle : exp (2 * ((k + 1 : ℕ) : ℝ) * π - 1) ≤ α (π / 2) := by
    simpa [hnorm_eq, hts] using (norm_eucApply_le Φ[finTwoDiagPlant,t,s] e₀).trans
      (hbound t s |>.trans_eq' (by simp [e₀]))
  have hlin : 2 * ((k + 1 : ℕ) : ℝ) * π ≤ α (π / 2) := by
    linarith [hle, Real.add_one_le_exp (2 * ((k + 1 : ℕ) : ℝ) * π - 1)]
  have hlt : α (π / 2) < 2 * π * (k : ℝ) := (div_lt_iff₀' Real.two_pi_pos).mp hk
  push_cast at hlin; linarith [Real.two_pi_pos]

private theorem hasNUCOBoundM_finTwoDiagPlant :
    HasNUCOBoundM finTwoDiagPlant (fun _ ↦ (1 : Mat[Fin 2,Fin 2])) := by
  have hC : Continuous (fun _ : ℝ ↦ (1 : Mat[Fin 2,Fin 2])) := continuous_const
  rw [hasNUCOBoundM_iff]
  refine ⟨2, 2, zero_le_two, zero_le_two, fun s ↦ exp (-4 - 2 * s),
    fun s ↦ (s + 1) * exp (4 + 2 * s), fun _ _ ↦ exp_pos _,
    fun s hs ↦ mul_pos (by linarith) (exp_pos _), fun r ↦ ⟨1, zero_lt_one, fun σ hσ ↦ ?_⟩⟩
  have hg_cont : ∀ v : EucS[Fin 2],
      Continuous (fun s ↦ ‖eucApply (1 * Φ[finTwoDiagPlant,s,r]) v‖ ^ 2) := fun v ↦
    (continuous_eucApply.comp ((continuous_const.matrix_mul
      ((continuous_transitionMatrix continuous_finTwoDiagPlant).comp
        (continuous_id.prodMk continuous_const))).prodMk continuous_const)).norm.pow 2
  have hEntry : ∀ v : EucS[Fin 2], ‖v‖ = 1 → ∀ s ∈ Icc r (r + σ),
      exp (-4 - 2 * σ) * exp (-4 * |r|) ≤ ‖eucApply (1 * Φ[finTwoDiagPlant,s,r]) v‖ ^ 2 ∧
      ‖eucApply (1 * Φ[finTwoDiagPlant,s,r]) v‖ ^ 2 ≤ exp (4 + 2 * σ) * exp (4 * |r|) :=
    fun v hv s hs ↦ by
    have hsr : |s - r| ≤ σ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hexp_sq : ∀ x, |x| ≤ 2 + 2 * |r| + σ → exp (-4 - 2 * σ) * exp (-4 * |r|) ≤ exp x ^ 2 ∧
        exp x ^ 2 ≤ exp (4 + 2 * σ) * exp (4 * |r|) := fun x hx ↦ by
      rw [exp_sq, ← exp_add, ← exp_add]
      exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp hx).1]),
        exp_le_exp.mpr (by linarith [(abs_le.mp hx).2])⟩
    have h0 := hexp_sq _ ((abs_phase_diff_le s r).trans (by linarith))
    have h1 := hexp_sq (-(s - r)) (by rw [abs_neg]; linarith [abs_nonneg r])
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [← hsq, hv, one_pow]
    rw [Matrix.one_mul, transitionMatrix_finTwoDiagPlant s r, norm_eucApply_diagonal_sq]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
      by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
  have hsymmM := isSymm_observabilityGramianM continuous_finTwoDiagPlant hC r (r + σ)
  refine ⟨(smul_one_le_iff_forall_norm_eq_one hsymmM _).mpr fun v hv ↦ ?_,
      (le_smul_one_iff_forall_norm_eq_one hsymmM _).mpr fun v hv ↦ ?_⟩ <;>
  rw [inner_observabilityGramianM continuous_finTwoDiagPlant hC r (r + σ) v]
  · have hlo := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r ≤ r + σ)
      (continuous_const.intervalIntegrable r (r + σ)) ((hg_cont v).intervalIntegrable r (r + σ))
      fun s hs ↦ (hEntry v hv s hs).1
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hlo
    exact ((mul_le_mul_of_nonneg_right (by linarith : 1 ≤ σ) (by positivity)).trans_eq' (by
      rw [show (-2 * 2 * |r| : ℝ) = -4 * |r| by ring, mul_comm (exp (-4 * |r|)), one_mul])).trans
      hlo
  · have hhi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r ≤ r + σ)
      ((hg_cont v).intervalIntegrable r (r + σ)) (continuous_const.intervalIntegrable r (r + σ))
      fun s hs ↦ (hEntry v hv s hs).2
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hhi
    exact hhi.trans ((mul_le_mul_of_nonneg_right (by linarith : σ ≤ σ + 1)
      (by positivity)).trans_eq (by rw [show (2 * 2 * |r| : ℝ) = 4 * |r| by ring]; ring))

private theorem isNUCO_finTwoDiagPlant :
    IsNUCO finTwoDiagPlant (fun _ ↦ (1 : Mat[Fin 2,Fin 2])) := by
  have hKal := hasNonUniformKalman_of_hasNonUniformBoundedGrowth
    ((hasNonUniformBoundedGrowth_iff _).mpr
      ⟨exp 2, 1, 2, hasNonUniformBoundedGrowthWith_finTwoDiagPlant⟩)
  exact (isNUCO_iff_hasNUCOBoundM_and_hasNUCOBoundN _ _).mpr
    ⟨hasNUCOBoundM_finTwoDiagPlant, hasNUCOBoundN_of_hasNonUniformKalman_of_hasNUCOBoundM
      continuous_finTwoDiagPlant continuous_const hKal hasNUCOBoundM_finTwoDiagPlant⟩

private theorem norm_one_finTwo_le : ‖(1 : Mat[Fin 2,Fin 2])‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [toEuclideanCLM_apply_eq_eucApply, eucApply_one, one_mul]

private noncomputable def finTwoDecayGain (z : ℝ) : Mat[Fin 2,Fin 2] := exp (-4 * |z|) • 1

private theorem continuous_finTwoDecayGain : Continuous finTwoDecayGain :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul continuous_const

private theorem norm_finTwoDecayGain_le (z : ℝ) : ‖finTwoDecayGain z‖ ≤ 1 * exp (-4 * |z|) := by
  rw [finTwoDecayGain, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right norm_one_finTwo_le (exp_pos _).le

/-- Genuine `Fin 2` non-uniform non-vacuity witness for `isNUCO_iff_outputFeedback_isNUCO`. -/
theorem fin_two_outputFeedback_nuco_witness :
    ∃ (A K C : ℝ → Mat[Fin 2,Fin 2]),
      Continuous A ∧ Continuous K ∧ Continuous C ∧
      HasNonUniformBoundedGrowthWith A (exp 2) 1 2 ∧ ¬ HasKalmanCondition A ∧
      (∀ z, ‖K z‖ ≤ 1 * exp (-4 * |z|)) ∧ (∀ z, ‖C z‖ ≤ 1 * exp (0 * |z|)) ∧
      IsNUCO A C ∧ IsNUCO (fun t ↦ A t - K t * C t) C := by
  have hC_exp : ∀ z, ‖(1 : Mat[Fin 2,Fin 2])‖ ≤ 1 * exp (0 * |z|) := fun z ↦ by
    rw [zero_mul, exp_zero, mul_one]; exact norm_one_finTwo_le
  exact ⟨finTwoDiagPlant, finTwoDecayGain, fun _ ↦ 1, continuous_finTwoDiagPlant,
    continuous_finTwoDecayGain, continuous_const, hasNonUniformBoundedGrowthWith_finTwoDiagPlant,
    not_hasKalmanCondition_finTwoDiagPlant, norm_finTwoDecayGain_le, hC_exp,
    isNUCO_finTwoDiagPlant, (Iff.mp (isNUCO_iff_outputFeedback_isNUCO continuous_finTwoDiagPlant
      continuous_finTwoDecayGain continuous_const hasNonUniformBoundedGrowthWith_finTwoDiagPlant
      zero_le_one zero_le_one le_rfl norm_finTwoDecayGain_le hC_exp
      (by norm_num))) isNUCO_finTwoDiagPlant⟩

/-- Genuine `Fin 2` non-uniform non-vacuity witness for `isNUCC_iff_stateFeedback_isNUCC`. -/
theorem fin_two_stateFeedback_nucc_witness :
    ∃ (A B F : ℝ → Mat[Fin 2,Fin 2]),
      Continuous A ∧ Continuous B ∧ Continuous F ∧
      HasNonUniformBoundedGrowthWith A (exp 2) 3 2 ∧ ¬ HasKalmanCondition A ∧
      (∀ z, ‖(F z)ᵀ‖ ≤ 1 * exp (-4 * |z|)) ∧ (∀ z, ‖(B z)ᵀ‖ ≤ 1 * exp (0 * |z|)) ∧
      IsNUCC A B ∧ IsNUCC (fun t ↦ A t - B t * F t) B := by
  let A_c : ℝ → Mat[Fin 2,Fin 2] := adjointMatrix finTwoDiagPlant
  let B : ℝ → Mat[Fin 2,Fin 2] := fun _ ↦ 1
  have hA_c := continuous_adjointMatrix continuous_finTwoDiagPlant
  have hBG_c : HasNonUniformBoundedGrowthWith A_c (exp 2) 3 2 := by
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      hasNonUniformBoundedGrowthWith_adjointMatrix continuous_finTwoDiagPlant
        hasNonUniformBoundedGrowthWith_finTwoDiagPlant
  have hNotKal_c : ¬ HasKalmanCondition A_c := by
    rw [hasKalmanCondition_iff]; rintro ⟨α, hαp, hαm, hb⟩
    refine not_hasKalmanCondition_finTwoDiagPlant
      (Iff.mpr (hasKalmanCondition_iff _) ⟨α, hαp, hαm, fun r τ ↦ ?_⟩)
    simpa [A_c, transitionMatrix_adjointMatrix continuous_finTwoDiagPlant, norm_transpose,
      abs_sub_comm] using hb τ r
  have hF_exp : ∀ z, ‖(finTwoDecayGain z)ᵀ‖ ≤ 1 * exp (-4 * |z|) := fun z ↦ by
    rw [norm_transpose]; exact norm_finTwoDecayGain_le z
  have hB_exp : ∀ z, ‖(B z)ᵀ‖ ≤ 1 * exp (0 * |z|) := fun z ↦ by
    rw [Matrix.transpose_one, zero_mul, exp_zero, mul_one]; exact norm_one_finTwo_le
  have hCC : IsNUCC A_c B := by
    let C_neg : ℝ → Mat[Fin 2,Fin 2] := fun _ ↦ -1
    have hM_eq : ∀ a b, M[finTwoDiagPlant,C_neg,a,b] = M[finTwoDiagPlant,B,a,b] := fun a b ↦ by
      rw [observabilityGramianM_def finTwoDiagPlant C_neg a b,
        observabilityGramianM_def finTwoDiagPlant B a b]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [C_neg, B, Matrix.transpose_one]
    have hN_eq : ∀ a b, observabilityGramianN finTwoDiagPlant C_neg a b =
        observabilityGramianN finTwoDiagPlant B a b := fun a b ↦ by
      rw [observabilityGramianN_def finTwoDiagPlant C_neg a b,
        observabilityGramianN_def finTwoDiagPlant B a b]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [C_neg, B, Matrix.transpose_one]
    have hObs_neg : IsNUCO finTwoDiagPlant C_neg := by
      simpa only [isNUCO_iff, hM_eq, hN_eq] using isNUCO_finTwoDiagPlant
    have hAdjB : adjointMatrix C_neg = B := by ext t i j; simp [C_neg, B, adjointMatrix_apply]
    simpa only [hAdjB] using
      (Iff.mp (isNUCO_iff_adjoint_isNUCC continuous_finTwoDiagPlant C_neg)) hObs_neg
  exact ⟨A_c, B, finTwoDecayGain, hA_c, continuous_const, continuous_finTwoDecayGain, hBG_c,
    hNotKal_c, hF_exp, hB_exp, hCC, (Iff.mp (isNUCC_iff_stateFeedback_isNUCC hA_c continuous_const
      continuous_finTwoDecayGain hBG_c zero_le_one zero_le_one le_rfl hF_exp hB_exp
      (by norm_num))) hCC⟩

end FinTwoNonVacuity

end Papers.arxiv_2512_13589
