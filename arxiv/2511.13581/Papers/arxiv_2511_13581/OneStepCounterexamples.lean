module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.GirsanovBridge

/-!
# One-Step ($k = 1$) Forward-Euler Counterexamples to Eq. (2.33) and Proposition 5.1

Formalizes the finite-step ($k = 1$) forward-Euler counterexamples to literal finite-$k$ equalities
in Detlef Lehmann, *"Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and
Girsanov Transformation"* (`arXiv:2511.13581v1`), under standard Lean axioms:

- At $k = 1$, `mainSDETraj ... ω 0 = 0` and `energyW ε μ r s u 0 = 0`, so both
  `mainBoltzmannWeight` and `prop51ItoWeight` equal `1` everywhere on `HubbardPathNoise Γ 1`,
  and their expectations under `hubbardQMCMeasure Γ 1` equal `1` (matched via
  `proposition_5_1_real_boltzmann` in the real-drift regime).
- For any nonempty finite ordered lattice `Γ`, any hopping matrix `ε`, couplings `μ, r, s`,
  $u \ne 0$, and $dt > 0$, Hermiticity and tracelessness of `hubbardH ε μ r s u` together with
  strict convexity of $\exp$ yield
  $1 < \mathrm{Re}\bigl(\mathrm{Tr}_{\mathcal{F}}(e^{-dt\,H}) / 4^{|\Gamma|}\bigr)$, refuting
  finite-$k$ equality at $k = 1$ (with and without the `partition_exp_factor_cancel` prefactor),
  together with the explicit $\Gamma = \mathrm{Fin}\,1$, $\varepsilon = 0$, $u = 4$, $dt = 1$
  witness where $\mathrm{Tr}_{\mathcal{F}}(e^{-H}) / 4 = \cosh(1) > 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped Matrix

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ

section ImportedDefAPI
variable {Γ : Type*}

private lemma energyW_eq [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) (G : CMat Γ) :
    energyW ε μ r s u G =
      let εC := ε.map (algebraMap ℝ ℂ) - (μ : ℂ) • (1 : Matrix Γ Γ ℂ)
      let Gab_uu := subBlock G 0 .up 1 .up; let Gab_ud := subBlock G 0 .up 1 .down
      let Gab_du := subBlock G 0 .down 1 .up; let Gab_dd := subBlock G 0 .down 1 .down
      let Gaa_ud := subBlock G 0 .up 0 .down; let Gbb_ud := subBlock G 1 .up 1 .down
      (1 / 2 : ℂ) * Matrix.trace
          (εC * (Gab_uu + Gab_dd) + ((s + r : ℝ) : ℂ) • Gab_du + ((s - r : ℝ) : ℂ) • Gab_ud) +
        ((u : ℂ) / 4) * ∑ j : Γ,
          (Gab_uu j j * Gab_dd j j - Gab_ud j j * Gab_du j j - Gaa_ud j j * Gbb_ud j j) := rfl

private lemma hubbardH_eq [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) :
    hubbardH (Γ := Γ) ε μ r s u = hubbardH0 ε μ r s + hubbardInt u := rfl

private lemma hubbardH0_eq [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    hubbardH0 (Γ := Γ) ε μ r s = (Complex.I / 2) • (
      (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) + majoranaA (.down, i) * majoranaB (.down, j))) +
      ((s - r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
      ((s + r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j))) := rfl

private lemma h0Matrix_eq [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    h0Matrix ε μ r s =
      let A := (h0UpperReal ε μ r s).map (algebraMap ℝ ℂ)
      ofFlavorBlocks 0 A (-Aᵀ) 0 := rfl

private lemma majoranaQuad_eq [Fintype Γ] [LinearOrder Γ]
    (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuad M = (Complex.I / 4) • ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
      M x y • (majoranaOp x * majoranaOp y) := rfl

private lemma atomisticEig_eq [Fintype Γ] [LinearOrder Γ] (u : ℝ) (s : Finset (SpinSite Γ)) :
    atomisticEig u s =
      (u / 4 : ℂ) * ∑ j : Γ, if ((.up, j) ∈ s ↔ (.down, j) ∈ s) then (1 : ℂ) else -1 := rfl

end ImportedDefAPI

section OneStepCounterexamples

/-- At $G = 0$, the grand canonical energy functional $W(0)$ vanishes identically. -/
theorem energyW_zero {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) : energyW ε μ r s u (0 : CMat Γ) = 0 := by
  rw [energyW_eq]; have hsub (f₁ f₂ : Fin 2) (σ₁ σ₂ : Spin) :
      subBlock (0 : CMat Γ) f₁ σ₁ f₂ σ₂ = 0 := by ext i j; simp
  simp [hsub]

/-- At $k = 1$, `mainBoltzmannWeight` is identically `1` on `HubbardPathNoise Γ 1`. -/
theorem mainBoltzmannWeight_k1_eq_one {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    (ω : HubbardPathNoise Γ 1) :
    mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω = 1 := by
  rw [mainBoltzmannWeight_apply, Fin.sum_univ_one, Fin.val_zero, mainSDETraj_apply]
  change Complex.exp (-((dt : ℂ) * energyW ε μ r s u 0)) = 1
  rw [energyW_zero, mul_zero, neg_zero, Complex.exp_zero]

/-- At $k = 1$, the `hubbardQMCMeasure Γ 1`-integral of `mainBoltzmannWeight` equals `1`. -/
theorem integral_mainBoltzmannWeight_k1 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) :
    ∫ ω : HubbardPathNoise Γ 1, mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω
      ∂(hubbardQMCMeasure Γ 1) = 1 := by
  simp_rw [mainBoltzmannWeight_k1_eq_one]; simp [probReal_univ]

/-- At $k = 1$, `prop51ItoWeight` is identically `1` on `HubbardPathNoise Γ 1`. -/
theorem prop51ItoWeight_k1_eq_one {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = (w₁ : ℂ) * ε₁) (hν₂ : ν₂ ^ 2 = (w₂ : ℂ) * ε₂)
    (hν₃ : ν₃ ^ 2 = (w₃ : ℂ) * ε₃) (ω : HubbardPathNoise Γ 1) :
    prop51ItoWeight ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω = 1 := by
  have hpart := partition_exp_factor_cancel (Γ := Γ) (u := u) (dt := dt) (β := (1 : ℕ) * dt)
    (k := 1) rfl h1 h2 h3 hν₁ hν₂ hν₃
  have htrace_one : (1 : CMat Γ).trace = (4 * Fintype.card Γ : ℂ) := by
    change (1 : Matrix (Fin 2 × Spin × Γ) (Fin 2 × Spin × Γ) ℂ).trace = _
    simp [Matrix.trace_one, Fintype.card_prod]; ring
  rw [prop51ItoWeight_apply, Fin.prod_univ_one]
  simp only [Fin.val_zero, untransformedSDEPrefix_zero, smul_zero, prop51ItoStepLog_apply,
    Matrix.trace_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, hpart.1,
    Matrix.trace_smul, smul_eq_mul, htrace_one, ← Complex.exp_add]
  rw [← Complex.exp_zero]; congr 1; push_cast; ring

/-- At $k = 1$, for any valid 3-channel coupling parameters, the `hubbardQMCMeasure Γ 1`-integral
of `prop51ItoWeight` equals `1`. -/
theorem integral_prop51ItoWeight_k1 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ dt : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = (w₁ : ℂ) * ε₁) (hν₂ : ν₂ ^ 2 = (w₂ : ℂ) * ε₂)
    (hν₃ : ν₃ ^ 2 = (w₃ : ℂ) * ε₃) :
    ∫ ω : HubbardPathNoise Γ 1, prop51ItoWeight ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω
      ∂(hubbardQMCMeasure Γ 1) = 1 := by
  simp_rw [prop51ItoWeight_k1_eq_one ε μ r s u w₁ w₂ w₃ dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
    h1 h2 h3 hν₁ hν₂ hν₃]; simp [probReal_univ]

/-- At $k = 1$ in the real-drift regime, `proposition_5_1_real_boltzmann` gives
$\int \mathrm{prop51ItoWeight}\,dP_1 = 1$. -/
theorem integral_prop51ItoWeight_k1_real {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u w₁ w₂ εu dt : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (hdt : 0 ≤ dt) (ε₃ : ℂ) :
    ∫ ω : HubbardPathNoise Γ 1, prop51ItoWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu)
      (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ω ∂(hubbardQMCMeasure Γ 1) = 1 := by
  have hboltz : (mainBoltzmannWeight (Γ := Γ) (k := 1) ε μ r s u dt
      (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃) = fun _ ↦ 1 :=
    funext (mainBoltzmannWeight_k1_eq_one ε μ r s u dt _ _ _ 0 _ _ ε₃)
  have hp51 := proposition_5_1_real_boltzmann hε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃
    (k := 1) (fun _ ↦ 1) (by rw [hboltz]; simp) (by rw [hboltz]; simp) (by rw [hboltz]; simp)
  rw [hp51.2.2.2.2.1, integral_mainBoltzmannWeight_k1]

private lemma majoranaOp_list_prod_swap_of_notMem {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (x : MajoranaIdx Γ) : ∀ (l : List (MajoranaIdx Γ)), (∀ y ∈ l, x ≠ y) →
      (l.map majoranaOp).prod * majoranaOp x =
        (-1 : ℂ) ^ l.length • (majoranaOp x * (l.map majoranaOp).prod)
  | [], _ => by simp
  | y :: ys, hxy => by
    have ih := majoranaOp_list_prod_swap_of_notMem x ys fun z hz ↦ hxy z (by simp [hz])
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
    rw [ih, mul_smul_comm, ← mul_assoc (majoranaOp y), majoranaOp_mul_swap (hxy y (by simp)).symm,
      neg_mul, smul_neg, ← neg_smul, pow_succ', neg_one_mul, mul_assoc]

private lemma trace_majoranaOp_mul_list_eq_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {x : MajoranaIdx Γ} {l : List (MajoranaIdx Γ)} (hlen : Odd l.length) (hxy : ∀ y ∈ l, x ≠ y) :
    Matrix.trace (majoranaOp x * (l.map majoranaOp).prod) = 0 := by
  have htr : Matrix.trace (majoranaOp x * (l.map majoranaOp).prod) =
      -Matrix.trace (majoranaOp x * (l.map majoranaOp).prod) := by
    conv_lhs => rw [Matrix.trace_mul_comm (majoranaOp x),
      majoranaOp_list_prod_swap_of_notMem x l hxy, Matrix.trace_smul, smul_eq_mul,
      hlen.neg_one_pow, neg_one_mul]
  exact (mul_eq_zero.mp (by linear_combination htr)).resolve_left two_ne_zero

private lemma trace_majorana_pair_ne {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {x y : MajoranaIdx Γ} (h : x ≠ y) : Matrix.trace (majoranaOp x * majoranaOp y) = 0 := by
  simpa using trace_majoranaOp_mul_list_eq_zero (x := x) (l := [y])
    (by simp only [List.length_cons, List.length_nil]; decide)
    (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ h)

private lemma trace_hubbardH_eq_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) : Matrix.trace (hubbardH (Γ := Γ) ε μ r s u) = 0 := by
  classical
  have h01 (σ τ : Spin) (i j : Γ) :
      Matrix.trace (majoranaOp (Γ := Γ) (0, σ, i) * majoranaOp (1, τ, j)) = 0 :=
    trace_majorana_pair_ne (by simp)
  have hH0 : Matrix.trace (hubbardH0 (Γ := Γ) ε μ r s) = 0 := by
    rw [hubbardH0_eq]
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, smul_eq_mul,
      ← majoranaOp_zero, ← majoranaOp_one, h01, add_zero, mul_zero, Finset.sum_const_zero]
  have hj (j : Γ) : Matrix.trace (majoranaA (Γ := Γ) (.up, j) * majoranaA (.down, j) *
      majoranaB (.up, j) * majoranaB (.down, j)) = 0 := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      majoranaOp_zero, majoranaOp_one, ← mul_assoc] using
      trace_majoranaOp_mul_list_eq_zero (Γ := Γ) (x := (0, .up, j))
        (l := [(0, .down, j), (1, .up, j), (1, .down, j)])
        (by simp only [List.length_cons, List.length_nil]; decide) (by simp)
  rw [hubbardH_eq, Matrix.trace_add, hH0, hubbardInt_eq_majorana, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]; simp [hj]

private lemma trace_majorana_ab_mul_site_quartic {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (σ₁ σ₂ : Spin) (i j m : Γ) :
    Matrix.trace ((majoranaOp (Γ := Γ) (0, σ₁, i) * majoranaOp (1, σ₂, j)) *
      (majoranaOp (0, .up, m) * majoranaOp (0, .down, m) *
        majoranaOp (1, .up, m) * majoranaOp (1, .down, m))) = 0 := by
  by_cases hmi : m = i
  · subst m; by_cases hji : j = i
    · subst j
      have hfl (f : Fin 2) (σ : Spin) : majoranaOp (Γ := Γ) (f, σ, i) *
          (majoranaOp (f, .up, i) * majoranaOp (f, .down, i)) =
          (if σ = .up then (1 : ℂ) else -1) • majoranaOp (f, σ.flip, i) := by
        cases σ
        · rw [← mul_assoc, majoranaOp_sq, one_mul]; simp
        · rw [← mul_assoc, majoranaOp_mul_swap (by simp), neg_mul, mul_assoc, majoranaOp_sq]; simp
      have hcomm : majoranaOp (Γ := Γ) (1, σ₂, i) *
          (majoranaOp (0, .up, i) * majoranaOp (0, .down, i)) =
          (majoranaOp (0, .up, i) * majoranaOp (0, .down, i)) * majoranaOp (1, σ₂, i) := by
        rw [← mul_assoc, majoranaOp_mul_swap (by simp), neg_mul, mul_assoc,
          majoranaOp_mul_swap (by simp), mul_neg, neg_neg, ← mul_assoc]
      have hprod : (majoranaOp (Γ := Γ) (0, σ₁, i) * majoranaOp (1, σ₂, i)) *
          (majoranaOp (0, .up, i) * majoranaOp (0, .down, i) *
            majoranaOp (1, .up, i) * majoranaOp (1, .down, i)) =
          ((if σ₁ = .up then (1 : ℂ) else -1) * (if σ₂ = .up then 1 else -1)) •
            (majoranaOp (0, σ₁.flip, i) * majoranaOp (1, σ₂.flip, i)) := by
        calc _ = majoranaOp (0, σ₁, i) * (majoranaOp (1, σ₂, i) *
              (majoranaOp (0, .up, i) * majoranaOp (0, .down, i))) *
              (majoranaOp (1, .up, i) * majoranaOp (1, .down, i)) := by simp only [mul_assoc]
          _ = (majoranaOp (0, σ₁, i) * (majoranaOp (0, .up, i) * majoranaOp (0, .down, i))) *
                (majoranaOp (1, σ₂, i) * (majoranaOp (1, .up, i) * majoranaOp (1, .down, i))) := by
              rw [hcomm]; simp only [mul_assoc]
          _ = _ := by rw [hfl 0 σ₁, hfl 1 σ₂, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hprod, Matrix.trace_smul, smul_eq_mul, trace_majorana_pair_ne (by simp), mul_zero]
    · rw [show (majoranaOp (Γ := Γ) (0, σ₁, i) * majoranaOp (1, σ₂, j)) *
          (majoranaOp (0, .up, i) * majoranaOp (0, .down, i) *
            majoranaOp (1, .up, i) * majoranaOp (1, .down, i)) =
          majoranaOp (0, σ₁, i) * (majoranaOp (1, σ₂, j) * (majoranaOp (0, .up, i) *
            majoranaOp (0, .down, i) * majoranaOp (1, .up, i) * majoranaOp (1, .down, i))) by
          simp only [mul_assoc], Matrix.trace_mul_comm (majoranaOp (0, σ₁, i))]
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← mul_assoc] using trace_majoranaOp_mul_list_eq_zero (Γ := Γ) (x := (1, σ₂, j))
          (l := [(0, .up, i), (0, .down, i), (1, .up, i), (1, .down, i), (0, σ₁, i)])
          (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hji])
  · simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] using trace_majoranaOp_mul_list_eq_zero (Γ := Γ) (x := (0, σ₁, i))
        (l := [(1, σ₂, j), (0, .up, m), (0, .down, m), (1, .up, m), (1, .down, m)])
        (by simp only [List.length_cons, List.length_nil]; decide) (by simp [Ne.symm hmi])

private lemma trace_hubbardH_sq_re_pos {Γ : Type*} [Fintype Γ] [LinearOrder Γ] [Nonempty Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    0 < (Matrix.trace (hubbardH (Γ := Γ) ε μ r s u * hubbardH (Γ := Γ) ε μ r s u)).re := by
  classical
  have hH0 : (hubbardH0 (Γ := Γ) ε μ r s).IsHermitian := by
    have h0 : (h0Matrix (Γ := Γ) ε μ r s)ᴴ = -h0Matrix ε μ r s := by
      have hreal : ∀ x y : MajoranaIdx Γ, star (h0Matrix ε μ r s x y) = h0Matrix ε μ r s x y := by
        rintro ⟨f₁, _, _⟩ ⟨f₂, _, _⟩
        rw [h0Matrix_eq]
        fin_cases f₁ <;> fin_cases f₂ <;> simp
      rw [← h0Matrix_transpose ε μ r s]; ext x y; simp [hreal]
    rw [hubbardH0_eq_majoranaQuad, Matrix.IsHermitian, majoranaQuad_eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      (majoranaOp_isHermitian (Γ := Γ) _).eq]
    rw [Finset.sum_comm, show star (Complex.I / 4) = -(Complex.I / 4) by simp [div_eq_mul_inv],
      neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_); rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [show star (h0Matrix ε μ r s y x) = -h0Matrix ε μ r s x y by
        simpa using congr_fun (congr_fun h0 x) y, neg_smul, neg_neg]
  have h0sq : 0 ≤ (Matrix.trace (hubbardH0 (Γ := Γ) ε μ r s * hubbardH0 ε μ r s)).re := by
    have htr : Matrix.trace (hubbardH0 (Γ := Γ) ε μ r s * hubbardH0 ε μ r s) =
        ∑ i, ∑ j, hubbardH0 ε μ r s i j * star (hubbardH0 ε μ r s i j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show hubbardH0 ε μ r s j i = star (hubbardH0 ε μ r s i j) from
        (congr_fun (congr_fun hH0.eq j) i).symm]
    rw [htr, Complex.re_sum]; exact Finset.sum_nonneg fun i _ ↦ by
      rw [Complex.re_sum]; exact Finset.sum_nonneg fun j _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
  have hInt : 0 < (Matrix.trace (hubbardInt (Γ := Γ) u * hubbardInt (Γ := Γ) u)).re := by
    rw [hubbardInt_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    let eigR : Finset (SpinSite Γ) → ℝ := fun s ↦
      (u / 4) * ∑ j : Γ, if ((.up, j) ∈ s ↔ (.down, j) ∈ s) then (1 : ℝ) else -1
    have heig (s : Finset (SpinSite Γ)) :
        atomisticEig (Γ := Γ) u s * atomisticEig u s = ((eigR s ^ 2 : ℝ) : ℂ) := by
      have h1 : atomisticEig (Γ := Γ) u s = ((eigR s : ℝ) : ℂ) := by
        simp only [atomisticEig_eq, eigR]; push_cast
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp)
      rw [h1, ← sq, ← Complex.ofReal_pow]
    simp_rw [heig, ← Complex.ofReal_sum, Complex.ofReal_re]
    refine Finset.sum_pos' (fun s _ ↦ sq_nonneg (eigR s)) ⟨∅, Finset.mem_univ _, ?_⟩
    rw [show eigR ∅ = (u / 4) * (Fintype.card Γ : ℝ) by simp [eigR]]
    exact sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hu (by norm_num))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have h01 : Matrix.trace (hubbardH0 (Γ := Γ) ε μ r s * hubbardInt (Γ := Γ) u) = 0 := by
    rw [hubbardH0_eq, hubbardInt_eq_majorana, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [add_mul, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum, Matrix.trace_add,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ← majoranaOp_zero, ← majoranaOp_one,
      trace_majorana_ab_mul_site_quartic, mul_zero, Finset.sum_const_zero, add_zero]
  have hmul : hubbardH (Γ := Γ) ε μ r s u * hubbardH ε μ r s u =
      hubbardH0 ε μ r s * hubbardH0 ε μ r s + hubbardH0 ε μ r s * hubbardInt u +
        hubbardInt u * hubbardH0 ε μ r s + hubbardInt u * hubbardInt u := by
    rw [hubbardH_eq]; noncomm_ring
  rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h01,
    Matrix.trace_mul_comm (hubbardInt u), h01, add_zero, add_zero, Complex.add_re]; linarith

private lemma trace_hermitian_exp_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (dt : ℝ) :
    Matrix.trace A = ∑ i : ι, (hA.eigenvalues i : ℂ) ∧
    Matrix.trace (NormedSpace.exp (-(dt : ℂ) • A)) =
      ∑ i : ι, Complex.exp (-(dt : ℂ) * (hA.eigenvalues i : ℂ)) := by
  let U : (Matrix ι ι ℂ)ˣ := ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ),
    (star hA.eigenvectorUnitary : Matrix ι ι ℂ), Unitary.coe_mul_star_self hA.eigenvectorUnitary,
    Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have hspec : A = (U : Matrix ι ι ℂ) * D * (↑(U⁻¹) : Matrix ι ι ℂ) := by
    have h := hA.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hspec, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul, Matrix.trace_diagonal]
  · have hexp : NormedSpace.exp (-(dt : ℂ) • A) =
        (U : Matrix ι ι ℂ) * NormedSpace.exp (-(dt : ℂ) • D) * (↑(U⁻¹) : Matrix ι ι ℂ) := by
      rw [show -(dt : ℂ) • A = (U : Matrix ι ι ℂ) * (-(dt : ℂ) • D) * (↑(U⁻¹) : Matrix ι ι ℂ) by
        rw [hspec, ← smul_mul_assoc, ← mul_smul_comm]]
      simpa using Matrix.exp_units_conj' U⁻¹ (-(dt : ℂ) • D)
    have hexpD : NormedSpace.exp (-(dt : ℂ) • D) =
        Matrix.diagonal fun i ↦ Complex.exp (-(dt : ℂ) * (hA.eigenvalues i : ℂ)) := by
      dsimp only [D]; rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
      ext a b; by_cases hab : a = b <;> simp [hab, Pi.exp_def, Complex.exp_eq_exp_ℂ]
    rw [hexp, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      hexpD, Matrix.trace_diagonal]

/-- Strict convexity lower bound $1 < \mathrm{Re}\bigl(\mathrm{Tr}_{\mathcal{F}}(e^{-dt\,H}) /
4^{|\Gamma|}\bigr)$ for any nonempty finite ordered lattice $\Gamma$, arbitrary real hopping
$\varepsilon$, couplings $\mu, r, s$, $u \ne 0$, and $dt > 0$. -/
theorem one_lt_re_trace_exp_hubbardH_div {Γ : Type*} [Fintype Γ] [LinearOrder Γ] [Nonempty Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) {u dt : ℝ} (hu : u ≠ 0) (hdt : 0 < dt) :
    1 < (Matrix.trace (NormedSpace.exp (-(dt : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) /
      (4 : ℂ) ^ Fintype.card Γ).re := by
  set H := hubbardH (Γ := Γ) ε μ r s u
  have hH : H.IsHermitian := hubbardH_isHermitian ε μ r s u
  rcases trace_hermitian_exp_eq_sum hH dt with ⟨htr_spec, hexp_spec⟩
  have htr0 : ∑ s : Finset (SpinSite Γ), hH.eigenvalues s = 0 := by
    have hc : (∑ s : Finset (SpinSite Γ), (hH.eigenvalues s : ℂ)) = 0 := by
      rw [← htr_spec, trace_hubbardH_eq_zero]
    exact_mod_cast hc
  have hex_ne : ∃ s₀ : Finset (SpinSite Γ), hH.eigenvalues s₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hspec := hH.spectral_theorem
    change H = ((Unitary.conjStarAlgAut ℂ _) hH.eigenvectorUnitary)
      (Matrix.diagonal fun s ↦ (hH.eigenvalues s : ℂ)) at hspec
    rw [show (Matrix.diagonal (fun s ↦ (hH.eigenvalues s : ℂ))) = 0 by
      ext a b; by_cases hab : a = b <;> simp [hab, hall], map_zero] at hspec
    have hsq := trace_hubbardH_sq_re_pos (Γ := Γ) ε μ r s hu
    change 0 < (Matrix.trace (H * H)).re at hsq
    rw [hspec, mul_zero, Matrix.trace_zero, Complex.zero_re] at hsq; exact lt_irrefl 0 hsq
  rcases hex_ne with ⟨s₀, hs₀⟩
  have hstrict : ∑ s : Finset (SpinSite Γ), (1 + (-dt * hH.eigenvalues s)) <
      ∑ s : Finset (SpinSite Γ), Real.exp (-dt * hH.eigenvalues s) :=
    Finset.sum_lt_sum (fun s _ ↦ (Real.add_one_le_exp _).trans_eq' (add_comm _ _))
      ⟨s₀, Finset.mem_univ _,
        (Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hdt.ne') hs₀)).trans_eq' (add_comm _ _)⟩
  have hsum_lhs : ∑ s : Finset (SpinSite Γ), (1 + (-dt * hH.eigenvalues s)) =
      (4 : ℝ) ^ Fintype.card Γ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, htr0, mul_zero, add_zero, Fintype.card_finset, Fintype.card_prod,
      Spin.card, Nat.cast_pow, Nat.cast_ofNat, pow_mul]; norm_num
  have htr_re : (Matrix.trace (NormedSpace.exp (-(dt : ℂ) • H))).re =
      ∑ s : Finset (SpinSite Γ), Real.exp (-dt * hH.eigenvalues s) := by
    rw [hexp_spec, Complex.re_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [show -(dt : ℂ) * (hH.eigenvalues s : ℂ) = ((-dt * hH.eigenvalues s : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ Fintype.card Γ := by positivity
  rw [show (Matrix.trace (NormedSpace.exp (-(dt : ℂ) • H)) / (4 : ℂ) ^ Fintype.card Γ).re =
      (Matrix.trace (NormedSpace.exp (-(dt : ℂ) • H))).re / (4 : ℝ) ^ Fintype.card Γ by
      rw [show (4 : ℂ) ^ Fintype.card Γ = (((4 : ℝ) ^ Fintype.card Γ : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re], lt_div_iff₀ h4pos, one_mul, htr_re]
  exact hsum_lhs.symm.trans_lt hstrict

/-- General $k = 1$ counterexample to literal finite-$k$ eq. (`2.33`) and Proposition `5.1`
for arbitrary nonempty finite ordered lattices `Γ`, arbitrary real hopping `ε`, couplings `μ, r, s`,
$u \ne 0$, and $dt > 0$ (both without and with the `partition_exp_factor_cancel` prefactor). -/
theorem forwardEuler_k1_partition_counterexample {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    [Nonempty Γ] (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) {u dt : ℝ} (hu : u ≠ 0) (hdt : 0 < dt)
    (w₁ w₂ w₃ : ℝ) (sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) :
    (Matrix.trace (NormedSpace.exp (-(dt : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) /
        Matrix.trace (1 : FockMat Γ) ≠
      ∫ ω : HubbardPathNoise Γ 1, mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω
        ∂(hubbardQMCMeasure Γ 1)) ∧
    (Matrix.trace (NormedSpace.exp (-(dt : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) /
        (4 : ℂ) ^ Fintype.card Γ ≠
      ∫ ω : HubbardPathNoise Γ 1, mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω
        ∂(hubbardQMCMeasure Γ 1)) ∧
    (∀ (w₁' w₂' εu : ℝ), 0 ≤ w₁' → 0 ≤ w₂' → w₁' + w₂' = 1 → εu ^ 2 = 1 → u = εu * |u| →
      εᵀ = ε →
      Matrix.trace (NormedSpace.exp (-(dt : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) /
          (4 : ℂ) ^ Fintype.card Γ ≠
        ∫ ω : HubbardPathNoise Γ 1, prop51ItoWeight ε μ r s u w₁' w₂' 0 dt (hsSqrtU u εu)
          (hsNu w₁' εu) (hsNu w₂' εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ω ∂(hubbardQMCMeasure Γ 1)) ∧
    (∀ (r₁ r₂ r₃ : ℝ), (r₁ : ℂ) = ε₁ → (r₂ : ℂ) = ε₂ → (r₃ : ℂ) = ε₃ →
      0 ≤ u * (w₁ * r₁ + w₂ * r₂ + w₃ * r₃) →
      Matrix.trace (NormedSpace.exp (-(dt : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) /
          (4 : ℂ) ^ Fintype.card Γ ≠
        (∫ ω : HubbardPathNoise Γ 1, mainBoltzmannWeight ε μ r s u dt sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ ω
          ∂(hubbardQMCMeasure Γ 1)) *
        Complex.exp (-((dt * (u / 4) * (w₁ * r₁ + w₂ * r₂ + w₃ * r₃) *
          (Fintype.card Γ : ℝ) : ℝ) : ℂ))) := by
  have hgt := one_lt_re_trace_exp_hubbardH_div (Γ := Γ) ε μ r s hu hdt
  have hne1 : Matrix.trace (NormedSpace.exp (-(dt : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) /
      (4 : ℂ) ^ Fintype.card Γ ≠ 1 := fun h ↦ by
    rw [h, Complex.one_re] at hgt; exact lt_irrefl 1 hgt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fock_trace_one, integral_mainBoltzmannWeight_k1]; exact hne1
  · rw [integral_mainBoltzmannWeight_k1]; exact hne1
  · intro w₁' w₂' εu hw₁' hw₂' hw' hεu hu_eq hε
    rw [integral_prop51ItoWeight_k1_real hε μ r s u w₁' w₂' εu dt hw₁' hw₂' hw' hεu hu_eq hdt.le ε₃]
    exact hne1
  · intro r₁ r₂ r₃ _ _ _ hnonneg h
    rw [integral_mainBoltzmannWeight_k1, one_mul,
      show (-((dt * (u / 4) * (w₁ * r₁ + w₂ * r₂ + w₃ * r₃) * (Fintype.card Γ : ℝ) : ℝ) : ℂ)) =
        (((-(dt * (u / 4) * (w₁ * r₁ + w₂ * r₂ + w₃ * r₃) *
          (Fintype.card Γ : ℝ)) : ℝ) : ℂ)) from by push_cast; rfl, ← Complex.ofReal_exp] at h
    rw [h, Complex.ofReal_re] at hgt
    have hexp_le : Real.exp (-(dt * (u / 4) * (w₁ * r₁ + w₂ * r₂ + w₃ * r₃) *
        (Fintype.card Γ : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ dt * (u * (w₁ * r₁ + w₂ * r₂ + w₃ * r₃)) / 4 * (Fintype.card Γ : ℝ) := by
        positivity
      linarith
    linarith

/-- Concrete $\Gamma = \mathrm{Fin}\,1$ counterexample at $\varepsilon = 0$, $\mu = r = s = 0$,
$u = 4$, $dt = 1$: `energyW 0 0 0 0 4 0 = 0`, both `mainBoltzmannWeight` and `prop51ItoWeight`
integrate to `1`, whereas $\mathrm{Tr}_{\mathcal{F}}(e^{-H}) / 4 = \cosh(1) > 1$ (and
$\cosh(1) \ne e^{-1}$ with the prefactor). -/
theorem forwardEuler_k1_partition_counterexample_fin1 :
    energyW (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 4 0 = 0 ∧
    (∫ ω : HubbardPathNoise (Fin 1) 1, mainBoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0
      4 1 (2 : ℂ) 1 0 0 1 1 1 (k := 1) ω ∂(hubbardQMCMeasure (Fin 1) 1) = 1) ∧
    (∫ ω : HubbardPathNoise (Fin 1) 1, prop51ItoWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 4 1 0
      0 1 (hsSqrtU 4 1) (hsNu 1 1) (hsNu 0 1) 0 (1 : ℂ) 1 1 (k := 1) ω
      ∂(hubbardQMCMeasure (Fin 1) 1) = 1) ∧
    (Matrix.trace (NormedSpace.exp (-(1 : ℂ) • hubbardH (Γ := Fin 1) 0 0 0 0 4)) /
        (4 : ℂ) = ((Real.cosh 1 : ℝ) : ℂ)) ∧
    (Matrix.trace (NormedSpace.exp (-(1 : ℂ) • hubbardH (Γ := Fin 1) 0 0 0 0 4)) / (4 : ℂ) ≠
      ∫ ω : HubbardPathNoise (Fin 1) 1, mainBoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0
        4 1 (2 : ℂ) 1 0 0 1 1 1 (k := 1) ω ∂(hubbardQMCMeasure (Fin 1) 1)) ∧
    (Matrix.trace (NormedSpace.exp (-(1 : ℂ) • hubbardH (Γ := Fin 1) 0 0 0 0 4)) / (4 : ℂ) ≠
      ∫ ω : HubbardPathNoise (Fin 1) 1, prop51ItoWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 4 1 0
        0 1 (hsSqrtU 4 1) (hsNu 1 1) (hsNu 0 1) 0 (1 : ℂ) 1 1 (k := 1) ω
        ∂(hubbardQMCMeasure (Fin 1) 1)) ∧
    (Matrix.trace (NormedSpace.exp (-(1 : ℂ) • hubbardH (Γ := Fin 1) 0 0 0 0 4)) / (4 : ℂ) ≠
      (∫ ω : HubbardPathNoise (Fin 1) 1, mainBoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0
          4 1 (2 : ℂ) 1 0 0 1 1 1 (k := 1) ω ∂(hubbardQMCMeasure (Fin 1) 1)) *
        Complex.exp (-((1 * (4 / 4 : ℝ) * (1 * 1 + 0 * 1 + 0 * 1) *
          (Fintype.card (Fin 1) : ℝ) : ℝ) : ℂ))) := by
  have hH0 : hubbardH0 (Γ := Fin 1) 0 0 0 0 = 0 := by simp [hubbardH0_eq]
  have htr : Matrix.trace (NormedSpace.exp (-(1 : ℂ) • hubbardH (Γ := Fin 1) 0 0 0 0 4)) /
      (4 : ℂ) = ((Real.cosh 1 : ℝ) : ℂ) := by
    rw [hubbardH_eq, hH0, zero_add]; simpa [Fintype.card_fin, Complex.ofReal_cosh] using
      congrArg (· / (4 : ℂ)) (atomistic_partition_eq (Γ := Fin 1) 1 4)
  have hgen := forwardEuler_k1_partition_counterexample (Γ := Fin 1) 0 0 0 0
    (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 1) 1 0 0 (2 : ℂ) 1 0 0 1 1 1
  have hε0 : (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 0 := by simp
  refine ⟨energyW_zero 0 0 0 0 4, integral_mainBoltzmannWeight_k1 0 0 0 0 4 1 2 1 0 0 1 1 1,
    integral_prop51ItoWeight_k1_real hε0 0 0 0 4 1 0 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 1, htr, ?_, ?_, ?_⟩
  · simpa using hgen.2.1
  · simpa using hgen.2.2.1 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hε0
  · simpa using hgen.2.2.2 1 1 1 rfl rfl rfl (by norm_num)

end OneStepCounterexamples
end Papers.arxiv_2511_13581
