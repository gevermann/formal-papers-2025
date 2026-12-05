module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Homogeneous Linear
   Calculus of Order 1 and a $\lambda$-Taylor Formula", arXiv:2506.22976 (v1),
   https://arxiv.org/abs/2506.22976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic

/-!
# Homogeneous Linear Calculus of Order 1: $\lambda$-Derivative and $\lambda$-Integral

Formalization in Lean under standard Lean axioms of Sections 1 and 3 of Ronald Orozco López,
*"Homogeneous Linear Calculus of Order 1 and a $\lambda$-Taylor Formula"* (`arXiv:2506.22976v1`):

1. **Order-1 homogeneous linear difference equation and $\lambda$-dilation**:
   solution verification `geom_seq_sub_mul_eq_zero` and uniqueness `seq_eq_pow_of_sub_mul_eq_zero`
   for $\psi_{n+1} - \lambda \psi_n = 0$, together with the dilation operator
   $\widehat{\mathrm{M}}_\lambda f(x) = f(\lambda x)$ (`lambdaDilation`) and its iteration law
   `iterate_lambdaDilation`.
2. **$\lambda$-differential operator $\mathbf{D}_\lambda$**:
   `lambdaDeriv` (defined by $f(\lambda x)/x$ for $x \ne 0$ and $\lim_{t \to 0} f(\lambda t)/t$ at
   $x = 0$), its bridge to Jackson's $q$-derivative
   $D_q = \frac{1}{1-q}(\mathbf{D}_1 - \mathbf{D}_q)$ (`qDeriv_eq_sub_lambdaDeriv_of_ne_zero`,
   `qDeriv_eq_sub_lambdaDeriv_at_zero`), linearity, constant and integer/positive power rules,
   product rules, symmetric product rule, quotient rules, iterated $\lambda$-derivatives
   $\mathbf{D}_\lambda^n$, real and complex power examples, and the Leibniz $\lambda$-rule.
3. **$\lambda$-integral operator $\widehat{\mathrm{I}}_\lambda$, $\mathcal{L}_\lambda^p$ spaces,
   and Fundamental Theorems**:
   `lambdaIntegral` and `definiteLambdaIntegral`, additivity and interval properties, iterated
   $\lambda$-integrals $\widehat{\mathrm{I}}_\lambda^n$, real and complex power examples, the spaces
   $\mathcal{L}_\lambda^p[\alpha, \beta]$ (`MemLambdaLp`) and
   $\mathcal{L}_\lambda^\infty[\alpha, \beta]$ (`MemLambdaLInf`), and both Fundamental Theorems of
   $\lambda$-calculus (`lambdaDeriv_definiteLambdaIntegral`, `definiteLambdaIntegral_lambdaDeriv`).

## Main declarations

* `Papers.arxiv_2506_22976.geom_seq_sub_mul_eq_zero`,
  `Papers.arxiv_2506_22976.seq_eq_pow_of_sub_mul_eq_zero`.
* `Papers.arxiv_2506_22976.lambdaDilation`,
  `Papers.arxiv_2506_22976.lambdaDilation_def`,
  `Papers.arxiv_2506_22976.lambdaDilation_apply`,
  `Papers.arxiv_2506_22976.lambdaDilation_one`,
  `Papers.arxiv_2506_22976.iterate_lambdaDilation`.
* `Papers.arxiv_2506_22976.lambdaDeriv`,
  `Papers.arxiv_2506_22976.lambdaDeriv_def`,
  `Papers.arxiv_2506_22976.lambdaDeriv_of_ne_zero`,
  `Papers.arxiv_2506_22976.lambdaDeriv_zero`,
  `Papers.arxiv_2506_22976.lambdaDeriv_zero_of_tendsto`,
  `Papers.arxiv_2506_22976.lambdaDeriv_zero_of_differentiableAt`,
  `Papers.arxiv_2506_22976.qDeriv_eq_sub_lambdaDeriv_of_ne_zero`,
  `Papers.arxiv_2506_22976.qDeriv_eq_sub_lambdaDeriv_at_zero`.
* `Papers.arxiv_2506_22976.lambdaDeriv_linear_of_ne_zero`,
  `Papers.arxiv_2506_22976.lambdaDeriv_add`,
  `Papers.arxiv_2506_22976.lambdaDeriv_const_mul`,
  `Papers.arxiv_2506_22976.lambdaDeriv_const`,
  `Papers.arxiv_2506_22976.lambdaDeriv_zpow`,
  `Papers.arxiv_2506_22976.lambdaDeriv_pow_succ`.
* `Papers.arxiv_2506_22976.lambdaDeriv_mul_left_of_ne_zero`,
  `Papers.arxiv_2506_22976.lambdaDeriv_mul_right_of_ne_zero`,
  `Papers.arxiv_2506_22976.lambdaDeriv_mul_eq_mul_lambdaDeriv_of_ne_zero`,
  `Papers.arxiv_2506_22976.eq_zero_of_continuousAt_of_tendsto_lambdaDeriv`,
  `Papers.arxiv_2506_22976.lambdaDeriv_mul_eq_mul_lambdaDeriv`,
  `Papers.arxiv_2506_22976.lambdaDeriv_mul_left`,
  `Papers.arxiv_2506_22976.lambdaDeriv_mul_right`,
  `Papers.arxiv_2506_22976.lambdaDeriv_mul_symm`,
  `Papers.arxiv_2506_22976.lambdaDeriv_div_eq_div`,
  `Papers.arxiv_2506_22976.lambdaDeriv_div_eq_div_mul`.
* `Papers.arxiv_2506_22976.iterate_lambdaDeriv_zero`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_rpow`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_cpow`,
  `Papers.arxiv_2506_22976.iterate_lambdaDeriv_mul`.
* `Papers.arxiv_2506_22976.lambdaIntegral`,
  `Papers.arxiv_2506_22976.lambdaIntegral_def`,
  `Papers.arxiv_2506_22976.lambdaIntegral_apply`,
  `Papers.arxiv_2506_22976.lambdaIntegral_eq_lambdaDilation_inv`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_def`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_eq_sub`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_add`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_self`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_symm`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_add_adjacent`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_rpow`,
  `Papers.arxiv_2506_22976.iterate_lambdaIntegral_cpow`,
  `Papers.arxiv_2506_22976.MemLambdaLp`,
  `Papers.arxiv_2506_22976.memLambdaLp_def`,
  `Papers.arxiv_2506_22976.memLambdaLp_iff`,
  `Papers.arxiv_2506_22976.memLambdaLp_iff_ereal_lt_top`,
  `Papers.arxiv_2506_22976.MemLambdaLInf`,
  `Papers.arxiv_2506_22976.memLambdaLInf_def`,
  `Papers.arxiv_2506_22976.memLambdaLInf_iff`,
  `Papers.arxiv_2506_22976.memLambdaLInf_iff_max_lt_top`,
  `Papers.arxiv_2506_22976.MemLambdaLInf.memLambdaLp`,
  `Papers.arxiv_2506_22976.lambdaDeriv_definiteLambdaIntegral`,
  `Papers.arxiv_2506_22976.definiteLambdaIntegral_lambdaDeriv`,
  `Papers.arxiv_2506_22976.lambdaCalculus_benchmark_witness_real`,
  `Papers.arxiv_2506_22976.lambdaCalculus_benchmark_witness_spaces`.

## Source correspondence

* `main.tex`:
  - Section 1, `\label{eqn_HLE}`: `geom_seq_sub_mul_eq_zero`, `seq_eq_pow_of_sub_mul_eq_zero`.
  - Section 1 & Section 3.1, $\widehat{\mathrm{M}}_\lambda$: `lambdaDilation`, `lambdaDilation_def`,
    `lambdaDilation_apply`, `lambdaDilation_one`, `iterate_lambdaDilation`.
  - Section 1, Eq. (2): `qDeriv_eq_sub_lambdaDeriv_of_ne_zero`,
    `qDeriv_eq_sub_lambdaDeriv_at_zero`.
  - Section 3.1, Definition 1: `lambdaDeriv`, `lambdaDeriv_def`, `lambdaDeriv_of_ne_zero`,
    `lambdaDeriv_zero`, `lambdaDeriv_zero_of_tendsto`,
    `lambdaDeriv_zero_of_differentiableAt`.
  - Section 3.1, `\label{prop_properties}`: `lambdaDeriv_linear_of_ne_zero`, `lambdaDeriv_add`,
    `lambdaDeriv_const_mul`, `lambdaDeriv_const`, `lambdaDeriv_zpow`, `lambdaDeriv_pow_succ`.
  - Section 3.1, `\label{prop_prod_rule}`: `lambdaDeriv_mul_left_of_ne_zero`,
    `lambdaDeriv_mul_right_of_ne_zero`, `lambdaDeriv_mul_eq_mul_lambdaDeriv_of_ne_zero`,
    `eq_zero_of_continuousAt_of_tendsto_lambdaDeriv`, `lambdaDeriv_mul_eq_mul_lambdaDeriv`,
    `lambdaDeriv_mul_left`, `lambdaDeriv_mul_right`.
  - Section 3.1, symmetric product rule & quotient rule: `lambdaDeriv_mul_symm`,
    `lambdaDeriv_div_eq_div`, `lambdaDeriv_div_eq_div_mul`.
  - Section 3.1, Example 1, Leibniz $\lambda$-rule:
    `iterate_lambdaDeriv_zero`, `iterate_lambdaDeriv`, `iterate_lambdaDeriv_rpow`,
    `iterate_lambdaDeriv_cpow`, `iterate_lambdaDeriv_mul`.
  - Section 3.2, `\label{eqn_int_int}`:
    `lambdaIntegral`, `lambdaIntegral_def`, `lambdaIntegral_apply`,
    `lambdaIntegral_eq_lambdaDilation_inv`, `definiteLambdaIntegral`, `definiteLambdaIntegral_def`,
    `definiteLambdaIntegral_eq_sub`.
  - Section 3.2, integral properties: `definiteLambdaIntegral_add`,
    `definiteLambdaIntegral_self`, `definiteLambdaIntegral_symm`,
    `definiteLambdaIntegral_add_adjacent`.
  - Section 3.2, `\label{prop_nth-int}` & Example 2: `iterate_lambdaIntegral`,
    `iterate_lambdaIntegral_rpow`, `iterate_lambdaIntegral_cpow`.
  - Section 3.2, $\mathcal{L}_\lambda^p[\alpha, \beta]$ and
    $\mathcal{L}_\lambda^\infty[\alpha, \beta]$: `MemLambdaLp`, `memLambdaLp_def`,
    `memLambdaLp_iff`, `memLambdaLp_iff_ereal_lt_top`, `MemLambdaLInf`, `memLambdaLInf_def`,
    `memLambdaLInf_iff`, `memLambdaLInf_iff_max_lt_top`, `MemLambdaLInf.memLambdaLp`.
  - Section 3.2, `\label{theo_funda}`: `lambdaDeriv_definiteLambdaIntegral`,
    `definiteLambdaIntegral_lambdaDeriv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_22976

/-! ### Section 1: Homogeneous Linear Difference Equation and $\lambda$-Dilation -/

section DifferenceAndDilation

/-- The geometric sequence $n \mapsto \lambda^n$ satisfies $\psi_{n+1} - \lambda \psi_n = 0$
over any ring `R`. -/
theorem geom_seq_sub_mul_eq_zero {R : Type*} [Ring R] (lam : R) (n : ℕ) :
    lam ^ (n + 1) - lam * lam ^ n = 0 := by
  rw [pow_succ', sub_self]

/-- Any sequence $\psi : \mathbb{N} \to R$ with $\psi(0) = 1$ satisfying
$\psi(n + 1) - \lambda \psi(n) = 0$ for all $n \in \mathbb{N}$ equals $n \mapsto \lambda^n$. -/
theorem seq_eq_pow_of_sub_mul_eq_zero {R : Type*} [Ring R] (lam : R) (ψ : ℕ → R)
    (h0 : ψ 0 = 1) (hrec : ∀ n : ℕ, ψ (n + 1) - lam * ψ n = 0) (n : ℕ) :
    ψ n = lam ^ n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := sub_eq_zero.mp (hrec n)
    rw [h, ih, pow_succ']

/-- The $\lambda$-dilation operator $(\widehat{\mathrm{M}}_\lambda f)(x) = f(\lambda x)$. -/
def lambdaDilation {K E : Type*} [Mul K] (lam : K) (f : K → E) (x : K) : E :=
  f (lam * x)

theorem lambdaDilation_def {K E : Type*} [Mul K] (lam : K) (f : K → E) (x : K) :
    lambdaDilation lam f x = f (lam * x) := rfl

@[simp, grind =] theorem lambdaDilation_apply {K E : Type*} [Mul K]
    (lam : K) (f : K → E) (x : K) :
    lambdaDilation lam f x = f (lam * x) := rfl

@[simp, grind =] theorem lambdaDilation_one {K E : Type*} [MulOneClass K] (f : K → E) :
    lambdaDilation (1 : K) f = f :=
  funext fun x ↦ by simp

/-- Iteration law $(\widehat{\mathrm{M}}_\lambda)^n f(x) = f(\lambda^n x)$ over any monoid
`K`. -/
@[simp, grind =] theorem iterate_lambdaDilation {K E : Type*} [Monoid K]
    (lam : K) (f : K → E) (n : ℕ) (x : K) :
    (lambdaDilation lam)^[n] f x = f (lam ^ n * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', lambdaDilation_apply, ih, ← mul_assoc, ← pow_succ]

end DifferenceAndDilation

/-! ### Section 3.1: The $\lambda$-Differential Operator $\mathbf{D}_\lambda$ -/

section LambdaDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The $\lambda$-differential operator $(\mathbf{D}_\lambda f)(x)$, defined as
$f(\lambda x) / x$ for $x \ne 0$ and $\lim_{t \to 0} f(\lambda t) / t$ at $x = 0$. -/
noncomputable def lambdaDeriv (lam : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  by classical exact
    if x = 0 then (Filter.limUnder (nhdsWithin (0 : 𝕜) {0}ᶜ) (fun t ↦ f (lam * t) / t))
    else (f (lam * x) / x)

theorem lambdaDeriv_def (lam : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    lambdaDeriv lam f x =
      (by classical exact
        if x = 0 then (Filter.limUnder (nhdsWithin (0 : 𝕜) {0}ᶜ) (fun t ↦ f (lam * t) / t))
        else (f (lam * x) / x)) := rfl

/-- Away from zero, $(\mathbf{D}_\lambda f)(x) = f(\lambda x) / x$. -/
theorem lambdaDeriv_of_ne_zero (lam : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam f x = f (lam * x) / x := by
  classical simp [lambdaDeriv_def, hx]

@[simp, grind =] theorem lambdaDeriv_zero (lam : 𝕜) (f : 𝕜 → 𝕜) :
    lambdaDeriv lam f 0 =
      Filter.limUnder (nhdsWithin (0 : 𝕜) {0}ᶜ) (fun t ↦ f (lam * t) / t) := by
  classical simp [lambdaDeriv_def]

private theorem nhdsWithin_zero_compl_neBot :
    Filter.NeBot (nhdsWithin (0 : 𝕜) {0}ᶜ) := by
  rw [Filter.neBot_iff]
  intro h
  have hmem : (∅ : Set 𝕜) ∈ nhdsWithin (0 : 𝕜) {0}ᶜ := h ▸ Filter.empty_mem_iff_bot.mpr rfl
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨ε, hε, hsub⟩ := hmem
  obtain ⟨x, hx0, hxε⟩ := NormedField.exists_norm_lt 𝕜 hε
  exact hsub ⟨by simpa using hxε, norm_pos_iff.mp hx0⟩

/-- If $\lim_{t \to 0} f(\lambda t) / t = L$, then $(\mathbf{D}_\lambda f)(0) = L$. -/
theorem lambdaDeriv_zero_of_tendsto {lam L : 𝕜} {f : 𝕜 → 𝕜}
    (h : Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L)) :
    lambdaDeriv lam f 0 = L := by
  have _ := nhdsWithin_zero_compl_neBot (𝕜 := 𝕜)
  rw [lambdaDeriv_zero]
  exact h.limUnder_eq

/-- Bridge between Jackson's $q$-derivative and the $\lambda$-differential operator away from
zero: $D_q f(x) = (1 - q)^{-1} (\mathbf{D}_1 f(x) - \mathbf{D}_q f(x))$ for $q \ne 1$ and
$x \ne 0$. -/
theorem qDeriv_eq_sub_lambdaDeriv_of_ne_zero {q : 𝕜} (hq : q ≠ 1) (f : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    QCalculus.qDeriv q f x = (1 - q)⁻¹ * (lambdaDeriv 1 f x - lambdaDeriv q f x) := by
  rw [QCalculus.qDeriv_of_ne_zero hx, lambdaDeriv_of_ne_zero 1 f hx,
    lambdaDeriv_of_ne_zero q f hx, one_mul]
  field_simp [sub_ne_zero.mpr hq.symm]

/-- Value of $(\mathbf{D}_\lambda f)(0)$ when $f(0) = 0$ and $f$ is differentiable at $0$:
$(\mathbf{D}_\lambda f)(0) = \lambda f'(0)$. -/
theorem lambdaDeriv_zero_of_differentiableAt (lam : 𝕜) {f : 𝕜 → 𝕜}
    (hf0 : f 0 = 0) (hf : DifferentiableAt 𝕜 f 0) :
    lambdaDeriv lam f 0 = lam * deriv f 0 := by
  refine lambdaDeriv_zero_of_tendsto ?_
  have hderiv : Filter.Tendsto (fun u : 𝕜 ↦ f u / u) (nhdsWithin 0 {0}ᶜ) (nhds (deriv f 0)) := by
    refine hf.hasDerivAt.tendsto_slope_zero.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
    simp [hf0, inv_mul_eq_div]
  by_cases hlam : lam = 0
  · subst hlam
    simp only [zero_mul, hf0, zero_div]
    exact tendsto_const_nhds
  · have hmap : Filter.Tendsto (fun t : 𝕜 ↦ lam * t)
        (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : 𝕜 ↦ lam * t) := continuous_const.mul continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ mul_ne_zero hlam ht
    refine ((tendsto_const_nhds (x := lam)).mul (hderiv.comp hmap)).congr'
      (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    dsimp only [Function.comp_def]
    field_simp

/-- Bridge between Jackson's $q$-derivative and the $\lambda$-differential operator at $x = 0$
when $q \ne 1$, $f(0) = 0$, and $f$ is differentiable at $0$. -/
theorem qDeriv_eq_sub_lambdaDeriv_at_zero {q : 𝕜} (hq : q ≠ 1) {f : 𝕜 → 𝕜}
    (hf0 : f 0 = 0) (hf : DifferentiableAt 𝕜 f 0) :
    QCalculus.qDeriv q f 0 = (1 - q)⁻¹ * (lambdaDeriv 1 f 0 - lambdaDeriv q f 0) := by
  rw [QCalculus.qDeriv_zero, lambdaDeriv_zero_of_differentiableAt 1 hf0 hf,
    lambdaDeriv_zero_of_differentiableAt q hf0 hf, one_mul, ← one_sub_mul,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hq.symm)]

/-- Linearity of $\mathbf{D}_\lambda$ away from zero:
$\mathbf{D}_\lambda(\alpha f + \beta g)(x) =
  \alpha \mathbf{D}_\lambda f(x) + \beta \mathbf{D}_\lambda g(x)$
for $x \ne 0$. -/
theorem lambdaDeriv_linear_of_ne_zero (α β lam : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ α * f t + β * g t) x =
      α * lambdaDeriv lam f x + β * lambdaDeriv lam g x := by
  simp only [lambdaDeriv_of_ne_zero _ _ hx]
  ring

/-- Additivity of $\mathbf{D}_\lambda$ at all points when the defining limits at $0$ exist. -/
theorem lambdaDeriv_add (lam : 𝕜) (f g : 𝕜 → 𝕜)
    (hf : ∃ L, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L))
    (hg : ∃ M, Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds M))
    (x : 𝕜) :
    lambdaDeriv lam (fun t ↦ f t + g t) x = lambdaDeriv lam f x + lambdaDeriv lam g x := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨L, hL⟩ := hf
    obtain ⟨M, hM⟩ := hg
    rw [lambdaDeriv_zero_of_tendsto hL, lambdaDeriv_zero_of_tendsto hM]
    refine lambdaDeriv_zero_of_tendsto ?_
    simpa [add_div] using hL.add hM
  · simp only [lambdaDeriv_of_ne_zero _ _ hx, add_div]

/-- Scalar homogeneity of $\mathbf{D}_\lambda$ at all points when the defining limit at $0$
exists. -/
theorem lambdaDeriv_const_mul (lam c : 𝕜) (f : 𝕜 → 𝕜)
    (hf : ∃ L, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L))
    (x : 𝕜) :
    lambdaDeriv lam (fun t ↦ c * f t) x = c * lambdaDeriv lam f x := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨L, hL⟩ := hf
    rw [lambdaDeriv_zero_of_tendsto hL]
    refine lambdaDeriv_zero_of_tendsto ?_
    simpa [mul_div_assoc] using tendsto_const_nhds.mul hL
  · simp only [lambdaDeriv_of_ne_zero _ _ hx, mul_div_assoc]

/-- Action of $\mathbf{D}_\lambda$ on constant functions away from zero:
$\mathbf{D}_\lambda(\gamma)(x) = \gamma / x$ for $x \ne 0$. -/
theorem lambdaDeriv_const (lam c : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun _ ↦ c) x = c / x :=
  lambdaDeriv_of_ne_zero lam (fun _ ↦ c) hx

/-- Integer power rule $\mathbf{D}_\lambda(t \mapsto t^n)(x) = \lambda^n x^{n - 1}$ for
$n \in \mathbb{Z}$, $x \ne 0$, and $\lambda \ne 0$ when $n < 0$. -/
theorem lambdaDeriv_zpow {lam : 𝕜} (n : ℤ) (hlam : n < 0 → lam ≠ 0)
    {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ t ^ n) x = lam ^ n * x ^ (n - 1) := by
  rw [lambdaDeriv_of_ne_zero _ _ hx]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, mul_pow, zpow_sub_one₀ hx m,
      zpow_natCast]
    ring
  | negSucc m =>
    have hlam0 : lam ≠ 0 := hlam (Int.negSucc_lt_zero m)
    rw [Int.negSucc_eq, ← Int.natCast_succ,
      show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by omega]
    simp only [zpow_neg, zpow_natCast, mul_pow]
    field_simp
    rw [Nat.succ_eq_add_one]
    ring

/-- Positive natural power rule $\mathbf{D}_\lambda(t \mapsto t^{n + 1})(x) = \lambda^{n + 1} x^n$
for all $n \in \mathbb{N}$ and all $x : \mathbb{k}$, including $x = 0$. -/
theorem lambdaDeriv_pow_succ (lam : 𝕜) (n : ℕ) (x : 𝕜) :
    lambdaDeriv lam (fun t ↦ t ^ (n + 1)) x = lam ^ (n + 1) * x ^ n := by
  by_cases hx : x = 0
  · subst hx
    refine lambdaDeriv_zero_of_tendsto ?_
    have hcont : Filter.Tendsto (fun t : 𝕜 ↦ lam ^ (n + 1) * t ^ n)
        (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds (lam ^ (n + 1) * (0 : 𝕜) ^ n)) :=
      (continuous_const.mul (continuous_pow n)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine hcont.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    dsimp only
    rw [mul_pow, pow_succ t n, ← mul_assoc, mul_div_cancel_right₀ _ ht]
  · rw [lambdaDeriv_of_ne_zero _ _ hx, mul_pow, pow_succ x n,
      ← mul_assoc, mul_div_cancel_right₀ _ hx]

/-- Product $\lambda$-rule (left factor outside) away from zero:
$\mathbf{D}_\lambda(f g)(x) = f(\lambda x) \mathbf{D}_\lambda g(x)$ for $x \ne 0$. -/
theorem lambdaDeriv_mul_left_of_ne_zero (lam : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = f (lam * x) * lambdaDeriv lam g x := by
  rw [lambdaDeriv_of_ne_zero _ _ hx, lambdaDeriv_of_ne_zero _ _ hx, mul_div_assoc]

/-- Product $\lambda$-rule (right factor outside) away from zero:
$\mathbf{D}_\lambda(f g)(x) = \mathbf{D}_\lambda f(x) g(\lambda x)$ for $x \ne 0$. -/
theorem lambdaDeriv_mul_right_of_ne_zero (lam : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = lambdaDeriv lam f x * g (lam * x) := by
  rw [lambdaDeriv_of_ne_zero _ _ hx, lambdaDeriv_of_ne_zero _ _ hx, div_mul_eq_mul_div]

/-- Product $\lambda$-rule (symmetric bilinear form) away from zero:
$\mathbf{D}_\lambda(f g)(x) = x \mathbf{D}_\lambda f(x) \mathbf{D}_\lambda g(x)$ for $x \ne 0$. -/
theorem lambdaDeriv_mul_eq_mul_lambdaDeriv_of_ne_zero (lam : 𝕜) (f g : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = x * lambdaDeriv lam f x * lambdaDeriv lam g x := by
  rw [lambdaDeriv_of_ne_zero lam _ hx, lambdaDeriv_of_ne_zero lam f hx,
    lambdaDeriv_of_ne_zero lam g hx]
  field_simp

/-- If $f$ is continuous at $0$ and $\lim_{t \to 0} f(\lambda t) / t$ exists, then $f(0) = 0$. -/
theorem eq_zero_of_continuousAt_of_tendsto_lambdaDeriv {lam L : 𝕜} {f : 𝕜 → 𝕜}
    (hfc : ContinuousAt f 0)
    (hf : Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L)) :
    f 0 = 0 := by
  have _ := nhdsWithin_zero_compl_neBot (𝕜 := 𝕜)
  have hmul : Filter.Tendsto (fun t ↦ t * (f (lam * t) / t))
      (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds (0 * L)) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hf
  rw [zero_mul] at hmul
  have hflam : Filter.Tendsto (fun t ↦ f (lam * t)) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds 0) :=
    hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ mul_div_cancel₀ _ ht)
  have h0 : Filter.Tendsto (fun t : 𝕜 ↦ lam * t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds 0) := by
    have hc : Continuous (fun t : 𝕜 ↦ lam * t) := continuous_const.mul continuous_id
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hfc.tendsto.comp h0) hflam

private theorem tendsto_lambdaDeriv_mul_zero {lam L M : 𝕜} {f g : 𝕜 → 𝕜}
    (hf : Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L))
    (hg : Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds M)) :
    Filter.Tendsto (fun t ↦ (f (lam * t) * g (lam * t)) / t)
      (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds 0) := by
  have hprod : Filter.Tendsto (fun t ↦ t * (f (lam * t) / t) * (g (lam * t) / t))
      (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds (0 * L * M)) :=
    ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hf).mul hg
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  field_simp

/-- Product $\lambda$-rule
$\mathbf{D}_\lambda(fg)(x) = x \mathbf{D}_\lambda f(x) \mathbf{D}_\lambda g(x)$
for all $x : \mathbb{k}$ when both defining limits at $0$ exist. -/
theorem lambdaDeriv_mul_eq_mul_lambdaDeriv (lam : 𝕜) (f g : 𝕜 → 𝕜)
    (hf : ∃ L, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L))
    (hg : ∃ M, Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds M))
    (x : 𝕜) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = x * lambdaDeriv lam f x * lambdaDeriv lam g x := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨L, hL⟩ := hf
    obtain ⟨M, hM⟩ := hg
    rw [lambdaDeriv_zero_of_tendsto (tendsto_lambdaDeriv_mul_zero hL hM), zero_mul, zero_mul]
  · exact lambdaDeriv_mul_eq_mul_lambdaDeriv_of_ne_zero lam f g hx

/-- Product $\lambda$-rule $\mathbf{D}_\lambda(fg)(x) = f(\lambda x) \mathbf{D}_\lambda g(x)$
for all $x : \mathbb{k}$ when $f(0) = 0$ and both defining limits at $0$ exist. -/
theorem lambdaDeriv_mul_left (lam : 𝕜) (f g : 𝕜 → 𝕜) (hf0 : f 0 = 0)
    (hf : ∃ L, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L))
    (hg : ∃ M, Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds M))
    (x : 𝕜) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = f (lam * x) * lambdaDeriv lam g x := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨L, hL⟩ := hf
    obtain ⟨M, hM⟩ := hg
    rw [lambdaDeriv_zero_of_tendsto (tendsto_lambdaDeriv_mul_zero hL hM), mul_zero, hf0, zero_mul]
  · exact lambdaDeriv_mul_left_of_ne_zero lam f g hx

/-- Product $\lambda$-rule $\mathbf{D}_\lambda(fg)(x) = \mathbf{D}_\lambda f(x) g(\lambda x)$
for all $x : \mathbb{k}$ when $g(0) = 0$ and both defining limits at $0$ exist. -/
theorem lambdaDeriv_mul_right (lam : 𝕜) (f g : 𝕜 → 𝕜) (hg0 : g 0 = 0)
    (hf : ∃ L, Filter.Tendsto (fun t ↦ f (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds L))
    (hg : ∃ M, Filter.Tendsto (fun t ↦ g (lam * t) / t) (nhdsWithin (0 : 𝕜) {0}ᶜ) (nhds M))
    (x : 𝕜) :
    lambdaDeriv lam (fun t ↦ f t * g t) x = lambdaDeriv lam f x * g (lam * x) := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨L, hL⟩ := hf
    obtain ⟨M, hM⟩ := hg
    rw [lambdaDeriv_zero_of_tendsto (tendsto_lambdaDeriv_mul_zero hL hM), mul_zero, hg0, mul_zero]
  · exact lambdaDeriv_mul_right_of_ne_zero lam f g hx

/-- Symmetric product $\lambda$-rule away from zero:
$\mathbf{D}_\lambda(fg)(x) =
  2^{-1} (f(\lambda x) \mathbf{D}_\lambda g(x) + \mathbf{D}_\lambda f(x) g(\lambda x))$
for $x \ne 0$ and $2 \ne 0$. -/
theorem lambdaDeriv_mul_symm (h2 : (2 : 𝕜) ≠ 0) (lam : 𝕜) (f g : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t * g t) x =
      2⁻¹ * (f (lam * x) * lambdaDeriv lam g x + lambdaDeriv lam f x * g (lam * x)) := by
  rw [← lambdaDeriv_mul_left_of_ne_zero lam f g hx,
    ← lambdaDeriv_mul_right_of_ne_zero lam f g hx, ← two_mul, inv_mul_cancel_left₀ h2]

/-- First form of the quotient $\lambda$-rule away from zero:
$\mathbf{D}_\lambda(f / g)(x) = \mathbf{D}_\lambda f(x) / g(\lambda x)$ for $x \ne 0$ and
$g(\lambda x) \ne 0$. -/
theorem lambdaDeriv_div_eq_div (lam : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hg : g (lam * x) ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t / g t) x = lambdaDeriv lam f x / g (lam * x) := by
  rw [lambdaDeriv_of_ne_zero _ _ hx, lambdaDeriv_of_ne_zero _ _ hx]
  field_simp

/-- Second form of the quotient $\lambda$-rule away from zero:
$\mathbf{D}_\lambda(f / g)(x) = \mathbf{D}_\lambda f(x) / (x \mathbf{D}_\lambda g(x))$ for
$x \ne 0$ and $g(\lambda x) \ne 0$. -/
theorem lambdaDeriv_div_eq_div_mul (lam : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hg : g (lam * x) ≠ 0) :
    lambdaDeriv lam (fun t ↦ f t / g t) x =
      lambdaDeriv lam f x / (x * lambdaDeriv lam g x) := by
  rw [lambdaDeriv_div_eq_div lam f g hx hg, lambdaDeriv_of_ne_zero lam g hx,
    mul_div_cancel₀ _ hx]

/-- Zeroth iterate of $\mathbf{D}_\lambda$ at any $x : \mathbb{k}$. -/
theorem iterate_lambdaDeriv_zero (lam : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    (lambdaDeriv lam)^[0] f x = f (lam ^ 0 * x) / (lam ^ (Nat.choose 0 2) * x ^ 0) := by
  simp

/-- Iterated $\lambda$-derivative formula:
$(\mathbf{D}_\lambda^n f)(x) = f(\lambda^n x) / (\lambda^{\binom{n}{2}} x^n)$ for all
$n \in \mathbb{N}$, $\lambda \ne 0$, and $x \ne 0$. -/
theorem iterate_lambdaDeriv {lam : 𝕜} (hlam : lam ≠ 0) (f : 𝕜 → 𝕜) (n : ℕ)
    {x : 𝕜} (hx : x ≠ 0) :
    (lambdaDeriv lam)^[n] f x = f (lam ^ n * x) / (lam ^ (n.choose 2) * x ^ n) := by
  induction n generalizing x with
  | zero => exact iterate_lambdaDeriv_zero lam f x
  | succ n ih =>
    rw [Function.iterate_succ_apply', lambdaDeriv_of_ne_zero _ _ hx,
      ih (mul_ne_zero hlam hx)]
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
    rw [pow_succ' lam n, hchoose, pow_add, pow_succ x n, mul_pow]
    have hden : lam ^ (n.choose 2) * (lam ^ n * x ^ n) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hlam) (mul_ne_zero (pow_ne_zero _ hlam) (pow_ne_zero _ hx))
    field_simp

/-- Iterated $\lambda$-derivative of $t \mapsto t^\alpha$ on $\mathbb{R}$ for $\lambda > 0$,
$x > 0$, $\alpha \in \mathbb{R}$, and $k \ge 1$. -/
theorem iterate_lambdaDeriv_rpow {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x)
    (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (lambdaDeriv lam)^[k] (fun t : ℝ ↦ t ^ α) x =
      lam ^ ((k : ℝ) * α - (k.choose 2 : ℝ)) * x ^ (α - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iterate_lambdaDeriv hlam.ne' (fun t : ℝ ↦ t ^ α) (m + 1) hx.ne',
    Real.mul_rpow (pow_pos hlam (m + 1)).le hx.le, ← Real.rpow_natCast lam (m + 1),
    ← Real.rpow_mul hlam.le, ← Real.rpow_natCast lam ((m + 1).choose 2),
    ← Real.rpow_natCast x (m + 1), Real.rpow_sub hlam, Real.rpow_sub hx]
  ring

/-- Iterated $\lambda$-derivative of $t \mapsto t^\alpha$ on $\mathbb{C}$ for $\lambda \ne 0$,
$x \ne 0$, and $k \ge 1$, under branch compatibility
$(\lambda^k x)^\alpha = \lambda^{k \alpha} x^\alpha$. -/
theorem iterate_lambdaDeriv_cpow {lam x : ℂ} (hlam : lam ≠ 0) (hx : x ≠ 0)
    (α : ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hbranch : (lam ^ k * x) ^ α = lam ^ ((k : ℂ) * α) * x ^ α) :
    (lambdaDeriv lam)^[k] (fun t : ℂ ↦ t ^ α) x =
      lam ^ ((k : ℂ) * α - (k.choose 2 : ℂ)) * x ^ (α - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iterate_lambdaDeriv hlam (fun t : ℂ ↦ t ^ α) (m + 1) hx, hbranch,
    ← Complex.cpow_natCast lam ((m + 1).choose 2), ← Complex.cpow_natCast x (m + 1),
    Complex.cpow_sub _ _ hlam, Complex.cpow_sub _ _ hx]
  ring

/-- Leibniz $\lambda$-rule for iterated $\lambda$-derivatives:
$\mathbf{D}_\lambda^n(fg)(x) =
  \lambda^{\binom{n}{2}} x^n \mathbf{D}_\lambda^n f(x) \mathbf{D}_\lambda^n g(x)$
for all $n \in \mathbb{N}$, $\lambda \ne 0$, and $x \ne 0$. -/
theorem iterate_lambdaDeriv_mul {lam : 𝕜} (hlam : lam ≠ 0) (f g : 𝕜 → 𝕜) (n : ℕ)
    {x : 𝕜} (hx : x ≠ 0) :
    (lambdaDeriv lam)^[n] (fun t ↦ f t * g t) x =
      lam ^ (n.choose 2) * x ^ n *
        ((lambdaDeriv lam)^[n] f x * (lambdaDeriv lam)^[n] g x) := by
  rw [iterate_lambdaDeriv hlam _ n hx, iterate_lambdaDeriv hlam f n hx,
    iterate_lambdaDeriv hlam g n hx]
  have hden : lam ^ (n.choose 2) * x ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hlam) (pow_ne_zero _ hx)
  field_simp

end LambdaDeriv

/-! ### Section 3.2: $\lambda$-Integral Operator $\widehat{\mathrm{I}}_\lambda$ and FTC -/

section LambdaIntegral

/-- The $\lambda$-integral operator
$(\widehat{\mathrm{I}}_\lambda f)(x) = \frac{x}{\lambda} f(x / \lambda)$ over any field `K`. -/
def lambdaIntegral {K : Type*} [Field K] (lam : K) (f : K → K) (x : K) : K :=
  (x / lam) * f (x / lam)

theorem lambdaIntegral_def {K : Type*} [Field K] (lam : K) (f : K → K) (x : K) :
    lambdaIntegral lam f x = (x / lam) * f (x / lam) := rfl

@[simp, grind =] theorem lambdaIntegral_apply {K : Type*} [Field K]
    (lam : K) (f : K → K) (x : K) :
    lambdaIntegral lam f x = (x / lam) * f (x / lam) := rfl

/-- Identity $\widehat{\mathrm{I}}_\lambda f(x) = \widehat{\mathrm{M}}_{1/\lambda}\{x f(x)\}$. -/
theorem lambdaIntegral_eq_lambdaDilation_inv {K : Type*} [Field K]
    (lam : K) (f : K → K) (x : K) :
    lambdaIntegral lam f x = lambdaDilation lam⁻¹ (fun t ↦ t * f t) x := by
  simp [inv_mul_eq_div]

/-- The definite $\lambda$-integral
$\int_a^b f(x)\,d_\lambda x = \widehat{\mathrm{I}}_\lambda f(b) - \widehat{\mathrm{I}}_\lambda f(a)$
over any field `K`. -/
def definiteLambdaIntegral {K : Type*} [Field K] (lam : K) (f : K → K) (a b : K) : K :=
  lambdaIntegral lam f b - lambdaIntegral lam f a

theorem definiteLambdaIntegral_def {K : Type*} [Field K]
    (lam : K) (f : K → K) (a b : K) :
    definiteLambdaIntegral lam f a b = lambdaIntegral lam f b - lambdaIntegral lam f a := rfl

@[grind =] theorem definiteLambdaIntegral_eq_sub {K : Type*} [Field K]
    (lam : K) (f : K → K) (a b : K) :
    definiteLambdaIntegral lam f a b = (b / lam) * f (b / lam) - (a / lam) * f (a / lam) := rfl

/-- Additivity of the definite $\lambda$-integral:
$\int_a^b (f(x) + g(x))\,d_\lambda x = \int_a^b f(x)\,d_\lambda x + \int_a^b g(x)\,d_\lambda x$. -/
theorem definiteLambdaIntegral_add {K : Type*} [Field K]
    (lam : K) (f g : K → K) (a b : K) :
    definiteLambdaIntegral lam (fun t ↦ f t + g t) a b =
      definiteLambdaIntegral lam f a b + definiteLambdaIntegral lam g a b := by
  simp only [definiteLambdaIntegral_eq_sub]
  ring

/-- Vanishing of the definite $\lambda$-integral over a zero-length interval:
$\int_a^a f(x)\,d_\lambda x = 0$. -/
@[simp, grind =] theorem definiteLambdaIntegral_self {K : Type*} [Field K]
    (lam : K) (f : K → K) (a : K) :
    definiteLambdaIntegral lam f a a = 0 := by
  simp only [definiteLambdaIntegral_eq_sub, sub_self]

/-- Orientation reversal for the definite $\lambda$-integral:
$\int_a^b f(x)\,d_\lambda x = -\int_b^a f(x)\,d_\lambda x$. -/
theorem definiteLambdaIntegral_symm {K : Type*} [Field K]
    (lam : K) (f : K → K) (a b : K) :
    definiteLambdaIntegral lam f a b = -definiteLambdaIntegral lam f b a := by
  simp only [definiteLambdaIntegral_eq_sub, neg_sub]

/-- Domain additivity for the definite $\lambda$-integral:
$\int_a^c f(x)\,d_\lambda x + \int_c^b f(x)\,d_\lambda x = \int_a^b f(x)\,d_\lambda x$. -/
theorem definiteLambdaIntegral_add_adjacent {K : Type*} [Field K]
    (lam : K) (f : K → K) (a c b : K) :
    definiteLambdaIntegral lam f a c + definiteLambdaIntegral lam f c b =
      definiteLambdaIntegral lam f a b := by
  simp only [definiteLambdaIntegral_eq_sub]
  ring

/-- Iterated $\lambda$-integral formula:
$(\widehat{\mathrm{I}}_\lambda^n f)(x) = \frac{x^n}{\lambda^{\binom{n+1}{2}}} f(x / \lambda^n)$
for all $n \in \mathbb{N}$ over any field `K`. -/
theorem iterate_lambdaIntegral {K : Type*} [Field K]
    (lam : K) (f : K → K) (n : ℕ) (x : K) :
    (lambdaIntegral lam)^[n] f x =
      (x ^ n / lam ^ ((n + 1).choose 2)) * f (x / lam ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', lambdaIntegral_apply, ih (x / lam),
      div_div, ← pow_succ' lam n]
    have hchoose : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]
    rw [pow_succ' lam n, pow_succ' x n, hchoose, pow_add, div_pow]
    by_cases hlam : lam = 0
    · subst hlam
      simp
    · field_simp
      ring

/-- Iterated $\lambda$-integral of $t \mapsto t^\alpha$ on $\mathbb{R}$ for $\lambda > 0$,
$x > 0$, $\alpha \in \mathbb{R}$, and $k \ge 1$. -/
theorem iterate_lambdaIntegral_rpow {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x)
    (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (lambdaIntegral lam)^[k] (fun t : ℝ ↦ t ^ α) x =
      x ^ ((k : ℝ) + α) / lam ^ ((k : ℝ) * α + ((k + 1).choose 2 : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iterate_lambdaIntegral lam (fun t : ℝ ↦ t ^ α) (m + 1) x,
    Real.div_rpow hx.le (pow_pos hlam (m + 1)).le, ← Real.rpow_natCast lam (m + 1),
    ← Real.rpow_mul hlam.le, ← Real.rpow_natCast x (m + 1),
    ← Real.rpow_natCast lam ((m + 1 + 1).choose 2), Real.rpow_add hx, Real.rpow_add hlam]
  ring

/-- Iterated $\lambda$-integral of $t \mapsto t^\alpha$ on $\mathbb{C}$ for $\lambda \ne 0$,
$x \ne 0$, and $k \ge 1$, under branch compatibility
$(x / \lambda^k)^\alpha = x^\alpha / \lambda^{k \alpha}$. -/
theorem iterate_lambdaIntegral_cpow {lam x : ℂ} (hlam : lam ≠ 0) (hx : x ≠ 0)
    (α : ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hbranch : (x / lam ^ k) ^ α = x ^ α / lam ^ ((k : ℂ) * α)) :
    (lambdaIntegral lam)^[k] (fun t : ℂ ↦ t ^ α) x =
      x ^ ((k : ℂ) + α) / lam ^ ((k : ℂ) * α + ((k + 1).choose 2 : ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iterate_lambdaIntegral lam (fun t : ℂ ↦ t ^ α) (m + 1) x, hbranch,
    ← Complex.cpow_natCast x (m + 1), ← Complex.cpow_natCast lam ((m + 1 + 1).choose 2),
    Complex.cpow_add _ _ hx, Complex.cpow_add _ _ hlam]
  ring

/-- Membership in $\mathcal{L}_\lambda^p[\alpha, \beta]$ for $p \ge 1$ and $\lambda \ne 0$:
the $\lambda$-integral $\int_\alpha^\beta \lvert f \rvert^p \, d_\lambda$ is finite. -/
def MemLambdaLp (lam p : ℝ) (f : ℝ → ℂ) (α β : ℝ) : Prop :=
  1 ≤ p ∧ lam ≠ 0 ∧
    ∃ M : ℝ, definiteLambdaIntegral lam (fun t : ℝ ↦ ‖f t‖ ^ p) α β ≤ M

theorem memLambdaLp_def (lam p : ℝ) (f : ℝ → ℂ) (α β : ℝ) :
    MemLambdaLp lam p f α β ↔
      1 ≤ p ∧ lam ≠ 0 ∧
        ∃ M : ℝ, definiteLambdaIntegral lam (fun t : ℝ ↦ ‖f t‖ ^ p) α β ≤ M :=
  Iff.rfl

@[simp, grind =] theorem memLambdaLp_iff (lam p : ℝ) (f : ℝ → ℂ) (α β : ℝ) :
    MemLambdaLp lam p f α β ↔
      1 ≤ p ∧ lam ≠ 0 ∧
        ∃ M : ℝ, definiteLambdaIntegral lam (fun t : ℝ ↦ ‖f t‖ ^ p) α β ≤ M :=
  Iff.rfl

/-- Equivalence between `MemLambdaLp` and strict upper finiteness in `EReal`. -/
theorem memLambdaLp_iff_ereal_lt_top (lam p : ℝ) (f : ℝ → ℂ) (α β : ℝ) :
    MemLambdaLp lam p f α β ↔
      1 ≤ p ∧ lam ≠ 0 ∧
        ((definiteLambdaIntegral lam (fun t : ℝ ↦ ‖f t‖ ^ p) α β : ℝ) : EReal) < ⊤ := by
  rw [memLambdaLp_iff, and_congr_right_iff]
  intro _
  rw [and_congr_right_iff]
  intro _
  simp only [EReal.coe_lt_top, iff_true]
  exact ⟨_, le_rfl⟩

/-- Membership in $\mathcal{L}_\lambda^\infty[\alpha, \beta]$ for $\lambda \ne 0$:
$\sup\{\lvert f(\alpha/\lambda) \rvert, \lvert f(\beta/\lambda) \rvert\} < \infty$. -/
def MemLambdaLInf (lam : ℝ) (f : ℝ → ℂ) (α β : ℝ) : Prop :=
  lam ≠ 0 ∧ iSup (fun x : ({α / lam, β / lam} : Set ℝ) ↦ (‖f x‖₊ : ENNReal)) < ⊤

theorem memLambdaLInf_def (lam : ℝ) (f : ℝ → ℂ) (α β : ℝ) :
    MemLambdaLInf lam f α β ↔
      lam ≠ 0 ∧ iSup (fun x : ({α / lam, β / lam} : Set ℝ) ↦ (‖f x‖₊ : ENNReal)) < ⊤ :=
  Iff.rfl

@[simp, grind =] theorem memLambdaLInf_iff (lam : ℝ) (f : ℝ → ℂ) (α β : ℝ) :
    MemLambdaLInf lam f α β ↔
      lam ≠ 0 ∧ iSup (fun x : ({α / lam, β / lam} : Set ℝ) ↦ (‖f x‖₊ : ENNReal)) < ⊤ :=
  Iff.rfl

/-- Equivalence between `MemLambdaLInf` and finiteness of $\max(\lVert f(\alpha/\lambda) \rVert,
\lVert f(\beta/\lambda) \rVert)$. -/
theorem memLambdaLInf_iff_max_lt_top (lam : ℝ) (f : ℝ → ℂ) (α β : ℝ) :
    MemLambdaLInf lam f α β ↔
      lam ≠ 0 ∧ ((max ‖f (α / lam)‖ ‖f (β / lam)‖ : ℝ) : EReal) < ⊤ := by
  rw [memLambdaLInf_iff, and_congr_right_iff]
  intro _
  simp only [EReal.coe_lt_top, iff_true]
  refine lt_of_le_of_lt (iSup_le fun x ↦ ?_)
    (ENNReal.coe_lt_top (r := max ‖f (α / lam)‖₊ ‖f (β / lam)‖₊))
  rcases x.2 with h | h <;> rw [h]
  · exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  · exact ENNReal.coe_le_coe.mpr (le_max_right _ _)

/-- Every function in $\mathcal{L}_\lambda^\infty[\alpha, \beta]$ lies in
$\mathcal{L}_\lambda^p[\alpha, \beta]$ for all $p \ge 1$. -/
theorem MemLambdaLInf.memLambdaLp {lam p : ℝ} {f : ℝ → ℂ} {α β : ℝ}
    (hf : MemLambdaLInf lam f α β) (hp : 1 ≤ p) :
    MemLambdaLp lam p f α β :=
  ⟨hp, hf.1, _, le_rfl⟩

/-- First Fundamental Theorem of $\lambda$-calculus: for $\lambda \ne 0$ and $x \ne 0$,
$\mathbf{D}_\lambda \left(\int_a^x f(t)\,d_\lambda t\right) =
  f(x) - \frac{a}{\lambda} f(a / \lambda) x^{-1}$. -/
theorem lambdaDeriv_definiteLambdaIntegral {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {lam : 𝕜} (hlam : lam ≠ 0) (f : 𝕜 → 𝕜) (a : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    lambdaDeriv lam (fun t ↦ definiteLambdaIntegral lam f a t) x =
      f x - (a / lam) * f (a / lam) * x⁻¹ := by
  rw [lambdaDeriv_of_ne_zero _ _ hx, definiteLambdaIntegral_eq_sub, mul_div_cancel_left₀ x hlam]
  field_simp

/-- Second Fundamental Theorem of $\lambda$-calculus: for $\lambda \ne 0$, $a \ne 0$, and $b \ne 0$,
$\int_a^b \mathbf{D}_\lambda f(x)\,d_\lambda x = f(b) - f(a)$. -/
theorem definiteLambdaIntegral_lambdaDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {lam : 𝕜} (hlam : lam ≠ 0) (f : 𝕜 → 𝕜) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) :
    definiteLambdaIntegral lam (lambdaDeriv lam f) a b = f b - f a := by
  rw [definiteLambdaIntegral_eq_sub,
    lambdaDeriv_of_ne_zero lam f (div_ne_zero hb hlam),
    lambdaDeriv_of_ne_zero lam f (div_ne_zero ha hlam),
    mul_div_cancel₀ _ (div_ne_zero hb hlam),
    mul_div_cancel₀ _ (div_ne_zero ha hlam),
    mul_div_cancel₀ b hlam, mul_div_cancel₀ a hlam]

end LambdaIntegral

/-! ### Non-Vacuity and Concrete Benchmark Witnesses -/

section Witnesses

/-- Concrete real benchmark witness for `lambdaDeriv`, `definiteLambdaIntegral`, and
`definiteLambdaIntegral_lambdaDeriv`: for $\lambda = 2$ and $f(t) = t^2 + 3$,
$\mathbf{D}_2 f(3) = 13$ and $\int_2^6 \mathbf{D}_2 f(x)\,d_2 x = f(6) - f(2) = 32$. -/
theorem lambdaCalculus_benchmark_witness_real :
    lambdaDeriv (2 : ℝ) (fun t : ℝ ↦ t ^ 2 + 3) 3 = 13 ∧
      definiteLambdaIntegral (2 : ℝ) (lambdaDeriv (2 : ℝ) (fun t : ℝ ↦ t ^ 2 + 3)) 2 6 = 32 := by
  refine ⟨?_, ?_⟩
  · rw [lambdaDeriv_of_ne_zero _ _ (by norm_num)]
    norm_num
  · rw [definiteLambdaIntegral_lambdaDeriv (by norm_num) (fun t : ℝ ↦ t ^ 2 + 3)
      (by norm_num) (by norm_num)]
    norm_num

/-- Concrete benchmark witness for `lambdaDeriv_definiteLambdaIntegral`, `MemLambdaLp`, and
`MemLambdaLInf` on $f(t) = t + 1$ with $\lambda = 2$ on $[2, 6]$. -/
theorem lambdaCalculus_benchmark_witness_spaces :
    lambdaDeriv (2 : ℝ)
        (fun t : ℝ ↦ definiteLambdaIntegral (2 : ℝ) (fun s : ℝ ↦ s ^ 2) 2 t) 3 = 26 / 3 ∧
      MemLambdaLp (2 : ℝ) 2 (fun t : ℝ ↦ (t : ℂ) + 1) 2 6 ∧
      MemLambdaLInf (2 : ℝ) (fun t : ℝ ↦ (t : ℂ) + 1) 2 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lambdaDeriv_definiteLambdaIntegral (by norm_num) (fun s : ℝ ↦ s ^ 2) 2 (by norm_num)]
    norm_num
  · exact ⟨by norm_num, by norm_num, _, le_rfl⟩
  · exact (memLambdaLInf_iff_max_lt_top 2 (fun t : ℝ ↦ (t : ℂ) + 1) 2 6).mpr
      ⟨by norm_num, EReal.coe_lt_top _⟩

end Witnesses

end Papers.arxiv_2506_22976
