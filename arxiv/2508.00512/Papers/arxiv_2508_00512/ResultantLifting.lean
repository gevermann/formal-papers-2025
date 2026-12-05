module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Lucas Michel, Erika
   Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm
   Zénaïdi, "Projective Delineability for Single Cell Construction", arXiv:2508.00512,
   https://arxiv.org/abs/2508.00512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00512.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Papers.arxiv_2508_00512.Delineability
import Papers.arxiv_2508_00512.SignInvariance
import TauCeti.Analysis.Analytic.FactorOrder
import TauCeti.Analysis.Analytic.Multiset
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Analysis.Polynomial.RootSum
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# Resultant Lifting of Pairs of Polynomials (`thm:irordering` and `thm:ordering:pdel`)

This module proves the two resultant-based root-ordering theorems recalled in Sections 2 and 3
of `arXiv:2508.00512`, unconditionally under standard Lean axioms:

* **Theorem 3.2 (`thm:ordering:pdel`)** [Michel et al. 2024, Thm. 3]:
  over a connected analytic submanifold `R ⊆ ℝⁱ`, if `p₁, p₂` are analytically projectively
  delineable on `R` and `res_{x_{i+1}}(p₁, p₂) ≠ 0` is order-invariant on `R`, then any two
  projective root functions `θ₁, θ₂ : R → ℙ` of `p₁` and `p₂` satisfying `θ₁(s) = θ₂(s)`
  (resp. `θ₁(s) ≠ θ₂(s)`) at a sample `s ∈ R` satisfy `θ₁ = θ₂` (resp. `θ₁ ≠ θ₂`) everywhere
  on `R`.
* **Theorem 2.2 (`thm:irordering`)** [Nalbach et al. 2024, Thm. A.1]:
  over a connected analytic submanifold `R ⊆ ℝⁱ`, if `p₁, p₂` are analytically delineable on
  `R` and `res_{x_{i+1}}(p₁, p₂) ≠ 0` is order-invariant on `R`, then any two real root
  functions `θ₁, θ₂ : R → ℝ` of `p₁` and `p₂` satisfying `θ₁(s) = θ₂(s)` (resp.
  `θ₁(s) < θ₂(s)`) at a sample `s ∈ R` satisfy `θ₁ = θ₂` (resp. `θ₁ < θ₂`) everywhere on `R`.

## Proof outline

Around a coincidence point `x₀ ∈ R` with `θ₁(x₀) = θ₂(x₀)`, choose `τ ∈ ℝ` avoiding the roots
of `p₁(x₀, ·)` and `p₂(x₀, ·)` and pass to the shift-and-reverse families
`q_k = shiftReversePoly p_k τ`. These have fixed degree `degLast p_k` near `x₀` and satisfy
`res(q₁, q₂) = ± res(p₁, p₂)`. Along a transverse line `x ↦ x + t • v` for `res(p₁, p₂)` at
`x₀`, the monic complex normalizations `M₁, M₂` split analytically into local factors
`M_k = f_k * g_k` isolating the root cluster near `β₀ = mobiusToInv τ (θ₁(x₀))` via
`Sym.analyticAt_sum_map_filter_coeffEquiv_symm` and Newton identities
(`TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow`). Upper semicontinuity of the
1-variable slice order of `res(g₁, g₂)` (`TauCeti.eventually_analyticOrderAt_curry_right_le`)
versus constancy of `ord(res(p₁, p₂))` on `R` forces `res(f₁, f₂)(x, 0) = 0` for `x ∈ R`
near `x₀`. Constant root multiplicity on `R` forces `f_k(x, 0) = (X - β_k(x))^{m_k}`, so
`β₁(x) = β₂(x)` and hence `{r : R | θ₁ r = θ₂ r}` is clopen in connected `R`.

## Main results

* `Papers.arxiv_2508_00512.projRootFn_eq_of_orderInvariant_res`:
  Theorem 3.2 (`thm:ordering:pdel`), equality branch.
* `Papers.arxiv_2508_00512.projRootFn_ne_of_orderInvariant_res`:
  Theorem 3.2 (`thm:ordering:pdel`), disequality branch.
* `Papers.arxiv_2508_00512.realRootFn_eq_of_orderInvariant_res`:
  Theorem 2.2 (`thm:irordering`), equality branch.
* `Papers.arxiv_2508_00512.realRootFn_lt_of_orderInvariant_res`:
  Theorem 2.2 (`thm:irordering`), strict inequality branch.
-/

public section

open Filter Function Metric MvPolynomial Polynomial Set Topology
open scoped OnePoint

namespace Papers.arxiv_2508_00512

/-! ### Analyticity of resultants of monic polynomial families -/

private theorem analyticAt_resultant_monicOfCoeff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m n : ℕ} {a : E → Fin m → ℂ} {b : E → Fin n → ℂ} {x₀ : E}
    (ha : AnalyticAt ℂ a x₀) (hb : AnalyticAt ℂ b x₀) :
    AnalyticAt ℂ
      (fun x ↦ (TauCeti.Polynomial.monicOfCoeff (a x)).resultant
        (TauCeti.Polynomial.monicOfCoeff (b x))) x₀ := by
  have hdeg_a (x : E) : (TauCeti.Polynomial.monicOfCoeff (a x)).natDegree = m :=
    TauCeti.Polynomial.natDegree_monicOfCoeff (a x)
  have hdeg_b (x : E) : (TauCeti.Polynomial.monicOfCoeff (b x)).natDegree = n :=
    TauCeti.Polynomial.natDegree_monicOfCoeff (b x)
  have hcoeff_a (k : ℕ) :
      AnalyticAt ℂ (fun x ↦ (TauCeti.Polynomial.monicOfCoeff (a x)).coeff k) x₀ := by
    have hlin := TauCeti.Polynomial.analyticAt_linearMap_monicOfCoeff
      (Polynomial.lcoeff ℂ k) (a x₀)
    exact hlin.comp ha
  have hcoeff_b (k : ℕ) :
      AnalyticAt ℂ (fun x ↦ (TauCeti.Polynomial.monicOfCoeff (b x)).coeff k) x₀ := by
    have hlin := TauCeti.Polynomial.analyticAt_linearMap_monicOfCoeff
      (Polynomial.lcoeff ℂ k) (b x₀)
    exact hlin.comp hb
  have hentry (r c : Fin (m + n)) :
      AnalyticAt ℂ (fun x ↦ Polynomial.sylvester (TauCeti.Polynomial.monicOfCoeff (a x))
        (TauCeti.Polynomial.monicOfCoeff (b x)) m n r c) x₀ := by
    induction c using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hcoeff_b _
      · exact analyticAt_const
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hcoeff_a _
      · exact analyticAt_const
  have hdet : AnalyticAt ℂ
      (fun x ↦ (Polynomial.sylvester (TauCeti.Polynomial.monicOfCoeff (a x))
        (TauCeti.Polynomial.monicOfCoeff (b x)) m n).det) x₀ := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
    refine (analyticAt_const (𝕜 := ℂ)).mul ?_
    exact Finset.analyticAt_fun_prod Finset.univ fun r _ ↦ hentry (σ r) r
  refine hdet.congr (.of_forall fun x ↦ ?_)
  change (Polynomial.sylvester _ _ m n).det =
    (Polynomial.sylvester _ _ (TauCeti.Polynomial.monicOfCoeff (a x)).natDegree
      (TauCeti.Polynomial.monicOfCoeff (b x)).natDegree).det
  rw [hdeg_a, hdeg_b]

/-! ### Analytic cluster factorization of a monic complex polynomial family -/

/-- Local analytic factorization of a monic complex polynomial family `monicOfCoeff (c x)`
into two monic analytic factors separating roots inside and outside an open set `U` whose
boundary avoids the roots at `x₀`. -/
private theorem exists_analytic_monic_factor_of_disjoint_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ} {c : E → Fin d → ℂ} {x₀ : E}
    (hc : AnalyticAt ℂ c x₀) {U : Set ℂ} [DecidablePred (· ∈ U)]
    (hfront : ∀ z ∈ (TauCeti.Polynomial.monicOfCoeff (c x₀)).roots, z ∉ frontier U) :
    let m := ((TauCeti.Polynomial.monicOfCoeff (c x₀)).roots.filter (· ∈ U)).card
    ∃ (a : E → Fin m → ℂ) (b : E → Fin (d - m) → ℂ),
      AnalyticAt ℂ a x₀ ∧ AnalyticAt ℂ b x₀ ∧
      ∀ᶠ x in 𝓝 x₀,
        TauCeti.Polynomial.monicOfCoeff (c x) =
          TauCeti.Polynomial.monicOfCoeff (a x) * TauCeti.Polynomial.monicOfCoeff (b x) ∧
        (TauCeti.Polynomial.monicOfCoeff (a x)).roots =
          (TauCeti.Polynomial.monicOfCoeff (c x)).roots.filter (· ∈ U) ∧
        (TauCeti.Polynomial.monicOfCoeff (b x)).roots =
          (TauCeti.Polynomial.monicOfCoeff (c x)).roots.filter (· ∉ U) := by
  intro m
  have hfront_sym : ∀ z ∈ (Sym.coeffEquiv ℂ d).symm (c x₀), z ∉ frontier U := by
    intro z hz
    apply hfront z
    rwa [← Sym.coeffEquiv_symm_apply]
  have hfront_compl : ∀ z ∈ (Sym.coeffEquiv ℂ d).symm (c x₀), z ∉ frontier Uᶜ := by
    rw [frontier_compl]
    exact hfront_sym
  let mIn : E → Multiset ℂ :=
    fun x ↦ (((Sym.coeffEquiv ℂ d).symm (c x) : Sym ℂ d) : Multiset ℂ).filter (· ∈ U)
  let mOut : E → Multiset ℂ :=
    fun x ↦ (((Sym.coeffEquiv ℂ d).symm (c x) : Sym ℂ d) : Multiset ℂ).filter (· ∉ U)
  have hmIn_pow (j : ℕ) : AnalyticAt ℂ (fun x ↦ ((mIn x).map (· ^ j)).sum) x₀ :=
    (Sym.analyticAt_sum_map_filter_coeffEquiv_symm (g := fun z : ℂ ↦ z ^ j) (U := U)
      hfront_sym fun _ _ _ ↦ analyticAt_id.pow j).comp hc
  have hmOut_pow (j : ℕ) : AnalyticAt ℂ (fun x ↦ ((mOut x).map (· ^ j)).sum) x₀ := by
    have h := (Sym.analyticAt_sum_map_filter_coeffEquiv_symm (g := fun z : ℂ ↦ z ^ j)
      (U := Uᶜ) hfront_compl fun _ _ _ ↦ analyticAt_id.pow j).comp hc
    refine h.congr (.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, mOut, mem_compl_iff]
  have hcard_ana : AnalyticAt ℂ (fun x ↦ ((mIn x).card : ℂ)) x₀ := by
    simpa only [pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
      using hmIn_pow 0
  have hm_eq : (mIn x₀).card = m := by
    simp only [mIn, m, Sym.coeffEquiv_symm_apply]
  have hcard_ev : ∀ᶠ x in 𝓝 x₀, (mIn x).card = m := by
    have hdist : ∀ᶠ x in 𝓝 x₀, dist ((mIn x).card : ℂ) ((mIn x₀).card : ℂ) < 1 :=
      hcard_ana.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hdist] with x hx
    rw [Complex.dist_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx
    have hint : |((mIn x).card : ℤ) - ((mIn x₀).card : ℤ)| < 1 := by
      exact_mod_cast hx
    rw [abs_lt] at hint
    have heq_nat : (mIn x).card = (mIn x₀).card := by omega
    exact heq_nat.trans hm_eq
  have hmIn_esymm (k : ℕ) : AnalyticAt ℂ (fun x ↦ (mIn x).esymm k) x₀ :=
    TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow k fun j _ _ ↦ hmIn_pow j
  have hmOut_esymm (k : ℕ) : AnalyticAt ℂ (fun x ↦ (mOut x).esymm k) x₀ :=
    TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow k fun j _ _ ↦ hmOut_pow j
  let a : E → Fin m → ℂ := fun x k ↦ (-1) ^ (m - k.1) * (mIn x).esymm (m - k.1)
  let b : E → Fin (d - m) → ℂ :=
    fun x k ↦ (-1) ^ ((d - m) - k.1) * (mOut x).esymm ((d - m) - k.1)
  have ha : AnalyticAt ℂ a x₀ :=
    AnalyticAt.pi fun k ↦ (analyticAt_const (𝕜 := ℂ)).mul (hmIn_esymm (m - k.1))
  have hb : AnalyticAt ℂ b x₀ :=
    AnalyticAt.pi fun k ↦ (analyticAt_const (𝕜 := ℂ)).mul (hmOut_esymm ((d - m) - k.1))
  refine ⟨a, b, ha, hb, ?_⟩
  filter_upwards [hcard_ev] with x hcardIn
  have hsum_card : (mIn x).card + (mOut x).card = d := by
    have hadd := Multiset.filter_add_not (· ∈ U)
      (((Sym.coeffEquiv ℂ d).symm (c x) : Sym ℂ d) : Multiset ℂ)
    have := congrArg Multiset.card hadd
    rw [Multiset.card_add] at this
    exact this.trans ((Sym.coeffEquiv ℂ d).symm (c x)).2
  have hcardOut : (mOut x).card = d - m := by omega
  let sIn : Sym ℂ m := ⟨mIn x, hcardIn⟩
  let sOut : Sym ℂ (d - m) := ⟨mOut x, hcardOut⟩
  have hmonIn : TauCeti.Polynomial.monicOfCoeff (a x) = (Sym.toMonic sIn : ℂ[X]) := by
    have hcoeff : a x = fun k : Fin m ↦ (Sym.toMonic sIn : ℂ[X]).coeff k.1 := by
      ext k
      rw [Sym.coeff_toMonic sIn k.isLt.le]
      rfl
    rw [hcoeff]
    exact TauCeti.Polynomial.monicOfCoeff_coeff (Sym.monic_toMonic sIn) (Sym.natDegree_toMonic sIn)
  have hmonOut : TauCeti.Polynomial.monicOfCoeff (b x) = (Sym.toMonic sOut : ℂ[X]) := by
    have hcoeff : b x = fun k : Fin (d - m) ↦ (Sym.toMonic sOut : ℂ[X]).coeff k.1 := by
      ext k
      rw [Sym.coeff_toMonic sOut k.isLt.le]
      rfl
    rw [hcoeff]
    exact TauCeti.Polynomial.monicOfCoeff_coeff (Sym.monic_toMonic sOut)
      (Sym.natDegree_toMonic sOut)
  have happ_eq : (Sym.toMonic (sIn.append sOut) : ℂ[X]) =
      TauCeti.Polynomial.monicOfCoeff (c x) := by
    rw [← Sym.toMonic_coeffEquiv_symm (c x)]
    have hmlt : ((sIn.append sOut : Sym ℂ (m + (d - m))) : Multiset ℂ) =
        (((Sym.coeffEquiv ℂ d).symm (c x) : Sym ℂ d) : Multiset ℂ) :=
      Multiset.filter_add_not (· ∈ U) _
    rw [Sym.coe_toMonic, Sym.coe_toMonic, hmlt]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmonIn, hmonOut, ← Sym.toMonic_append, happ_eq]
  · rw [hmonIn, Sym.roots_toMonic]
    change mIn x = _
    simp only [mIn, Sym.coeffEquiv_symm_apply]
  · rw [hmonOut, Sym.roots_toMonic]
    change mOut x = _
    simp only [mOut, Sym.coeffEquiv_symm_apply]

/-! ### Continuity of `mobiusToInv` off `τ` -/

private theorem continuousAt_mobiusToInv {τ : ℝ} {z : OnePoint ℝ} (hz : z ≠ (τ : OnePoint ℝ)) :
    ContinuousAt (mobiusToInv τ) z := by
  have heq : mobiusToInv τ = fun w ↦
      OnePoint.invChart (Homeomorph.onePointCongr (Homeomorph.addLeft (-τ)) w) := by
    funext w
    induction w using OnePoint.rec with
    | infty => simp [OnePoint.invChart_infty]
    | coe t => simp [OnePoint.invChart_coe, sub_eq_add_neg, add_comm]
  rw [heq]
  have hmem : Homeomorph.onePointCongr (Homeomorph.addLeft (-τ)) z ∈
      (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℝ) ℝ).source := by
    rw [OnePoint.invChart_source, mem_compl_iff, mem_singleton_iff]
    intro h0
    apply hz
    apply (Homeomorph.onePointCongr (Homeomorph.addLeft (-τ))).injective
    refine h0.trans ?_
    change ((0 : ℝ) : OnePoint ℝ) = ((-τ + τ : ℝ) : OnePoint ℝ)
    simp
  exact (OnePoint.invChart.continuousAt hmem).comp
    (Homeomorph.onePointCongr (Homeomorph.addLeft (-τ))).continuous.continuousAt

private theorem injective_ofRealHom : Function.Injective Complex.ofRealHom :=
  Complex.ofReal_injective

private theorem eval_map_ofRealHom {i : ℕ} (Q : MvPolynomial (Fin i) ℝ) (r : Fin i → ℝ) :
    MvPolynomial.eval (fun j ↦ (r j : ℂ)) (Q.map Complex.ofRealHom) =
      (MvPolynomial.eval r Q : ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha => simp [ha]

/-! ### Core clopen coincidence theorem under order-invariant nonzero resultant -/

private theorem eq_of_projRootMultiplicity_const_of_orderInvariant_res {i : ℕ}
    {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ}
    (hnull₁ : ∀ r ∈ R, ¬IsNullified p₁ r) (hnull₂ : ∀ r ∈ R, ¬IsNullified p₂ r)
    (hres_ne : resLast p₁ p₂ ≠ 0) (hres_ord : OrderInvariant (resLast p₁ p₂) R)
    {θ₁ θ₂ : R → OnePoint ℝ} (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hmult₁ : ∀ r : R, projRootMultiplicity (degLast p₁) (fiberPoly p₁ r.1) (θ₁ r) = m₁)
    (hmult₂ : ∀ r : R, projRootMultiplicity (degLast p₂) (fiberPoly p₂ r.1) (θ₂ r) = m₂)
    {s : Fin i → ℝ} (hs : s ∈ R) (heq : θ₁ ⟨s, hs⟩ = θ₂ ⟨s, hs⟩) :
    ∀ r : R, θ₁ r = θ₂ r := by
  classical
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  set S : Set R := {r | θ₁ r = θ₂ r}
  have hS_closed : IsClosed S := isClosed_eq hθ₁ hθ₂
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    have hfp₁ : fiberPoly p₁ x₀.1 ≠ 0 := fun h ↦ hnull₁ x₀.1 x₀.2 (isNullified_iff.mpr h)
    have hfp₂ : fiberPoly p₂ x₀.1 ≠ 0 := fun h ↦ hnull₂ x₀.1 x₀.2 (isNullified_iff.mpr h)
    -- Pick `τ ∈ ℝ` that is neither a root of `p₁(x₀, ·)` nor a root of `p₂(x₀, ·)`.
    obtain ⟨τ, hτ_notMem⟩ := Infinite.exists_notMem_finset
      ((fiberPoly p₁ x₀.1).roots.toFinset ∪ (fiberPoly p₂ x₀.1).roots.toFinset)
    have hτ₁ : (fiberPoly p₁ x₀.1).eval τ ≠ 0 := fun h ↦
      hτ_notMem (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hfp₁).mpr h)))
    have hτ₂ : (fiberPoly p₂ x₀.1).eval τ ≠ 0 := fun h ↦
      hτ_notMem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hfp₂).mpr h)))
    -- Shifted-reversed polynomials `q₁, q₂` with `res(q₁, q₂) = ± res(p₁, p₂)`.
    let q₁ := shiftReversePoly p₁ τ
    let q₂ := shiftReversePoly p₂ τ
    let d₁ := degLast p₁
    let d₂ := degLast p₂
    let cPoly₁ : MvPolynomial (Fin i) ℝ := (toLastVarPoly p₁).eval (MvPolynomial.C τ)
    let cPoly₂ : MvPolynomial (Fin i) ℝ := (toLastVarPoly p₂).eval (MvPolynomial.C τ)
    have hcPoly₁_eval (r : Fin i → ℝ) : MvPolynomial.eval r cPoly₁ = (fiberPoly p₁ r).eval τ :=
      eval_toLastVarPoly_C p₁ r τ
    have hcPoly₂_eval (r : Fin i → ℝ) : MvPolynomial.eval r cPoly₂ = (fiberPoly p₂ r).eval τ :=
      eval_toLastVarPoly_C p₂ r τ
    have hcPoly₁_ne : cPoly₁ ≠ 0 := fun h ↦ hτ₁ (by rw [← hcPoly₁_eval, h, map_zero])
    have hcPoly₂_ne : cPoly₂ ≠ 0 := fun h ↦ hτ₂ (by rw [← hcPoly₂_eval, h, map_zero])
    have hq₁_deg : q₁.natDegree = d₁ := shiftReversePoly_natDegree hcPoly₁_ne
    have hq₂_deg : q₂.natDegree = d₂ := shiftReversePoly_natDegree hcPoly₂_ne
    have hq₁_lc : q₁.leadingCoeff = cPoly₁ := shiftReversePoly_leadingCoeff hcPoly₁_ne
    have hq₂_lc : q₂.leadingCoeff = cPoly₂ := shiftReversePoly_leadingCoeff hcPoly₂_ne
    have hq_res : q₁.resultant q₂ = (-1) ^ (d₁ * d₂) * resLast p₁ p₂ :=
      shiftReversePoly_resultant hcPoly₁_ne hcPoly₂_ne
    -- Choose a transverse direction `v : Fin i → ℝ` for `resLast p₁ p₂` at `x₀`.
    have hord_ne_top : (resLast p₁ p₂).orderAt x₀.1 ≠ ⊤ := by
      rw [ne_eq, MvPolynomial.orderAt_eq_top_iff]
      exact hres_ne
    obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
    obtain ⟨v, hv_ne, hv_deg⟩ :=
      MvPolynomial.exists_natTrailingDegree_aeval_C_add_C_mul_X_eq (resLast p₁ p₂) x₀.1 hM.symm
    -- Complexified affine slice `H (z, t) = z + t • v` and monic complex normalizations.
    let toC : (Fin i → ℝ) → (Fin i → ℂ) := fun r j ↦ (r j : ℂ)
    let z₀ : Fin i → ℂ := toC x₀.1
    let H : (Fin i → ℂ) × ℂ → Fin i → ℂ := fun p j ↦ p.1 j + (v j : ℂ) * p.2
    have hH_ana : AnalyticAt ℂ H (z₀, 0) := by
      refine AnalyticAt.pi fun j ↦ ?_
      have hf : AnalyticAt ℂ (fun p : (Fin i → ℂ) × ℂ ↦ p.1 j) (z₀, 0) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin i ↦ ℂ) j).comp
          (ContinuousLinearMap.fst ℂ (Fin i → ℂ) ℂ)).analyticAt (z₀, 0)
      exact hf.add ((analyticAt_const (𝕜 := ℂ)).mul analyticAt_snd)
    have hmv_ana (Q : MvPolynomial (Fin i) ℝ) :
        AnalyticAt ℂ (fun p : (Fin i → ℂ) × ℂ ↦
          MvPolynomial.eval (H p) (Q.map Complex.ofRealHom)) (z₀, 0) := by
      have hQ : AnalyticAt ℂ (fun z : Fin i → ℂ ↦ MvPolynomial.eval z (Q.map Complex.ofRealHom))
          (H (z₀, 0)) := by
        induction Q using MvPolynomial.induction_on with
        | C a =>
          simp only [MvPolynomial.map_C, MvPolynomial.eval_C]
          exact analyticAt_const
        | add a b ha hb =>
          simp only [map_add]
          exact ha.add hb
        | mul_X a j ha =>
          simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
          exact ha.mul ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin i ↦ ℂ) j).analyticAt _)
      exact hQ.comp hH_ana
    let c₁ : (Fin i → ℂ) × ℂ → ℂ :=
      fun p ↦ MvPolynomial.eval (H p) (cPoly₁.map Complex.ofRealHom)
    let c₂ : (Fin i → ℂ) × ℂ → ℂ :=
      fun p ↦ MvPolynomial.eval (H p) (cPoly₂.map Complex.ofRealHom)
    have hc₁0 : c₁ (z₀, 0) ≠ 0 := by
      have hev : c₁ (z₀, 0) = (((fiberPoly p₁ x₀.1).eval τ : ℝ) : ℂ) := by
        simp only [c₁, H, z₀, toC, mul_zero, add_zero]
        rw [eval_map_ofRealHom, hcPoly₁_eval]
      rw [hev]
      exact Complex.ofReal_ne_zero.mpr hτ₁
    have hc₂0 : c₂ (z₀, 0) ≠ 0 := by
      have hev : c₂ (z₀, 0) = (((fiberPoly p₂ x₀.1).eval τ : ℝ) : ℂ) := by
        simp only [c₂, H, z₀, toC, mul_zero, add_zero]
        rw [eval_map_ofRealHom, hcPoly₂_eval]
      rw [hev]
      exact Complex.ofReal_ne_zero.mpr hτ₂
    let vec₁ : (Fin i → ℂ) × ℂ → Fin d₁ → ℂ :=
      fun p k ↦ MvPolynomial.eval (H p) ((q₁.coeff k.1).map Complex.ofRealHom) / c₁ p
    let vec₂ : (Fin i → ℂ) × ℂ → Fin d₂ → ℂ :=
      fun p k ↦ MvPolynomial.eval (H p) ((q₂.coeff k.1).map Complex.ofRealHom) / c₂ p
    have hvec₁_ana : AnalyticAt ℂ vec₁ (z₀, 0) :=
      AnalyticAt.pi fun k ↦ (hmv_ana (q₁.coeff k.1)).div (hmv_ana cPoly₁) hc₁0
    have hvec₂_ana : AnalyticAt ℂ vec₂ (z₀, 0) :=
      AnalyticAt.pi fun k ↦ (hmv_ana (q₂.coeff k.1)).div (hmv_ana cPoly₂) hc₂0
    let M₁ : (Fin i → ℂ) × ℂ → ℂ[X] := fun p ↦ TauCeti.Polynomial.monicOfCoeff (vec₁ p)
    let M₂ : (Fin i → ℂ) × ℂ → ℂ[X] := fun p ↦ TauCeti.Polynomial.monicOfCoeff (vec₂ p)
    -- Express `q_k` specialized at `H p` as `C (c_k p) * M_k p` whenever `c_k p ≠ 0`.
    have hq₁_eq_mul (p : (Fin i → ℂ) × ℂ) (hc : c₁ p ≠ 0) :
        q₁.map ((MvPolynomial.eval (H p)).comp (MvPolynomial.map Complex.ofRealHom)) =
          Polynomial.C (c₁ p) * M₁ p := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k < d₁
      · have hck : (M₁ p).coeff k = vec₁ p ⟨k, hk⟩ :=
          TauCeti.Polynomial.coeff_monicOfCoeff (vec₁ p) ⟨k, hk⟩
        rw [hck]
        simp only [vec₁, RingHom.comp_apply]
        exact (mul_div_cancel₀ _ hc).symm
      · by_cases hkeq : k = d₁
        · subst hkeq
          have hck : (M₁ p).coeff d₁ = 1 :=
            TauCeti.Polynomial.coeff_monicOfCoeff_self (vec₁ p)
          rw [hck, mul_one]
          have hlc : q₁.coeff d₁ = cPoly₁ := by rw [← hq₁_deg, Polynomial.coeff_natDegree, hq₁_lc]
          simp only [RingHom.comp_apply, hlc, c₁]
        · have hgt : d₁ < k := Nat.lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkeq)
          have hck : (M₁ p).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rwa [TauCeti.Polynomial.natDegree_monicOfCoeff])
          have hq0 : q₁.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (hq₁_deg ▸ hgt)
          simp [hck, hq0]
    have hq₂_eq_mul (p : (Fin i → ℂ) × ℂ) (hc : c₂ p ≠ 0) :
        q₂.map ((MvPolynomial.eval (H p)).comp (MvPolynomial.map Complex.ofRealHom)) =
          Polynomial.C (c₂ p) * M₂ p := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k < d₂
      · have hck : (M₂ p).coeff k = vec₂ p ⟨k, hk⟩ :=
          TauCeti.Polynomial.coeff_monicOfCoeff (vec₂ p) ⟨k, hk⟩
        rw [hck]
        simp only [vec₂, RingHom.comp_apply]
        exact (mul_div_cancel₀ _ hc).symm
      · by_cases hkeq : k = d₂
        · subst hkeq
          have hck : (M₂ p).coeff d₂ = 1 :=
            TauCeti.Polynomial.coeff_monicOfCoeff_self (vec₂ p)
          rw [hck, mul_one]
          have hlc : q₂.coeff d₂ = cPoly₂ := by rw [← hq₂_deg, Polynomial.coeff_natDegree, hq₂_lc]
          simp only [RingHom.comp_apply, hlc, c₂]
        · have hgt : d₂ < k := Nat.lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkeq)
          have hck : (M₂ p).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rwa [TauCeti.Polynomial.natDegree_monicOfCoeff])
          have hq0 : q₂.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (hq₂_deg ▸ hgt)
          simp [hck, hq0]
    -- Isolate the common shifted-reversed root `β₀` in a small complex disk `ball β₀ δ`.
    have hθ₁_ne_tau : θ₁ x₀ ≠ (τ : OnePoint ℝ) := by
      intro hEq
      have hpos : 0 < projRootMultiplicity (degLast p₁) (fiberPoly p₁ x₀.1) (τ : OnePoint ℝ) := by
        rw [← hEq, hmult₁ x₀]; exact hm₁
      have hroot := ((projRootMultiplicity_pos_iff (natDegree_fiberPoly_le p₁ x₀.1) _).mp hpos).2
      rw [isProjRoot_coe_iff (natDegree_fiberPoly_le p₁ x₀.1)] at hroot
      exact hτ₁ hroot
    let w₀ : ℝ := mobiusToInv τ (θ₁ x₀)
    let β₀ : ℂ := (w₀ : ℂ)
    -- Every other complex root of `M₁ (z₀, 0)` or `M₂ (z₀, 0)` has positive distance from `β₀`.
    let others : Finset ℂ :=
      ((M₁ (z₀, 0)).roots.toFinset ∪ (M₂ (z₀, 0)).roots.toFinset).erase β₀
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ others, δ < dist w β₀ := by
      by_cases hemp : others.Nonempty
      · let minD : ℝ := others.inf' hemp (fun w ↦ dist w β₀)
        have hminD_pos : 0 < minD := by
          rw [Finset.lt_inf'_iff]
          intro w hw
          exact dist_pos.mpr (Finset.ne_of_mem_erase hw)
        refine ⟨minD / 2, half_pos hminD_pos, fun w hw ↦ ?_⟩
        have hle : minD ≤ dist w β₀ := Finset.inf'_le _ hw
        linarith
      · refine ⟨1, zero_lt_one, fun w hw ↦ absurd ⟨w, hw⟩ hemp⟩
    let U : Set ℂ := Metric.ball β₀ δ
    have hfront₁ : ∀ z ∈ (M₁ (z₀, 0)).roots, z ∉ frontier U := by
      intro z hz hfr
      have hdist : dist z β₀ = δ := by
        have hsub : frontier U ⊆ Metric.sphere β₀ δ := frontier_ball_subset_sphere
        exact mem_sphere.mp (hsub hfr)
      by_cases hzb : z = β₀
      · rw [hzb, dist_self] at hdist
        linarith
      · have hw : z ∈ others :=
          Finset.mem_erase.mpr ⟨hzb, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hz)⟩
        linarith [hδ_lt z hw]
    have hfront₂ : ∀ z ∈ (M₂ (z₀, 0)).roots, z ∉ frontier U := by
      intro z hz hfr
      have hdist : dist z β₀ = δ := by
        have hsub : frontier U ⊆ Metric.sphere β₀ δ := frontier_ball_subset_sphere
        exact mem_sphere.mp (hsub hfr)
      by_cases hzb : z = β₀
      · rw [hzb, dist_self] at hdist
        linarith
      · have hw : z ∈ others :=
          Finset.mem_erase.mpr ⟨hzb, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz)⟩
        linarith [hδ_lt z hw]
    -- Compute the multiplicities of `β₀` in `M₁ (z₀, 0)` and `M₂ (z₀, 0)` and match `m₁, m₂`.
    have hrootMult_real₁ (r : R) (hr : (fiberPoly p₁ r.1).eval τ ≠ 0) (w : ℝ) :
        (M₁ (toC r.1, 0)).rootMultiplicity (w : ℂ) =
          projRootMultiplicity d₁ (fiberPoly p₁ r.1) (mobiusFromInv τ w) := by
      have hc_ne : c₁ (toC r.1, 0) ≠ 0 := by
        have hev : c₁ (toC r.1, 0) = (((fiberPoly p₁ r.1).eval τ : ℝ) : ℂ) := by
          simp only [c₁, H, toC, mul_zero, add_zero]
          rw [eval_map_ofRealHom, hcPoly₁_eval]
        rw [hev]; exact Complex.ofReal_ne_zero.mpr hr
      have hmap_eq : (q₁.map (MvPolynomial.eval r.1)).map Complex.ofRealHom =
          Polynomial.C (c₁ (toC r.1, 0)) * M₁ (toC r.1, 0) := by
        rw [← hq₁_eq_mul (toC r.1, 0) hc_ne, Polynomial.map_map]
        congr 1
        ext a
        · simp [H, toC]
        · simp [H, toC]
      have hC_ne : Polynomial.C (c₁ (toC r.1, 0)) ≠ 0 := Polynomial.C_ne_zero.mpr hc_ne
      have hM_ne : M₁ (toC r.1, 0) ≠ 0 := (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero
      have hrm : (Polynomial.C (c₁ (toC r.1, 0)) * M₁ (toC r.1, 0)).rootMultiplicity (w : ℂ) =
          (M₁ (toC r.1, 0)).rootMultiplicity (w : ℂ) := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hC_ne hM_ne),
          Polynomial.rootMultiplicity_C, zero_add]
      have hmap_rm : (q₁.map (MvPolynomial.eval r.1)).rootMultiplicity w =
          ((q₁.map (MvPolynomial.eval r.1)).map Complex.ofRealHom).rootMultiplicity
            (Complex.ofRealHom w) :=
        Polynomial.eq_rootMultiplicity_map injective_ofRealHom w
      rw [← hrm, ← hmap_eq, show (w : ℂ) = Complex.ofRealHom w from rfl, ← hmap_rm,
        rootMultiplicity_shiftReversePoly_eq hr w]
    have hrootMult_real₂ (r : R) (hr : (fiberPoly p₂ r.1).eval τ ≠ 0) (w : ℝ) :
        (M₂ (toC r.1, 0)).rootMultiplicity (w : ℂ) =
          projRootMultiplicity d₂ (fiberPoly p₂ r.1) (mobiusFromInv τ w) := by
      have hc_ne : c₂ (toC r.1, 0) ≠ 0 := by
        have hev : c₂ (toC r.1, 0) = (((fiberPoly p₂ r.1).eval τ : ℝ) : ℂ) := by
          simp only [c₂, H, toC, mul_zero, add_zero]
          rw [eval_map_ofRealHom, hcPoly₂_eval]
        rw [hev]; exact Complex.ofReal_ne_zero.mpr hr
      have hmap_eq : (q₂.map (MvPolynomial.eval r.1)).map Complex.ofRealHom =
          Polynomial.C (c₂ (toC r.1, 0)) * M₂ (toC r.1, 0) := by
        rw [← hq₂_eq_mul (toC r.1, 0) hc_ne, Polynomial.map_map]
        congr 1
        ext a
        · simp [H, toC]
        · simp [H, toC]
      have hC_ne : Polynomial.C (c₂ (toC r.1, 0)) ≠ 0 := Polynomial.C_ne_zero.mpr hc_ne
      have hM_ne : M₂ (toC r.1, 0) ≠ 0 := (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero
      have hrm : (Polynomial.C (c₂ (toC r.1, 0)) * M₂ (toC r.1, 0)).rootMultiplicity (w : ℂ) =
          (M₂ (toC r.1, 0)).rootMultiplicity (w : ℂ) := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hC_ne hM_ne),
          Polynomial.rootMultiplicity_C, zero_add]
      have hmap_rm : (q₂.map (MvPolynomial.eval r.1)).rootMultiplicity w =
          ((q₂.map (MvPolynomial.eval r.1)).map Complex.ofRealHom).rootMultiplicity
            (Complex.ofRealHom w) :=
        Polynomial.eq_rootMultiplicity_map injective_ofRealHom w
      rw [← hrm, ← hmap_eq, show (w : ℂ) = Complex.ofRealHom w from rfl, ← hmap_rm,
        rootMultiplicity_shiftReversePoly_eq hr w]
    have hfilter₁_x₀ : (M₁ (z₀, 0)).roots.filter (· ∈ U) = Multiset.replicate m₁ β₀ := by
      ext z
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hzb : z = β₀
      · subst hzb
        have hmemU : β₀ ∈ U := Metric.mem_ball_self hδ_pos
        simp only [hmemU, ↓reduceIte, Polynomial.count_roots]
        rw [hrootMult_real₁ x₀ hτ₁ w₀, mobiusFromInv_mobiusToInv hθ₁_ne_tau, hmult₁ x₀]
      · simp only [eq_comm (a := β₀), hzb, ↓reduceIte]
        split_ifs with hmemU
        · by_contra hcnt
          have hmem : z ∈ (M₁ (z₀, 0)).roots := Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
          have hw : z ∈ others :=
            Finset.mem_erase.mpr ⟨hzb, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hmem)⟩
          have h1 : dist z β₀ < δ := Metric.mem_ball.mp hmemU
          linarith [hδ_lt z hw]
        · rfl
    have hfilter₂_x₀ : (M₂ (z₀, 0)).roots.filter (· ∈ U) = Multiset.replicate m₂ β₀ := by
      ext z
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hzb : z = β₀
      · subst hzb
        have hmemU : β₀ ∈ U := Metric.mem_ball_self hδ_pos
        simp only [hmemU, ↓reduceIte, Polynomial.count_roots]
        have hθ₂_eq : θ₂ x₀ = θ₁ x₀ := hx₀.symm
        rw [hrootMult_real₂ x₀ hτ₂ w₀, mobiusFromInv_mobiusToInv hθ₁_ne_tau, ← hθ₂_eq, hmult₂ x₀]
      · simp only [eq_comm (a := β₀), hzb, ↓reduceIte]
        split_ifs with hmemU
        · by_contra hcnt
          have hmem : z ∈ (M₂ (z₀, 0)).roots := Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
          have hw : z ∈ others :=
            Finset.mem_erase.mpr ⟨hzb, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hmem)⟩
          have h1 : dist z β₀ < δ := Metric.mem_ball.mp hmemU
          linarith [hδ_lt z hw]
        · rfl
    have hcard₁_x₀ : ((M₁ (z₀, 0)).roots.filter (· ∈ U)).card = m₁ := by
      rw [hfilter₁_x₀, Multiset.card_replicate]
    have hcard₂_x₀ : ((M₂ (z₀, 0)).roots.filter (· ∈ U)).card = m₂ := by
      rw [hfilter₂_x₀, Multiset.card_replicate]
    -- Apply analytic cluster factorization to `M₁` and `M₂` around `(z₀, 0)`.
    obtain ⟨a₁, b₁, ha₁_ana, hb₁_ana, hfac₁⟩ :=
      exists_analytic_monic_factor_of_disjoint_frontier hvec₁_ana hfront₁
    obtain ⟨a₂, b₂, ha₂_ana, hb₂_ana, hfac₂⟩ :=
      exists_analytic_monic_factor_of_disjoint_frontier hvec₂_ana hfront₂
    let f₁ : (Fin i → ℂ) × ℂ → ℂ[X] := fun p ↦ TauCeti.Polynomial.monicOfCoeff (a₁ p)
    let g₁ : (Fin i → ℂ) × ℂ → ℂ[X] := fun p ↦ TauCeti.Polynomial.monicOfCoeff (b₁ p)
    let f₂ : (Fin i → ℂ) × ℂ → ℂ[X] := fun p ↦ TauCeti.Polynomial.monicOfCoeff (a₂ p)
    let g₂ : (Fin i → ℂ) × ℂ → ℂ[X] := fun p ↦ TauCeti.Polynomial.monicOfCoeff (b₂ p)
    let R_ff : (Fin i → ℂ) × ℂ → ℂ := fun p ↦ (f₁ p).resultant (f₂ p)
    let R_fg : (Fin i → ℂ) × ℂ → ℂ := fun p ↦ (f₁ p).resultant (g₂ p)
    let R_gf : (Fin i → ℂ) × ℂ → ℂ := fun p ↦ (g₁ p).resultant (f₂ p)
    let R_gg : (Fin i → ℂ) × ℂ → ℂ := fun p ↦ (g₁ p).resultant (g₂ p)
    let U_c : (Fin i → ℂ) × ℂ → ℂ := fun p ↦ (-1) ^ (d₁ * d₂) * c₁ p ^ d₂ * c₂ p ^ d₁
    let G_all : (Fin i → ℂ) × ℂ → ℂ :=
      fun p ↦ MvPolynomial.eval (H p) ((resLast p₁ p₂).map Complex.ofRealHom)
    have hRff_ana : AnalyticAt ℂ R_ff (z₀, 0) :=
      analyticAt_resultant_monicOfCoeff ha₁_ana ha₂_ana
    have hRfg_ana : AnalyticAt ℂ R_fg (z₀, 0) :=
      analyticAt_resultant_monicOfCoeff ha₁_ana hb₂_ana
    have hRgf_ana : AnalyticAt ℂ R_gf (z₀, 0) :=
      analyticAt_resultant_monicOfCoeff hb₁_ana ha₂_ana
    have hRgg_ana : AnalyticAt ℂ R_gg (z₀, 0) :=
      analyticAt_resultant_monicOfCoeff hb₁_ana hb₂_ana
    have hUc_ana : AnalyticAt ℂ U_c (z₀, 0) :=
      ((analyticAt_const (𝕜 := ℂ)).mul ((hmv_ana cPoly₁).pow d₂)).mul ((hmv_ana cPoly₂).pow d₁)
    -- Product formula `G_all p = U_c p * R_ff p * R_fg p * R_gf p * R_gg p` near `(z₀, 0)`.
    have hG_eq : ∀ᶠ p in 𝓝 (z₀, 0),
        G_all p = U_c p * R_ff p * R_fg p * R_gf p * R_gg p := by
      filter_upwards [(hmv_ana cPoly₁).continuousAt.eventually_ne hc₁0,
        (hmv_ana cPoly₂).continuousAt.eventually_ne hc₂0, hfac₁, hfac₂] with p hc1 hc2 hf1 hf2
      let φ : MvPolynomial (Fin i) ℝ →+* ℂ :=
        (MvPolynomial.eval (H p)).comp (MvPolynomial.map Complex.ofRealHom)
      have hres_map : φ (q₁.resultant q₂) =
          (q₁.map φ).resultant (q₂.map φ) d₁ d₂ := by
        change φ (q₁.resultant q₂ q₁.natDegree q₂.natDegree) = _
        rw [hq₁_deg, hq₂_deg, Polynomial.resultant_map_map]
      have hres_lhs : φ (q₁.resultant q₂) = (-1) ^ (d₁ * d₂) * G_all p := by
        rw [hq_res, map_mul, map_pow, map_neg, map_one]
        rfl
      have hres_rhs : (q₁.map φ).resultant (q₂.map φ) d₁ d₂ =
          c₁ p ^ d₂ * c₂ p ^ d₁ * (M₁ p).resultant (M₂ p) := by
        rw [hq₁_eq_mul p hc1, hq₂_eq_mul p hc2, Polynomial.resultant_C_mul_left,
          Polynomial.resultant_C_mul_right]
        have hm1 : (M₁ p).natDegree = d₁ := TauCeti.Polynomial.natDegree_monicOfCoeff _
        have hm2 : (M₂ p).natDegree = d₂ := TauCeti.Polynomial.natDegree_monicOfCoeff _
        change c₁ p ^ d₂ * (c₂ p ^ d₁ * (M₁ p).resultant (M₂ p) d₁ d₂) = _
        rw [← hm1, ← hm2, mul_assoc]
      have hM_mul : (M₁ p).resultant (M₂ p) = R_ff p * R_fg p * R_gf p * R_gg p := by
        have hmon_f₁ : (f₁ p).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
        have hmon_g₁ : (g₁ p).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
        have hmon_f₂ : (f₂ p).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
        have hmon_g₂ : (g₂ p).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
        dsimp only [M₁, M₂]
        rw [hf1.1, hf2.1]
        have hd_fg1 : (f₁ p * g₁ p).natDegree = (f₁ p).natDegree + (g₁ p).natDegree :=
          hmon_f₁.natDegree_mul hmon_g₁
        have hd_fg2 : (f₂ p * g₂ p).natDegree = (f₂ p).natDegree + (g₂ p).natDegree :=
          hmon_f₂.natDegree_mul hmon_g₂
        change (f₁ p * g₁ p).resultant (f₂ p * g₂ p) (f₁ p * g₁ p).natDegree
          (f₂ p * g₂ p).natDegree = _
        rw [hd_fg1, hd_fg2, Polynomial.resultant_mul_left _ _ _ _ hd_fg2.le,
          Polynomial.resultant_mul_right _ _ _ _ le_rfl,
          Polynomial.resultant_mul_right _ _ _ _ le_rfl]
        change (R_ff p * R_fg p) * (R_gf p * R_gg p) = _
        ring
      have hsign_sq : ((-1 : ℂ) ^ (d₁ * d₂)) * ((-1 : ℂ) ^ (d₁ * d₂)) = 1 := by
        rw [← mul_pow]; norm_num
      have hcomb : (-1) ^ (d₁ * d₂) * G_all p =
          c₁ p ^ d₂ * c₂ p ^ d₁ * (R_ff p * R_fg p * R_gf p * R_gg p) := by
        rw [← hres_lhs, hres_map, hres_rhs, hM_mul]
      calc G_all p
          = ((-1 : ℂ) ^ (d₁ * d₂)) * ((-1 : ℂ) ^ (d₁ * d₂) * G_all p) := by
            rw [← mul_assoc, hsign_sq, one_mul]
        _ = ((-1 : ℂ) ^ (d₁ * d₂)) *
            (c₁ p ^ d₂ * c₂ p ^ d₁ * (R_ff p * R_fg p * R_gf p * R_gg p)) := by rw [hcomb]
        _ = U_c p * R_ff p * R_fg p * R_gf p * R_gg p := by
            dsimp only [U_c]; ring
    -- Nonvanishing of `U_c`, `R_fg`, `R_gf` and vanishing of `R_ff` at `(z₀, 0)`.
    have hUc0 : U_c (z₀, 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc₁0))
        (pow_ne_zero _ hc₂0)
    have hfac₁_0 := hfac₁.self_of_nhds
    have hfac₂_0 := hfac₂.self_of_nhds
    have hRfg0 : R_fg (z₀, 0) ≠ 0 := by
      dsimp only [R_fg]
      rw [Polynomial.resultant_eq_prod_roots_sub _ _
        (TauCeti.Polynomial.monic_monicOfCoeff _) (TauCeti.Polynomial.monic_monicOfCoeff _)
        (IsAlgClosed.splits _) (IsAlgClosed.splits _)]
      rw [hfac₁_0.2.1, hfac₂_0.2.2]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      simp only [Multiset.mem_map, Multiset.mem_product, Multiset.mem_filter, Prod.exists] at h0
      obtain ⟨u, w, ⟨⟨_, huU⟩, ⟨_, hwU⟩⟩, hsub⟩ := h0
      exact hwU (sub_eq_zero.mp hsub ▸ huU)
    have hRgf0 : R_gf (z₀, 0) ≠ 0 := by
      dsimp only [R_gf]
      rw [Polynomial.resultant_eq_prod_roots_sub _ _
        (TauCeti.Polynomial.monic_monicOfCoeff _) (TauCeti.Polynomial.monic_monicOfCoeff _)
        (IsAlgClosed.splits _) (IsAlgClosed.splits _)]
      rw [hfac₁_0.2.2, hfac₂_0.2.1]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      simp only [Multiset.mem_map, Multiset.mem_product, Multiset.mem_filter, Prod.exists] at h0
      obtain ⟨u, w, ⟨⟨_, huU⟩, ⟨_, hwU⟩⟩, hsub⟩ := h0
      exact huU (sub_eq_zero.mp hsub ▸ hwU)
    have hRff0 : R_ff (z₀, 0) = 0 := by
      dsimp only [R_ff]
      rw [Polynomial.resultant_eq_prod_roots_sub _ _
        (TauCeti.Polynomial.monic_monicOfCoeff _) (TauCeti.Polynomial.monic_monicOfCoeff _)
        (IsAlgClosed.splits _) (IsAlgClosed.splits _)]
      rw [hfac₁_0.2.1, hfac₂_0.2.1, hfilter₁_x₀, hfilter₂_x₀]
      rw [Multiset.prod_eq_zero_iff]
      simp only [Multiset.mem_map, Multiset.mem_product, Multiset.mem_replicate, Prod.exists]
      exact ⟨β₀, β₀, ⟨⟨hm₁.ne', rfl⟩, ⟨hm₂.ne', rfl⟩⟩, sub_self β₀⟩
    -- Compute the 1-variable slice order of `G_all (z, ·)` at `0` for `z = toC r` (`r ∈ R`).
    have hslice_eval (r : Fin i → ℝ) (t : ℂ) :
        G_all (toC r, t) =
          ((MvPolynomial.aeval (fun j ↦ Polynomial.C (r j) + Polynomial.C (v j) * Polynomial.X)
            (resLast p₁ p₂)).map Complex.ofRealHom).eval t := by
      dsimp only [G_all, H, toC]
      induction (resLast p₁ p₂) using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a j ha => simp [ha]
    have hG_ord_x₀ : analyticOrderAt (fun t : ℂ ↦ G_all (z₀, t)) 0 = (M : ℕ∞) := by
      have heq_f : (fun t : ℂ ↦ G_all (z₀, t)) =
          fun t ↦ ((MvPolynomial.aeval (fun j ↦ Polynomial.C (x₀.1 j) +
            Polynomial.C (v j) * Polynomial.X) (resLast p₁ p₂)).map Complex.ofRealHom).eval t :=
        funext (hslice_eval x₀.1)
      rw [heq_f]
      set g₀ := MvPolynomial.aeval
        (fun j ↦ Polynomial.C (x₀.1 j) + Polynomial.C (v j) * Polynomial.X) (resLast p₁ p₂)
      have hg₀_C : g₀.map Complex.ofRealHom ≠ 0 := by
        intro h
        exact hv_ne ((Polynomial.map_injective Complex.ofRealHom injective_ofRealHom)
          (by simpa using h))
      rw [Polynomial.analyticOrderAt_eval hg₀_C 0]
      have hrm : (g₀.map Complex.ofRealHom).rootMultiplicity 0 = g₀.rootMultiplicity 0 := by
        simpa using (Polynomial.eq_rootMultiplicity_map injective_ofRealHom (p := g₀) 0).symm
      rw [hrm, Polynomial.rootMultiplicity_eq_natTrailingDegree]
      simp only [map_zero, add_zero, Polynomial.comp_X, hv_deg]
    have hG_ord_ge (r : R) :
        (M : ℕ∞) ≤ analyticOrderAt (fun t : ℂ ↦ G_all (toC r.1, t)) 0 := by
      have heq_f : (fun t : ℂ ↦ G_all (toC r.1, t)) =
          fun t ↦ ((MvPolynomial.aeval (fun j ↦ Polynomial.C (r.1 j) +
            Polynomial.C (v j) * Polynomial.X) (resLast p₁ p₂)).map Complex.ofRealHom).eval t :=
        funext (hslice_eval r.1)
      rw [heq_f]
      set gr := MvPolynomial.aeval
        (fun j ↦ Polynomial.C (r.1 j) + Polynomial.C (v j) * Polynomial.X) (resLast p₁ p₂)
      by_cases hgr : gr = 0
      · simp [hgr]
      · have hgr_C : gr.map Complex.ofRealHom ≠ 0 := fun h ↦
          hgr ((Polynomial.map_injective Complex.ofRealHom injective_ofRealHom)
            (by simpa using h))
        rw [Polynomial.analyticOrderAt_eval hgr_C 0]
        have hrm : (gr.map Complex.ofRealHom).rootMultiplicity 0 = gr.rootMultiplicity 0 := by
          simpa using (Polynomial.eq_rootMultiplicity_map injective_ofRealHom (p := gr) 0).symm
        rw [hrm, Polynomial.rootMultiplicity_eq_natTrailingDegree]
        simp only [map_zero, add_zero, Polynomial.comp_X]
        have hle := MvPolynomial.orderAt_le_trailingDegree_aeval_C_add_C_mul_X
          (resLast p₁ p₂) r.1 v
        rw [(orderInvariant_iff.mp hres_ord) r.1 r.2 x₀.1 x₀.2, ← hM,
          Polynomial.trailingDegree_eq_natTrailingDegree hgr] at hle
        exact hle
    -- Decompose `(M : ℕ∞) = m_ff + m_gg` at `z₀` with `1 ≤ m_ff`.
    have hslice_ana {F : (Fin i → ℂ) × ℂ → ℂ} {z : Fin i → ℂ} (hF : AnalyticAt ℂ F (z, 0)) :
        AnalyticAt ℂ (fun t : ℂ ↦ F (z, t)) 0 :=
      hF.comp ((analyticAt_const (𝕜 := ℂ)).prod analyticAt_id)
    have hord_sum_x₀ :
        (M : ℕ∞) = analyticOrderAt (fun t ↦ R_ff (z₀, t)) 0 +
          analyticOrderAt (fun t ↦ R_gg (z₀, t)) 0 := by
      have hev_t : (fun t ↦ G_all (z₀, t)) =ᶠ[𝓝 (0 : ℂ)]
          fun t ↦ U_c (z₀, t) * R_ff (z₀, t) * R_fg (z₀, t) * R_gf (z₀, t) * R_gg (z₀, t) :=
        (continuousAt_const.prodMk continuousAt_id).eventually hG_eq
      rw [← hG_ord_x₀, analyticOrderAt_congr hev_t]
      have h1 := hslice_ana hUc_ana
      have h2 := hslice_ana hRff_ana
      have h3 := hslice_ana hRfg_ana
      have h4 := hslice_ana hRgf_ana
      have h5 := hslice_ana hRgg_ana
      change analyticOrderAt (((((fun t ↦ U_c (z₀, t)) * fun t ↦ R_ff (z₀, t)) *
        fun t ↦ R_fg (z₀, t)) * fun t ↦ R_gf (z₀, t)) * fun t ↦ R_gg (z₀, t)) 0 = _
      rw [analyticOrderAt_mul (((h1.mul h2).mul h3).mul h4) h5,
        analyticOrderAt_mul ((h1.mul h2).mul h3) h4,
        analyticOrderAt_mul (h1.mul h2) h3,
        analyticOrderAt_mul h1 h2,
        h1.analyticOrderAt_eq_zero.mpr hUc0,
        h3.analyticOrderAt_eq_zero.mpr hRfg0,
        h4.analyticOrderAt_eq_zero.mpr hRgf0]
      simp
    have hRff_ne_top : analyticOrderAt (fun t ↦ R_ff (z₀, t)) 0 ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hord_sum_x₀
      exact ENat.natCast_ne_top M hord_sum_x₀
    have hRgg_ne_top : analyticOrderAt (fun t ↦ R_gg (z₀, t)) 0 ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hord_sum_x₀
      exact ENat.natCast_ne_top M hord_sum_x₀
    obtain ⟨m_ff, hm_ff⟩ := ENat.ne_top_iff_exists.mp hRff_ne_top
    obtain ⟨m_gg, hm_gg⟩ := ENat.ne_top_iff_exists.mp hRgg_ne_top
    have hm_sum : m_ff + m_gg = M := by
      rw [← hm_ff, ← hm_gg] at hord_sum_x₀
      exact Nat.cast_injective hord_sum_x₀.symm
    have hm_ff_pos : 0 < m_ff := by
      by_contra h0
      have hzero : m_ff = 0 := by omega
      rw [hzero, Nat.cast_zero] at hm_ff
      exact ((hslice_ana hRff_ana).analyticOrderAt_eq_zero.mp hm_ff.symm) hRff0
    -- Apply upper semicontinuity of `analyticOrderAt (t ↦ R_gg (z, t)) 0` near `z₀`.
    have hRgg_le := TauCeti.eventually_analyticOrderAt_curry_right_le hRgg_ana hm_gg.symm
    -- Collect all open conditions on `r : R` near `x₀`.
    have htoC_cont : Continuous (fun r : R ↦ toC r.1) :=
      continuous_pi fun j ↦ Complex.continuous_ofReal.comp
        ((continuous_apply j).comp continuous_subtype_val)
    have hpair_cont : Continuous (fun r : R ↦ (toC r.1, (0 : ℂ))) :=
      htoC_cont.prodMk continuous_const
    have hG_ev_z : ∀ᶠ z in 𝓝 z₀, ∀ᶠ t in 𝓝 (0 : ℂ),
        G_all (z, t) = U_c (z, t) * R_ff (z, t) * R_fg (z, t) * R_gf (z, t) * R_gg (z, t) := by
      have h := hG_eq
      rw [nhds_prod_eq] at h
      exact h.curry
    have hev_r : ∀ᶠ r : R in 𝓝 x₀,
        (fiberPoly p₁ r.1).eval τ ≠ 0 ∧
        (fiberPoly p₂ r.1).eval τ ≠ 0 ∧
        θ₁ r ≠ (τ : OnePoint ℝ) ∧
        θ₂ r ≠ (τ : OnePoint ℝ) ∧
        (mobiusToInv τ (θ₁ r) : ℂ) ∈ U ∧
        (mobiusToInv τ (θ₂ r) : ℂ) ∈ U ∧
        (f₁ (toC r.1, 0)).roots = (M₁ (toC r.1, 0)).roots.filter (· ∈ U) ∧
        (f₂ (toC r.1, 0)).roots = (M₂ (toC r.1, 0)).roots.filter (· ∈ U) ∧
        U_c (toC r.1, 0) ≠ 0 ∧
        R_fg (toC r.1, 0) ≠ 0 ∧
        R_gf (toC r.1, 0) ≠ 0 ∧
        AnalyticAt ℂ U_c (toC r.1, 0) ∧
        AnalyticAt ℂ R_ff (toC r.1, 0) ∧
        AnalyticAt ℂ R_fg (toC r.1, 0) ∧
        AnalyticAt ℂ R_gf (toC r.1, 0) ∧
        AnalyticAt ℂ R_gg (toC r.1, 0) ∧
        analyticOrderAt (fun t ↦ R_gg (toC r.1, t)) 0 ≤ (m_gg : ℕ∞) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ),
          G_all (toC r.1, t) = U_c (toC r.1, t) * R_ff (toC r.1, t) *
            R_fg (toC r.1, t) * R_gf (toC r.1, t) * R_gg (toC r.1, t) := by
      have hτ₁_ev : ∀ᶠ r : R in 𝓝 x₀, (fiberPoly p₁ r.1).eval τ ≠ 0 := by
        have hcont : Continuous (fun r : R ↦ MvPolynomial.eval r.1 cPoly₁) :=
          (MvPolynomial.continuous_eval cPoly₁).comp continuous_subtype_val
        have h0 : MvPolynomial.eval x₀.1 cPoly₁ ≠ 0 := by rwa [hcPoly₁_eval]
        filter_upwards [hcont.continuousAt.eventually_ne h0] with r hr
        rwa [← hcPoly₁_eval]
      have hτ₂_ev : ∀ᶠ r : R in 𝓝 x₀, (fiberPoly p₂ r.1).eval τ ≠ 0 := by
        have hcont : Continuous (fun r : R ↦ MvPolynomial.eval r.1 cPoly₂) :=
          (MvPolynomial.continuous_eval cPoly₂).comp continuous_subtype_val
        have h0 : MvPolynomial.eval x₀.1 cPoly₂ ≠ 0 := by rwa [hcPoly₂_eval]
        filter_upwards [hcont.continuousAt.eventually_ne h0] with r hr
        rwa [← hcPoly₂_eval]
      have hθ₁_ev : ∀ᶠ r : R in 𝓝 x₀, θ₁ r ≠ (τ : OnePoint ℝ) :=
        hθ₁.continuousAt.eventually_ne hθ₁_ne_tau
      have hθ₂_ev : ∀ᶠ r : R in 𝓝 x₀, θ₂ r ≠ (τ : OnePoint ℝ) :=
        hθ₂.continuousAt.eventually_ne (hx₀.symm ▸ hθ₁_ne_tau)
      have hβ₁_ev : ∀ᶠ r : R in 𝓝 x₀, (mobiusToInv τ (θ₁ r) : ℂ) ∈ U := by
        have hc : ContinuousAt (fun r : R ↦ (mobiusToInv τ (θ₁ r) : ℂ)) x₀ :=
          Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_mobiusToInv hθ₁_ne_tau).comp hθ₁.continuousAt)
        exact hc.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
      have hβ₂_ev : ∀ᶠ r : R in 𝓝 x₀, (mobiusToInv τ (θ₂ r) : ℂ) ∈ U := by
        have hc : ContinuousAt (fun r : R ↦ (mobiusToInv τ (θ₂ r) : ℂ)) x₀ :=
          Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_mobiusToInv (hx₀.symm ▸ hθ₁_ne_tau)).comp hθ₂.continuousAt)
        have hmem : (mobiusToInv τ (θ₂ x₀) : ℂ) ∈ U := by
          rw [hx₀.symm]; exact Metric.mem_ball_self hδ_pos
        exact hc.eventually (Metric.isOpen_ball.mem_nhds hmem)
      filter_upwards [hτ₁_ev, hτ₂_ev, hθ₁_ev, hθ₂_ev, hβ₁_ev, hβ₂_ev,
        hpair_cont.continuousAt.eventually hfac₁,
        hpair_cont.continuousAt.eventually hfac₂,
        hpair_cont.continuousAt.eventually (hUc_ana.continuousAt.eventually_ne hUc0),
        hpair_cont.continuousAt.eventually (hRfg_ana.continuousAt.eventually_ne hRfg0),
        hpair_cont.continuousAt.eventually (hRgf_ana.continuousAt.eventually_ne hRgf0),
        hpair_cont.continuousAt.eventually hUc_ana.eventually_analyticAt,
        hpair_cont.continuousAt.eventually hRff_ana.eventually_analyticAt,
        hpair_cont.continuousAt.eventually hRfg_ana.eventually_analyticAt,
        hpair_cont.continuousAt.eventually hRgf_ana.eventually_analyticAt,
        hpair_cont.continuousAt.eventually hRgg_ana.eventually_analyticAt,
        htoC_cont.continuousAt.eventually hRgg_le,
        htoC_cont.continuousAt.eventually hG_ev_z] with
        r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
      exact ⟨h1, h2, h3, h4, h5, h6, h7.2.1, h8.2.1, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18⟩
    filter_upwards [hev_r] with r
      ⟨hrτ₁, hrτ₂, hrθ₁, hrθ₂, hβ₁U, hβ₂U, hf₁_roots, hf₂_roots, hUc_r, hRfg_r, hRgf_r,
        hUc_ar, hRff_ar, hRfg_ar, hRgf_ar, hRgg_ar, hRgg_ord, hG_ev_t⟩
    -- Show `R_ff (toC r.1, 0) = 0` by comparing slice orders at `0`.
    have hRff_zero : R_ff (toC r.1, 0) = 0 := by
      by_contra hRff_ne
      have h1 := hslice_ana hUc_ar
      have h2 := hslice_ana hRff_ar
      have h3 := hslice_ana hRfg_ar
      have h4 := hslice_ana hRgf_ar
      have h5 := hslice_ana hRgg_ar
      have hG_r : analyticOrderAt (fun t ↦ G_all (toC r.1, t)) 0 =
          analyticOrderAt (fun t ↦ R_gg (toC r.1, t)) 0 := by
        rw [analyticOrderAt_congr hG_ev_t]
        change analyticOrderAt (((((fun t ↦ U_c (toC r.1, t)) * fun t ↦ R_ff (toC r.1, t)) *
          fun t ↦ R_fg (toC r.1, t)) * fun t ↦ R_gf (toC r.1, t)) *
          fun t ↦ R_gg (toC r.1, t)) 0 = _
        rw [analyticOrderAt_mul (((h1.mul h2).mul h3).mul h4) h5,
          analyticOrderAt_mul ((h1.mul h2).mul h3) h4,
          analyticOrderAt_mul (h1.mul h2) h3,
          analyticOrderAt_mul h1 h2,
          h1.analyticOrderAt_eq_zero.mpr hUc_r,
          h2.analyticOrderAt_eq_zero.mpr hRff_ne,
          h3.analyticOrderAt_eq_zero.mpr hRfg_r,
          h4.analyticOrderAt_eq_zero.mpr hRgf_r]
        simp
      have hle : (M : ℕ∞) ≤ (m_gg : ℕ∞) := (hG_ord_ge r).trans (hG_r ▸ hRgg_ord)
      have hle_nat : M ≤ m_gg := Nat.cast_le.mp hle
      omega
    -- Constant multiplicity forces `f₁ (toC r.1, 0)` and `f₂ (toC r.1, 0)` to be pure powers.
    let β₁ : ℂ := (mobiusToInv τ (θ₁ r) : ℂ)
    let β₂ : ℂ := (mobiusToInv τ (θ₂ r) : ℂ)
    have hf₁_eq : (f₁ (toC r.1, 0)).roots = Multiset.replicate m₁ β₁ := by
      have hcard : (f₁ (toC r.1, 0)).roots.card = m₁ := by
        rw [(IsAlgClosed.splits (f₁ (toC r.1, 0))).natDegree_eq_card_roots.symm,
          TauCeti.Polynomial.natDegree_monicOfCoeff, hcard₁_x₀]
      have hcnt : Multiset.count β₁ (f₁ (toC r.1, 0)).roots = m₁ := by
        rw [hf₁_roots, Multiset.count_filter_of_pos hβ₁U, Polynomial.count_roots,
          hrootMult_real₁ r hrτ₁ (mobiusToInv τ (θ₁ r)), mobiusFromInv_mobiusToInv hrθ₁, hmult₁ r]
      have hle_sub : Multiset.replicate m₁ β₁ ≤ (f₁ (toC r.1, 0)).roots :=
        Multiset.le_iff_count.mpr fun z ↦ by
          rw [Multiset.count_replicate]
          split_ifs with hz
          · subst hz; exact hcnt.ge
          · exact Nat.zero_le _
      exact (Multiset.eq_of_le_of_card_le hle_sub (by rw [Multiset.card_replicate, hcard])).symm
    have hf₂_eq : (f₂ (toC r.1, 0)).roots = Multiset.replicate m₂ β₂ := by
      have hcard : (f₂ (toC r.1, 0)).roots.card = m₂ := by
        rw [(IsAlgClosed.splits (f₂ (toC r.1, 0))).natDegree_eq_card_roots.symm,
          TauCeti.Polynomial.natDegree_monicOfCoeff, hcard₂_x₀]
      have hcnt : Multiset.count β₂ (f₂ (toC r.1, 0)).roots = m₂ := by
        rw [hf₂_roots, Multiset.count_filter_of_pos hβ₂U, Polynomial.count_roots,
          hrootMult_real₂ r hrτ₂ (mobiusToInv τ (θ₂ r)), mobiusFromInv_mobiusToInv hrθ₂, hmult₂ r]
      have hle_sub : Multiset.replicate m₂ β₂ ≤ (f₂ (toC r.1, 0)).roots :=
        Multiset.le_iff_count.mpr fun z ↦ by
          rw [Multiset.count_replicate]
          split_ifs with hz
          · subst hz; exact hcnt.ge
          · exact Nat.zero_le _
      exact (Multiset.eq_of_le_of_card_le hle_sub (by rw [Multiset.card_replicate, hcard])).symm
    -- Now `0 = R_ff (toC r.1, 0) = (β₁ - β₂)^(m₁ * m₂)` forces `β₁ = β₂`, hence `θ₁ r = θ₂ r`.
    have hβ_eq : β₁ = β₂ := by
      rw [show R_ff (toC r.1, 0) = (f₁ (toC r.1, 0)).resultant (f₂ (toC r.1, 0)) from rfl,
        Polynomial.resultant_eq_prod_roots_sub _ _
          (TauCeti.Polynomial.monic_monicOfCoeff _) (TauCeti.Polynomial.monic_monicOfCoeff _)
          (IsAlgClosed.splits _) (IsAlgClosed.splits _),
        hf₁_eq, hf₂_eq] at hRff_zero
      rw [Multiset.prod_eq_zero_iff] at hRff_zero
      simp only [Multiset.mem_map, Multiset.mem_product, Multiset.mem_replicate, Prod.exists]
        at hRff_zero
      obtain ⟨u, w, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hsub⟩ := hRff_zero
      exact sub_eq_zero.mp hsub
    have hw_eq : mobiusToInv τ (θ₁ r) = mobiusToInv τ (θ₂ r) := Complex.ofReal_injective hβ_eq
    change θ₁ r = θ₂ r
    rw [← mobiusFromInv_mobiusToInv hrθ₁, ← mobiusFromInv_mobiusToInv hrθ₂, hw_eq]
  have hS_univ : S = univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hempty | huniv
    · exact absurd (hempty ▸ heq : (⟨s, hs⟩ : R) ∈ (∅ : Set R)) (notMem_empty _)
    · exact huniv
  intro r
  exact Set.eq_univ_iff_forall.mp hS_univ r

/-! ### Theorem 3.2 (`thm:ordering:pdel`): Projective Lifting of Pairs of Polynomials -/

/-- **Theorem 3.2 (`thm:ordering:pdel`), equality branch** [Michel et al. 2024, Thm. 3]
(`main.tex:688-692`):
if `p₁, p₂` are projectively delineable on a connected set `R ⊆ ℝⁱ` (in particular, if they are
analytically projectively delineable on a connected analytic submanifold `R`),
`res_{x_{i+1}}(p₁, p₂) ≠ 0` is order-invariant on `R`, and two projective root functions
`θ₁, θ₂ : R → ℙ` agree at `s ∈ R`, then `θ₁ = θ₂` everywhere on `R`. -/
theorem projRootFn_eq_of_orderInvariant_res {i : ℕ} {R : Set (Fin i → ℝ)}
    (hR : IsConnected R) {s : Fin i → ℝ} (hs : s ∈ R)
    {p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ}
    (hres_ne : resLast p₁ p₂ ≠ 0) (hres_ord : OrderInvariant (resLast p₁ p₂) R)
    {θ₁ θ₂ : R → OnePoint ℝ} (hθ₁ : IsProjRootFn p₁ R θ₁) (hθ₂ : IsProjRootFn p₂ R θ₂)
    (heq : θ₁ ⟨s, hs⟩ = θ₂ ⟨s, hs⟩) :
    ∀ r : R, θ₁ r = θ₂ r := by
  obtain ⟨D₁, j₁, rfl⟩ := isProjRootFn_iff.mp hθ₁
  obtain ⟨D₂, j₂, rfl⟩ := isProjRootFn_iff.mp hθ₂
  exact eq_of_projRootMultiplicity_const_of_orderInvariant_res hR
    (fun r hr ↦ D₁.not_isNullified ⟨r, hr⟩) (fun r hr ↦ D₂.not_isNullified ⟨r, hr⟩)
    hres_ne hres_ord (D₁.continuous_root j₁) (D₂.continuous_root j₂)
    (D₁.multiplicity_pos j₁) (D₂.multiplicity_pos j₂)
    (fun r ↦ D₁.projRootMultiplicity_root r j₁) (fun r ↦ D₂.projRootMultiplicity_root r j₂)
    hs heq

/-- **Theorem 3.2 (`thm:ordering:pdel`), disequality branch** [Michel et al. 2024, Thm. 3]
(`main.tex:688-692`):
under the same hypotheses, if `θ₁(s) ≠ θ₂(s)` at `s ∈ R`, then `θ₁(r) ≠ θ₂(r)` for all
`r ∈ R`. -/
theorem projRootFn_ne_of_orderInvariant_res {i : ℕ} {R : Set (Fin i → ℝ)}
    (hR : IsConnected R) {s : Fin i → ℝ} (hs : s ∈ R)
    {p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ}
    (hres_ne : resLast p₁ p₂ ≠ 0) (hres_ord : OrderInvariant (resLast p₁ p₂) R)
    {θ₁ θ₂ : R → OnePoint ℝ} (hθ₁ : IsProjRootFn p₁ R θ₁) (hθ₂ : IsProjRootFn p₂ R θ₂)
    (hne : θ₁ ⟨s, hs⟩ ≠ θ₂ ⟨s, hs⟩) :
    ∀ r : R, θ₁ r ≠ θ₂ r := fun r hr ↦
  hne (projRootFn_eq_of_orderInvariant_res hR r.2 hres_ne hres_ord hθ₁ hθ₂ hr ⟨s, hs⟩)

/-! ### Theorem 2.2 (`thm:irordering`): Classical Lifting of Pairs of Polynomials -/

/-- **Theorem 2.2 (`thm:irordering`), equality branch** [Nalbach et al. 2024, Thm. A.1]
(`main.tex:471-476`):
if `p₁, p₂` are delineable on a connected set `R ⊆ ℝⁱ` (in particular, if they are analytically
delineable on a connected analytic submanifold `R`), `res_{x_{i+1}}(p₁, p₂) ≠ 0` is
order-invariant on `R`, and two real root functions `θ₁, θ₂ : R → ℝ` agree at `s ∈ R`, then
`θ₁ = θ₂` everywhere on `R`. -/
theorem realRootFn_eq_of_orderInvariant_res {i : ℕ} {R : Set (Fin i → ℝ)}
    (hR : IsConnected R) {s : Fin i → ℝ} (hs : s ∈ R)
    {p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ}
    (hres_ne : resLast p₁ p₂ ≠ 0) (hres_ord : OrderInvariant (resLast p₁ p₂) R)
    {θ₁ θ₂ : R → ℝ} (hθ₁ : IsRealRootFn p₁ R θ₁) (hθ₂ : IsRealRootFn p₂ R θ₂)
    (heq : θ₁ ⟨s, hs⟩ = θ₂ ⟨s, hs⟩) :
    ∀ r : R, θ₁ r = θ₂ r := by
  obtain ⟨D₁, j₁, rfl⟩ := isRealRootFn_iff.mp hθ₁
  obtain ⟨D₂, j₂, rfl⟩ := isRealRootFn_iff.mp hθ₂
  have h := eq_of_projRootMultiplicity_const_of_orderInvariant_res hR
    (fun r hr ↦ D₁.not_isNullified ⟨r, hr⟩) (fun r hr ↦ D₂.not_isNullified ⟨r, hr⟩)
    hres_ne hres_ord
    (OnePoint.continuous_coe.comp (D₁.continuous_root j₁))
    (OnePoint.continuous_coe.comp (D₂.continuous_root j₂))
    (D₁.multiplicity_pos j₁) (D₂.multiplicity_pos j₂)
    (fun r ↦ by
      simp only [Function.comp_apply, projRootMultiplicity_coe]
      exact D₁.rootMultiplicity_root r j₁)
    (fun r ↦ by
      simp only [Function.comp_apply, projRootMultiplicity_coe]
      exact D₂.rootMultiplicity_root r j₂)
    hs (congrArg ((↑) : ℝ → OnePoint ℝ) heq)
  intro r
  exact OnePoint.coe_eq_coe.mp (h r)

/-- **Theorem 2.2 (`thm:irordering`), strict inequality branch** [Nalbach et al. 2024, Thm. A.1]
(`main.tex:471-476`):
under the same hypotheses, if `θ₁(s) < θ₂(s)` at `s ∈ R`, then `θ₁(r) < θ₂(r)` for all
`r ∈ R`. -/
theorem realRootFn_lt_of_orderInvariant_res {i : ℕ} {R : Set (Fin i → ℝ)}
    (hR : IsConnected R) {s : Fin i → ℝ} (hs : s ∈ R)
    {p₁ p₂ : MvPolynomial (Fin (i + 1)) ℝ}
    (hres_ne : resLast p₁ p₂ ≠ 0) (hres_ord : OrderInvariant (resLast p₁ p₂) R)
    {θ₁ θ₂ : R → ℝ} (hθ₁ : IsRealRootFn p₁ R θ₁) (hθ₂ : IsRealRootFn p₂ R θ₂)
    (hlt : θ₁ ⟨s, hs⟩ < θ₂ ⟨s, hs⟩) :
    ∀ r : R, θ₁ r < θ₂ r := by
  let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  have hne : ∀ r : R, θ₁ r ≠ θ₂ r := fun r hr ↦
    hlt.ne (realRootFn_eq_of_orderInvariant_res hR r.2 hres_ne hres_ord hθ₁ hθ₂ hr ⟨s, hs⟩)
  exact continuous_lt_forall_of_ne hθ₁.continuous hθ₂.continuous hne hlt

end Papers.arxiv_2508_00512
