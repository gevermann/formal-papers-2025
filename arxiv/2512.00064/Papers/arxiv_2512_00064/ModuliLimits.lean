module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Witt type
   Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures", arXiv:2512.00064 (v1),
   https://arxiv.org/abs/2512.00064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00064.CayleyKleinAlgebra
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration
public import TauCeti.Analysis.Meromorphic.Derivation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Realizations at the Limiting Values of the Moduli

Section 6 (`CK_ijtp.tex:604-631`) and Remark 5 of Chakraborty (`arXiv:2512.00064v1`):
- Real Glaisher quotients (`realNs`..`realDc`) and `k → 0⁺` trig limits (`snCnDnRealTriple`,
  `snCnDnTrigLimit`, `table4RealTriple`, `table4TrigLimit`) with Witt `LieHom`s (`trig*LieHom`).
- `k → 1⁻` hyperbolic limits (`table2RealTriple`, `table2HypLimit`, `table4HypLimit`), identities
  (`complex_neg_I_mul_sin_div_cos_mul_I`, `complex_one_div_cos_mul_I`), and Witt `LieHom`s
  (`hyp*LieHom`).
- Divergence (`table2_no_limit_nhdsGT_zero`, `snCnDn_no_limit_nhdsLT_one`) and Remark 5
  (`table3RealTriple`, `table3_purely_elliptic_no_limits`).
- Errata witnesses (`line616_errata_sech_ne_tanh`, `not_tendsto_jacobiCn_nhdsLT_one_tanh`,
  `table4_row4_literal_{trig,hyp}_not_doublyHyperbolic`) and repaired Table 2 Row 2, Table 3
  Rows 2 & 4, and Table 4 Row 4.
-/

namespace Papers.arxiv_2512_00064

open Filter Topology
open Complex (I)
open TauCeti (meromorphicGerms)
open TauCeti.Real (jacobiAm jacobiSn jacobiCn jacobiDn
  tendsto_jacobiSn_nhdsLT_one tendsto_jacobiCn_nhdsLT_one tendsto_jacobiDn_nhdsLT_one)
open scoped Real

public section

/-! ### Real Glaisher Elliptic Functions -/

/-- Real Glaisher elliptic function `ns(x; k) = 1 / sn(x; k)`. -/
noncomputable def realNs (k x : ℝ) : ℝ := (jacobiSn k x)⁻¹
/-- Real Glaisher elliptic function `nc(x; k) = 1 / cn(x; k)`. -/
noncomputable def realNc (k x : ℝ) : ℝ := (jacobiCn k x)⁻¹
/-- Real Glaisher elliptic function `nd(x; k) = 1 / dn(x; k)`. -/
noncomputable def realNd (k x : ℝ) : ℝ := (jacobiDn k x)⁻¹
/-- Real Glaisher elliptic function `sc(x; k) = sn(x; k) / cn(x; k)`. -/
noncomputable def realSc (k x : ℝ) : ℝ := jacobiSn k x / jacobiCn k x
/-- Real Glaisher elliptic function `sd(x; k) = sn(x; k) / dn(x; k)`. -/
noncomputable def realSd (k x : ℝ) : ℝ := jacobiSn k x / jacobiDn k x
/-- Real Glaisher elliptic function `cd(x; k) = cn(x; k) / dn(x; k)`. -/
noncomputable def realCd (k x : ℝ) : ℝ := jacobiCn k x / jacobiDn k x
/-- Real Glaisher elliptic function `cs(x; k) = cn(x; k) / sn(x; k)`. -/
noncomputable def realCs (k x : ℝ) : ℝ := jacobiCn k x / jacobiSn k x
/-- Real Glaisher elliptic function `ds(x; k) = dn(x; k) / sn(x; k)`. -/
noncomputable def realDs (k x : ℝ) : ℝ := jacobiDn k x / jacobiSn k x
/-- Real Glaisher elliptic function `dc(x; k) = dn(x; k) / cn(x; k)`. -/
noncomputable def realDc (k x : ℝ) : ℝ := jacobiDn k x / jacobiCn k x

@[simp] theorem realNs_def (k x : ℝ) : realNs k x = (jacobiSn k x)⁻¹ := by rfl
@[simp] theorem realNc_def (k x : ℝ) : realNc k x = (jacobiCn k x)⁻¹ := by rfl
@[simp] theorem realNd_def (k x : ℝ) : realNd k x = (jacobiDn k x)⁻¹ := by rfl
@[simp] theorem realSc_def (k x : ℝ) : realSc k x = jacobiSn k x / jacobiCn k x := by rfl
@[simp] theorem realSd_def (k x : ℝ) : realSd k x = jacobiSn k x / jacobiDn k x := by rfl
@[simp] theorem realCd_def (k x : ℝ) : realCd k x = jacobiCn k x / jacobiDn k x := by rfl
@[simp] theorem realCs_def (k x : ℝ) : realCs k x = jacobiCn k x / jacobiSn k x := by rfl
@[simp] theorem realDs_def (k x : ℝ) : realDs k x = jacobiDn k x / jacobiSn k x := by rfl
@[simp] theorem realDc_def (k x : ℝ) : realDc k x = jacobiDn k x / jacobiCn k x := by rfl

/-! ### Continuity and Trigonometric Limits as `k → 0⁺` -/

private theorem tDiv {F : Filter ℝ} {f g : ℝ → ℝ} {a b c : ℝ} (hf : Tendsto f F (𝓝 a))
    (hg : Tendsto g F (𝓝 b)) (hb : b ≠ 0) (hc : a / b = c) :
    Tendsto (fun x ↦ f x / g x) F (𝓝 c) := by simpa [Pi.div_def, hc] using hf.div hg hb
private theorem tTriple {F : Filter ℝ} {f₁ f₂ f₃ : ℝ → ℂ} {L₁ L₂ L₃ : ℂ}
    (h₁ : Tendsto f₁ F (𝓝 L₁)) (h₂ : Tendsto f₂ F (𝓝 L₂)) (h₃ : Tendsto f₃ F (𝓝 L₃)) :
    Tendsto (fun k ↦ (f₁ k, f₂ k, f₃ k)) F (𝓝 (L₁, L₂, L₃)) := by
  rw [nhds_prod_eq, nhds_prod_eq]; exact h₁.prodMk (h₂.prodMk h₃)
private theorem tCMul {F : Filter ℝ} {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f F (𝓝 L)) (c : ℂ) :
    Tendsto (fun k : ℝ ↦ c * (f k : ℂ)) F (𝓝 (c * (L : ℂ))) :=
  tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hf)

/-- As `k → 0⁺`, `jacobiAm k x` tends pointwise to `x`. -/
theorem tendsto_realJacobiAm_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ jacobiAm k x) (𝓝[>] 0) (𝓝 x) := by
  have hopen : IsOpen {k : ℝ | k ^ 2 < 1} := isOpen_lt (continuous_pow 2) continuous_const
  have hmem0 : (0 : ℝ) ∈ {k : ℝ | k ^ 2 < 1} := by simp
  have hF : Tendsto (fun k ↦ TauCeti.Real.legendreF x k) (𝓝 0) (𝓝 x) := by
    simpa [TauCeti.Real.legendreF_zero_modulus] using
      ((TauCeti.Real.continuousOn_legendreF_modulus x).continuousAt (hopen.mem_nhds hmem0)).tendsto
  refine (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (by simpa using (tendsto_const_nhds (x := x)).dist hF))).mono_left nhdsWithin_le_nhds
  filter_upwards [hopen.mem_nhds hmem0] with k hk
  simpa only [NNReal.coe_one, one_mul, TauCeti.Real.jacobiAm_legendreF hk] using
    (TauCeti.Real.lipschitzWith_jacobiAm k).dist_le_mul x (TauCeti.Real.legendreF x k)

/-- As `k → 0⁺`, `sn(x; k) → sin x`. -/
theorem tendsto_realJacobiSn_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ jacobiSn k x) (𝓝[>] 0) (𝓝 (Real.sin x)) := by
  simp_rw [TauCeti.Real.jacobiSn_def]
  exact Real.continuous_sin.continuousAt.tendsto.comp (tendsto_realJacobiAm_nhdsGT_zero x)
/-- As `k → 0⁺`, `cn(x; k) → cos x`. -/
theorem tendsto_realJacobiCn_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ jacobiCn k x) (𝓝[>] 0) (𝓝 (Real.cos x)) := by
  simp_rw [TauCeti.Real.jacobiCn_def]
  exact Real.continuous_cos.continuousAt.tendsto.comp (tendsto_realJacobiAm_nhdsGT_zero x)
/-- As `k → 0⁺`, `dn(x; k) → 1`. -/
theorem tendsto_realJacobiDn_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ jacobiDn k x) (𝓝[>] 0) (𝓝 1) := by
  have hk : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0) (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [← TauCeti.Real.jacobiDn_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero, Real.sqrt_one] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hk.pow 2).mul ((tendsto_realJacobiSn_nhdsGT_zero x).pow 2))).sqrt
/-- As `k → 0⁺`, `√(1 - k²) → 1`. -/
theorem tendsto_compModulus_nhdsGT_zero : Tendsto (fun k : ℝ ↦ √(1 - k ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0)
      (𝓝 0)).pow 2)).sqrt
/-- As `k → 0⁺`, `nd(x; k) → 1`. -/
theorem tendsto_realJacobiNd_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ realNd k x) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_realJacobiDn_nhdsGT_zero x).inv₀ one_ne_zero
/-- As `k → 0⁺`, `cd(x; k) → cos x`. -/
theorem tendsto_realJacobiCd_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ realCd k x) (𝓝[>] 0) (𝓝 (Real.cos x)) :=
  tDiv (tendsto_realJacobiCn_nhdsGT_zero x) (tendsto_realJacobiDn_nhdsGT_zero x)
    one_ne_zero (div_one _)
/-- As `k → 0⁺`, `sd(x; k) → sin x`. -/
theorem tendsto_realJacobiSd_nhdsGT_zero (x : ℝ) :
    Tendsto (fun k ↦ realSd k x) (𝓝[>] 0) (𝓝 (Real.sin x)) :=
  tDiv (tendsto_realJacobiSn_nhdsGT_zero x) (tendsto_realJacobiDn_nhdsGT_zero x)
    one_ne_zero (div_one _)
/-- Away from zeros of `sin`, `ns(x; k) → (sin x)⁻¹` as `k → 0⁺`. -/
theorem tendsto_realJacobiNs_nhdsGT_zero {x : ℝ} (hx : Real.sin x ≠ 0) :
    Tendsto (fun k ↦ realNs k x) (𝓝[>] 0) (𝓝 (Real.sin x)⁻¹) :=
  (tendsto_realJacobiSn_nhdsGT_zero x).inv₀ hx
/-- Away from zeros of `sin`, `ds(x; k) → (sin x)⁻¹` as `k → 0⁺`. -/
theorem tendsto_realJacobiDs_nhdsGT_zero {x : ℝ} (hx : Real.sin x ≠ 0) :
    Tendsto (fun k ↦ realDs k x) (𝓝[>] 0) (𝓝 (Real.sin x)⁻¹) :=
  tDiv (tendsto_realJacobiDn_nhdsGT_zero x) (tendsto_realJacobiSn_nhdsGT_zero x) hx (one_div _)
/-- Away from zeros of `cos`, `nc(x; k) → (cos x)⁻¹` as `k → 0⁺`. -/
theorem tendsto_realJacobiNc_nhdsGT_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    Tendsto (fun k ↦ realNc k x) (𝓝[>] 0) (𝓝 (Real.cos x)⁻¹) :=
  (tendsto_realJacobiCn_nhdsGT_zero x).inv₀ hx
/-- Away from zeros of `cos`, `dc(x; k) → (cos x)⁻¹` as `k → 0⁺`. -/
theorem tendsto_realJacobiDc_nhdsGT_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    Tendsto (fun k ↦ realDc k x) (𝓝[>] 0) (𝓝 (Real.cos x)⁻¹) :=
  tDiv (tendsto_realJacobiDn_nhdsGT_zero x) (tendsto_realJacobiCn_nhdsGT_zero x) hx (one_div _)

/-! ### Case 1 (`k → 0⁺`): Coefficient Limits & Trigonometric Witt Realizations -/

private theorem tCDivω₀ {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) (c : ℂ) :
    Tendsto (fun k : ℝ ↦ c * (f k : ℂ) / (√(1 - k ^ 2) : ℂ)) (𝓝[>] 0) (𝓝 (c * (L : ℂ))) := by
  simpa [Pi.div_def] using (tCMul hf c).div
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_compModulus_nhdsGT_zero)
    one_ne_zero

/-- Generator triple `(J, P₁, P₂)` of the `{sn, cn, dn}` family (Eqs. 19–23). -/
@[expose] noncomputable def snCnDnRealTriple (t : CKType) (k x : ℝ) : ℂ × ℂ × ℂ :=
  let sn := (jacobiSn k x : ℂ); let cn := (jacobiCn k x : ℂ)
  let dn := (jacobiDn k x : ℂ); let ω := (√(1 - k ^ 2) : ℂ)
  match t with
  | .elliptic => (-dn / ω, I * cn / ω, I * sn) | .hyperbolic => (-dn / ω, cn / ω, sn)
  | .coHyperbolic => (cn / ω, dn / ω, sn) | .doublyHyperbolic => (sn, -I * dn / ω, I * cn / ω)

/-- Trigonometric limit triple for the `{sn, cn, dn}` family as `k → 0⁺`. -/
@[expose] noncomputable def snCnDnTrigLimit (t : CKType) (x : ℝ) : ℂ × ℂ × ℂ :=
  match t with
  | .elliptic => (-1, I * (Real.cos x : ℂ), I * (Real.sin x : ℂ))
  | .hyperbolic => (-1, (Real.cos x : ℂ), (Real.sin x : ℂ))
  | .coHyperbolic => ((Real.cos x : ℂ), 1, (Real.sin x : ℂ))
  | .doublyHyperbolic => ((Real.sin x : ℂ), -I, I * (Real.cos x : ℂ))

/-- Pointwise `k → 0⁺` convergence of the `{sn, cn, dn}` generator triples. -/
theorem tendsto_snCnDnRealTriple_nhdsGT_zero (t : CKType) (x : ℝ) :
    Tendsto (fun k ↦ snCnDnRealTriple t k x) (𝓝[>] 0) (𝓝 (snCnDnTrigLimit t x)) := by
  let f := @tCDivω₀; let m := @tCMul (𝓝[>] 0)
  have hs := tendsto_realJacobiSn_nhdsGT_zero x; have hc := tendsto_realJacobiCn_nhdsGT_zero x
  have hd := tendsto_realJacobiDn_nhdsGT_zero x
  cases t with
  | elliptic =>
      simpa [snCnDnRealTriple, snCnDnTrigLimit] using tTriple (f hd (-1)) (f hc I) (m hs I)
  | hyperbolic =>
      simpa [snCnDnRealTriple, snCnDnTrigLimit] using tTriple (f hd (-1)) (f hc 1) (m hs 1)
  | coHyperbolic =>
      simpa [snCnDnRealTriple, snCnDnTrigLimit] using tTriple (f hc 1) (f hd 1) (m hs 1)
  | doublyHyperbolic =>
      simpa [snCnDnRealTriple, snCnDnTrigLimit] using tTriple (m hs 1) (f hd (-I)) (f hc I)

/-- Generator triple `(J, P₁, P₂)` of the `{nd, cd, sd}` family (Table 4; repaired Row 4). -/
@[expose] noncomputable def table4RealTriple (t : CKType) (k x : ℝ) : ℂ × ℂ × ℂ :=
  let nd := (realNd k x : ℂ); let cd := (realCd k x : ℂ); let sd := (realSd k x : ℂ)
  match t with
  | .elliptic => (-nd, I * cd, I * sd) | .hyperbolic => (nd, sd, cd)
  | .coHyperbolic => (I * nd, I * sd, -cd) | .doublyHyperbolic => (sd, -I * nd, I * cd)

/-- Trigonometric limit triple for the `{nd, cd, sd}` family as `k → 0⁺`. -/
@[expose] noncomputable def table4TrigLimit (t : CKType) (x : ℝ) : ℂ × ℂ × ℂ :=
  match t with
  | .elliptic => (-1, I * (Real.cos x : ℂ), I * (Real.sin x : ℂ))
  | .hyperbolic => (1, (Real.sin x : ℂ), (Real.cos x : ℂ))
  | .coHyperbolic => (I, I * (Real.sin x : ℂ), -(Real.cos x : ℂ))
  | .doublyHyperbolic => ((Real.sin x : ℂ), -I, I * (Real.cos x : ℂ))

/-- Pointwise `k → 0⁺` convergence of the `{nd, cd, sd}` generator triples. -/
theorem tendsto_table4RealTriple_nhdsGT_zero (t : CKType) (x : ℝ) :
    Tendsto (fun k ↦ table4RealTriple t k x) (𝓝[>] 0) (𝓝 (table4TrigLimit t x)) := by
  let m := @tCMul (𝓝[>] 0)
  have hn := tendsto_realJacobiNd_nhdsGT_zero x; have hc := tendsto_realJacobiCd_nhdsGT_zero x
  have hs := tendsto_realJacobiSd_nhdsGT_zero x
  cases t with
  | elliptic =>
      simpa [table4RealTriple, table4TrigLimit] using tTriple (m hn (-1)) (m hc I) (m hs I)
  | hyperbolic =>
      simpa [table4RealTriple, table4TrigLimit] using tTriple (m hn 1) (m hs 1) (m hc 1)
  | coHyperbolic =>
      simpa [table4RealTriple, table4TrigLimit] using tTriple (m hn I) (m hs I) (m hc (-1))
  | doublyHyperbolic =>
      simpa [table4RealTriple, table4TrigLimit] using tTriple (m hs 1) (m hn (-I)) (m hc I)

/-! #### Meromorphic Germ Witt Realizations for Trigonometric & Hyperbolic Limits -/

section GermHelpers

private noncomputable def limitWittField (z₀ : ℂ) (f : meromorphicGerms ℂ z₀) :
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  f • meromorphicGerms.derivation
private theorem limitWittField_coord (z₀ : ℂ) (f : meromorphicGerms ℂ z₀) :
    limitWittField z₀ f (meromorphicGerms.coordinate z₀) = f := by
  simp [limitWittField, meromorphicGerms.derivation_coordinate]
private theorem bracket_limitWittField (z₀ : ℂ) (f g : meromorphicGerms ℂ z₀) :
    ⁅limitWittField z₀ f, limitWittField z₀ g⁆ = limitWittField z₀
      (f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f) := by
  ext a; rw [Derivation.commutator_apply, limitWittField, limitWittField, limitWittField]
  simp only [smul_apply, smul_eq_mul, Derivation.leibniz, sub_mul, mul_add]
  ring

private lemma deriv_mk {z₀ : ℂ} {f g : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hg : MeromorphicAt g z₀) (h : ∀ z, deriv f z = g z) :
    meromorphicGerms.derivation (meromorphicGerms.mk f hf) = meromorphicGerms.mk g hg := by
  rw [meromorphicGerms.derivation_mk, meromorphicGerms.mk_eq_mk_iff]; exact .of_forall h
private lemma sq_sub_smul_sq_mk {z₀ : ℂ} {u v : ℂ → ℂ} (hu : MeromorphicAt u z₀)
    (hv : MeromorphicAt v z₀) (s : ℂ) (h : ∀ z, u z ^ 2 - s * v z ^ 2 = 1) :
    meromorphicGerms.mk u hu ^ 2 - s • meromorphicGerms.mk v hv ^ 2 = 1 := by
  rw [sq, sq, ← meromorphicGerms.mk_mul, ← meromorphicGerms.mk_mul, ← meromorphicGerms.mk_smul,
    sub_eq_add_neg, ← neg_one_smul ℂ, ← meromorphicGerms.mk_smul, ← meromorphicGerms.mk_add,
    ← meromorphicGerms.mk_one, meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z ↦ by simpa [sq, smul_eq_mul, sub_eq_add_neg] using h z

private structure DiffBasis (z₀ : ℂ) where
  (s : ℂ) (hs : s ≠ 0) (u v : meromorphicGerms ℂ z₀)
  (hu : meromorphicGerms.derivation u = s • v)
  (hv : meromorphicGerms.derivation v = u) (hpy : u ^ 2 - s • v ^ 2 = 1)

private noncomputable def trigBasis (z₀ : ℂ) : DiffBasis z₀ where
  s := -1; hs := by norm_num
  u := meromorphicGerms.mk Complex.cos (Complex.analyticAt_cos (x := z₀)).meromorphicAt
  v := meromorphicGerms.mk Complex.sin (Complex.analyticAt_sin (x := z₀)).meromorphicAt
  hu := by rw [← meromorphicGerms.mk_smul]; exact deriv_mk _ _ fun z ↦ by simp
  hv := deriv_mk _ _ fun z ↦ by simp
  hpy := sq_sub_smul_sq_mk _ _ (-1) fun z ↦ by simp [Complex.cos_sq_add_sin_sq z]

private noncomputable def hypBasis (z₀ : ℂ) : DiffBasis z₀ where
  s := 1; hs := one_ne_zero
  u := meromorphicGerms.mk Complex.cosh (Complex.analyticAt_cosh (x := z₀)).meromorphicAt
  v := meromorphicGerms.mk Complex.sinh (Complex.analyticAt_sinh (x := z₀)).meromorphicAt
  hu := by rw [one_smul]; exact deriv_mk _ _ fun z ↦ (Complex.hasDerivAt_cosh z).deriv
  hv := deriv_mk _ _ fun z ↦ (Complex.hasDerivAt_sinh z).deriv
  hpy := sq_sub_smul_sq_mk _ _ 1 fun z ↦ by simp [Complex.cosh_sq_sub_sinh_sq z]

private theorem DiffBasis.linearIndependent {z₀ : ℂ} (B : DiffBasis z₀) :
    LinearIndependent ℂ ![1, B.u, B.v] := by
  have hsmul : ∀ r : ℂ, r • (1 : meromorphicGerms ℂ z₀) = 0 → r = 0 := fun r hr ↦ by
    rw [Algebra.smul_def, mul_one] at hr
    exact (RingHom.injective (algebraMap ℂ _)).eq_iff.mp (hr.trans (map_zero _).symm)
  rw [Fintype.linearIndependent_iff]; intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have h1 : c 1 • (B.s • B.v) + c 2 • B.u = 0 := by
    simpa only [Derivation.map_add, Derivation.map_smul, Derivation.map_one_eq_zero,
      smul_zero, zero_add, B.hu, B.hv, Derivation.map_zero] using
      congrArg meromorphicGerms.derivation hc
  have h2 : B.s • (c 1 • B.u + c 2 • B.v) = 0 := by
    have h := congrArg meromorphicGerms.derivation h1
    simp only [Derivation.map_add, Derivation.map_smul, B.hu, B.hv, Derivation.map_zero] at h
    rw [smul_add]; simp only [Algebra.smul_def] at h ⊢
    calc algebraMap ℂ _ B.s * (algebraMap ℂ _ (c 1) * B.u) +
            algebraMap ℂ _ B.s * (algebraMap ℂ _ (c 2) * B.v)
        = algebraMap ℂ _ (c 1) * (algebraMap ℂ _ B.s * B.u) +
            algebraMap ℂ _ (c 2) * (algebraMap ℂ _ B.s * B.v) := by ring
      _ = 0 := h
  have hlin : c 1 • B.u + c 2 • B.v = 0 := (smul_eq_zero.mp h2).resolve_left B.hs
  have hc0 : c 0 = 0 := hsmul (c 0) <| by
    calc c 0 • (1 : meromorphicGerms ℂ z₀)
        = (c 0 • 1 + c 1 • B.u + c 2 • B.v) - (c 1 • B.u + c 2 • B.v) := by abel
      _ = 0 := by rw [hc, hlin, sub_self]
  simp only [Algebra.smul_def] at hlin h1
  have hpy' : B.u ^ 2 - algebraMap ℂ _ B.s * B.v ^ 2 = 1 := by
    simpa [Algebra.smul_def] using B.hpy
  have hkill (r x y : meromorphicGerms ℂ z₀) (hk : r * (B.u ^ 2 - algebraMap ℂ _ B.s * B.v ^ 2) =
      x * (algebraMap ℂ _ (c 1) * B.u + algebraMap ℂ _ (c 2) * B.v) -
      y * (algebraMap ℂ _ (c 1) * (algebraMap ℂ _ B.s * B.v) + algebraMap ℂ _ (c 2) * B.u)) :
      r = 0 := by rwa [hpy', mul_one, hlin, h1, mul_zero, mul_zero, sub_self] at hk
  have hc1 : c 1 = 0 := hsmul (c 1) <| by
    rw [Algebra.smul_def, mul_one]; exact hkill _ B.u B.v (by ring)
  have hc2 : c 2 = 0 := hsmul (c 2) <| by
    rw [Algebra.smul_def, mul_one]; exact hkill _ (-(algebraMap ℂ _ B.s * B.v)) (-B.u) (by ring)
  intro i; fin_cases i <;> assumption

private abbrev diffIdx (i j : Fin 3) : Fin 3 :=
  match i, j with | 0, 1 | 1, 0 => 2 | 0, 2 | 2, 0 => 1 | _, _ => 0
private abbrev diffSign (s : ℂ) (i j : Fin 3) : ℂ :=
  match i, j with
  | 0, 1 => s | 1, 0 => -s | 0, 2 => 1 | 2, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0
private abbrev ValidIdx (p₀ p₁ p₂ : Fin 3) : Prop :=
  (p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂) ∧
  diffIdx p₀ p₁ = p₂ ∧ diffIdx p₀ p₂ = p₁ ∧ diffIdx p₁ p₂ = p₀
private abbrev ValidCoeff (s κ₁ κ₂ a₀ a₁ a₂ : ℂ) (p₀ p₁ p₂ : Fin 3) : Prop :=
  a₀ * a₁ * diffSign s p₀ p₁ = a₂ ∧ a₀ * a₂ * diffSign s p₀ p₂ = -κ₂ * a₁ ∧
  a₁ * a₂ * diffSign s p₁ p₂ = κ₁ * a₀

private lemma DiffBasis.bracket {z₀ : ℂ} (B : DiffBasis z₀) {i j : Fin 3} (hij : i ≠ j) :
    ![(1 : meromorphicGerms ℂ z₀), B.u, B.v] i *
        meromorphicGerms.derivation (![(1 : meromorphicGerms ℂ z₀), B.u, B.v] j) -
      ![(1 : meromorphicGerms ℂ z₀), B.u, B.v] j *
        meromorphicGerms.derivation (![(1 : meromorphicGerms ℂ z₀), B.u, B.v] i) =
      diffSign B.s i j • ![(1 : meromorphicGerms ℂ z₀), B.u, B.v] (diffIdx i j) := by
  fin_cases i <;> fin_cases j <;> dsimp [diffIdx, diffSign] <;> simp_all [B.hu, B.hv]
  · simp [← B.hpy, sq, Algebra.smul_def]
  · simp [← B.hpy, sq, Algebra.smul_def]

private theorem germ_bracket_smul {z₀ : ℂ} (a b : ℂ) (f g : meromorphicGerms ℂ z₀) :
    (a • f) * meromorphicGerms.derivation (b • g) -
      (b • g) * meromorphicGerms.derivation (a • f) =
      (a * b) • (f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f) := by
  rw [Derivation.map_smul, Derivation.map_smul]; simp only [Algebra.smul_def, map_mul]; ring

private noncomputable def DiffBasis.lieHom {z₀ : ℂ} (B : DiffBasis z₀) {κ₁ κ₂ : ℂ}
    (a₀ a₁ a₂ : ℂ) (p₀ p₁ p₂ : Fin 3) (hidx : ValidIdx p₀ p₁ p₂)
    (hbr : ValidCoeff B.s κ₁ κ₂ a₀ a₁ a₂ p₀ p₁ p₂) :
    CayleyKleinLie ℂ κ₁ κ₂ →ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let b := ![(1 : meromorphicGerms ℂ z₀), B.u, B.v]
  let f (a : ℂ) (p : Fin 3) := limitWittField z₀ (a • b p)
  have hbr' (i j k : ℂ) (p q r : Fin 3) (hpq : p ≠ q) (hqr : diffIdx p q = r)
      (hs : i * j * diffSign B.s p q = k) : ⁅f i p, f j q⁆ = f k r := by
    rw [bracket_limitWittField, germ_bracket_smul, B.bracket hpq, smul_smul, hs, hqr]
  liftLieHom (f a₀ p₀) (f a₁ p₁) (f a₂ p₂)
    (hbr' a₀ a₁ a₂ p₀ p₁ p₂ hidx.1.1 hidx.2.1 hbr.1)
    (by rw [hbr' a₀ a₂ (-κ₂ * a₁) p₀ p₂ p₁ hidx.1.2.1 hidx.2.2.1 hbr.2.1]
        ext; simp [f, limitWittField, smul_apply, neg_mul, mul_smul])
    (by rw [hbr' a₁ a₂ (κ₁ * a₀) p₁ p₂ p₀ hidx.1.2.2 hidx.2.2.2 hbr.2.2]
        ext; simp [f, limitWittField, smul_apply, mul_smul])

private theorem DiffBasis.injective {z₀ : ℂ} (B : DiffBasis z₀) {κ₁ κ₂ a₀ a₁ a₂ : ℂ}
    {p₀ p₁ p₂ : Fin 3} {hidx : ValidIdx p₀ p₁ p₂}
    {hbr : ValidCoeff B.s κ₁ κ₂ a₀ a₁ a₂ p₀ p₁ p₂} (ha : a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0) :
    Function.Injective (B.lieHom (κ₁ := κ₁) (κ₂ := κ₂) a₀ a₁ a₂ p₀ p₁ p₂ hidx hbr) := by
  refine injective_liftLieHom_of_linearIndependent _ _ _ _ _ _ ?_
  have hpi : Function.Injective ![p₀, p₁, p₂] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ValidIdx]
  have hli : LinearIndependent ℂ
      ![a₀ • ![1, B.u, B.v] p₀, a₁ • ![1, B.u, B.v] p₁, a₂ • ![1, B.u, B.v] p₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hg := Fintype.linearIndependent_iff.mp (B.linearIndependent.comp _ hpi)
      ![c 0 * a₀, c 1 * a₁, c 2 * a₂] (by simpa [Fin.sum_univ_three, mul_smul] using hc)
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (hg 0)).resolve_right ha.1
    · exact (mul_eq_zero.mp (hg 1)).resolve_right ha.2.1
    · exact (mul_eq_zero.mp (hg 2)).resolve_right ha.2.2
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
  have heval := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
      (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_apply, smul_apply, zero_apply, limitWittField_coord] at heval
  exact hli c (by simpa [Fin.sum_univ_three] using heval)

private theorem literal_row4_contra {z₀ : ℂ} {a b c : meromorphicGerms ℂ z₀}
    (ha : a * meromorphicGerms.derivation b - b * meromorphicGerms.derivation a = c)
    (hc : c ≠ 0) :
    ⁅a • (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)),
      b • (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀))⁆ ≠
      -(c • (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀))) := by
  intro h
  have heval := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
      (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h
  change ⁅limitWittField z₀ a, limitWittField z₀ b⁆ _ = (-limitWittField z₀ c) _ at heval
  rw [bracket_limitWittField, neg_apply, limitWittField_coord, limitWittField_coord, ha] at heval
  exact hc ((smul_eq_zero.mp (by rw [two_smul, eq_neg_iff_add_eq_zero.mp heval] :
    (2 : ℂ) • c = 0)).resolve_left two_ne_zero)

end GermHelpers

/-- Trigonometric Witt realization of the elliptic CK-algebra `(-∂, I cos z ∂, I sin z ∂)`. -/
noncomputable def trigEllipticLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .elliptic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (trigBasis z₀).lieHom (-1) I I 0 1 2 (by decide) (by simp [ValidCoeff, trigBasis, diffSign])
/-- Injectivity of `trigEllipticLieHom`. -/
theorem injective_trigEllipticLieHom (z₀ : ℂ) : Function.Injective (trigEllipticLieHom z₀) :=
  (trigBasis z₀).injective (by simp)
/-- Trigonometric Witt realization of the hyperbolic CK-algebra `(-∂, cos z ∂, sin z ∂)`. -/
noncomputable def trigHyperbolicLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .hyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (trigBasis z₀).lieHom (-1) 1 1 0 1 2 (by decide) (by simp [ValidCoeff, trigBasis, diffSign])
/-- Trigonometric Witt realization of the co-hyperbolic CK-algebra `(cos z ∂, ∂, sin z ∂)`. -/
noncomputable def trigCoHyperbolicLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .coHyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (trigBasis z₀).lieHom 1 1 1 1 0 2 (by decide) (by simp [ValidCoeff, trigBasis, diffSign])
/-- Trigonometric Witt realization of the doubly-hyperbolic CK-algebra
`(sin z ∂, -I ∂, I cos z ∂)`. -/
noncomputable def trigDoublyHyperbolicLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .doublyHyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (trigBasis z₀).lieHom 1 (-I) I 2 0 1 (by decide) (by simp [ValidCoeff, trigBasis, diffSign])

/-- Injectivity of the hyperbolic, co-hyperbolic, and doubly-hyperbolic trig realizations. -/
theorem injective_trigLimitLieHoms (z₀ : ℂ) :
    Function.Injective (trigHyperbolicLieHom z₀) ∧
    Function.Injective (trigCoHyperbolicLieHom z₀) ∧
    Function.Injective (trigDoublyHyperbolicLieHom z₀) :=
  ⟨(trigBasis z₀).injective (by simp), (trigBasis z₀).injective (by simp),
    (trigBasis z₀).injective (by simp)⟩

/-- Trigonometric Witt realization of CK type `t` arising from `{nd, cd, sd}` as `k → 0⁺`. -/
noncomputable def trigTable4LieHom (t : CKType) (z₀ : ℂ) : NormalizedCKLie ℂ t →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  match t with
  | .elliptic => trigEllipticLieHom z₀
  | .hyperbolic =>
      (trigBasis z₀).lieHom 1 1 1 0 2 1 (by decide) (by simp [ValidCoeff, trigBasis, diffSign])
  | .coHyperbolic =>
      (trigBasis z₀).lieHom I I (-1) 0 2 1 (by decide) (by simp [ValidCoeff, trigBasis, diffSign])
  | .doublyHyperbolic => trigDoublyHyperbolicLieHom z₀

/-- Injectivity of `trigTable4LieHom` for every CK type. -/
theorem injective_trigTable4LieHom (t : CKType) (z₀ : ℂ) :
    Function.Injective (trigTable4LieHom t z₀) := by
  cases t with
  | elliptic => exact injective_trigEllipticLieHom z₀
  | hyperbolic => dsimp only [trigTable4LieHom]; exact (trigBasis z₀).injective (by simp)
  | coHyperbolic => dsimp only [trigTable4LieHom]; exact (trigBasis z₀).injective (by simp)
  | doublyHyperbolic => exact (injective_trigLimitLieHoms z₀).2.2

/-- Errata counterexample: literal Table 4 Row 4 limit `(sin z ∂, -∂, cos z ∂)` fails
`[P₁, P₂] = -J`. -/
theorem table4_row4_literal_trig_not_doublyHyperbolic (z₀ : ℂ) :
    ⁅(-1 : meromorphicGerms ℂ z₀) • (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)),
      meromorphicGerms.mk Complex.cos (Complex.analyticAt_cos (x := z₀)).meromorphicAt •
        (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀))⁆ ≠
      -(meromorphicGerms.mk Complex.sin (Complex.analyticAt_sin (x := z₀)).meromorphicAt •
        (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀))) :=
  literal_row4_contra (a := -1) (b := (trigBasis z₀).u) (c := (trigBasis z₀).v)
    (by
      have hu := (trigBasis z₀).hu
      rw [show (trigBasis z₀).s = -1 from rfl, neg_one_smul] at hu
      rw [Derivation.map_neg, Derivation.map_one_eq_zero, hu]; ring)
    fun h0 ↦ one_ne_zero
    (Fintype.linearIndependent_iff.mp (trigBasis z₀).linearIndependent ![0, 0, 1]
      (by simpa [Fin.sum_univ_three] using h0) 2)

/-! #### Divergence as `k → 0⁺` for `{nc, sc, dc}` and `{ns, cs, ds}` -/

private theorem tendsto_norm_div_atTop {F : Filter ℝ} {c : ℂ} (hc : c ≠ 0)
    {num den : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hnum : Tendsto num F (𝓝 L)) (hden : Tendsto den F (𝓝[>] 0)) :
    Tendsto (fun k ↦ ‖c * ((num k / den k : ℝ) : ℂ)‖) F atTop := by
  have hprod : Tendsto (fun k ↦ (den k)⁻¹ * |num k|) F atTop :=
    (tendsto_inv_nhdsGT_zero.comp hden).atTop_mul_pos (abs_pos.mpr hL) hnum.abs
  refine (hprod.const_mul_atTop (norm_pos_iff.mpr hc)).congr' ?_
  filter_upwards [hden.eventually self_mem_nhdsWithin] with k hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk, div_eq_inv_mul]

private theorem tendsto_mul_compModulus_nhdsGT_zero :
    Tendsto (fun k : ℝ ↦ k * √(1 - k ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0)
      (𝓝 0)).mul tendsto_compModulus_nhdsGT_zero
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk
    exact mul_pos hk.1 (Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2]))

/-- As `k → 0⁺`, `‖c * (dc(x; k) / k)‖ → +∞` whenever `cos x ≠ 0`. -/
theorem tendsto_norm_realDc_div_nhdsGT_zero {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : Real.cos x ≠ 0) :
    Tendsto (fun k : ℝ ↦ ‖c * ((realDc k x / k : ℝ) : ℂ)‖) (𝓝[>] 0) atTop :=
  tendsto_norm_div_atTop hc (inv_ne_zero hx) (tendsto_realJacobiDc_nhdsGT_zero hx) tendsto_id
/-- As `k → 0⁺`, `‖c * (nc(x; k) / k)‖ → +∞` whenever `cos x ≠ 0`. -/
theorem tendsto_norm_realNc_div_nhdsGT_zero {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : Real.cos x ≠ 0) :
    Tendsto (fun k : ℝ ↦ ‖c * ((realNc k x / k : ℝ) : ℂ)‖) (𝓝[>] 0) atTop :=
  tendsto_norm_div_atTop hc (inv_ne_zero hx) (tendsto_realJacobiNc_nhdsGT_zero hx) tendsto_id
/-- As `k → 0⁺`, `‖c * (ns(x; k) / k)‖ → +∞` whenever `sin x ≠ 0`. -/
theorem tendsto_norm_realNs_div_nhdsGT_zero {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : Real.sin x ≠ 0) :
    Tendsto (fun k : ℝ ↦ ‖c * ((realNs k x / k : ℝ) : ℂ)‖) (𝓝[>] 0) atTop :=
  tendsto_norm_div_atTop hc (inv_ne_zero hx) (tendsto_realJacobiNs_nhdsGT_zero hx) tendsto_id
/-- As `k → 0⁺`, `‖c * (ds(x; k) / (k √(1 - k²)))‖ → +∞` whenever `sin x ≠ 0`. -/
theorem tendsto_norm_realDs_div_nhdsGT_zero {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : Real.sin x ≠ 0) :
    Tendsto (fun k : ℝ ↦ ‖c * ((realDs k x / (k * √(1 - k ^ 2)) : ℝ) : ℂ)‖) (𝓝[>] 0) atTop :=
  tendsto_norm_div_atTop hc (inv_ne_zero hx)
    (tendsto_realJacobiDs_nhdsGT_zero hx) tendsto_mul_compModulus_nhdsGT_zero

/-! ### Case 2 (`k → 1⁻`, `ω → 0⁺`): Hyperbolic Limits, Realizations & Divergence -/

private theorem one_div_cosh_ne_zero (x : ℝ) : (1 / Real.cosh x) ≠ 0 :=
  div_ne_zero one_ne_zero (Real.cosh_pos x).ne'
private theorem tanh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.tanh x ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero (Real.sinh_eq_zero.not.mpr hx) (Real.cosh_pos x).ne'
private lemma tanh_div_sech (x : ℝ) : Real.tanh x / (1 / Real.cosh x) = Real.sinh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos x).ne']
private lemma sech_div_tanh (x : ℝ) : (1 / Real.cosh x) / Real.tanh x = (Real.sinh x)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos x).ne']

/-- As `k → 1⁻`, `√(1 - k²)` approaches `0` through positive values. -/
theorem tendsto_compModulus_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ √(1 - k ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1)
        (𝓝 1)).pow 2)).sqrt
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
    exact Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2])

private theorem tendsto_mul_compModulus_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ k * √(1 - k ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1)
      (𝓝 1)).mul (tendsto_compModulus_nhdsLT_one.mono_right nhdsWithin_le_nhds)
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
    exact mul_pos hk.1 (Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2]))

/-- As `k → 1⁻`, `dc(x; k) → 1`. -/
theorem tendsto_realJacobiDc_nhdsLT_one (x : ℝ) : Tendsto (fun k ↦ realDc k x) (𝓝[<] 1) (𝓝 1) :=
  tDiv (tendsto_jacobiDn_nhdsLT_one x) (tendsto_jacobiCn_nhdsLT_one x)
    (one_div_cosh_ne_zero x) (div_self (one_div_cosh_ne_zero x))
/-- As `k → 1⁻`, `nc(x; k) → cosh x`. -/
theorem tendsto_realJacobiNc_nhdsLT_one (x : ℝ) :
    Tendsto (fun k ↦ realNc k x) (𝓝[<] 1) (𝓝 (Real.cosh x)) := by
  simpa using (tendsto_jacobiCn_nhdsLT_one x).inv₀ (one_div_cosh_ne_zero x)
/-- As `k → 1⁻`, `sc(x; k) → sinh x`. -/
theorem tendsto_realJacobiSc_nhdsLT_one (x : ℝ) :
    Tendsto (fun k ↦ realSc k x) (𝓝[<] 1) (𝓝 (Real.sinh x)) :=
  tDiv (tendsto_jacobiSn_nhdsLT_one x) (tendsto_jacobiCn_nhdsLT_one x)
    (one_div_cosh_ne_zero x) (tanh_div_sech x)
/-- As `k → 1⁻`, `nd(x; k) → cosh x`. -/
theorem tendsto_realJacobiNd_nhdsLT_one (x : ℝ) :
    Tendsto (fun k ↦ realNd k x) (𝓝[<] 1) (𝓝 (Real.cosh x)) := by
  simpa using (tendsto_jacobiDn_nhdsLT_one x).inv₀ (one_div_cosh_ne_zero x)
/-- As `k → 1⁻`, `cd(x; k) → 1`. -/
theorem tendsto_realJacobiCd_nhdsLT_one (x : ℝ) : Tendsto (fun k ↦ realCd k x) (𝓝[<] 1) (𝓝 1) :=
  tDiv (tendsto_jacobiCn_nhdsLT_one x) (tendsto_jacobiDn_nhdsLT_one x)
    (one_div_cosh_ne_zero x) (div_self (one_div_cosh_ne_zero x))
/-- As `k → 1⁻`, `sd(x; k) → sinh x`. -/
theorem tendsto_realJacobiSd_nhdsLT_one (x : ℝ) :
    Tendsto (fun k ↦ realSd k x) (𝓝[<] 1) (𝓝 (Real.sinh x)) :=
  tDiv (tendsto_jacobiSn_nhdsLT_one x) (tendsto_jacobiDn_nhdsLT_one x)
    (one_div_cosh_ne_zero x) (tanh_div_sech x)
/-- For `x ≠ 0`, `cs(x; k) → (sinh x)⁻¹` as `k → 1⁻`. -/
theorem tendsto_realJacobiCs_nhdsLT_one {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k ↦ realCs k x) (𝓝[<] 1) (𝓝 (Real.sinh x)⁻¹) :=
  tDiv (tendsto_jacobiCn_nhdsLT_one x) (tendsto_jacobiSn_nhdsLT_one x)
    (tanh_ne_zero_of_ne_zero hx) (sech_div_tanh x)
/-- For `x ≠ 0`, `ds(x; k) → (sinh x)⁻¹` as `k → 1⁻`. -/
theorem tendsto_realJacobiDs_nhdsLT_one {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k ↦ realDs k x) (𝓝[<] 1) (𝓝 (Real.sinh x)⁻¹) :=
  tDiv (tendsto_jacobiDn_nhdsLT_one x) (tendsto_jacobiSn_nhdsLT_one x)
    (tanh_ne_zero_of_ne_zero hx) (sech_div_tanh x)

/-- Complex trigonometric-to-hyperbolic identity `-i sin(i x) / cos(i x) = tanh x`. -/
theorem complex_neg_I_mul_sin_div_cos_mul_I (x : ℝ) :
    -I * (Complex.sin (I * (x : ℂ)) / Complex.cos (I * (x : ℂ))) = (Real.tanh x : ℂ) := by
  rw [mul_comm I (x : ℂ), Complex.sin_mul_I, Complex.cos_mul_I, Real.tanh_eq_sinh_div_cosh]
  push_cast
  calc -I * (Complex.sinh (x : ℂ) * I / Complex.cosh (x : ℂ))
      = -(I * I) * (Complex.sinh (x : ℂ) / Complex.cosh (x : ℂ)) := by ring
    _ = Complex.sinh (x : ℂ) / Complex.cosh (x : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
/-- Complex trigonometric-to-hyperbolic identity `1 / cos(i x) = (cosh x)⁻¹`. -/
theorem complex_one_div_cos_mul_I (x : ℝ) :
    1 / Complex.cos (I * (x : ℂ)) = ((Real.cosh x)⁻¹ : ℂ) := by
  rw [mul_comm I (x : ℂ), Complex.cos_mul_I]; simp
/-- Errata witness: `sech 1 ≠ tanh 1`, refuting literal `lim_{k'→1} cn(z; k') = tanh z`. -/
theorem line616_errata_sech_ne_tanh : (Real.cosh 1)⁻¹ ≠ Real.tanh 1 := by
  intro h; have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsinh : 1 < Real.sinh 1 := by
    rw [Real.sinh_eq, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by linarith)
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, inv_eq_one_div, div_eq_div_iff (Real.cosh_pos 1).ne'
    (Real.cosh_pos 1).ne'] at h
  linarith [mul_right_cancel₀ (Real.cosh_pos 1).ne'
    (by linarith : 1 * Real.cosh 1 = Real.sinh 1 * Real.cosh 1)]
/-- Errata witness: `cn(1; k) → (cosh 1)⁻¹ ≠ tanh 1` as `k → 1⁻` (`CK_ijtp.tex:616`). -/
theorem not_tendsto_jacobiCn_nhdsLT_one_tanh :
    ¬ Tendsto (fun k ↦ jacobiCn k 1) (𝓝[<] 1) (𝓝 (Real.tanh 1)) := fun h ↦
  line616_errata_sech_ne_tanh <| by
    rw [inv_eq_one_div]; exact tendsto_nhds_unique (tendsto_jacobiCn_nhdsLT_one 1) h

private theorem tCDivK₁ {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f (𝓝[<] 1) (𝓝 L)) (c : ℂ) :
    Tendsto (fun k : ℝ ↦ c * (f k : ℂ) / (k : ℂ)) (𝓝[<] 1) (𝓝 (c * (L : ℂ))) := by
  have hk : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[<] 1) (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa [Pi.div_def] using (tCMul hf c).div (by simpa using hk) one_ne_zero

/-- Generator triple `(J, P₁, P₂)` of the `{nc, sc, dc}` family (Table 2; repaired Row 2). -/
@[expose] noncomputable def table2RealTriple (t : CKType) (k x : ℝ) : ℂ × ℂ × ℂ :=
  let dc := (realDc k x : ℂ); let nc := (realNc k x : ℂ)
  let sc := (realSc k x : ℂ); let γ := (k : ℂ)
  match t with
  | .elliptic => (I * dc / γ, nc / γ, I * sc) | .hyperbolic => (I * dc / γ, -sc, -I * nc / γ)
  | .coHyperbolic => (dc / γ, nc / γ, sc) | .doublyHyperbolic => (dc / γ, I * nc / γ, I * sc)

/-- Hyperbolic limit triple for the `{nc, sc, dc}` family as `k → 1⁻`. -/
@[expose] noncomputable def table2HypLimit (t : CKType) (x : ℝ) : ℂ × ℂ × ℂ :=
  match t with
  | .elliptic => (I, (Real.cosh x : ℂ), I * (Real.sinh x : ℂ))
  | .hyperbolic => (I, -(Real.sinh x : ℂ), -I * (Real.cosh x : ℂ))
  | .coHyperbolic => (1, (Real.cosh x : ℂ), (Real.sinh x : ℂ))
  | .doublyHyperbolic => (1, I * (Real.cosh x : ℂ), I * (Real.sinh x : ℂ))

/-- Pointwise `k → 1⁻` convergence of the `{nc, sc, dc}` generator triples. -/
theorem tendsto_table2RealTriple_nhdsLT_one (t : CKType) (x : ℝ) :
    Tendsto (fun k ↦ table2RealTriple t k x) (𝓝[<] 1) (𝓝 (table2HypLimit t x)) := by
  let f := @tCDivK₁; let m := @tCMul (𝓝[<] 1)
  have hd := tendsto_realJacobiDc_nhdsLT_one x; have hn := tendsto_realJacobiNc_nhdsLT_one x
  have hs := tendsto_realJacobiSc_nhdsLT_one x
  cases t with
  | elliptic =>
      simpa [table2RealTriple, table2HypLimit] using tTriple (f hd I) (f hn 1) (m hs I)
  | hyperbolic =>
      simpa [table2RealTriple, table2HypLimit] using tTriple (f hd I) (m hs (-1)) (f hn (-I))
  | coHyperbolic =>
      simpa [table2RealTriple, table2HypLimit] using tTriple (f hd 1) (f hn 1) (m hs 1)
  | doublyHyperbolic =>
      simpa [table2RealTriple, table2HypLimit] using tTriple (f hd 1) (f hn I) (m hs I)

/-- Hyperbolic limit triple for the `{nd, cd, sd}` family as `k → 1⁻`. -/
@[expose] noncomputable def table4HypLimit (t : CKType) (x : ℝ) : ℂ × ℂ × ℂ :=
  match t with
  | .elliptic => (-(Real.cosh x : ℂ), I, I * (Real.sinh x : ℂ))
  | .hyperbolic => ((Real.cosh x : ℂ), (Real.sinh x : ℂ), 1)
  | .coHyperbolic => (I * (Real.cosh x : ℂ), I * (Real.sinh x : ℂ), -1)
  | .doublyHyperbolic => ((Real.sinh x : ℂ), -I * (Real.cosh x : ℂ), I)

/-- Pointwise `k → 1⁻` convergence of the `{nd, cd, sd}` generator triples. -/
theorem tendsto_table4RealTriple_nhdsLT_one (t : CKType) (x : ℝ) :
    Tendsto (fun k ↦ table4RealTriple t k x) (𝓝[<] 1) (𝓝 (table4HypLimit t x)) := by
  let m := @tCMul (𝓝[<] 1)
  have hn := tendsto_realJacobiNd_nhdsLT_one x; have hc := tendsto_realJacobiCd_nhdsLT_one x
  have hs := tendsto_realJacobiSd_nhdsLT_one x
  cases t with
  | elliptic =>
      simpa [table4RealTriple, table4HypLimit] using tTriple (m hn (-1)) (m hc I) (m hs I)
  | hyperbolic =>
      simpa [table4RealTriple, table4HypLimit] using tTriple (m hn 1) (m hs 1) (m hc 1)
  | coHyperbolic =>
      simpa [table4RealTriple, table4HypLimit] using tTriple (m hn I) (m hs I) (m hc (-1))
  | doublyHyperbolic =>
      simpa [table4RealTriple, table4HypLimit] using tTriple (m hs 1) (m hn (-I)) (m hc I)

/-! #### Hyperbolic Witt Realizations (`k → 1⁻`) -/

/-- Hyperbolic Witt realization of the elliptic CK-algebra `(I ∂, cosh z ∂, I sinh z ∂)`. -/
noncomputable def hypEllipticLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .elliptic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (hypBasis z₀).lieHom I 1 I 0 1 2 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])
/-- Injectivity of `hypEllipticLieHom`. -/
theorem injective_hypEllipticLieHom (z₀ : ℂ) : Function.Injective (hypEllipticLieHom z₀) :=
  (hypBasis z₀).injective (by simp)
/-- Hyperbolic Witt realization of the hyperbolic CK-algebra `(I ∂, -sinh z ∂, -I cosh z ∂)`. -/
noncomputable def hypHyperbolicLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .hyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (hypBasis z₀).lieHom I (-1) (-I) 0 2 1 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])
/-- Hyperbolic Witt realization of the co-hyperbolic CK-algebra `(∂, cosh z ∂, sinh z ∂)`. -/
noncomputable def hypCoHyperbolicLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .coHyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (hypBasis z₀).lieHom 1 1 1 0 1 2 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])
/-- Hyperbolic Witt realization of the doubly-hyperbolic CK-algebra
`(∂, I cosh z ∂, I sinh z ∂)`. -/
noncomputable def hypDoublyHyperbolicLieHom (z₀ : ℂ) : NormalizedCKLie ℂ .doublyHyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  (hypBasis z₀).lieHom 1 I I 0 1 2 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])

/-- Injectivity of the hyperbolic, co-hyperbolic, and doubly-hyperbolic hyp realizations. -/
theorem injective_hypLimitLieHoms (z₀ : ℂ) :
    Function.Injective (hypHyperbolicLieHom z₀) ∧
    Function.Injective (hypCoHyperbolicLieHom z₀) ∧
    Function.Injective (hypDoublyHyperbolicLieHom z₀) :=
  ⟨(hypBasis z₀).injective (by simp), (hypBasis z₀).injective (by simp),
    (hypBasis z₀).injective (by simp)⟩

/-- Hyperbolic Witt realization of CK type `t` arising from `{nd, cd, sd}` as `k → 1⁻`. -/
noncomputable def hypTable4LieHom (t : CKType) (z₀ : ℂ) : NormalizedCKLie ℂ t →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  match t with
  | .elliptic =>
      (hypBasis z₀).lieHom (-1) I I 1 0 2 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])
  | .hyperbolic =>
      (hypBasis z₀).lieHom 1 1 1 1 2 0 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])
  | .coHyperbolic =>
      (hypBasis z₀).lieHom I I (-1) 1 2 0 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])
  | .doublyHyperbolic =>
      (hypBasis z₀).lieHom 1 (-I) I 2 1 0 (by decide) (by simp [ValidCoeff, hypBasis, diffSign])

/-- Injectivity of `hypTable4LieHom` for every CK type. -/
theorem injective_hypTable4LieHom (t : CKType) (z₀ : ℂ) :
    Function.Injective (hypTable4LieHom t z₀) := by
  cases t <;> dsimp only [hypTable4LieHom] <;> exact (hypBasis z₀).injective (by simp)

/-- Errata counterexample: literal Table 4 Row 4 `k → 1⁻` limit `(sinh z ∂, -cosh z ∂, ∂)`
fails `[P₁, P₂] = -J`. -/
theorem table4_row4_literal_hyp_not_doublyHyperbolic (z₀ : ℂ) :
    ⁅-(meromorphicGerms.mk Complex.cosh (Complex.analyticAt_cosh (x := z₀)).meromorphicAt) •
        (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)),
      (1 : meromorphicGerms ℂ z₀) • (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀))⁆ ≠
      -(meromorphicGerms.mk Complex.sinh (Complex.analyticAt_sinh (x := z₀)).meromorphicAt •
        (meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀))) :=
  literal_row4_contra (a := -(hypBasis z₀).u) (b := 1) (c := (hypBasis z₀).v)
    (by
      have hu := (hypBasis z₀).hu
      rw [show (hypBasis z₀).s = 1 from rfl, one_smul] at hu
      rw [Derivation.map_one_eq_zero, Derivation.map_neg, hu]; ring)
    fun h0 ↦ one_ne_zero
    (Fintype.linearIndependent_iff.mp (hypBasis z₀).linearIndependent ![0, 0, 1]
      (by simpa [Fin.sum_univ_three] using h0) 2)

/-! #### Divergence as `k → 1⁻`, Prohibited Regimes, and Remark 5 -/

/-- As `k → 1⁻`, `‖c * (dn(x; k) / √(1 - k²))‖ → +∞`. -/
theorem tendsto_norm_jacobiDn_div_omega_nhdsLT_one {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    Tendsto (fun k : ℝ ↦ ‖c * ((jacobiDn k x / √(1 - k ^ 2) : ℝ) : ℂ)‖) (𝓝[<] 1) atTop :=
  tendsto_norm_div_atTop hc (one_div_cosh_ne_zero x)
    (tendsto_jacobiDn_nhdsLT_one x) tendsto_compModulus_nhdsLT_one
/-- As `k → 1⁻`, `‖c * (cn(x; k) / √(1 - k²))‖ → +∞`. -/
theorem tendsto_norm_jacobiCn_div_omega_nhdsLT_one {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    Tendsto (fun k : ℝ ↦ ‖c * ((jacobiCn k x / √(1 - k ^ 2) : ℝ) : ℂ)‖) (𝓝[<] 1) atTop :=
  tendsto_norm_div_atTop hc (one_div_cosh_ne_zero x)
    (tendsto_jacobiCn_nhdsLT_one x) tendsto_compModulus_nhdsLT_one
/-- As `k → 1⁻`, `‖c * (cs(x; k) / √(1 - k²))‖ → +∞` whenever `x ≠ 0`. -/
theorem tendsto_norm_realCs_div_omega_nhdsLT_one {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℝ ↦ ‖c * ((realCs k x / √(1 - k ^ 2) : ℝ) : ℂ)‖) (𝓝[<] 1) atTop :=
  tendsto_norm_div_atTop hc (inv_ne_zero (Real.sinh_eq_zero.not.mpr hx))
    (tendsto_realJacobiCs_nhdsLT_one hx) tendsto_compModulus_nhdsLT_one
/-- As `k → 1⁻`, `‖c * (ds(x; k) / (k √(1 - k²)))‖ → +∞` whenever `x ≠ 0`. -/
theorem tendsto_norm_realDs_div_nhdsLT_one {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℝ ↦ ‖c * ((realDs k x / (k * √(1 - k ^ 2)) : ℝ) : ℂ)‖) (𝓝[<] 1) atTop :=
  tendsto_norm_div_atTop hc (inv_ne_zero (Real.sinh_eq_zero.not.mpr hx))
    (tendsto_realJacobiDs_nhdsLT_one hx) tendsto_mul_compModulus_nhdsLT_one

/-- In every CK type of Table 2 (`{nc, sc, dc}`), generator norms diverge as `k → 0⁺`. -/
theorem table2_no_limit_nhdsGT_zero (t : CKType) : ∃ x : ℝ,
    Tendsto (fun k ↦ max ‖(table2RealTriple t k x).1‖
      (max ‖(table2RealTriple t k x).2.1‖ ‖(table2RealTriple t k x).2.2‖))
      (𝓝[>] 0) atTop := by
  refine ⟨0, ?_⟩
  cases t <;> refine tendsto_atTop_mono (fun k ↦ ?_)
    (tendsto_norm_realDc_div_nhdsGT_zero one_ne_zero (by simp : Real.cos 0 ≠ 0)) <;>
    simp [table2RealTriple]

/-- In every CK type of Eqs. (19)–(23) (`{sn, cn, dn}`), generator norms diverge as `k → 1⁻`. -/
theorem snCnDn_no_limit_nhdsLT_one (t : CKType) : ∃ x : ℝ,
    Tendsto (fun k ↦ max ‖(snCnDnRealTriple t k x).1‖
      (max ‖(snCnDnRealTriple t k x).2.1‖ ‖(snCnDnRealTriple t k x).2.2‖))
      (𝓝[<] 1) atTop := by
  refine ⟨0, ?_⟩
  cases t <;> refine tendsto_atTop_mono (fun k ↦ ?_)
    (tendsto_norm_jacobiDn_div_omega_nhdsLT_one one_ne_zero 0) <;>
    simp [snCnDnRealTriple]

/-- Generator triple `(J, P₁, P₂)` of the `{ns, cs, ds}` family (Table 3; repaired Rows 2 & 4). -/
@[expose] noncomputable def table3RealTriple (t : CKType) (k x : ℝ) : ℂ × ℂ × ℂ :=
  let ns := (realNs k x : ℂ); let cs := (realCs k x : ℂ)
  let ds := (realDs k x : ℂ); let γ := (k : ℂ); let ω := (√(1 - k ^ 2) : ℂ)
  match t with
  | .elliptic => (I * ns / γ, I * cs / ω, ds / (γ * ω))
  | .hyperbolic => (ds / (γ * ω), ns / γ, cs / ω)
  | .coHyperbolic => (cs / ω, ds / (γ * ω), ns / γ)
  | .doublyHyperbolic => (-ns / γ, cs / ω, ds / (γ * ω))

/-- Remark 5: in every CK type of Table 3 (`{ns, cs, ds}`), generator norms diverge both as
`k → 0⁺` and as `k → 1⁻`, leaving no finite trigonometric or hyperbolic limit realization. -/
theorem table3_purely_elliptic_no_limits (t : CKType) : ∃ x : ℝ,
    Tendsto (fun k ↦ max ‖(table3RealTriple t k x).1‖
      (max ‖(table3RealTriple t k x).2.1‖ ‖(table3RealTriple t k x).2.2‖)) (𝓝[>] 0) atTop ∧
    Tendsto (fun k ↦ max ‖(table3RealTriple t k x).1‖
      (max ‖(table3RealTriple t k x).2.1‖ ‖(table3RealTriple t k x).2.2‖)) (𝓝[<] 1) atTop := by
  refine ⟨1, ?_, ?_⟩
  · have hsin : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne'
    have hds := tendsto_norm_realDs_div_nhdsGT_zero one_ne_zero hsin
    cases t <;> refine tendsto_atTop_mono (fun k ↦ ?_) hds <;>
      simp [table3RealTriple, Complex.ofReal_div, Complex.ofReal_mul]
  · have hds := tendsto_norm_realDs_div_nhdsLT_one one_ne_zero one_ne_zero
    cases t <;> refine tendsto_atTop_mono (fun k ↦ ?_) hds <;>
      simp [table3RealTriple, Complex.ofReal_div, Complex.ofReal_mul]

end

end Papers.arxiv_2512_00064
