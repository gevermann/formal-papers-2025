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

public import Papers.arxiv_2512_00064.WittElliptic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Coordinate Pushforwards, Lawden Theta Functions, and Modular Generators `{P, Q}`

Formalizes the coordinate pullback/pushforward infrastructure on `meromorphicGerms` and the
Appendix of Chakraborty (`arXiv:2512.00064v1`, `CK_ijtp.tex:643-683`):
- `derivPushforwardEquiv`, `scaleAlgEquiv`, and `scaleWittEquiv` pushing forward meromorphic
  derivations and Witt fields under coordinate scaling `ζ = c * z` (`c ≠ 0`).
- Lawden's four theta functions `lawdenTheta₁`..`lawdenTheta₄` linked to Mumford's `θ₁₁`..`θ₀₁`,
  Jacobi quotient & `q`-product formulas `jacobi_lawden_formulas` and `jacobi_q_products`, and the
  Appendix line-650 `Θ₁`/`Θ₃` typo witness `appendix_line650_theta1_ne_theta3`.
- Modular group generators `modGenP` and `modGenQ` (`closure_modGenP_modGenQ`) and the
  column-ratio Möbius action `colMobiusUpper` (`CK_ijtp.tex:666-683`).
-/

namespace Papers.arxiv_2512_00064

public section

open Complex Filter Matrix
open TauCeti (meromorphicGerms)
open scoped MatrixGroups Real Topology UpperHalfPlane

/-! ### Coordinate Pullback and Pushforward Equivalences on `meromorphicGerms` -/

section CoordinatePushforward

/-- Pushforward Lie-algebra equivalence `Derivation ℂ A A ≃ₗ⁅ℂ⁆ Derivation ℂ B B` induced by an
algebra equivalence `e : A ≃ₐ[ℂ] B`. -/
def derivPushforwardEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) : Derivation ℂ A A ≃ₗ⁅ℂ⁆ Derivation ℂ B B where
  toFun D :=
    { toFun := fun b ↦ e (D (e.symm b))
      map_add' := fun b₁ b₂ ↦ by simp
      map_smul' := fun r b ↦ by simp
      map_one_eq_zero' := by simp
      leibniz' := fun b₁ b₂ ↦ by simp [D.leibniz, smul_eq_mul] }
  invFun D :=
    { toFun := fun a ↦ e.symm (D (e a))
      map_add' := fun a₁ a₂ ↦ by simp
      map_smul' := fun r a ↦ by simp
      map_one_eq_zero' := by simp
      leibniz' := fun a₁ a₂ ↦ by simp [D.leibniz, smul_eq_mul] }
  left_inv D := by ext a; simp
  right_inv D := by ext b; simp
  map_add' _ _ := by ext b; simp
  map_smul' _ _ := by ext b; simp
  map_lie' {D₁ D₂} := by ext b; simp [Derivation.commutator_apply]

@[simp] theorem derivPushforwardEquiv_apply {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (D : Derivation ℂ A A) (b : B) :
    derivPushforwardEquiv e D b = e (D (e.symm b)) := by rfl

@[simp] theorem derivPushforwardEquiv_wittField {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (D : Derivation ℂ A A) (f : A) :
    derivPushforwardEquiv e (wittField D f) = wittField (derivPushforwardEquiv e D) (e f) := by
  ext b; simp [wittField_apply]

private lemma analyticAt_const_mul (c z₀ : ℂ) : AnalyticAt ℂ (fun z ↦ c * z) z₀ :=
  analyticAt_const.mul analyticAt_id

private noncomputable def scaleHom (c : ℂ) (hc : c ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z ↦ c * z
  invFun := fun z ↦ c⁻¹ * z
  source := Set.univ
  target := Set.univ
  map_source' := fun _ _ ↦ Set.mem_univ _
  map_target' := fun _ _ ↦ Set.mem_univ _
  left_inv' := fun z _ ↦ by simp [inv_mul_cancel_left₀ hc]
  right_inv' := fun z _ ↦ by simp [mul_inv_cancel_left₀ hc]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_const.mul continuous_id).continuousOn
  continuousOn_invFun := (continuous_const.mul continuous_id).continuousOn

private lemma mem_scaleHom_source (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) :
    z₀ ∈ (scaleHom c hc).source := Set.mem_univ z₀

private lemma tendsto_const_mul_nhdsNE (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) :
    Tendsto (fun z : ℂ ↦ c * z) (𝓝[≠] z₀) (𝓝[≠] (c * z₀)) :=
  (scaleHom c hc).tendsto_nhdsNE (mem_scaleHom_source c hc z₀)

/-- `ℂ`-algebra equivalence `meromorphicGerms ℂ (c * z₀) ≃ₐ[ℂ] meromorphicGerms ℂ z₀` given by
pullback along `z ↦ c * z` (`c ≠ 0`). -/
noncomputable def scaleAlgEquiv (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) :
    meromorphicGerms ℂ (c * z₀) ≃ₐ[ℂ] meromorphicGerms ℂ z₀ :=
  let e := scaleHom c hc
  have hz : z₀ ∈ e.source := mem_scaleHom_source c hc z₀
  have he : AnalyticAt ℂ e z₀ := analyticAt_const_mul c z₀
  have he' : AnalyticAt ℂ e.symm (e z₀) := analyticAt_const_mul c⁻¹ (e z₀)
  { (e.meromorphicGermsEquiv hz he he' :
      meromorphicGerms ℂ (c * z₀) ≃+* meromorphicGerms ℂ z₀) with
    commutes' := fun r ↦ by
      change (e.meromorphicGermsEquiv hz he he') (algebraMap ℂ _ r) = _
      rw [OpenPartialHomeomorph.meromorphicGermsEquiv_apply, meromorphicGerms.pullback_algebraMap] }

private lemma scaleAlgEquiv_apply (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ)
    (φ : meromorphicGerms ℂ (c * z₀)) :
    scaleAlgEquiv c hc z₀ φ =
      meromorphicGerms.pullback (fun z ↦ c * z) (analyticAt_const_mul c z₀) rfl
        (tendsto_const_mul_nhdsNE c hc z₀) φ := by
  dsimp only [scaleAlgEquiv]
  exact OpenPartialHomeomorph.meromorphicGermsEquiv_apply (scaleHom c hc)
    (mem_scaleHom_source c hc z₀) (analyticAt_const_mul c z₀)
    (analyticAt_const_mul c⁻¹ ((scaleHom c hc) z₀)) φ

theorem scaleAlgEquiv_mk (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f (c * z₀)) (hg : MeromorphicAt g z₀)
    (heq : ∀ᶠ z in 𝓝[≠] z₀, f (c * z) = g z) :
    scaleAlgEquiv c hc z₀ (meromorphicGerms.mk f hf) = meromorphicGerms.mk g hg := by
  rw [scaleAlgEquiv_apply, meromorphicGerms.pullback_mk]
  exact meromorphicGerms.mk_eq_mk_iff.mpr heq

theorem scaleAlgEquiv_symm_eq_of_mk (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) {f g : ℂ → ℂ}
    (hf : MeromorphicAt f (c * z₀)) (hg : MeromorphicAt g z₀)
    (heq : ∀ᶠ z in 𝓝[≠] z₀, f (c * z) = g z) :
    (scaleAlgEquiv c hc z₀).symm (meromorphicGerms.mk g hg) = meromorphicGerms.mk f hf :=
  (scaleAlgEquiv c hc z₀).symm_apply_eq.mpr (scaleAlgEquiv_mk c hc z₀ hf hg heq).symm

/-- Pushforward Lie equivalence of meromorphic derivations under `ζ = c * z`. -/
noncomputable def scaleWittEquiv (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) :
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) ≃ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ (c * z₀)) (meromorphicGerms ℂ (c * z₀)) :=
  derivPushforwardEquiv (scaleAlgEquiv c hc z₀).symm

@[simp] theorem scaleWittEquiv_derivation (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ) :
    scaleWittEquiv c hc z₀ meromorphicGerms.derivation =
      c • (meromorphicGerms.derivation (𝕜 := ℂ) (a := c * z₀)) := by
  apply Derivation.ext
  intro φ
  have h1 : meromorphicGerms.derivation (scaleAlgEquiv c hc z₀ φ) =
      c • scaleAlgEquiv c hc z₀ (meromorphicGerms.derivation φ) := by
    rw [scaleAlgEquiv_apply, meromorphicGerms.derivation_pullback, scaleAlgEquiv_apply]
    have hder : meromorphicGerms.mk (deriv fun z : ℂ ↦ c * z)
        (analyticAt_const_mul c z₀).meromorphicAt.deriv =
        algebraMap ℂ (meromorphicGerms ℂ z₀) c := by
      rw [← mul_one (algebraMap ℂ (meromorphicGerms ℂ z₀) c), ← Algebra.smul_def,
        ← meromorphicGerms.mk_one, ← meromorphicGerms.mk_smul, meromorphicGerms.mk_eq_mk_iff]
      exact .of_forall fun z ↦ by simp
    rw [hder, Algebra.smul_def, mul_comm]
  have h2 := congrArg (scaleAlgEquiv c hc z₀).symm h1
  rw [map_smul, (scaleAlgEquiv c hc z₀).symm_apply_apply] at h2
  rw [scaleWittEquiv, derivPushforwardEquiv_apply, AlgEquiv.symm_symm]
  exact h2

@[simp] theorem scaleWittEquiv_meroWittField (c : ℂ) (hc : c ≠ 0) (z₀ : ℂ)
    (f : meromorphicGerms ℂ z₀) :
    scaleWittEquiv c hc z₀ (meroWittField z₀ f) =
      meroWittField (c * z₀) (c • (scaleAlgEquiv c hc z₀).symm f) := by
  rw [scaleWittEquiv, meroWittField_def, derivPushforwardEquiv_wittField,
    ← scaleWittEquiv, scaleWittEquiv_derivation, meroWittField_def, wittField_def, wittField_def,
    smul_assoc, smul_comm c ((scaleAlgEquiv c hc z₀).symm f)]

end CoordinatePushforward

/-! ### Appendix: Lawden Theta Functions and `SL(2, ℤ)` Generators `{P, Q}` -/

section AppendixLawdenModular
open PaperLib.UpperHalfPlane

/-- Lawden's first theta function `Θ₁(u | τ) = 2 ∑_{n≥0} (-1)^n q^{(n+1/2)²} sin((2n+1) u)`
(`CK_ijtp.tex:648`). -/
noncomputable def lawdenTheta₁ (τ : ℍ) (u : ℂ) : ℂ :=
  2 * ∑' n : ℕ, (-1 : ℂ) ^ n *
    cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) * Complex.sin ((2 * n + 1 : ℂ) * u)

/-- Lawden's second theta function `Θ₂(u | τ) = 2 ∑_{n≥0} q^{(n+1/2)²} cos((2n+1) u)`
(`CK_ijtp.tex:649`). -/
noncomputable def lawdenTheta₂ (τ : ℍ) (u : ℂ) : ℂ :=
  2 * ∑' n : ℕ,
    cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) * Complex.cos ((2 * n + 1 : ℂ) * u)

/-- Lawden's third theta function `Θ₃(u | τ) = 1 + 2 ∑_{n≥1} q^{n²} cos(2n u)`
(`CK_ijtp.tex:650`). -/
noncomputable def lawdenTheta₃ (τ : ℍ) (u : ℂ) : ℂ :=
  1 + 2 * ∑' n : ℕ,
    cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) * Complex.cos ((2 * ((n : ℂ) + 1)) * u)

/-- Lawden's fourth theta function `Θ₄(u | τ) = 1 + 2 ∑_{n≥1} (-1)^n q^{n²} cos(2n u)`
(`CK_ijtp.tex:651`). -/
noncomputable def lawdenTheta₄ (τ : ℍ) (u : ℂ) : ℂ :=
  1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
    cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) * Complex.cos ((2 * ((n : ℂ) + 1)) * u)

private def int_nat_negSucc_equiv : ℤ ≃ ℕ ⊕ ℕ where
  toFun k := match k with | Int.ofNat n => .inl n | Int.negSucc n => .inr n
  invFun x := match x with | .inl n => (n : ℤ) | .inr n => (-1 - n : ℤ)
  left_inv k := by
    cases k with
    | ofNat n => rfl
    | negSucc n => dsimp only; omega
  right_inv x := by
    rcases x with n | n
    · rfl
    · have h : (-1 - (n : ℤ)) = Int.negSucc n := by omega
      dsimp only; rw [h]

private lemma hasSum_int_add_negSucc {f : ℤ → ℂ} {s : ℂ} (hf : HasSum f s) :
    HasSum (fun n : ℕ ↦ f n + f (-1 - n)) s := by
  have hs : Summable f := hf.summable
  have hs₀ : Summable (fun n : ℕ ↦ f n) := hs.comp_injective Nat.cast_injective
  have hs₁ : Summable (fun n : ℕ ↦ f (-1 - n)) :=
    hs.comp_injective (fun a b h ↦ by omega)
  have hsum : HasSum (fun x : ℕ ⊕ ℕ ↦ Sum.elim (fun n : ℕ ↦ f n) (fun n : ℕ ↦ f (-1 - n)) x) s :=
    (int_nat_negSucc_equiv.symm.hasSum_iff.mpr hf).congr_fun fun x ↦ by
      rcases x with n | n <;> rfl
  have hts : s = (∑' n : ℕ, f n) + (∑' n : ℕ, f (-1 - n)) := by
    rw [← hsum.tsum_eq, Summable.tsum_sum hs₀ hs₁]; rfl
  rw [hts]; exact hs₀.hasSum.add hs₁.hasSum

private lemma hasSum_int_zero_add_pos_neg {f : ℤ → ℂ} {s : ℂ} (hf : HasSum f s) :
    HasSum (fun n : ℕ ↦ f (n + 1 : ℤ) + f (-(n + 1 : ℤ))) (s - f 0) := by
  have hs : Summable f := hf.summable
  have hs₀ : Summable (fun n : ℕ ↦ f n) := hs.comp_injective Nat.cast_injective
  have hs₁ : Summable (fun n : ℕ ↦ f (-1 - n)) :=
    hs.comp_injective (fun a b h ↦ by omega)
  have h0 := (hasSum_nat_add_iff' 1).mpr hs₀.hasSum
  simp only [Finset.sum_range_one, CharP.cast_eq_zero] at h0
  have htot : (∑' n : ℕ, f n) + (∑' n : ℕ, f (-1 - n)) = s :=
    (hs₀.hasSum.add hs₁.hasSum).unique (hasSum_int_add_negSucc hf)
  have hadd := h0.add hs₁.hasSum
  rw [show (∑' n : ℕ, f n) - f 0 + ∑' n : ℕ, f (-1 - n) = s - f 0 by linear_combination htot]
    at hadd
  exact hadd.congr_fun fun n ↦
    congrArg₂ (· + ·) (congrArg f (by omega)) (congrArg f (by omega))

private lemma two_mul_cos_eq (w : ℂ) : 2 * Complex.cos w = cexp (I * w) + cexp (-I * w) := by
  have h1 := Complex.exp_mul_I w; have h2 := Complex.exp_mul_I (-w)
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [mul_comm I w, show -I * w = (-w) * I by ring, h1, h2]; ring

private lemma two_mul_sin_eq (w : ℂ) : 2 * Complex.sin w = I * (cexp (-I * w) - cexp (I * w)) := by
  have h1 := Complex.exp_mul_I w; have h2 := Complex.exp_mul_I (-w)
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [mul_comm I w, show -I * w = (-w) * I by ring, h1, h2]
  linear_combination 2 * Complex.sin w * Complex.I_mul_I

private lemma neg_one_pow_eq_cexp_pi_I (n : ℕ) :
    (-1 : ℂ) ^ n = cexp (Real.pi * I * (n : ℂ)) := by
  rw [show Real.pi * I * (n : ℂ) = (n : ℂ) * (Real.pi * I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

private lemma neg_one_pow_eq_cexp_neg_pi_I (n : ℕ) :
    (-1 : ℂ) ^ n = cexp (-(Real.pi * I * (n : ℂ))) := by
  rw [Complex.exp_neg, ← neg_one_pow_eq_cexp_pi_I, ← inv_pow, inv_neg, inv_one]

private lemma neg_one_pow_succ_eq_cexp_pi_I (n : ℕ) :
    (-1 : ℂ) ^ (n + 1) = cexp (Real.pi * I * ((n : ℂ) + 1)) := by
  rw [show Real.pi * I * ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) * (Real.pi * I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma neg_one_pow_succ_eq_cexp_neg_pi_I (n : ℕ) :
    (-1 : ℂ) ^ (n + 1) = cexp (-(Real.pi * I * ((n : ℂ) + 1))) := by
  rw [Complex.exp_neg, ← neg_one_pow_succ_eq_cexp_pi_I, ← inv_pow, inv_neg, inv_one]

private lemma hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- Bridge between Lawden's `Θ₁` and Mumford's `θ₁₁`: `Θ₁(u | τ) = -θ₁₁(τ, u / π)`. -/
theorem lawdenTheta₁_eq_theta11 (τ : ℍ) (u : ℂ) :
    lawdenTheta₁ τ u = -theta11 τ (u / Real.pi) := by
  have hp := hasSum_int_add_negSucc (hasSum_theta11 τ (u / Real.pi))
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_neg, Int.cast_one] at hp
  have hm : HasSum (fun n : ℕ ↦ 2 * ((-1 : ℂ) ^ n *
      cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * n + 1 : ℂ) * u))) (-theta11 τ (u / Real.pi)) := by
    refine hp.neg.congr_fun fun n ↦ ?_
    have him : cexp (-(Real.pi / 2 * I)) = -I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hpos' : cexp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * ((n : ℂ) + 1 / 2) * (u / Real.pi + 1 / 2)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
          cexp (Real.pi * I * (n : ℂ)) * cexp (Real.pi / 2 * I) *
          cexp (I * ((2 * n + 1 : ℂ) * u)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp [hpi_ne]; ring
    have hpos : cexp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * ((n : ℂ) + 1 / 2) * (u / Real.pi + 1 / 2)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) * (-1 : ℂ) ^ n * I *
        cexp (I * ((2 * n + 1 : ℂ) * u)) := by
      simpa only [← neg_one_pow_eq_cexp_pi_I, Complex.exp_pi_div_two_mul_I] using hpos'
    have hneg' : cexp (Real.pi * I * (-1 - (n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * (-1 - (n : ℂ) + 1 / 2) * (u / Real.pi + 1 / 2)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
          cexp (-(Real.pi * I * (n : ℂ))) * cexp (-(Real.pi / 2 * I)) *
          cexp (-I * ((2 * n + 1 : ℂ) * u)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp [hpi_ne]; ring
    have hneg : cexp (Real.pi * I * (-1 - (n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * (-1 - (n : ℂ) + 1 / 2) * (u / Real.pi + 1 / 2)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) * (-1 : ℂ) ^ n * (-I) *
        cexp (-I * ((2 * n + 1 : ℂ) * u)) := by
      simpa only [← neg_one_pow_eq_cexp_neg_pi_I, him] using hneg'
    rw [hpos, hneg]
    rw [show 2 * ((-1 : ℂ) ^ n *
          cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.sin ((2 * n + 1 : ℂ) * u)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) * (-1 : ℂ) ^ n *
          (2 * Complex.sin ((2 * n + 1 : ℂ) * u)) by ring]
    rw [two_mul_sin_eq]; ring
  rw [lawdenTheta₁, ← hm.tsum_eq, tsum_mul_left]

/-- Bridge between Lawden's `Θ₂` and Mumford's `θ₁₀`: `Θ₂(u | τ) = θ₁₀(τ, u / π)`. -/
theorem lawdenTheta₂_eq_theta10 (τ : ℍ) (u : ℂ) :
    lawdenTheta₂ τ u = theta10 τ (u / Real.pi) := by
  have hp := hasSum_int_add_negSucc (hasSum_theta10 τ (u / Real.pi))
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_neg, Int.cast_one] at hp
  have hm : HasSum (fun n : ℕ ↦ 2 *
      (cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * n + 1 : ℂ) * u))) (theta10 τ (u / Real.pi)) := by
    refine hp.congr_fun fun n ↦ ?_
    have hpos : cexp (Real.pi * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * ((n : ℂ) + 1 / 2) * (u / Real.pi)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
        cexp (I * ((2 * n + 1 : ℂ) * u)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hpi_ne]
    have hneg : cexp (Real.pi * I * (-1 - (n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * (-1 - (n : ℂ) + 1 / 2) * (u / Real.pi)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
        cexp (-I * ((2 * n + 1 : ℂ) * u)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hpi_ne]; ring
    rw [hpos, hneg, ← mul_add, ← two_mul_cos_eq]; ring
  rw [lawdenTheta₂, ← hm.tsum_eq, tsum_mul_left]

/-- Bridge between Lawden's `Θ₃` and Mumford's `θ₀₀`: `Θ₃(u | τ) = θ₀₀(τ, u / π)`. -/
theorem lawdenTheta₃_eq_theta00 (τ : ℍ) (u : ℂ) :
    lawdenTheta₃ τ u = theta00 τ (u / Real.pi) := by
  have hp := hasSum_int_zero_add_pos_neg (hasSum_theta00 τ (u / Real.pi))
  simp only [Int.cast_zero, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_natCast, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero,
    Complex.exp_zero] at hp
  have hm : HasSum (fun n : ℕ ↦ 2 *
      (cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) *
      Complex.cos ((2 * ((n : ℂ) + 1)) * u))) (theta00 τ (u / Real.pi) - 1) := by
    refine hp.congr_fun fun n ↦ ?_
    have hpos : cexp (Real.pi * I * ((n : ℂ) + 1) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * ((n : ℂ) + 1) * (u / Real.pi)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) *
        cexp (I * (2 * ((n : ℂ) + 1) * u)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hpi_ne]
    have hneg : cexp (Real.pi * I * (-((n : ℂ) + 1)) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * (-((n : ℂ) + 1)) * (u / Real.pi)) =
        cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) *
        cexp (-I * (2 * ((n : ℂ) + 1) * u)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hpi_ne]
    rw [hpos, hneg, ← mul_add, ← two_mul_cos_eq]; ring
  rw [lawdenTheta₃, ← tsum_mul_left, hm.tsum_eq]; ring

/-- Bridge between Lawden's `Θ₄` and Mumford's `θ₀₁`: `Θ₄(u | τ) = θ₀₁(τ, u / π)`. -/
theorem lawdenTheta₄_eq_theta01 (τ : ℍ) (u : ℂ) :
    lawdenTheta₄ τ u = theta01 τ (u / Real.pi) := by
  have hp := hasSum_int_zero_add_pos_neg (hasSum_theta01 τ (u / Real.pi))
  simp only [Int.cast_zero, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_natCast, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero,
    Complex.exp_zero] at hp
  have hm : HasSum (fun n : ℕ ↦ 2 * ((-1 : ℂ) ^ (n + 1) *
      cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) *
      Complex.cos ((2 * ((n : ℂ) + 1)) * u))) (theta01 τ (u / Real.pi) - 1) := by
    refine hp.congr_fun fun n ↦ ?_
    have hpos : cexp (Real.pi * I * ((n : ℂ) + 1) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * ((n : ℂ) + 1) * (u / Real.pi + 1 / 2)) =
        (-1 : ℂ) ^ (n + 1) * cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) *
        cexp (I * (2 * ((n : ℂ) + 1) * u)) := by
      rw [neg_one_pow_succ_eq_cexp_pi_I, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp [hpi_ne]; ring
    have hneg : cexp (Real.pi * I * (-((n : ℂ) + 1)) ^ 2 * (τ : ℂ) +
        2 * Real.pi * I * (-((n : ℂ) + 1)) * (u / Real.pi + 1 / 2)) =
        (-1 : ℂ) ^ (n + 1) * cexp (Real.pi * I * (τ : ℂ) * ((n : ℂ) + 1) ^ 2) *
        cexp (-I * (2 * ((n : ℂ) + 1) * u)) := by
      rw [neg_one_pow_succ_eq_cexp_neg_pi_I, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp [hpi_ne]; ring
    rw [hpos, hneg, ← mul_add, ← two_mul_cos_eq]; ring
  rw [lawdenTheta₄, ← tsum_mul_left, hm.tsum_eq]; ring

/-- Lawden's quotient definitions of `sn`, `cn`, `dn`, `k`, and `k'` (`CK_ijtp.tex:655-659`). -/
theorem jacobi_lawden_formulas (τ : ℍ) (u : ℂ) :
    let z := u * lawdenTheta₃ τ 0 ^ 2
    τ.jacobiSn z = (lawdenTheta₃ τ 0 / lawdenTheta₂ τ 0) *
        (lawdenTheta₁ τ u / lawdenTheta₄ τ u) ∧
      τ.jacobiCn z = (lawdenTheta₄ τ 0 / lawdenTheta₂ τ 0) *
        (lawdenTheta₂ τ u / lawdenTheta₄ τ u) ∧
      τ.jacobiDn z = (lawdenTheta₄ τ 0 / lawdenTheta₃ τ 0) *
        (lawdenTheta₃ τ u / lawdenTheta₄ τ u) ∧
      τ.jacobiModulus = lawdenTheta₂ τ 0 ^ 2 / lawdenTheta₃ τ 0 ^ 2 ∧
      τ.jacobiCompModulus = lawdenTheta₄ τ 0 ^ 2 / lawdenTheta₃ τ 0 ^ 2 := by
  intro z
  have hz : τ.jacobiThetaCoord z = u / Real.pi := by
    dsimp only [z]
    rw [UpperHalfPlane.jacobiThetaCoord_def, lawdenTheta₃_eq_theta00, zero_div]
    field_simp [hpi_ne, theta00_zero_ne_zero τ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [UpperHalfPlane.jacobiSn_def, hz, lawdenTheta₁_eq_theta11, lawdenTheta₂_eq_theta10,
      lawdenTheta₃_eq_theta00, lawdenTheta₄_eq_theta01, zero_div]; ring
  · simp only [UpperHalfPlane.jacobiCn_def, hz, lawdenTheta₂_eq_theta10, lawdenTheta₄_eq_theta01,
      zero_div]
  · simp only [UpperHalfPlane.jacobiDn_def, hz, lawdenTheta₃_eq_theta00, lawdenTheta₄_eq_theta01,
      zero_div]
  · simp only [UpperHalfPlane.jacobiModulus_def, lawdenTheta₂_eq_theta10, lawdenTheta₃_eq_theta00,
      zero_div]
  · simp only [UpperHalfPlane.jacobiCompModulus_def, lawdenTheta₄_eq_theta01,
      lawdenTheta₃_eq_theta00, zero_div]

/-- `q`-product formulas for `k` and `k'` (`CK_ijtp.tex:661`), with nome `q = cexp (π i τ)`. -/
theorem jacobi_q_products (τ : ℍ) :
    let q : ℂ := cexp (Real.pi * I * (τ : ℂ))
    let qHalf : ℂ := cexp (Real.pi * I * (τ : ℂ) / 2)
    qHalf ^ 2 = q ∧
      τ.jacobiModulus = 4 * qHalf *
        ∏' n : ℕ, ((1 + q ^ (2 * (n + 1))) / (1 + q ^ (2 * n + 1))) ^ 4 ∧
      τ.jacobiCompModulus =
        ∏' n : ℕ, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 4 := by
  intro q qHalf
  refine ⟨?_, ?_, UpperHalfPlane.jacobiCompModulus_eq_tprod τ⟩
  · dsimp only [q, qHalf]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · simpa only [mul_add, mul_one] using UpperHalfPlane.jacobiModulus_eq_tprod τ

/-- Erratum for Appendix line 650 (`CK_ijtp.tex:650`): `lawdenTheta₁ τ 0 = 0`, whereas the
series `1 + 2 ∑_{n≥1} q^{n²}` printed on line 650 equals `lawdenTheta₃ τ 0 = τ.theta00 0 ≠ 0`. -/
theorem appendix_line650_theta1_ne_theta3 (τ : ℍ) :
    lawdenTheta₁ τ 0 = 0 ∧ lawdenTheta₃ τ 0 ≠ 0 ∧ lawdenTheta₁ τ 0 ≠ lawdenTheta₃ τ 0 := by
  have h1 : lawdenTheta₁ τ 0 = 0 := by simp [lawdenTheta₁]
  have h3 : lawdenTheta₃ τ 0 ≠ 0 := by
    rw [lawdenTheta₃_eq_theta00, zero_div]; exact theta00_zero_ne_zero τ
  exact ⟨h1, h3, fun h ↦ h3 (by rw [← h, h1])⟩

/-- Modular group generator `P = [[1, 0], [1, 1]]` (`CK_ijtp.tex:670`). -/
def modGenP : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- Modular group generator `Q = [[0, 1], [-1, 0]]` (`CK_ijtp.tex:673`). -/
def modGenQ : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private lemma modGenQ_eq_S_inv : modGenQ = ModularGroup.S⁻¹ := by
  have hs : ModularGroup.S * modGenQ = 1 := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp [modGenQ])
  exact eq_inv_of_mul_eq_one_right hs

private def modTInv : SL(2, ℤ) := ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma conj_modGenP_eq_T_inv : modGenQ⁻¹ * modGenP * modGenQ = ModularGroup.T⁻¹ := by
  have hTinv : ModularGroup.T⁻¹ = modTInv := by
    refine inv_eq_of_mul_eq_one_left (Subtype.ext ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, ModularGroup.coe_T]
    ext i j; fin_cases i <;> fin_cases j <;> simp [modTInv]
  rw [hTinv, modGenQ_eq_S_inv, inv_inv,
    show (ModularGroup.S⁻¹ : SL(2, ℤ)) = modGenQ from modGenQ_eq_S_inv.symm]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S]
  ext i j; fin_cases i <;> fin_cases j <;> simp [modGenP, modGenQ, modTInv]

/-- `{P, Q}` generates `SL(2, ℤ)` (`CK_ijtp.tex:679`). -/
theorem closure_modGenP_modGenQ :
    Subgroup.closure {modGenP, modGenQ} = (⊤ : Subgroup SL(2, ℤ)) := by
  refine top_unique ?_
  rw [← TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S, Subgroup.closure_le]
  have hP : modGenP ∈ Subgroup.closure {modGenP, modGenQ} := Subgroup.subset_closure (by simp)
  have hQ : modGenQ ∈ Subgroup.closure {modGenP, modGenQ} := Subgroup.subset_closure (by simp)
  have hS : ModularGroup.S ∈ Subgroup.closure {modGenP, modGenQ} := by
    rw [show ModularGroup.S = modGenQ⁻¹ by rw [modGenQ_eq_S_inv, inv_inv]]; exact inv_mem hQ
  have hT : ModularGroup.T ∈ Subgroup.closure {modGenP, modGenQ} := by
    have hTinv : ModularGroup.T⁻¹ ∈ Subgroup.closure {modGenP, modGenQ} := by
      rw [← conj_modGenP_eq_T_inv]; exact mul_mem (mul_mem (inv_mem hQ) hP) hQ
    simpa using inv_mem hTinv
  exact Set.pair_subset hS (mul_mem hT hS)

/-- Conjugation by `J₀ = [[0, 1], [1, 0]]` translating the column-ratio Möbius action
`(c + d τ) / (a + b τ)` into the standard `SL(2, ℤ)` action on `ℍ` (`CK_ijtp.tex:666`). -/
def conjSwapSL (M : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![M 1 1, M 1 0; M 0 1, M 0 0], by
    have hd := M.prop
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hd ⊢
    linear_combination hd⟩

@[simp] theorem conjSwapSL_mul (M₁ M₂ : SL(2, ℤ)) :
    conjSwapSL (M₁ * M₂) = conjSwapSL M₁ * conjSwapSL M₂ := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjSwapSL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] theorem conjSwapSL_modGenP : conjSwapSL modGenP = ModularGroup.T := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [conjSwapSL, modGenP, ModularGroup.coe_T]

@[simp] theorem conjSwapSL_modGenQ : conjSwapSL modGenQ = ModularGroup.S := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [conjSwapSL, modGenQ, ModularGroup.coe_S]

/-- Column-ratio Möbius transformation `M •_col τ = (c + d τ) / (a + b τ)` on `ℍ`. -/
noncomputable def colMobiusUpper (M : SL(2, ℤ)) (τ : ℍ) : ℍ := conjSwapSL M • τ

theorem coe_colMobiusUpper (M : SL(2, ℤ)) (τ : ℍ) :
    (colMobiusUpper M τ : ℂ) =
      ((M 1 0 : ℂ) + (M 1 1 : ℂ) * (τ : ℂ)) / ((M 0 0 : ℂ) + (M 0 1 : ℂ) * (τ : ℂ)) := by
  rw [colMobiusUpper, UpperHalfPlane.specialLinearGroup_apply]
  simp only [eq_intCast, conjSwapSL, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

theorem colMobiusUpper_modGenP (τ : ℍ) : colMobiusUpper modGenP τ = ModularGroup.T • τ := by
  simp [colMobiusUpper]

theorem colMobiusUpper_modGenQ (τ : ℍ) : colMobiusUpper modGenQ τ = ModularGroup.S • τ := by
  simp [colMobiusUpper]

theorem colMobiusUpper_mul (M₁ M₂ : SL(2, ℤ)) (τ : ℍ) :
    colMobiusUpper (M₁ * M₂) τ = colMobiusUpper M₁ (colMobiusUpper M₂ τ) := by
  simp [colMobiusUpper, mul_smul]

end AppendixLawdenModular

end
end Papers.arxiv_2512_00064
