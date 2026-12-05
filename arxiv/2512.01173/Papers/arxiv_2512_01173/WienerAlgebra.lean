module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, Kaito Sato, "Spectrally additive
   maps on the positive cones of the Wiener algebra", arXiv:2512.01173,
   https://arxiv.org/abs/2512.01173, DOI: https://doi.org/10.1007/s00013-026-02224-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerAlgebra
public import Papers.arxiv_2512_01173.BoundarySet

/-!
# The Wiener Algebra on the Unit Circle

This module formalizes the Wiener algebra $A(\mathbb{T})$ of continuous functions on Mathlib's
multiplicative unit circle `Circle` with absolutely summable Fourier series, built directly on
`AddCircle.wienerSubalgebra` and `DiscreteConvolution.AddLpOneAlgebra ℤ` from
`PaperLib.Analysis.Fourier.WienerAlgebra` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_01173.circleFourierCoeff`,
  `Papers.arxiv_2512_01173.circleFourierCoeff_def`,
  `Papers.arxiv_2512_01173.circleFourierCoeff_eq_intervalIntegral`: the $n$-th Fourier
  coefficient $\widehat{f}(n) = \frac{1}{2\pi} \int_0^{2\pi} f(e^{i\theta}) e^{-in\theta}\,d\theta$
  of $f : \mathbb{T} \to \mathbb{C}$.
- `Papers.arxiv_2512_01173.wienerCircleSubalgebra`,
  `Papers.arxiv_2512_01173.mem_wienerCircleSubalgebra_iff`,
  `Papers.arxiv_2512_01173.circleWienerNorm`,
  `Papers.arxiv_2512_01173.circleWienerNorm_def`: the Wiener $\star$-subalgebra
  $A(\mathbb{T}) \subseteq C(\mathbb{T}, \mathbb{C})$ and its $\ell^1$ Fourier norm
  $\|f\| = \sum_{n \in \mathbb{Z}} |\widehat{f}(n)|$.
- `Papers.arxiv_2512_01173.wienerCircleEquivAddCircle`,
  `Papers.arxiv_2512_01173.wienerCircleFourierEquiv`,
  `Papers.arxiv_2512_01173.ofConv_wienerCircleFourierEquiv_apply`,
  `Papers.arxiv_2512_01173.norm_wienerCircleFourierEquiv`,
  `Papers.arxiv_2512_01173.wienerCircleSubalgebra_ext_fourierCoeff`: $\star$-algebra equivalence
  with `AddCircle.wienerSubalgebra T`, isometric $\star$-algebra isomorphism
  $A(\mathbb{T}) \simeq_{\star} \ell_1(\mathbb{Z})$ (`DiscreteConvolution.AddLpOneAlgebra ℤ`), and
  Fourier-coefficient extensionality.
- `Papers.arxiv_2512_01173.wienerCircleSubalgebra_eval_eq_tsum`,
  `Papers.arxiv_2512_01173.spectrum_wienerCircleSubalgebra_eq_range`: uniform Fourier series
  expansion and spectrum-equals-range theorem $\sigma(f) = \mathrm{range}(f)$ on $A(\mathbb{T})$.
- `Papers.arxiv_2512_01173.wienerCircleInvEquiv`,
  `Papers.arxiv_2512_01173.circleMonomial`,
  `Papers.arxiv_2512_01173.circleMonomial_injective`: coordinate-inversion $\star$-algebra
  automorphism $f(z) \mapsto f(z^{-1})$ and integer-exponent characters $z \mapsto z^n$ in
  $A(\mathbb{T})$.

## Source correspondence

- `arXiv:2512.01173` (`1201.tex`), lines 45–51 (definitions of
  $A(\mathbb{T})$, $\widehat{f}(n)$, $\|f\|$, isometric isomorphism with $\ell_1(\mathbb{Z})$, and
  $\sigma(f) = \mathrm{range}(f)$): `circleFourierCoeff`, `circleFourierCoeff_eq_intervalIntegral`,
  `wienerCircleSubalgebra`, `circleWienerNorm`, `wienerCircleFourierEquiv`,
  `norm_wienerCircleFourierEquiv`, `spectrum_wienerCircleSubalgebra_eq_range`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01173

open Circle DiscreteConvolution Filter MeasureTheory Set
open scoped ComplexConjugate Topology

private instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Fourier coefficients and the Wiener algebra on `Circle` -/

/-- The `n`-th Fourier coefficient of `f : Circle → ℂ`, defined via pullback along
`AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) ≃ₜ Circle`. -/
def circleFourierCoeff (f : Circle → ℂ) (n : ℤ) : ℂ :=
  @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ (f ∘ AddCircle.homeomorphCircle') n

/-- Definitional expansion of `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : Circle → ℂ) (n : ℤ) :
    circleFourierCoeff f n =
      @fourierCoeff (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ (f ∘ AddCircle.homeomorphCircle') n := by
  rfl

/-- Explicit interval-integral representation
`circleFourierCoeff f n = (1 / (2 * π)) • ∫ θ in 0..2*π, f (exp (i θ)) * exp (-i n θ)`. -/
theorem circleFourierCoeff_eq_intervalIntegral (f : Circle → ℂ) (n : ℤ) :
    circleFourierCoeff f n =
      (1 / (2 * Real.pi)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (Circle.exp θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [circleFourierCoeff_def,
    @fourierCoeff_eq_intervalIntegral (2 * Real.pi) ⟨Real.two_pi_pos⟩ ℂ _ _ _ n 0, zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change (@fourier (2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi))) *
      f (AddCircle.homeomorphCircle' (θ : AddCircle (2 * Real.pi))) = _
  rw [AddCircle.homeomorphCircle'_apply_mk, fourier_coe_apply]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (θ : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [hexp, mul_comm]

private def continuousMapCircleStarAlgEquiv (T : ℝ) [hT : Fact (0 < T)] :
    C(Circle, ℂ) ≃⋆ₐ[ℂ] C(AddCircle T, ℂ) where
  toFun f := f.comp ⟨AddCircle.homeomorphCircle hT.out.ne',
    (AddCircle.homeomorphCircle hT.out.ne').continuous⟩
  invFun g := g.comp ⟨(AddCircle.homeomorphCircle hT.out.ne').symm,
    (AddCircle.homeomorphCircle hT.out.ne').symm.continuous⟩
  left_inv f := by ext z; simp
  right_inv g := by ext x; simp
  map_mul' f g := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  map_star' f := by ext x; simp

private lemma circleFourierCoeff_eq_fourierCoeff_comp (T : ℝ) [hT : Fact (0 < T)]
    (f : C(Circle, ℂ)) (n : ℤ) :
    fourierCoeff ((continuousMapCircleStarAlgEquiv T f : C(AddCircle T, ℂ)) : AddCircle T → ℂ) n =
      circleFourierCoeff f n := by
  rw [circleFourierCoeff_eq_intervalIntegral, fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hT_pos : 0 < T := hT.out
  have hT_ne : T ≠ 0 := hT_pos.ne'
  let c : ℝ := 2 * Real.pi / T
  have hc_pos : 0 < c := by positivity
  have hchg :=
    intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ f (Circle.exp θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      hc_pos.ne' (a := 0) (b := T)
  rw [mul_zero] at hchg
  have hcT : c * T = 2 * Real.pi := div_mul_cancel₀ (2 * Real.pi) hT_ne
  rw [hcT] at hchg
  have hint_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (Circle.exp θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        c • ∫ x in (0 : ℝ)..T,
          f (Circle.exp (c * x)) * Complex.exp (-Complex.I * (n : ℂ) * ((c * x : ℝ) : ℂ)) := by
    rw [hchg, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hsmul :
      (1 / (2 * Real.pi)) •
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (Circle.exp θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
        (1 / T) •
          ∫ x in (0 : ℝ)..T,
            f (Circle.exp (c * x)) * Complex.exp (-Complex.I * (n : ℂ) * ((c * x : ℝ) : ℂ)) := by
    rw [hint_eq, smul_smul]
    congr 1
    dsimp only [c]
    field_simp [Real.pi_ne_zero, hT_ne]
  rw [hsmul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change @fourier T (-n) (x : AddCircle T) *
      f (AddCircle.homeomorphCircle hT_ne (x : AddCircle T)) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, fourier_coe_apply]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (T : ℂ) =
        -Complex.I * (n : ℂ) * ((c * x : ℝ) : ℂ) := by
    have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_ne
    dsimp only [c]
    push_cast
    field_simp
  rw [hexp, mul_comm]

private lemma mem_wienerSubalgebra_comp_iff (T : ℝ) [hT : Fact (0 < T)] (f : C(Circle, ℂ)) :
    continuousMapCircleStarAlgEquiv T f ∈ AddCircle.wienerSubalgebra T ↔
      Summable fun n : ℤ ↦ ‖circleFourierCoeff f n‖ := by
  rw [AddCircle.mem_wienerSubalgebra_iff, AddCircle.hasAbsSummableFourier_iff]
  exact summable_congr fun n ↦ by rw [circleFourierCoeff_eq_fourierCoeff_comp T f n]

/-- The Wiener algebra $A(\mathbb{T})$ on `Circle`, bundled as the unital $\star$-subalgebra of
`C(Circle, ℂ)` consisting of continuous functions with absolutely summable Fourier coefficients. -/
def wienerCircleSubalgebra : StarSubalgebra ℂ C(Circle, ℂ) where
  carrier := {f : C(Circle, ℂ) | Summable fun n : ℤ ↦ ‖circleFourierCoeff f n‖}
  mul_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [← mem_wienerSubalgebra_comp_iff (2 * Real.pi)] at hf hg ⊢
    rw [map_mul]
    exact mul_mem hf hg
  one_mem' := by
    rw [Set.mem_ofPred_eq, ← mem_wienerSubalgebra_comp_iff (2 * Real.pi), map_one]
    exact one_mem _
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [← mem_wienerSubalgebra_comp_iff (2 * Real.pi)] at hf hg ⊢
    rw [map_add]
    exact add_mem hf hg
  zero_mem' := by
    rw [Set.mem_ofPred_eq, ← mem_wienerSubalgebra_comp_iff (2 * Real.pi), map_zero]
    exact zero_mem _
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, ← mem_wienerSubalgebra_comp_iff (2 * Real.pi), AlgHomClass.commutes]
    exact Subalgebra.algebraMap_mem _ c
  star_mem' {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    rw [← mem_wienerSubalgebra_comp_iff (2 * Real.pi)] at hf ⊢
    rw [map_star]
    exact star_mem hf

@[simp, grind =]
theorem mem_wienerCircleSubalgebra_iff (f : C(Circle, ℂ)) :
    f ∈ wienerCircleSubalgebra ↔ Summable fun n : ℤ ↦ ‖circleFourierCoeff f n‖ := by
  rfl

/-- Every `f : wienerCircleSubalgebra` has summable Fourier-coefficient norms. -/
theorem summable_norm_circleFourierCoeff (f : wienerCircleSubalgebra) :
    Summable fun n : ℤ ↦ ‖circleFourierCoeff (f : Circle → ℂ) n‖ :=
  (mem_wienerCircleSubalgebra_iff f.1).mp f.2

/-- The Wiener norm `‖f‖ = ∑' n : ℤ, ‖circleFourierCoeff f n‖` of `f : Circle → ℂ`. -/
def circleWienerNorm (f : Circle → ℂ) : ℝ :=
  ∑' n : ℤ, ‖circleFourierCoeff f n‖

/-- Definitional expansion of `circleWienerNorm`. -/
theorem circleWienerNorm_def (f : Circle → ℂ) :
    circleWienerNorm f = ∑' n : ℤ, ‖circleFourierCoeff f n‖ := by
  rfl

/-- Unital $\star$-algebra equivalence between `wienerCircleSubalgebra` and
`AddCircle.wienerSubalgebra T` for any period `T > 0`. -/
def wienerCircleEquivAddCircle (T : ℝ) [hT : Fact (0 < T)] :
    wienerCircleSubalgebra ≃⋆ₐ[ℂ] AddCircle.wienerSubalgebra T where
  toFun f := ⟨continuousMapCircleStarAlgEquiv T (f : C(Circle, ℂ)),
    (mem_wienerSubalgebra_comp_iff T f.1).mpr ((mem_wienerCircleSubalgebra_iff f.1).mp f.2)⟩
  invFun g := ⟨(continuousMapCircleStarAlgEquiv T).symm (g : C(AddCircle T, ℂ)), by
    rw [mem_wienerCircleSubalgebra_iff, ← mem_wienerSubalgebra_comp_iff T,
      StarAlgEquiv.apply_symm_apply]
    exact g.2⟩
  left_inv f := by
    ext z
    exact DFunLike.congr_fun ((continuousMapCircleStarAlgEquiv T).symm_apply_apply f.1) z
  right_inv g := by
    ext x
    exact DFunLike.congr_fun ((continuousMapCircleStarAlgEquiv T).apply_symm_apply g.1) x
  map_mul' f g := by ext x; rfl
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl
  map_star' f := by ext x; rfl

@[simp]
theorem coe_wienerCircleEquivAddCircle_apply (T : ℝ) [hT : Fact (0 < T)]
    (f : wienerCircleSubalgebra) (x : AddCircle T) :
    ((wienerCircleEquivAddCircle T f : AddCircle.wienerSubalgebra T) : C(AddCircle T, ℂ)) x =
      (f : C(Circle, ℂ)) (AddCircle.homeomorphCircle hT.out.ne' x) := by
  rfl

@[simp]
theorem coe_wienerCircleEquivAddCircle_symm_apply (T : ℝ) [hT : Fact (0 < T)]
    (g : AddCircle.wienerSubalgebra T) (z : Circle) :
    (((wienerCircleEquivAddCircle T).symm g : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      (g : C(AddCircle T, ℂ)) ((AddCircle.homeomorphCircle hT.out.ne').symm z) := by
  rfl

/-- The Fourier transform unital $\star$-algebra isomorphism
`wienerCircleSubalgebra ≃⋆ₐ[ℂ] DiscreteConvolution.AddLpOneAlgebra ℤ` sending `f` to its sequence
of Fourier coefficients `{circleFourierCoeff f n}_{n ∈ ℤ}`. -/
def wienerCircleFourierEquiv :
    wienerCircleSubalgebra ≃⋆ₐ[ℂ] AddLpOneAlgebra ℤ :=
  (wienerCircleEquivAddCircle (2 * Real.pi)).trans
    (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm

@[simp, grind =]
theorem ofConv_wienerCircleFourierEquiv_apply (f : wienerCircleSubalgebra) (n : ℤ) :
    (wienerCircleFourierEquiv f).ofConv n = circleFourierCoeff (f : Circle → ℂ) n := by
  change (((AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
    (wienerCircleEquivAddCircle (2 * Real.pi) f)).ofConv n) = _
  rw [AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply]
  exact circleFourierCoeff_eq_fourierCoeff_comp (2 * Real.pi) (f : C(Circle, ℂ)) n

/-- Two elements of `wienerCircleSubalgebra` are equal if and only if all their Fourier
coefficients coincide. -/
theorem wienerCircleSubalgebra_ext_fourierCoeff {f g : wienerCircleSubalgebra}
    (h : ∀ n : ℤ, circleFourierCoeff (f : Circle → ℂ) n = circleFourierCoeff (g : Circle → ℂ) n) :
    f = g := by
  apply wienerCircleFourierEquiv.injective
  ext n
  have hf := ofConv_wienerCircleFourierEquiv_apply f n
  have hg := ofConv_wienerCircleFourierEquiv_apply g n
  exact hf.trans ((h n).trans hg.symm)

@[simp]
theorem coe_wienerCircleFourierEquiv_symm_apply (a : AddLpOneAlgebra ℤ) (z : Circle) :
    ((wienerCircleFourierEquiv.symm a : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      AddLpOneAlgebra.circleCharAlgHom z a := by
  let hhomeo := AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne'
  dsimp only [wienerCircleFourierEquiv]
  rw [StarAlgEquiv.symm_trans_apply, StarAlgEquiv.symm_symm,
    coe_wienerCircleEquivAddCircle_symm_apply, AddCircle.coe_fourierSynthesisStarAlgEquiv_apply]
  have hzx : AddCircle.toCircle (hhomeo.symm z) = z := by
    rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne']
    exact hhomeo.apply_symm_apply z
  rw [← AddCircle.circleCharAlgHom_toCircle, hzx]

/-- Pointwise evaluation of `f : wienerCircleSubalgebra` equals its Fourier series
`∑' n : ℤ, circleFourierCoeff f n * z ^ n`. -/
theorem wienerCircleSubalgebra_eval_eq_tsum (f : wienerCircleSubalgebra) (z : Circle) :
    (f : C(Circle, ℂ)) z = ∑' n : ℤ, circleFourierCoeff (f : Circle → ℂ) n * (z : ℂ) ^ n := by
  conv_lhs => rw [← wienerCircleFourierEquiv.symm_apply_apply f]
  rw [coe_wienerCircleFourierEquiv_symm_apply, AddLpOneAlgebra.circleCharAlgHom_apply]
  exact tsum_congr fun n ↦ by rw [ofConv_wienerCircleFourierEquiv_apply]

/-- The Fourier transform `wienerCircleFourierEquiv` is isometric with respect to
`circleWienerNorm` and the $\ell^1(\mathbb{Z})$ Banach-algebra norm on `AddLpOneAlgebra ℤ`. -/
@[simp]
theorem norm_wienerCircleFourierEquiv (f : wienerCircleSubalgebra) :
    ‖wienerCircleFourierEquiv f‖ = circleWienerNorm (f : Circle → ℂ) := by
  rw [← AddLpOneAlgebra.tsum_norm_ofConv, circleWienerNorm_def]
  exact tsum_congr fun n ↦ by rw [ofConv_wienerCircleFourierEquiv_apply]

/-- For every `f : wienerCircleSubalgebra`, its Banach-algebra spectrum `spectrum ℂ f` coincides
with its pointwise range `Set.range (f : Circle → ℂ)`. -/
theorem spectrum_wienerCircleSubalgebra_eq_range (f : wienerCircleSubalgebra) :
    spectrum ℂ f = Set.range (fun z : Circle ↦ (f : C(Circle, ℂ)) z) := by
  have hspec :=
    AlgEquiv.spectrum_eq (wienerCircleEquivAddCircle (2 * Real.pi)).toAlgEquiv f
  rw [← hspec, AddCircle.wienerSubalgebra_spectrum_eq_range]
  ext w
  simp only [mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨AddCircle.homeomorphCircle Real.two_pi_pos.ne' x, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z, ?_⟩
    simp [coe_wienerCircleEquivAddCircle_apply]

/-! ### Coordinate inversion, conjugation, and monomials in `wienerCircleSubalgebra` -/

private def lpOneReflectStarAlgEquiv : AddLpOneAlgebra ℤ ≃⋆ₐ[ℂ] AddLpOneAlgebra ℤ where
  toFun a := AddLpOneAlgebra.toConv ⟨fun n : ℤ ↦ a.ofConv (-n), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact (Equiv.neg ℤ).summable_iff.mpr a.summable_norm_ofConv⟩
  invFun a := AddLpOneAlgebra.toConv ⟨fun n : ℤ ↦ a.ofConv (-n), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact (Equiv.neg ℤ).summable_iff.mpr a.summable_norm_ofConv⟩
  left_inv a := by ext n; simp
  right_inv a := by ext n; simp
  map_mul' a b := by
    ext n
    simp only [AddLpOneAlgebra.ofConv_mul_apply]
    refine ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun h ↦ ?_)
    simp [sub_eq_add_neg, add_comm]
  map_add' a b := by ext n; simp
  map_smul' c a := by ext n; simp
  map_star' a := by ext n; simp [AddLpOneAlgebra.ofConv_star_apply]

/-- Coordinate-inversion unital $\star$-algebra automorphism of `wienerCircleSubalgebra`, sending
`f(z)` to `f(z⁻¹)` (i.e., `f(e^{it}) ↦ f(e^{-it})`). -/
def wienerCircleInvEquiv : wienerCircleSubalgebra ≃⋆ₐ[ℂ] wienerCircleSubalgebra :=
  wienerCircleFourierEquiv.trans (lpOneReflectStarAlgEquiv.trans wienerCircleFourierEquiv.symm)

@[simp]
theorem coe_wienerCircleInvEquiv_apply (f : wienerCircleSubalgebra) (z : Circle) :
    ((wienerCircleInvEquiv f : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      (f : C(Circle, ℂ)) z⁻¹ := by
  have hdef : ((wienerCircleInvEquiv f : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      ((wienerCircleFourierEquiv.symm
        (lpOneReflectStarAlgEquiv (wienerCircleFourierEquiv f)) : wienerCircleSubalgebra) :
          C(Circle, ℂ)) z := rfl
  rw [hdef, coe_wienerCircleFourierEquiv_symm_apply, AddLpOneAlgebra.circleCharAlgHom_apply,
    wienerCircleSubalgebra_eval_eq_tsum f z⁻¹]
  refine ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun n ↦ ?_)
  simp [lpOneReflectStarAlgEquiv, Circle.coe_inv, zpow_neg]

@[simp]
theorem circleFourierCoeff_wienerCircleInvEquiv (f : wienerCircleSubalgebra) (n : ℤ) :
    circleFourierCoeff (wienerCircleInvEquiv f : Circle → ℂ) n =
      circleFourierCoeff (f : Circle → ℂ) (-n) := by
  rw [← ofConv_wienerCircleFourierEquiv_apply, ← ofConv_wienerCircleFourierEquiv_apply]
  have h : wienerCircleFourierEquiv (wienerCircleInvEquiv f) =
      lpOneReflectStarAlgEquiv (wienerCircleFourierEquiv f) :=
    wienerCircleFourierEquiv.apply_symm_apply _
  rw [h]
  rfl

@[simp]
theorem wienerCircleInvEquiv_involutive (f : wienerCircleSubalgebra) :
    wienerCircleInvEquiv (wienerCircleInvEquiv f) = f := by
  ext z
  simp

@[simp]
theorem circleFourierCoeff_star (f : wienerCircleSubalgebra) (n : ℤ) :
    circleFourierCoeff (star (f : Circle → ℂ)) n =
      star (circleFourierCoeff (f : Circle → ℂ) (-n)) := by
  have hcoe : star (f : Circle → ℂ) = ((star f : wienerCircleSubalgebra) : Circle → ℂ) := rfl
  rw [hcoe, ← ofConv_wienerCircleFourierEquiv_apply, map_star, AddLpOneAlgebra.ofConv_star_apply,
    ofConv_wienerCircleFourierEquiv_apply]

/-- Fourier coefficients of `star f` in `wienerCircleSubalgebra` satisfy
`circleFourierCoeff (star f) n = star (circleFourierCoeff f (-n))`. -/
theorem circleFourierCoeff_coe_star (f : wienerCircleSubalgebra) (n : ℤ) :
    circleFourierCoeff ((star f : wienerCircleSubalgebra) : Circle → ℂ) n =
      star (circleFourierCoeff (f : Circle → ℂ) (-n)) :=
  circleFourierCoeff_star f n

/-- The `n`-th Fourier monomial `z ↦ z ^ n` in `wienerCircleSubalgebra`. -/
def circleMonomial (n : ℤ) : wienerCircleSubalgebra :=
  wienerCircleFourierEquiv.symm (AddLpOneAlgebra.single n 1)

/-- Definitional expansion of `circleMonomial`. -/
theorem circleMonomial_def (n : ℤ) :
    circleMonomial n = wienerCircleFourierEquiv.symm (AddLpOneAlgebra.single n 1) := by
  rfl

@[simp, grind =]
theorem coe_circleMonomial_apply (n : ℤ) (z : Circle) :
    ((circleMonomial n : wienerCircleSubalgebra) : C(Circle, ℂ)) z = (z : ℂ) ^ n := by
  rw [circleMonomial_def, coe_wienerCircleFourierEquiv_symm_apply,
    AddLpOneAlgebra.circleCharAlgHom_single, one_mul]

@[simp]
theorem wienerCircleFourierEquiv_circleMonomial (n : ℤ) :
    wienerCircleFourierEquiv (circleMonomial n) = AddLpOneAlgebra.single n 1 :=
  wienerCircleFourierEquiv.apply_symm_apply _

@[simp]
theorem circleFourierCoeff_circleMonomial_self (n : ℤ) :
    circleFourierCoeff (circleMonomial n : Circle → ℂ) n = 1 := by
  rw [← ofConv_wienerCircleFourierEquiv_apply, wienerCircleFourierEquiv_circleMonomial,
    AddLpOneAlgebra.ofConv_single_self]

/-- Off-diagonal Fourier coefficients of `circleMonomial n` vanish. -/
theorem circleFourierCoeff_circleMonomial_of_ne {n m : ℤ} (hmn : m ≠ n) :
    circleFourierCoeff (circleMonomial n : Circle → ℂ) m = 0 := by
  rw [← ofConv_wienerCircleFourierEquiv_apply, wienerCircleFourierEquiv_circleMonomial,
    AddLpOneAlgebra.ofConv_single_of_ne 1 hmn]

@[simp]
theorem circleMonomial_zero : circleMonomial 0 = 1 := by
  rw [circleMonomial_def, ← AddLpOneAlgebra.one_def, map_one]

/-- Multiplicativity `circleMonomial (m + n) = circleMonomial m * circleMonomial n` of integer
Fourier monomials. -/
theorem circleMonomial_add (m n : ℤ) :
    circleMonomial (m + n) = circleMonomial m * circleMonomial n := by
  rw [circleMonomial_def, circleMonomial_def, circleMonomial_def, ← map_mul,
    AddLpOneAlgebra.single_mul_single, one_mul]

@[simp]
theorem wienerCircleInvEquiv_circleMonomial (n : ℤ) :
    wienerCircleInvEquiv (circleMonomial n) = circleMonomial (-n) := by
  ext z
  simp [Circle.coe_inv, zpow_neg]

@[simp]
theorem star_circleMonomial (n : ℤ) :
    star (circleMonomial n) = circleMonomial (-n) := by
  ext z
  have h1 : (((star (circleMonomial n) : wienerCircleSubalgebra) : C(Circle, ℂ)) z) =
      star (((circleMonomial n : wienerCircleSubalgebra) : C(Circle, ℂ)) z) := rfl
  rw [h1, coe_circleMonomial_apply, coe_circleMonomial_apply, Complex.star_def, map_zpow₀,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]

/-- Injectivity of `n ↦ circleMonomial n`. -/
theorem circleMonomial_injective : Function.Injective circleMonomial := fun m n h ↦ by
  by_contra hmn
  have h1 : circleFourierCoeff (circleMonomial m : Circle → ℂ) m =
      circleFourierCoeff (circleMonomial n : Circle → ℂ) m := by rw [h]
  rw [circleFourierCoeff_circleMonomial_self, circleFourierCoeff_circleMonomial_of_ne hmn] at h1
  exact one_ne_zero h1

end Papers.arxiv_2512_01173
