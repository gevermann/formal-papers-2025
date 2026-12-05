module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.Defs

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complex Homogeneous Convolutions on Finitely Generated Abelian Groups (`arXiv:2505.06757v1`)

This module formalizes Theorem 1.2 and the complex part of
Example 1.4 from Section 1 of Rachel Greenfeld and Terence Tao, *Some variants of the periodic
tiling conjecture* (`arXiv:2505.06757v1`). All declarations in this module hold under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06757.boundedFunToFinsupp`,
  `Papers.arxiv_2505_06757.boundedFunToFinsupp_injective`: canonical inverse identifying
  $\ell^\infty(G, R)_{\mathrm{c}}$ with finitely supported functions $G \to_0 R$.
* `Papers.arxiv_2505_06757.main_complex`,
  `Papers.arxiv_2505_06757.main_complex_compact`,
  `main_complex_of_mem_compactlySupportedSubgroup`: Theorem 1.2, characterizing nontrivial
  bounded solutions to $f * a = 0$ over
  $\mathbb{C}$ by vanishing of a unitary character Fourier coefficient $\widehat{f}(\chi) = 0$.
* `Papers.arxiv_2505_06757.example14Filter`,
  `Papers.arxiv_2505_06757.example14FilterComplex`,
  `Papers.arxiv_2505_06757.circleExpZChar`,
  `Papers.arxiv_2505_06757.fourierCoeffChar_example14FilterComplex`,
  `Papers.arxiv_2505_06757.example14FilterComplex_exists_fourierCoeffChar_eq_zero`,
  `Papers.arxiv_2505_06757.example14FilterComplex_exists_convLp_eq_zero`: complex part of
  Example 1.4 ($f = 3 \cdot \mathbf{1}_{\{-1, 1\}} - 2 \cdot \mathbf{1}_{\{0\}}$ on $\mathbb{Z}$).

## Source correspondence

* `ptc_variants.tex:240-248`: `main_complex`, `main_complex_compact`,
  `main_complex_of_mem_compactlySupportedSubgroup`.
* `ptc_variants.tex:264-265`: `example14Filter`, `example14FilterComplex`, `circleExpZChar`,
  `fourierCoeffChar_example14FilterComplex`,
  `example14FilterComplex_exists_fourierCoeffChar_eq_zero`,
  `example14FilterComplex_exists_convLp_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

/-! ### 1. Inverse Identification for Compactly Supported Functions -/

private noncomputable def boundedFunToFinsuppFun {G R : Type*} [NormedAddCommGroup R]
    (f : compactlySupportedSubgroup G R) : G →₀ R := by
  classical
  have hf := mem_compactlySupportedSubgroup_iff.mp f.2
  exact Finsupp.onFinset hf.toFinset (f.1 : G → R) (fun x hx ↦ hf.mem_toFinset.mpr hx)

private lemma boundedFunToFinsuppFun_apply {G R : Type*} [NormedAddCommGroup R]
    (f : compactlySupportedSubgroup G R) (x : G) :
    boundedFunToFinsuppFun f x = f.1 x := by
  classical
  dsimp [boundedFunToFinsuppFun]

/-- Canonical additive homomorphism identifying $\ell^\infty(G, R)_{\mathrm{c}}$ with
$G \to_0 R$. -/
noncomputable def boundedFunToFinsupp {G R : Type*} [NormedAddCommGroup R] :
    compactlySupportedSubgroup G R →+ (G →₀ R) where
  toFun := boundedFunToFinsuppFun
  map_zero' := by
    ext x
    rw [boundedFunToFinsuppFun_apply]
    simp
  map_add' f g := by
    ext x
    rw [boundedFunToFinsuppFun_apply, Finsupp.add_apply, boundedFunToFinsuppFun_apply,
      boundedFunToFinsuppFun_apply]
    rfl

@[simp, grind =]
lemma boundedFunToFinsupp_apply {G R : Type*} [NormedAddCommGroup R]
    (f : compactlySupportedSubgroup G R) (x : G) :
    boundedFunToFinsupp f x = f.1 x :=
  boundedFunToFinsuppFun_apply f x

lemma boundedFunToFinsupp_def {G R : Type*} [NormedAddCommGroup R]
    (f : compactlySupportedSubgroup G R) :
    (boundedFunToFinsupp f : G → R) = (f.1 : G → R) := by
  ext x
  exact boundedFunToFinsupp_apply f x

/-- `boundedFunToFinsupp` is injective. -/
theorem boundedFunToFinsupp_injective {G R : Type*} [NormedAddCommGroup R] :
    Function.Injective (boundedFunToFinsupp (G := G) (R := R)) := by
  intro f g h
  ext x
  have hx := congrArg (fun u : G →₀ R ↦ u x) h
  simpa [boundedFunToFinsupp_apply] using hx

@[simp]
lemma finsuppToBoundedFun_boundedFunToFinsupp {G R : Type*} [NormedAddCommGroup R]
    (f : compactlySupportedSubgroup G R) :
    finsuppToBoundedFun G R (boundedFunToFinsupp f) = f.1 := by
  ext x
  simp

@[simp]
lemma boundedFunToFinsupp_finsuppToBoundedFun {G R : Type*} [NormedAddCommGroup R]
    (f : G →₀ R) :
    boundedFunToFinsupp
      ⟨finsuppToBoundedFun G R f, finsuppToBoundedFun_mem_compactlySupportedSubgroup f⟩ = f := by
  ext x
  simp

/-! ### 2. Additive Equivalence Transport and Finite Abelian Orthogonality -/

private noncomputable def compAddEquiv {G G₀ R : Type*} [NormedAddCommGroup R]
    (φ : G₀ ≃ G) (a : BoundedFun G R) : BoundedFun G₀ R :=
  mkBoundedFun (fun y ↦ a (φ y)) ‖a‖ (fun y ↦ norm_boundedFun_apply_le a (φ y))

@[simp]
private lemma compAddEquiv_apply {G G₀ R : Type*} [NormedAddCommGroup R]
    (φ : G₀ ≃ G) (a : BoundedFun G R) (y : G₀) :
    compAddEquiv φ a y = a (φ y) := by
  simp [compAddEquiv]

private lemma convLp_equivMapDomain {G G₀ : Type*} [AddCommGroup G] [AddCommGroup G₀]
    (e : G ≃+ G₀) (f : G →₀ ℂ) (a : BoundedFun G ℂ) (y : G₀) :
    convLp (f.equivMapDomain e.toEquiv) (compAddEquiv e.symm.toEquiv a) y =
      convLp f a (e.symm y) := by
  rw [convLp_apply, convLp_apply]
  change (f.equivMapDomain e.toEquiv).sum
      (fun x c ↦ c * compAddEquiv e.symm.toEquiv a (y - x)) =
    f.sum (fun z c ↦ c * a (e.symm y - z))
  rw [Finsupp.sum_equivMapDomain]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only
  have hca : compAddEquiv e.symm.toEquiv a (y - e.toEquiv z) = a (e.symm (y - e.toEquiv z)) :=
    compAddEquiv_apply _ _ _
  have hsub : e.symm (y - e.toEquiv z) = e.symm y - z := by
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_sub, AddEquiv.symm_apply_apply]
  rw [hca, hsub]

private lemma fourierCoeffChar_equivMapDomain {G G₀ : Type*} [AddCommGroup G] [AddCommGroup G₀]
    (e : G ≃+ G₀) (f : G →₀ ℂ) (χ : AddChar G₀ Circle) :
    fourierCoeffChar (f.equivMapDomain e.toEquiv) χ =
      fourierCoeffChar f (χ.compAddMonoidHom e.toAddMonoidHom) := by
  rw [fourierCoeffChar_def, fourierCoeffChar_def]
  change (f.equivMapDomain e.toEquiv).sum (fun x c ↦ c * star (χ x : ℂ)) =
    f.sum (fun z c ↦ c * star (χ.compAddMonoidHom e.toAddMonoidHom z : ℂ))
  rw [Finsupp.sum_equivMapDomain]
  rfl

private noncomputable def finsuppAddEquivFun {α M : Type*} [Finite α] [AddCommMonoid M] :
    (α →₀ M) ≃+ (α → M) :=
  { Finsupp.equivFunOnFinite with
    map_add' := fun _ _ ↦ rfl }

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]

private lemma circle_star_coe (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Complex.star_def]
  exact (Circle.coe_inv_eq_conj z).symm

private noncomputable def finiteProdChar {ι : Type*} [Fintype ι] {N : ι → ℕ}
    [∀ i, NeZero (N i)] (k : ∀ i, ZMod (N i)) : AddChar (∀ i, ZMod (N i)) Circle where
  toFun h := ∏ i : ι, ZMod.toCircle (k i * h i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' h₁ h₂ := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private lemma finiteProdChar_coe {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    (k h : ∀ i, ZMod (N i)) :
    (finiteProdChar k h : ℂ) = ∏ i : ι, (ZMod.toCircle (k i * h i) : ℂ) :=
  circle_coe_prod Finset.univ fun i ↦ ZMod.toCircle (k i * h i)

private lemma sum_finiteProdChar_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ℕ}
    [∀ i, NeZero (N i)] (h : ∀ i, ZMod (N i)) :
    ∑ k : ∀ i, ZMod (N i), (finiteProdChar k h : ℂ) =
      if h = 0 then (Fintype.card (∀ i, ZMod (N i)) : ℂ) else 0 := by
  simp_rw [finiteProdChar_coe]
  have hsum : (∑ k : ∀ i, ZMod (N i), ∏ i : ι, (ZMod.toCircle (k i * h i) : ℂ)) =
      ∏ i : ι, ∑ ki : ZMod (N i), (ZMod.toCircle (ki * h i) : ℂ) :=
    (Fintype.prod_sum fun i ki ↦ (ZMod.toCircle (ki * h i) : ℂ)).symm
  rw [hsum]
  have hfac : ∀ i : ι,
      (∑ ki : ZMod (N i), (ZMod.toCircle (ki * h i) : ℂ)) =
        if h i = 0 then (Fintype.card (ZMod (N i)) : ℂ) else 0 := by
    intro i
    let ψ : AddChar (ZMod (N i)) ℂ :=
      ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulRight (h i))
    have hψ : ∀ ki : ZMod (N i), (ZMod.toCircle (ki * h i) : ℂ) = ψ ki := fun ki ↦ by
      simp [ψ, ZMod.stdAddChar_apply]
    simp_rw [hψ]
    classical
    rw [AddChar.sum_eq_ite ψ]
    have hzero : ψ = 0 ↔ h i = 0 := by
      constructor
      · intro h0
        have h1 : ψ 1 = 1 := by simp [h0]
        have h2 : ZMod.stdAddChar (h i) = ZMod.stdAddChar (0 : ZMod (N i)) := by
          simpa [ψ] using h1
        exact ZMod.injective_stdAddChar h2
      · intro hi
        ext ki
        simp [ψ, hi]
    simp only [hzero]
  simp_rw [hfac]
  split_ifs with hh
  · subst hh
    simp [Fintype.card_pi]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hh
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi₀)

/-! ### 3. Iterated Torus Integration and Integration by Parts -/

private noncomputable def torusInt : ∀ d : ℕ, ((Fin d → ℝ) → ℂ) → ℂ
  | 0, g => g Fin.elim0
  | d + 1, g => ∫ t in (0 : ℝ)..1, torusInt d (fun θ ↦ g (Fin.cons t θ))

private lemma continuous_finCons {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f₀ : X → ℝ} {f : X → Fin d → ℝ} (hf₀ : Continuous f₀) (hf : Continuous f) :
    Continuous fun x ↦ (Fin.cons (f₀ x) (f x) : Fin (d + 1) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp only [Fin.cons_zero]
    exact hf₀
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp hf

private lemma continuous_torusInt {X : Type*} [TopologicalSpace X] :
    ∀ (d : ℕ) {G : X → (Fin d → ℝ) → ℂ},
      Continuous (Function.uncurry G) → Continuous fun x ↦ torusInt d (G x)
  | 0, _, hG => hG.comp (continuous_id.prodMk continuous_const)
  | d + 1, G, hG => by
      let G' : X × ℝ → (Fin d → ℝ) → ℂ := fun p θ ↦ G p.1 (Fin.cons p.2 θ)
      have hG' : Continuous (Function.uncurry G') :=
        hG.comp (continuous_fst.fst.prodMk (continuous_finCons continuous_fst.snd continuous_snd))
      have h_inner : Continuous (Function.uncurry fun (x : X) (t : ℝ) ↦
          torusInt d (fun θ ↦ G x (Fin.cons t θ))) :=
        continuous_torusInt d hG'
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        h_inner continuous_const

private lemma continuous_torusInt_cons {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℂ}
    (hg : Continuous g) :
    Continuous fun t : ℝ ↦ torusInt d (fun θ ↦ g (Fin.cons t θ)) :=
  continuous_torusInt d (G := fun t θ ↦ g (Fin.cons t θ))
    (hg.comp (continuous_finCons continuous_fst continuous_snd))

private lemma torusInt_zero : ∀ (d : ℕ), torusInt d 0 = 0
  | 0 => rfl
  | d + 1 => by
      change (∫ t in (0 : ℝ)..1, torusInt d 0) = 0
      simp [torusInt_zero d]

private lemma torusInt_add :
    ∀ (d : ℕ) {g₁ g₂ : (Fin d → ℝ) → ℂ}, Continuous g₁ → Continuous g₂ →
      torusInt d (fun θ ↦ g₁ θ + g₂ θ) = torusInt d g₁ + torusInt d g₂
  | 0, _, _, _, _ => rfl
  | d + 1, g₁, g₂, hg₁, hg₂ => by
      have h_eq : (fun t : ℝ ↦ torusInt d (fun θ ↦ g₁ (Fin.cons t θ) + g₂ (Fin.cons t θ))) =
          fun t : ℝ ↦ torusInt d (fun θ ↦ g₁ (Fin.cons t θ)) +
            torusInt d (fun θ ↦ g₂ (Fin.cons t θ)) := by
        ext t
        exact torusInt_add d
          (hg₁.comp (continuous_finCons continuous_const continuous_id))
          (hg₂.comp (continuous_finCons continuous_const continuous_id))
      change (∫ t in (0 : ℝ)..1,
        torusInt d (fun θ ↦ g₁ (Fin.cons t θ) + g₂ (Fin.cons t θ))) = _
      rw [h_eq, intervalIntegral.integral_add
        ((continuous_torusInt_cons hg₁).intervalIntegrable 0 1)
        ((continuous_torusInt_cons hg₂).intervalIntegrable 0 1)]
      rfl

private lemma torusInt_const_mul :
    ∀ (d : ℕ) (c : ℂ) (g : (Fin d → ℝ) → ℂ),
      torusInt d (fun θ ↦ c * g θ) = c * torusInt d g
  | 0, _, _ => rfl
  | d + 1, c, g => by
      simp only [torusInt, torusInt_const_mul d c, intervalIntegral.integral_const_mul]

private lemma continuous_finset_sum_complex {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → X → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma torusInt_finset_sum {ι : Type*} (d : ℕ) (s : Finset ι)
    (g : ι → (Fin d → ℝ) → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    torusInt d (fun θ ↦ ∑ i ∈ s, g i θ) = ∑ i ∈ s, torusInt d (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact torusInt_zero d
  | insert a s ha ih =>
      have hg_s : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have h_eq : (fun θ ↦ ∑ i ∈ insert a s, g i θ) = fun θ ↦ g a θ + ∑ i ∈ s, g i θ := by
        ext θ; rw [Finset.sum_insert ha]
      rw [h_eq, torusInt_add d (hg a (Finset.mem_insert_self a s))
        (continuous_finset_sum_complex s g hg_s), Finset.sum_insert ha, ih hg_s]

private lemma norm_torusInt_le :
    ∀ (d : ℕ) (g : (Fin d → ℝ) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ θ ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1), ‖g θ‖ ≤ M) →
      ‖torusInt d g‖ ≤ M
  | 0, g, _, _, hM => hM Fin.elim0 fun i _ ↦ Fin.elim0 i
  | d + 1, g, M, hM0, hM => by
      change ‖∫ t in (0 : ℝ)..1, torusInt d (fun θ ↦ g (Fin.cons t θ))‖ ≤ M
      have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖torusInt d (fun θ ↦ g (Fin.cons t θ))‖ ≤ M := by
        intro t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        refine norm_torusInt_le d (fun θ ↦ g (Fin.cons t θ)) M hM0 fun θ hθ ↦ hM _ ?_
        intro i _
        refine Fin.cases ⟨ht.1.le, ht.2⟩ (fun j ↦ hθ j (Set.mem_univ j)) i
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa using hle

private lemma torusInt_swap :
    ∀ (d : ℕ) (F : ℝ → (Fin d → ℝ) → ℂ), Continuous (Function.uncurry F) →
      (∫ t in (0 : ℝ)..1, torusInt d (F t)) =
        torusInt d fun φ ↦ ∫ t in (0 : ℝ)..1, F t φ
  | 0, _, _ => rfl
  | d + 1, F, hF => by
      have h_slice : ∀ s : ℝ,
          Continuous (Function.uncurry fun t φ ↦ F t (Fin.cons s φ)) := fun s ↦
        hF.comp (continuous_fst.prodMk (continuous_finCons continuous_const continuous_snd))
      have hG : Continuous (Function.uncurry fun (p : ℝ × ℝ) (φ : Fin d → ℝ) ↦
          F p.1 (Fin.cons p.2 φ)) :=
        hF.comp (continuous_fst.fst.prodMk (continuous_finCons continuous_fst.snd continuous_snd))
      have h_inner : Continuous (Function.uncurry fun t s : ℝ ↦
          torusInt d (fun φ ↦ F t (Fin.cons s φ))) :=
        continuous_torusInt d hG
      have h_int : MeasureTheory.IntegrableOn
          (Function.uncurry fun t s : ℝ ↦ torusInt d (fun φ ↦ F t (Fin.cons s φ)))
          (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
        refine (h_inner.continuousOn.integrableOn_compact
          ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set ?_
        rw [Set.uIoc_of_le (by norm_num)]
        exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      calc
        ∫ t in (0 : ℝ)..1, torusInt (d + 1) (F t)
          = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
              torusInt d (fun φ ↦ F t (Fin.cons s φ)) := rfl
        _ = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
              torusInt d (fun φ ↦ F t (Fin.cons s φ)) :=
            MeasureTheory.intervalIntegral_intervalIntegral_swap h_int
        _ = ∫ s in (0 : ℝ)..1,
              torusInt d (fun φ ↦ ∫ t in (0 : ℝ)..1, F t (Fin.cons s φ)) := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            exact torusInt_swap d (fun t φ ↦ F t (Fin.cons s φ)) (h_slice s)
        _ = torusInt (d + 1) fun φ ↦ ∫ t in (0 : ℝ)..1, F t φ := rfl

private noncomputable def expDot {d : ℕ} (m : Fin d → ℤ) (θ : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℂ) * (θ j : ℂ))

private lemma continuous_expDot {d : ℕ} (m : Fin d → ℤ) : Continuous (expDot m) :=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum_complex Finset.univ
    (fun (j : Fin d) (θ : Fin d → ℝ) ↦ (m j : ℂ) * (θ j : ℂ)) fun j _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))

private lemma expDot_cons {d : ℕ} (m : Fin (d + 1) → ℤ) (t : ℝ) (φ : Fin d → ℝ) :
    expDot m (Fin.cons t φ) =
      Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t) * expDot (m ∘ Fin.succ) φ := by
  simp only [expDot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  rw [mul_add, Complex.exp_add]
  ring_nf

private lemma star_expDot {d : ℕ} (m : Fin d → ℤ) (θ : Fin d → ℝ) :
    star (expDot m θ) = expDot (-m) θ := by
  rw [Complex.star_def, expDot, expDot, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum, map_intCast,
    Pi.neg_apply, Int.cast_neg]
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]
  ring

private lemma intervalIntegral_exp_int_eq_ite (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    let F : ℝ → ℂ := fun t ↦
      (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)) t := by
      intro t _
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * s)
          (2 * Real.pi * Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (2 * Real.pi * Complex.I * (k : ℂ))
      convert harg.cexp.const_mul (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)) MeasureTheory.volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2
      ring
    simp [F, h1]

private lemma torusInt_expDot :
    ∀ (d : ℕ) (m : Fin d → ℤ), torusInt d (expDot m) = if m = 0 then 1 else 0
  | 0, m => by
      have hm : m = 0 := Subsingleton.elim m 0
      simp [torusInt, expDot, hm]
  | d + 1, m => by
      have h_eq : (fun t : ℝ ↦ torusInt d (fun φ ↦ expDot m (Fin.cons t φ))) =
          fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t) *
            torusInt d (expDot (m ∘ Fin.succ)) := by
        ext t
        simp_rw [expDot_cons]
        exact torusInt_const_mul d _ _
      change (∫ t in (0 : ℝ)..1, torusInt d (fun φ ↦ expDot m (Fin.cons t φ))) = _
      rw [h_eq, intervalIntegral.integral_mul_const, intervalIntegral_exp_int_eq_ite (m 0),
        torusInt_expDot d (m ∘ Fin.succ)]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        by_cases h0 : m 0 = 0
        · have htail : m ∘ Fin.succ ≠ 0 := by
            intro h
            apply hm
            ext i
            refine Fin.cases h0 (fun j ↦ congrFun h j) i
          simp [h0, htail]
        · simp [h0]

private noncomputable def finCons0CLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ Fin.cons (0 : ℝ) φ
      map_add' := fun φ₁ φ₂ ↦ by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      map_smul' := fun c φ ↦ by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i }

private lemma finCons0CLM_apply (d : ℕ) (φ : Fin d → ℝ) :
    finCons0CLM d φ = Fin.cons (0 : ℝ) φ :=
  rfl

private lemma finCons0CLM_single {d : ℕ} (j : Fin d) :
    finCons0CLM d (Pi.single j (1 : ℝ)) = Pi.single j.succ (1 : ℝ) := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [finCons0CLM_apply]
  · simp [finCons0CLM_apply, Pi.single_apply]

private lemma fin_cons_eq_add {d : ℕ} (t : ℝ) (φ : Fin d → ℝ) :
    Fin.cons t φ = Fin.cons t (0 : Fin d → ℝ) + finCons0CLM d φ := by
  ext i
  refine Fin.cases (by simp [finCons0CLM_apply]) (fun j ↦ by simp [finCons0CLM_apply]) i

private lemma fin_cons_eq_add_smul {d : ℕ} (t : ℝ) (φ : Fin d → ℝ) :
    Fin.cons t φ = Fin.cons (0 : ℝ) φ + t • Pi.single 0 (1 : ℝ) := by
  ext i
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  simp

private noncomputable def partialDerivCoord {d : ℕ} (j : Fin d) (g : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  fun θ ↦ fderiv ℝ g θ (Pi.single j 1)

private noncomputable def torusIbpOp {d : ℕ} (j : Fin d) (g : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  fun θ ↦ g θ - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * partialDerivCoord j (partialDerivCoord j g) θ

private noncomputable def applyAllIbp {d : ℕ} (g : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  (List.finRange d).foldr torusIbpOp g

private def IsZPeriodic {d : ℕ} (g : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ (θ : Fin d → ℝ) (k : Fin d → ℤ), g (fun i ↦ θ i + (k i : ℝ)) = g θ

open scoped ContDiff in
private lemma contDiff_partialDerivCoord {d : ℕ} (j : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (partialDerivCoord j g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private lemma isZPeriodic_partialDerivCoord {d : ℕ} (j : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : IsZPeriodic g) :
    IsZPeriodic (partialDerivCoord j g) := by
  intro θ k
  let v : Fin d → ℝ := fun i ↦ (k i : ℝ)
  have h_eq : (fun ψ ↦ g (ψ + v)) = g := by ext ψ; exact hg ψ k
  have hfd : fderiv ℝ g (θ + v) = fderiv ℝ g θ := by rw [← fderiv_comp_add_right v, h_eq]
  change fderiv ℝ g (θ + v) (Pi.single j 1) = fderiv ℝ g θ (Pi.single j 1)
  rw [hfd]

open scoped ContDiff in
private lemma contDiff_torusIbpOp {d : ℕ} (j : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (torusIbpOp j g) :=
  hg.sub (contDiff_const.mul (contDiff_partialDerivCoord j (contDiff_partialDerivCoord j hg)))

private lemma isZPeriodic_torusIbpOp {d : ℕ} (j : Fin d) {g : (Fin d → ℝ) → ℂ}
    (hg : IsZPeriodic g) :
    IsZPeriodic (torusIbpOp j g) := by
  intro θ k
  simp only [torusIbpOp]
  rw [hg θ k, isZPeriodic_partialDerivCoord j (isZPeriodic_partialDerivCoord j hg) θ k]

open scoped ContDiff in
private lemma contDiff_foldr_torusIbpOp {d : ℕ} :
    ∀ (l : List (Fin d)) {g : (Fin d → ℝ) → ℂ},
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ (l.foldr torusIbpOp g)
  | [], _, hg => hg
  | j :: js, _, hg => contDiff_torusIbpOp j (contDiff_foldr_torusIbpOp js hg)

private lemma isZPeriodic_foldr_torusIbpOp {d : ℕ} :
    ∀ (l : List (Fin d)) {g : (Fin d → ℝ) → ℂ},
      IsZPeriodic g → IsZPeriodic (l.foldr torusIbpOp g)
  | [], _, hg => hg
  | j :: js, _, hg => isZPeriodic_torusIbpOp j (isZPeriodic_foldr_torusIbpOp js hg)

open scoped ContDiff in
private lemma partialDerivCoord_succ_cons {d : ℕ} (j : Fin d) {g : (Fin (d + 1) → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) (t : ℝ) (φ : Fin d → ℝ) :
    partialDerivCoord j.succ g (Fin.cons t φ) =
      partialDerivCoord j (fun ψ ↦ g (Fin.cons t ψ)) φ := by
  have hdiff : DifferentiableAt ℝ g (Fin.cons t φ) := (hg.differentiable (by simp)) _
  have haff : HasFDerivAt (fun ψ ↦ Fin.cons t (0 : Fin d → ℝ) + finCons0CLM d ψ)
      (finCons0CLM d) φ :=
    (finCons0CLM d).hasFDerivAt.const_add (Fin.cons t (0 : Fin d → ℝ))
  have h2 : HasFDerivAt g (fderiv ℝ g (Fin.cons t φ))
      (Fin.cons t (0 : Fin d → ℝ) + finCons0CLM d φ) := by
    rw [← fin_cons_eq_add t φ]
    exact hdiff.hasFDerivAt
  have hcomp : HasFDerivAt (fun ψ ↦ g (Fin.cons t ψ))
      ((fderiv ℝ g (Fin.cons t φ)).comp (finCons0CLM d)) φ := by
    have h_eq : (fun ψ ↦ g (Fin.cons t ψ)) =
        fun ψ ↦ g (Fin.cons t (0 : Fin d → ℝ) + finCons0CLM d ψ) := by
      ext ψ; rw [fin_cons_eq_add]
    rw [h_eq]
    exact h2.comp φ haff
  simp only [partialDerivCoord, hcomp.fderiv, ContinuousLinearMap.comp_apply, finCons0CLM_single]

open scoped ContDiff in
private lemma torusIbpOp_succ_cons {d : ℕ} (j : Fin d) {g : (Fin (d + 1) → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) (t : ℝ) (φ : Fin d → ℝ) :
    torusIbpOp j.succ g (Fin.cons t φ) = torusIbpOp j (fun ψ ↦ g (Fin.cons t ψ)) φ := by
  have h2 : (fun ψ ↦ partialDerivCoord j.succ g (Fin.cons t ψ)) =
      partialDerivCoord j (fun ψ ↦ g (Fin.cons t ψ)) := by
    ext ψ
    exact partialDerivCoord_succ_cons j hg t ψ
  change torusIbpOp j.succ g (Fin.cons t φ) = _
  dsimp [torusIbpOp]
  rw [partialDerivCoord_succ_cons j (contDiff_partialDerivCoord j.succ hg) t φ, h2]

open scoped ContDiff in
private lemma foldr_map_succ_torusIbpOp_cons {d : ℕ} (t : ℝ) :
    ∀ (l : List (Fin d)) {g : (Fin (d + 1) → ℝ) → ℂ}, ContDiff ℝ ∞ g →
      ∀ φ : Fin d → ℝ,
        ((l.map Fin.succ).foldr torusIbpOp g) (Fin.cons t φ) =
          (l.foldr torusIbpOp fun ψ ↦ g (Fin.cons t ψ)) φ
  | [], _, _, _ => rfl
  | j :: js, g, hg, φ => by
      have hIH : (fun ψ ↦ ((js.map Fin.succ).foldr torusIbpOp g) (Fin.cons t ψ)) =
          js.foldr torusIbpOp fun ψ ↦ g (Fin.cons t ψ) := by
        ext ψ; exact foldr_map_succ_torusIbpOp_cons t js hg ψ
      have hcont : ContDiff ℝ ∞ ((js.map Fin.succ).foldr torusIbpOp g) :=
        contDiff_foldr_torusIbpOp (js.map Fin.succ) hg
      change torusIbpOp j.succ ((js.map Fin.succ).foldr torusIbpOp g) (Fin.cons t φ) =
        torusIbpOp j (js.foldr torusIbpOp fun ψ ↦ g (Fin.cons t ψ)) φ
      rw [torusIbpOp_succ_cons j hcont t φ, hIH]

open scoped ContDiff in
private lemma hasDerivAt_cons_coord0 {d : ℕ} {h : (Fin (d + 1) → ℝ) → ℂ}
    (hh : ContDiff ℝ ∞ h) (φ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h (Fin.cons s φ)) (partialDerivCoord 0 h (Fin.cons t φ)) t := by
  have hdiff : DifferentiableAt ℝ h (Fin.cons (0 : ℝ) φ + t • Pi.single 0 (1 : ℝ)) := by
    rw [← fin_cons_eq_add_smul]; exact (hh.differentiable (by simp)) _
  have hline : HasDerivAt (fun s : ℝ ↦ Fin.cons (0 : ℝ) φ + s • Pi.single 0 (1 : ℝ))
      (Pi.single 0 (1 : ℝ)) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single 0 (1 : ℝ))).const_add
      (Fin.cons (0 : ℝ) φ : Fin (d + 1) → ℝ)
  have h_eq : (fun s : ℝ ↦ h (Fin.cons s φ)) =
      fun s : ℝ ↦ h (Fin.cons (0 : ℝ) φ + s • Pi.single 0 (1 : ℝ)) := by
    ext s; rw [fin_cons_eq_add_smul]
  rw [h_eq]
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hline
  dsimp [Function.comp_def] at hcomp
  rw [← fin_cons_eq_add_smul] at hcomp
  exact hcomp

private lemma intervalIntegral_ibp_1d (m₀ : ℤ) {u u' u'' : ℝ → ℂ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t)
    (hcu : Continuous u) (hcu'' : Continuous u'')
    (hu10 : u 1 = u 0) (hu'10 : u' 1 = u' 0) :
    (∫ t in (0 : ℝ)..1, u t * Complex.exp (2 * Real.pi * Complex.I * (m₀ : ℂ) * t)) =
      (1 + (m₀ : ℂ) ^ 2)⁻¹ *
        ∫ t in (0 : ℝ)..1, (u t - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * u'' t) *
          Complex.exp (2 * Real.pi * Complex.I * (m₀ : ℂ) * t) := by
  let k : ℂ := 2 * Real.pi * Complex.I * (m₀ : ℂ)
  let em : ℝ → ℂ := fun t ↦ Complex.exp (k * t)
  have hem : ∀ t, HasDerivAt em (k * em t) t := fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ k * s) k t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k
    simpa [em, mul_comm k] using harg.cexp
  let W : ℝ → ℂ := fun t ↦ (u' t - k * u t) * em t
  have hW : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt W ((u'' t + (4 * Real.pi ^ 2 * (m₀ : ℂ) ^ 2) * u t) * em t) t := by
    intro t _
    have hlin : HasDerivAt (fun s ↦ u' s - k * u s) (u'' t - k * u' t) t :=
      (hu' t).sub ((hu t).const_mul k)
    have hmul := hlin.mul (hem t)
    convert hmul using 1
    have hk2 : k ^ 2 = -(4 * Real.pi ^ 2 * (m₀ : ℂ) ^ 2) := by
      dsimp [k]; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
    have hgoal : (u'' t + 4 * (Real.pi : ℂ) ^ 2 * (m₀ : ℂ) ^ 2 * u t) * em t =
        (u'' t - k * u' t) * em t + (u' t - k * u t) * (k * em t) := by
      linear_combination (u t * em t) * hk2
    exact hgoal
  have hem10 : em 1 = em 0 := by
    have h1 : Complex.exp (k * (1 : ℝ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I m₀ using 2
      dsimp [k]; ring
    simp [em, h1]
  have hcont_em : Continuous em :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint1 : IntervalIntegrable
      (fun t ↦ (u'' t + (4 * Real.pi ^ 2 * (m₀ : ℂ) ^ 2) * u t) * em t)
      MeasureTheory.volume 0 1 :=
    ((hcu''.add (continuous_const.mul hcu)).mul hcont_em).intervalIntegrable 0 1
  have hftc : (∫ t in (0 : ℝ)..1,
      (u'' t + (4 * Real.pi ^ 2 * (m₀ : ℂ) ^ 2) * u t) * em t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW hint1]
    simp [W, hu10, hu'10, hem10]
  have hint_rhs : IntervalIntegrable
      (fun t ↦ ((4 * Real.pi ^ 2 : ℂ) * u t - u'' t) * em t) MeasureTheory.volume 0 1 :=
    (((continuous_const.mul hcu).sub hcu'').mul hcont_em).intervalIntegrable 0 1
  have h_id : (fun t : ℝ ↦ (4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2)) * (u t * em t)) =
      fun t : ℝ ↦ ((4 * Real.pi ^ 2 : ℂ) * u t - u'' t) * em t +
        (u'' t + (4 * Real.pi ^ 2 * (m₀ : ℂ) ^ 2) * u t) * em t := by
    ext t; ring
  have h_int_eq : (4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2)) * (∫ t in (0 : ℝ)..1, u t * em t) =
      ∫ t in (0 : ℝ)..1, ((4 * Real.pi ^ 2 : ℂ) * u t - u'' t) * em t := by
    rw [← intervalIntegral.integral_const_mul, h_id,
      intervalIntegral.integral_add hint_rhs hint1, hftc, add_zero]
  have hpi : (4 * Real.pi ^ 2 : ℂ) ≠ 0 := by
    have : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hm0 : (1 + (m₀ : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + (m₀ : ℝ) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have h_integrand : (fun t : ℝ ↦
      (4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2))⁻¹ * (((4 * Real.pi ^ 2 : ℂ) * u t - u'' t) * em t)) =
      fun t : ℝ ↦ (1 + (m₀ : ℂ) ^ 2)⁻¹ *
        ((u t - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * u'' t) * em t) := by
    ext t
    push_cast
    field_simp [hpi, hm0]
  calc
    ∫ t in (0 : ℝ)..1, u t * em t
      = (4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2))⁻¹ *
          ((4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2)) * ∫ t in (0 : ℝ)..1, u t * em t) := by
          rw [inv_mul_cancel_left₀ (mul_ne_zero hpi hm0)]
    _ = (4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2))⁻¹ *
          ∫ t in (0 : ℝ)..1, ((4 * Real.pi ^ 2 : ℂ) * u t - u'' t) * em t := by rw [h_int_eq]
    _ = ∫ t in (0 : ℝ)..1, (4 * Real.pi ^ 2 * (1 + (m₀ : ℂ) ^ 2))⁻¹ *
          (((4 * Real.pi ^ 2 : ℂ) * u t - u'' t) * em t) :=
          (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ t in (0 : ℝ)..1, (1 + (m₀ : ℂ) ^ 2)⁻¹ *
          ((u t - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * u'' t) * em t) := by rw [h_integrand]
    _ = (1 + (m₀ : ℂ) ^ 2)⁻¹ *
          ∫ t in (0 : ℝ)..1, (u t - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * u'' t) * em t :=
          intervalIntegral.integral_const_mul _ _

open scoped ContDiff in
private lemma torusInt_ibp_zero {d : ℕ} (m : Fin (d + 1) → ℤ) {h : (Fin (d + 1) → ℝ) → ℂ}
    (hh : ContDiff ℝ ∞ h) (hper : IsZPeriodic h) :
    torusInt (d + 1) (fun θ ↦ h θ * expDot m θ) =
      (1 + ((m 0 : ℤ) : ℂ) ^ 2)⁻¹ *
        torusInt (d + 1) (fun θ ↦ torusIbpOp 0 h θ * expDot m θ) := by
  let c₀ : ℂ := (1 + ((m 0 : ℤ) : ℂ) ^ 2)⁻¹
  have h_1d : ∀ φ : Fin d → ℝ,
      (∫ t in (0 : ℝ)..1, h (Fin.cons t φ) *
        Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t)) =
      c₀ * ∫ t in (0 : ℝ)..1, torusIbpOp 0 h (Fin.cons t φ) *
        Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t) := by
    intro φ
    have h1eq : (Fin.cons (1 : ℝ) φ : Fin (d + 1) → ℝ) =
        fun i ↦ (Fin.cons (0 : ℝ) φ : Fin (d + 1) → ℝ) i +
          ((Pi.single 0 (1 : ℤ) : Fin (d + 1) → ℤ) i : ℝ) := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
    have hcu : Continuous fun t : ℝ ↦ h (Fin.cons t φ) :=
      hh.continuous.comp (continuous_finCons continuous_id continuous_const)
    have hcu'' : Continuous fun t : ℝ ↦
        partialDerivCoord 0 (partialDerivCoord 0 h) (Fin.cons t φ) :=
      (contDiff_partialDerivCoord 0 (contDiff_partialDerivCoord 0 hh)).continuous.comp
        (continuous_finCons continuous_id continuous_const)
    have hu10 : h (Fin.cons (1 : ℝ) φ) = h (Fin.cons (0 : ℝ) φ) := by
      simpa [h1eq] using hper (Fin.cons (0 : ℝ) φ) (Pi.single 0 (1 : ℤ))
    have hu'10 : partialDerivCoord 0 h (Fin.cons (1 : ℝ) φ) =
        partialDerivCoord 0 h (Fin.cons (0 : ℝ) φ) := by
      simpa [h1eq] using
        isZPeriodic_partialDerivCoord 0 hper (Fin.cons (0 : ℝ) φ) (Pi.single 0 (1 : ℤ))
    exact intervalIntegral_ibp_1d (m 0) (hasDerivAt_cons_coord0 hh φ)
      (hasDerivAt_cons_coord0 (contDiff_partialDerivCoord 0 hh) φ) hcu hcu'' hu10 hu'10
  have hF1 : Continuous
      (Function.uncurry fun t φ ↦ h (Fin.cons t φ) * expDot m (Fin.cons t φ)) :=
    (hh.continuous.mul (continuous_expDot m)).comp
      (continuous_finCons continuous_fst continuous_snd)
  have hF2 : Continuous (Function.uncurry fun t φ ↦
      torusIbpOp 0 h (Fin.cons t φ) * expDot m (Fin.cons t φ)) :=
    ((contDiff_torusIbpOp 0 hh).continuous.mul (continuous_expDot m)).comp
      (continuous_finCons continuous_fst continuous_snd)
  calc
    torusInt (d + 1) (fun θ ↦ h θ * expDot m θ)
      = ∫ t in (0 : ℝ)..1, torusInt d (fun φ ↦ h (Fin.cons t φ) * expDot m (Fin.cons t φ)) := rfl
    _ = torusInt d (fun φ ↦ ∫ t in (0 : ℝ)..1, h (Fin.cons t φ) * expDot m (Fin.cons t φ)) :=
        torusInt_swap d _ hF1
    _ = torusInt d (fun φ ↦
          (∫ t in (0 : ℝ)..1, h (Fin.cons t φ) *
            Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t)) *
          expDot (m ∘ Fin.succ) φ) := by
        congr 1; ext φ; simp_rw [expDot_cons, ← mul_assoc, intervalIntegral.integral_mul_const]
    _ = torusInt d (fun φ ↦ c₀ *
          ((∫ t in (0 : ℝ)..1, torusIbpOp 0 h (Fin.cons t φ) *
            Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t)) *
          expDot (m ∘ Fin.succ) φ)) := by
        congr 1; ext φ; rw [h_1d φ, mul_assoc]
    _ = c₀ * torusInt d (fun φ ↦
          ∫ t in (0 : ℝ)..1, torusIbpOp 0 h (Fin.cons t φ) * expDot m (Fin.cons t φ)) := by
        rw [torusInt_const_mul]; congr 2; ext φ
        simp_rw [expDot_cons, ← mul_assoc, intervalIntegral.integral_mul_const]
    _ = c₀ * ∫ t in (0 : ℝ)..1,
          torusInt d (fun φ ↦ torusIbpOp 0 h (Fin.cons t φ) * expDot m (Fin.cons t φ)) := by
        rw [← torusInt_swap d _ hF2]
    _ = c₀ * torusInt (d + 1) (fun θ ↦ torusIbpOp 0 h θ * expDot m θ) := rfl

open scoped ContDiff in
private lemma torusInt_applyAllIbp :
    ∀ (d : ℕ) (m : Fin d → ℤ) {g : (Fin d → ℝ) → ℂ}, ContDiff ℝ ∞ g → IsZPeriodic g →
      torusInt d (fun θ ↦ g θ * expDot m θ) =
        (∏ j : Fin d, (1 + ((m j : ℤ) : ℂ) ^ 2)⁻¹) *
          torusInt d (fun θ ↦ applyAllIbp g θ * expDot m θ)
  | 0, m, g, _, _ => by simp [applyAllIbp]
  | d + 1, m, g, hg, hper => by
      let g_tail : (Fin (d + 1) → ℝ) → ℂ :=
        ((List.finRange d).map Fin.succ).foldr torusIbpOp g
      have hg_tail_cd : ContDiff ℝ ∞ g_tail := contDiff_foldr_torusIbpOp _ hg
      have hg_tail_per : IsZPeriodic g_tail := isZPeriodic_foldr_torusIbpOp _ hper
      have h_slice : ∀ t : ℝ,
          torusInt d (fun φ ↦ g (Fin.cons t φ) * expDot (m ∘ Fin.succ) φ) =
            (∏ j : Fin d, (1 + ((m j.succ : ℤ) : ℂ) ^ 2)⁻¹) *
              torusInt d (fun φ ↦ g_tail (Fin.cons t φ) * expDot (m ∘ Fin.succ) φ) := by
        intro t
        have h_aff : ContDiff ℝ ∞ (fun φ : Fin d → ℝ ↦ (Fin.cons t φ : Fin (d + 1) → ℝ)) := by
          have h_eq : (fun φ : Fin d → ℝ ↦ (Fin.cons t φ : Fin (d + 1) → ℝ)) =
              fun φ ↦ Fin.cons t (0 : Fin d → ℝ) + finCons0CLM d φ :=
            funext (fin_cons_eq_add t)
          rw [h_eq]
          exact contDiff_const.add (finCons0CLM d).contDiff
        have h_cd : ContDiff ℝ ∞ (fun φ : Fin d → ℝ ↦ g (Fin.cons t φ)) := hg.comp h_aff
        have h_per : IsZPeriodic (fun φ : Fin d → ℝ ↦ g (Fin.cons t φ)) := by
          intro φ k
          have hk : (Fin.cons t (fun i ↦ φ i + (k i : ℝ)) : Fin (d + 1) → ℝ) =
              fun j ↦ (Fin.cons t φ : Fin (d + 1) → ℝ) j +
                ((Fin.cons (0 : ℤ) k : Fin (d + 1) → ℤ) j : ℝ) := by
            ext j
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
          dsimp only
          rw [hk]
          exact hper (Fin.cons t φ) (Fin.cons (0 : ℤ) k)
        have h_ih := torusInt_applyAllIbp d (m ∘ Fin.succ) h_cd h_per
        simp only [Function.comp_apply] at h_ih ⊢
        rw [h_ih]
        congr 2; ext φ
        simp only [applyAllIbp, g_tail]
        rw [foldr_map_succ_torusIbpOp_cons t (List.finRange d) hg φ]
      have h_outer : torusInt (d + 1) (fun θ ↦ g θ * expDot m θ) =
          (∏ j : Fin d, (1 + ((m j.succ : ℤ) : ℂ) ^ 2)⁻¹) *
            torusInt (d + 1) (fun θ ↦ g_tail θ * expDot m θ) := by
        change (∫ t in (0 : ℝ)..1,
          torusInt d (fun φ ↦ g (Fin.cons t φ) * expDot m (Fin.cons t φ))) = _
        have h_eq1 : (fun t : ℝ ↦ torusInt d (fun φ ↦ g (Fin.cons t φ) * expDot m (Fin.cons t φ))) =
            fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t) *
              torusInt d (fun φ ↦ g (Fin.cons t φ) * expDot (m ∘ Fin.succ) φ) := by
          ext t; simp_rw [expDot_cons, mul_left_comm (g (Fin.cons t _)), ← torusInt_const_mul]
        have h_eq2 : (fun t : ℝ ↦
            torusInt d (fun φ ↦ g_tail (Fin.cons t φ) * expDot m (Fin.cons t φ))) =
            fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * t) *
              torusInt d (fun φ ↦ g_tail (Fin.cons t φ) * expDot (m ∘ Fin.succ) φ) := by
          ext t; simp_rw [expDot_cons, mul_left_comm (g_tail (Fin.cons t _)), ← torusInt_const_mul]
        rw [h_eq1]
        simp_rw [h_slice, mul_left_comm (Complex.exp _), intervalIntegral.integral_const_mul]
        change _ = (∏ j : Fin d, (1 + ((m j.succ : ℤ) : ℂ) ^ 2)⁻¹) *
          ∫ t in (0 : ℝ)..1, torusInt d (fun φ ↦ g_tail (Fin.cons t φ) * expDot m (Fin.cons t φ))
        rw [h_eq2]
      rw [h_outer, torusInt_ibp_zero m hg_tail_cd hg_tail_per]
      have h_app : applyAllIbp g = torusIbpOp 0 g_tail := by
        rw [applyAllIbp, List.finRange_succ, List.foldr_cons]
      rw [h_app, Fin.prod_univ_succ]
      ring

private lemma summable_one_add_sq_inv_int :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2)⁻¹ := by
  have hp : Summable fun k : ℤ ↦ 1 / (k : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hdom : Summable fun k : ℤ ↦ 1 / (k : ℝ) ^ 2 + if k = 0 then (1 : ℝ) else 0 :=
    hp.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
  by_cases hk : k = 0
  · subst hk; norm_num
  · have hpos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    simp only [hk, ↓reduceIte, add_zero, one_div]
    exact inv_anti₀ hpos (by linarith)

private lemma summable_prod_one_add_sq_inv :
    ∀ d : ℕ, Summable fun m : Fin d → ℤ ↦ ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹
  | 0 => Summable.of_finite
  | d + 1 => by
      let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
        Fin.consEquiv (fun _ ↦ ℤ)
      rw [← Equiv.summable_iff (e := e)]
      have h_eq : ((fun m : Fin (d + 1) → ℤ ↦ ∏ j : Fin (d + 1), (1 + (m j : ℝ) ^ 2)⁻¹) ∘ e) =
          fun p : ℤ × (Fin d → ℤ) ↦
            (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ j : Fin d, (1 + (p.2 j : ℝ) ^ 2)⁻¹ := by
        ext ⟨t, φ⟩
        simp only [Function.comp_apply, e]
        rw [Fin.prod_univ_succ]
        simp
      rw [h_eq]
      exact Summable.mul_of_nonneg summable_one_add_sq_inv_int
        (summable_prod_one_add_sq_inv d)
        (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

/-! ### 4. Main Complex Theorem -/

private noncomputable def torusChar {d : ℕ} {ι : Type*} [Fintype ι] {N : ι → ℕ}
    [∀ i, NeZero (N i)] (θ : Fin d → ℝ) (k : ∀ i, ZMod (N i)) :
    AddChar ((Fin d → ℤ) × (∀ i, ZMod (N i))) Circle where
  toFun x := (∏ j : Fin d, (Circle.exp (2 * Real.pi * θ j)) ^ x.1 j) * finiteProdChar k x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib,
      AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _

private lemma expDot_eq_prod_circle {d : ℕ} (n : Fin d → ℤ) (θ : Fin d → ℝ) :
    expDot n θ = ((∏ j : Fin d, (Circle.exp (2 * Real.pi * θ j)) ^ n j : Circle) : ℂ) := by
  rw [circle_coe_prod]
  simp only [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_sum,
    Finset.mul_sum, expDot]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma torusChar_coe {d : ℕ} {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    (θ : Fin d → ℝ) (k : ∀ i, ZMod (N i)) (n : Fin d → ℤ) (h : ∀ i, ZMod (N i)) :
    (torusChar θ k (n, h) : ℂ) = expDot n θ * (finiteProdChar k h : ℂ) := by
  exact (Circle.coe_mul (∏ j : Fin d, (Circle.exp (2 * Real.pi * θ j)) ^ n j)
    (finiteProdChar k h)).trans (by rw [← expDot_eq_prod_circle])

private lemma torusChar_star_coe {d : ℕ} {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    (θ : Fin d → ℝ) (k : ∀ i, ZMod (N i)) (n : Fin d → ℤ) (h : ∀ i, ZMod (N i)) :
    star (torusChar θ k (n, h) : ℂ) = expDot (-n) θ * star (finiteProdChar k h : ℂ) := by
  rw [torusChar_coe, star_mul', star_expDot, mul_comm]

open scoped ContDiff in
private lemma main_complex_forward_model {d : ℕ} {ι : Type*} [Finite ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    (f : ((Fin d → ℤ) × (∀ i, ZMod (N i))) →₀ ℂ)
    (hno : ∀ χ : AddChar ((Fin d → ℤ) × (∀ i, ZMod (N i))) Circle,
      fourierCoeffChar f χ ≠ 0)
    (a : BoundedFun ((Fin d → ℤ) × (∀ i, ZMod (N i))) ℂ)
    (ha : convLp f a = 0) :
    a = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let H := ∀ i : ι, ZMod (N i)
  let P : H → (Fin d → ℝ) → ℂ := fun k θ ↦ fourierCoeffChar f (torusChar θ k)
  have hP_ne : ∀ k θ, P k θ ≠ 0 := fun k θ ↦ hno (torusChar θ k)
  have hP_cd : ∀ k, ContDiff ℝ ∞ (P k) := by
    intro k
    have h_eq : P k = fun θ ↦ ∑ x ∈ f.support,
        f x * star (finiteProdChar k x.2 : ℂ) * expDot (-x.1) θ := by
      ext θ; simp only [P, fourierCoeffChar_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [torusChar_star_coe]; ring
    rw [h_eq]
    refine ContDiff.sum fun x _ ↦ contDiff_const.mul (ContDiff.cexp (contDiff_const.mul ?_))
    exact ContDiff.sum fun j _ ↦
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) j))
  have hP_per : ∀ k, IsZPeriodic (P k) := by
    intro k θ z
    simp only [P, fourierCoeffChar_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have htc : torusChar (fun i ↦ θ i + (z i : ℝ)) k x = torusChar θ k x := by
      simp only [torusChar, AddChar.coe_mk]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (z j : ℝ),
        Circle.exp_int_mul_two_pi, mul_one]
    rw [htc]
  let g : H → (Fin d → ℝ) → ℂ := fun k θ ↦ (P k θ)⁻¹
  have hg_cd : ∀ k, ContDiff ℝ ∞ (g k) := fun k ↦ (hP_cd k).inv (hP_ne k)
  have hg_per : ∀ k, IsZPeriodic (g k) := fun k θ z ↦ by simp [g, hP_per k θ z]
  let F : (Fin d → ℤ) × H → ℂ := fun x ↦
    (Fintype.card H : ℂ)⁻¹ * ∑ k : H, (finiteProdChar k x.2 : ℂ) *
      torusInt d (fun θ ↦ g k θ * expDot x.1 θ)
  have hF_summable_norm : Summable fun x : (Fin d → ℤ) × H ↦ ‖F x‖ := by
    have hbound_k : ∀ k : H, ∃ C : ℝ, 0 ≤ C ∧
        ∀ θ ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
          ‖applyAllIbp (g k) θ‖ ≤ C := by
      intro k
      have hcont : Continuous (applyAllIbp (g k)) :=
        (contDiff_foldr_torusIbpOp (List.finRange d) (hg_cd k)).continuous
      obtain ⟨C, hC⟩ :=
        (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).exists_bound_of_continuousOn
          hcont.continuousOn
      exact ⟨max C 0, le_max_right _ _, fun θ hθ ↦ (hC θ hθ).trans (le_max_left _ _)⟩
    choose C hC0 hC using hbound_k
    let M : ℝ := ∑ k : H, C k
    have h_norm_le : ∀ m : Fin d → ℤ, ∀ h : H,
        ‖F (m, h)‖ ≤ M * ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ := by
      intro m h
      have h_ibp : ∀ k : H,
          ‖torusInt d (fun θ ↦ g k θ * expDot m θ)‖ ≤
            C k * ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ := by
        intro k
        rw [torusInt_applyAllIbp d m (hg_cd k) (hg_per k), norm_mul]
        have h_prod_norm : ‖∏ j : Fin d, (1 + ((m j : ℤ) : ℂ) ^ 2)⁻¹‖ =
            ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ := by
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [norm_inv]
          have hpos : (0 : ℝ) < 1 + (m j : ℝ) ^ 2 := by positivity
          have hcast : ((1 + ((m j : ℤ) : ℂ) ^ 2) : ℂ) = ((1 + (m j : ℝ) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        rw [h_prod_norm, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
        refine norm_torusInt_le d _ (C k) (hC0 k) fun θ hθ ↦ ?_
        have hexp_norm : ‖expDot m θ‖ = 1 := by
          rw [expDot_eq_prod_circle, Circle.norm_coe]
        rw [norm_mul, hexp_norm, mul_one]
        exact hC k θ hθ
      calc
        ‖F (m, h)‖
          = ‖(Fintype.card H : ℂ)⁻¹‖ * ‖∑ k : H, (finiteProdChar k h : ℂ) *
              torusInt d (fun θ ↦ g k θ * expDot m θ)‖ := norm_mul _ _
        _ ≤ (Fintype.card H : ℝ)⁻¹ * ∑ k : H,
              ‖(finiteProdChar k h : ℂ) * torusInt d (fun θ ↦ g k θ * expDot m θ)‖ := by
              refine mul_le_mul_of_nonneg ?_ (norm_sum_le _ _) (by positivity) (by positivity)
              rw [norm_inv, Complex.norm_natCast]
        _ ≤ 1 * ∑ k : H, C k * ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ := by
              refine mul_le_mul ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
                (Finset.sum_nonneg fun k _ ↦ norm_nonneg _) (by positivity)
              · rw [inv_le_one_iff₀]; right; exact_mod_cast (Fintype.card_pos (α := H))
              · rw [norm_mul, Circle.norm_coe, one_mul]; exact h_ibp k
        _ = M * ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ := by rw [one_mul, ← Finset.sum_mul]
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_prod_one_add_sq_inv d).mul_left (Fintype.card H * M))
    rw [tsum_eq_sum (s := Finset.univ) (fun _ hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    calc
      ∑ h : H, ‖F (m, h)‖
        ≤ ∑ _ : H, M * ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun h _ ↦ h_norm_le m h
      _ = (Fintype.card H * M) * ∏ j : Fin d, (1 + (m j : ℝ) ^ 2)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hF_inv : ∀ w : (Fin d → ℤ) × H,
      ∑ z ∈ f.support, F (w - z) * f z = if w = 0 then (1 : ℂ) else 0 := by
    rintro ⟨m, h⟩
    have h_inner : ∀ k : H,
        (∑ z ∈ f.support, (finiteProdChar k (h - z.2) : ℂ) *
          torusInt d (fun θ ↦ g k θ * expDot (m - z.1) θ) * f z) =
        (finiteProdChar k h : ℂ) * torusInt d (fun θ ↦ expDot m θ) := by
      intro k
      have h_term : ∀ z ∈ f.support,
          (finiteProdChar k (h - z.2) : ℂ) *
            torusInt d (fun θ ↦ g k θ * expDot (m - z.1) θ) * f z =
          (finiteProdChar k h : ℂ) *
            torusInt d (fun θ ↦ (f z * star (torusChar θ k z : ℂ)) * (g k θ * expDot m θ)) := by
        intro z _
        have hfpc : (finiteProdChar k (h - z.2) : ℂ) =
            (finiteProdChar k h : ℂ) * star (finiteProdChar k z.2 : ℂ) := by
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul,
            Circle.coe_inv_eq_conj, Complex.star_def]
        have hed : ∀ θ : Fin d → ℝ,
            expDot (m - z.1) θ = expDot (-z.1) θ * expDot m θ := by
          intro θ
          simp only [expDot, Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_neg]
          rw [← Complex.exp_add]; congr 1
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hmul1 : (finiteProdChar k h : ℂ) * star (finiteProdChar k z.2 : ℂ) *
            torusInt d (fun θ ↦ g k θ * expDot (m - z.1) θ) * f z =
            (finiteProdChar k h : ℂ) *
              ((f z * star (finiteProdChar k z.2 : ℂ)) *
                torusInt d (fun θ ↦ g k θ * (expDot (-z.1) θ * expDot m θ))) := by
          simp_rw [hed]; ring
        rw [hfpc, hmul1, ← torusInt_const_mul]
        congr 2; ext θ
        have hzpair : z = (z.1, z.2) := rfl
        rw [hzpair, torusChar_star_coe]; ring
      calc
        ∑ z ∈ f.support, (finiteProdChar k (h - z.2) : ℂ) *
            torusInt d (fun θ ↦ g k θ * expDot (m - z.1) θ) * f z
          = ∑ z ∈ f.support, (finiteProdChar k h : ℂ) *
              torusInt d (fun θ ↦ (f z * star (torusChar θ k z : ℂ)) * (g k θ * expDot m θ)) :=
            Finset.sum_congr rfl h_term
        _ = (finiteProdChar k h : ℂ) * ∑ z ∈ f.support,
              torusInt d (fun θ ↦ (f z * star (torusChar θ k z : ℂ)) * (g k θ * expDot m θ)) := by
            rw [Finset.mul_sum]
        _ = (finiteProdChar k h : ℂ) * torusInt d (fun θ ↦
              ∑ z ∈ f.support, (f z * star (torusChar θ k z : ℂ)) * (g k θ * expDot m θ)) := by
            congr 1; symm
            refine torusInt_finset_sum d f.support _ fun z _ ↦ ?_
            have hstar_cont : Continuous fun θ : Fin d → ℝ ↦ star (torusChar θ k z : ℂ) := by
              have h_eq : (fun θ : Fin d → ℝ ↦ star (torusChar θ k z : ℂ)) =
                  fun θ ↦ expDot (-z.1) θ * star (finiteProdChar k z.2 : ℂ) := by
                ext θ
                exact torusChar_star_coe θ k z.1 z.2
              rw [h_eq]
              exact (continuous_expDot _).mul continuous_const
            exact (continuous_const.mul hstar_cont).mul
              ((hg_cd k).continuous.mul (continuous_expDot m))
        _ = (finiteProdChar k h : ℂ) * torusInt d (fun θ ↦ expDot m θ) := by
            congr 2; ext θ
            rw [← Finset.sum_mul]
            have hPg : (∑ z ∈ f.support, f z * star (torusChar θ k z : ℂ)) * g k θ = 1 := by
              have h1 := mul_inv_cancel₀ (hP_ne k θ)
              simpa [P, g, fourierCoeffChar_def] using h1
            rw [← mul_assoc, hPg, one_mul]
    calc
      ∑ z ∈ f.support, F ((m, h) - z) * f z
        = ∑ z ∈ f.support, (Fintype.card H : ℂ)⁻¹ *
            ∑ k : H, (finiteProdChar k (h - z.2) : ℂ) *
              torusInt d (fun θ ↦ g k θ * expDot (m - z.1) θ) * f z := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            simp [F, Finset.sum_mul, mul_assoc]
      _ = (Fintype.card H : ℂ)⁻¹ * ∑ k : H, ∑ z ∈ f.support,
            (finiteProdChar k (h - z.2) : ℂ) *
              torusInt d (fun θ ↦ g k θ * expDot (m - z.1) θ) * f z := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Fintype.card H : ℂ)⁻¹ * ∑ k : H,
            (finiteProdChar k h : ℂ) * torusInt d (fun θ ↦ expDot m θ) := by
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ h_inner k
      _ = ((Fintype.card H : ℂ)⁻¹ * ∑ k : H, (finiteProdChar k h : ℂ)) *
            torusInt d (fun θ ↦ expDot m θ) := by
            rw [← Finset.sum_mul, mul_assoc]
      _ = if (m, h) = 0 then (1 : ℂ) else 0 := by
            rw [sum_finiteProdChar_eq_ite, torusInt_expDot]
            have hcard : (Fintype.card H : ℂ) ≠ 0 := by
              exact_mod_cast (Fintype.card_ne_zero (α := H))
            by_cases hmh : (m, h) = 0
            · have hm : m = 0 := congrArg Prod.fst hmh
              have hh : h = 0 := congrArg Prod.snd hmh
              rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmh hn,
                ite_eq_left_iff.mpr fun hn ↦ absurd hh hn,
                ite_eq_left_iff.mpr fun hn ↦ absurd hm hn, mul_one]
              change (Fintype.card H : ℂ)⁻¹ * (Fintype.card H : ℂ) = 1
              exact inv_mul_cancel₀ hcard
            · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hmh]
              by_cases hh : h = 0
              · have hm : m ≠ 0 := fun hm0 ↦ hmh (Prod.ext hm0 hh)
                simp [hh, hm]
              · simp [hh]
  ext y
  have h_sum_item : ∀ z ∈ f.support,
      Summable fun x : (Fin d → ℤ) × H ↦ F x * (f z * a (y - x - z)) := by
    intro z _
    refine Summable.of_norm_bounded (hF_summable_norm.mul_right (‖f z‖ * ‖a‖)) fun x ↦ ?_
    calc
      ‖F x * (f z * a (y - x - z))‖
        = ‖F x‖ * ‖f z * a (y - x - z)‖ := norm_mul _ _
      _ = ‖F x‖ * (‖f z‖ * ‖a (y - x - z)‖) := by rw [norm_mul (f z)]
      _ ≤ ‖F x‖ * (‖f z‖ * ‖a‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_boundedFun_apply_le a _) (norm_nonneg _))
            (norm_nonneg _)
  have h_conv0 : (∑' x : (Fin d → ℤ) × H, F x * convLp f a (y - x)) = 0 := by
    have hzero : ∀ x : (Fin d → ℤ) × H, F x * convLp f a (y - x) = 0 := fun x ↦ by
      rw [ha, lp.coeFn_zero, Pi.zero_apply, mul_zero]
    simp only [hzero, tsum_zero]
  have h_reindexed : (∑' x : (Fin d → ℤ) × H, F x * convLp f a (y - x)) = a y := by
    calc
      ∑' x : (Fin d → ℤ) × H, F x * convLp f a (y - x)
        = ∑' x : (Fin d → ℤ) × H, ∑ z ∈ f.support, F x * (f z * a (y - x - z)) := by
            refine tsum_congr fun x ↦ ?_; rw [convLp_apply, Finset.mul_sum]
      _ = ∑ z ∈ f.support, ∑' x : (Fin d → ℤ) × H, F x * (f z * a (y - x - z)) :=
            Summable.tsum_finsetSum h_sum_item
      _ = ∑ z ∈ f.support, ∑' w : (Fin d → ℤ) × H, (F (w - z) * f z) * a (y - w) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Equiv.tsum_eq (Equiv.subRight z)]
            congr 1; ext w
            have hsub : y - (w - z) - z = y - w := by abel
            simp only [Equiv.subRight_apply, hsub]; ring
      _ = ∑' w : (Fin d → ℤ) × H, ∑ z ∈ f.support, (F (w - z) * f z) * a (y - w) := by
            symm
            refine Summable.tsum_finsetSum fun z hz ↦ ?_
            have h_eq : (fun w : (Fin d → ℤ) × H ↦ (F (w - z) * f z) * a (y - w)) =
                fun w ↦ F (w - z) * (f z * a (y - (w - z) - z)) := by
              ext w
              have hsub : y - (w - z) - z = y - w := by abel
              rw [hsub, mul_assoc]
            rw [h_eq]
            exact (Equiv.summable_iff (e := Equiv.subRight z)).mpr (h_sum_item z hz)
      _ = ∑' w : (Fin d → ℤ) × H, (∑ z ∈ f.support, F (w - z) * f z) * a (y - w) := by
            congr 1; ext w; rw [Finset.sum_mul]
      _ = ∑' w : (Fin d → ℤ) × H, if w = 0 then a y else 0 := by
            congr 1; ext w; rw [hF_inv w]
            split_ifs with hw
            · subst hw; simp
            · simp
      _ = a y := by simp
  have hay : a y = 0 := h_reindexed.symm.trans h_conv0
  simpa using hay

/-- **Theorem 1.2** (`\label{main-complex}`, `ptc_variants.tex:240-248`): for a finitely generated
abelian group $G$ and $f : G \to_0 \mathbb{C}$, there exists a nonzero bounded function
$a \in \ell^\infty(G, \mathbb{C})$ with $f * a = 0$ if and only if $\widehat{f}(\chi) = 0$ for
some unitary character $\chi : G \to S^1$. -/
theorem main_complex {G : Type*} [AddCommGroup G] [AddGroup.FG G] (f : G →₀ ℂ) :
    (∃ a : BoundedFun G ℂ, a ≠ 0 ∧ convLp f a = 0) ↔
      ∃ χ : AddChar G Circle, fourierCoeffChar f χ = 0 := by
  constructor
  · intro ⟨a, hane, ha⟩
    by_contra hno
    push Not at hno
    obtain ⟨d, ι, hfin, p, hp, epow, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
    let instFin : Fintype ι := hfin
    classical
    let instNZ (i : ι) : NeZero (p i ^ epow i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    let e_free : (Fin d →₀ ℤ) ≃+ (Fin d → ℤ) := finsuppAddEquivFun
    let e_tor : DirectSum ι (fun i ↦ ZMod (p i ^ epow i)) ≃+ (∀ i : ι, ZMod (p i ^ epow i)) :=
      DirectSum.addEquivProd _
    let e : G ≃+ (Fin d → ℤ) × (∀ i : ι, ZMod (p i ^ epow i)) :=
      e₀.trans (e_free.prodCongr e_tor)
    let f₀ := f.equivMapDomain e.toEquiv
    let a₀ := compAddEquiv e.symm.toEquiv a
    have ha₀ : convLp f₀ a₀ = 0 := by
      ext y
      rw [convLp_equivMapDomain e f a y, ha]
      rfl
    have hno₀ : ∀ χ₀ : AddChar ((Fin d → ℤ) × (∀ i : ι, ZMod (p i ^ epow i))) Circle,
        fourierCoeffChar f₀ χ₀ ≠ 0 := by
      intro χ₀
      rw [fourierCoeffChar_equivMapDomain]
      exact hno _
    have ha₀_zero : a₀ = 0 := main_complex_forward_model f₀ hno₀ a₀ ha₀
    apply hane
    ext x
    have h0 : a₀ (e x) = 0 := by rw [ha₀_zero]; rfl
    simpa [a₀] using h0
  · rintro ⟨χ, hχ⟩
    exact ⟨charToLp χ, charToLp_ne_zero χ, (convLp_charToLp_eq_zero_iff f χ).mpr hχ⟩

/-- Compactly supported subgroup formulation of Theorem 1.2. -/
theorem main_complex_compact {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (f : compactlySupportedSubgroup G ℂ) :
    (∃ a : BoundedFun G ℂ, a ≠ 0 ∧ convLp (boundedFunToFinsupp f) a = 0) ↔
      ∃ χ : AddChar G Circle, fourierCoeffChar (boundedFunToFinsupp f) χ = 0 :=
  main_complex (boundedFunToFinsupp f)

/-- Membership-based compactly supported formulation of Theorem 1.2. -/
theorem main_complex_of_mem_compactlySupportedSubgroup {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] {f : BoundedFun G ℂ} (hf : f ∈ compactlySupportedSubgroup G ℂ) :
    (∃ a : BoundedFun G ℂ, a ≠ 0 ∧ convLp (boundedFunToFinsupp ⟨f, hf⟩) a = 0) ↔
      ∃ χ : AddChar G Circle, fourierCoeffChar (boundedFunToFinsupp ⟨f, hf⟩) χ = 0 :=
  main_complex_compact ⟨f, hf⟩

/-! ### 5. Complex Part of Example 1.4 (`ptc_variants.tex:264-265`) -/

/-- The convolution filter $f = 3 \cdot \mathbf{1}_{\{-1, 1\}} - 2 \cdot \mathbf{1}_{\{0\}}$ on
$\mathbb{Z}$ from Example 1.4 (`ptc_variants.tex:264`). -/
noncomputable def example14Filter : ℤ →₀ ℤ :=
  3 • indicatorFinsupp ({-1, 1} : Finset ℤ) ℤ - 2 • indicatorFinsupp ({0} : Finset ℤ) ℤ

/-- Complex-valued cast of `example14Filter`. -/
noncomputable def example14FilterComplex : ℤ →₀ ℂ :=
  example14Filter.mapRange Int.cast Int.cast_zero

lemma example14Filter_def :
    example14Filter =
      3 • indicatorFinsupp ({-1, 1} : Finset ℤ) ℤ - 2 • indicatorFinsupp ({0} : Finset ℤ) ℤ := by
  rfl

lemma example14FilterComplex_def :
    example14FilterComplex = example14Filter.mapRange Int.cast Int.cast_zero := by
  rfl

lemma example14Filter_apply (x : ℤ) :
    example14Filter x =
      3 * indicatorFinsupp ({-1, 1} : Finset ℤ) ℤ x -
        2 * indicatorFinsupp ({0} : Finset ℤ) ℤ x := by
  simp [example14Filter_def]

@[simp]
lemma example14FilterComplex_apply (x : ℤ) :
    example14FilterComplex x = (example14Filter x : ℂ) := by
  simp [example14FilterComplex_def]

/-- Unitary character $n \mapsto e^{2\pi i \theta n}$ on $\mathbb{Z}$. -/
noncomputable def circleExpZChar (θ : ℝ) : AddChar ℤ Circle where
  toFun n := Circle.exp (2 * Real.pi * θ * n)
  map_zero_eq_one' := by simp
  map_add_eq_mul' n m := by simp only [Int.cast_add, mul_add, Circle.exp_add]

@[simp, grind =]
lemma circleExpZChar_apply (θ : ℝ) (n : ℤ) :
    circleExpZChar θ n = Circle.exp (2 * Real.pi * θ * n) := by
  rfl

/-- Fourier coefficient of `example14FilterComplex` at the unitary character
$n \mapsto e^{2\pi i \theta n}$ (`ptc_variants.tex:264`). -/
theorem fourierCoeffChar_example14FilterComplex (θ : ℝ) :
    fourierCoeffChar example14FilterComplex (circleExpZChar θ) =
      ((6 * Real.cos (2 * Real.pi * θ) - 2 : ℝ) : ℂ) := by
  classical
  have hsupp : example14FilterComplex.support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro x hx
    rw [Finsupp.mem_support_iff, example14FilterComplex_apply, Int.cast_ne_zero,
      example14Filter_apply] at hx
    by_contra hnot
    have hx1 : x ≠ -1 := fun h ↦ hnot (by simp [h])
    have hx0 : x ≠ 0 := fun h ↦ hnot (by simp [h])
    have hx2 : x ≠ 1 := fun h ↦ hnot (by simp [h])
    simp [indicatorFinsupp_apply, hx1, hx0, hx2] at hx
  rw [fourierCoeffChar_def]
  rw [Finset.sum_subset hsupp fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]]
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by norm_num
  have h0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by norm_num
  rw [Finset.sum_insert h1, Finset.sum_insert h0, Finset.sum_singleton]
  have hf_neg1 : example14FilterComplex (-1) = 3 := by
    simp [example14Filter_apply]
  have hf_0 : example14FilterComplex 0 = -2 := by
    simp [example14Filter_apply]
  have hf_1 : example14FilterComplex 1 = 3 := by
    simp [example14Filter_apply]
  have hc_neg1 : star (circleExpZChar θ (-1) : ℂ) =
      Complex.exp ((2 * Real.pi * θ : ℂ) * Complex.I) := by
    rw [circleExpZChar_apply, circle_star_coe, ← Circle.exp_neg, Circle.coe_exp]
    push_cast; ring_nf
  have hc_0 : star (circleExpZChar θ 0 : ℂ) = 1 := by simp
  have hc_1 : star (circleExpZChar θ 1 : ℂ) =
      Complex.exp (-(2 * Real.pi * θ : ℂ) * Complex.I) := by
    rw [circleExpZChar_apply, circle_star_coe, ← Circle.exp_neg, Circle.coe_exp]
    push_cast; ring_nf
  rw [hf_neg1, hf_0, hf_1, hc_neg1, hc_0, hc_1]
  have hp := Complex.exp_mul_I (2 * Real.pi * θ : ℂ)
  have hm := Complex.exp_mul_I (-(2 * Real.pi * θ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at hm
  rw [hp, hm]
  rw [show (2 * (Real.pi : ℂ) * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos]
  push_cast
  ring

/-- Example 1.4 admits a unitary character $\chi : \mathbb{Z} \to S^1$ at which
$\widehat{f}(\chi) = 0$ (`ptc_variants.tex:264-265`). -/
theorem example14FilterComplex_exists_fourierCoeffChar_eq_zero :
    ∃ χ : AddChar ℤ Circle, fourierCoeffChar example14FilterComplex χ = 0 := by
  let φ : ℝ → ℝ := fun θ ↦ 6 * Real.cos (2 * Real.pi * θ) - 2
  have hcont : ContinuousOn φ (Set.Icc 0 (1 / 2)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul 6).sub
      continuous_const |>.continuousOn
  have h0 : φ 0 = 4 := by simp [φ]; norm_num
  have hhalf : φ (1 / 2) = -8 := by
    dsimp [φ]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hivt : (0 : ℝ) ∈ φ '' Set.Icc 0 (1 / 2) :=
    intermediate_value_Icc' (by norm_num) hcont ⟨by linarith, by linarith⟩
  obtain ⟨θ, _, hθ⟩ := hivt
  refine ⟨circleExpZChar θ, ?_⟩
  rw [fourierCoeffChar_example14FilterComplex]
  exact_mod_cast hθ

/-- Complex part of Example 1.4 (`ptc_variants.tex:265`): $f * a = 0$ has a nontrivial bounded
complex solution $a \in \ell^\infty(\mathbb{Z}, \mathbb{C}) \setminus \{0\}$. -/
theorem example14FilterComplex_exists_convLp_eq_zero :
    ∃ a : BoundedFun ℤ ℂ, a ≠ 0 ∧ convLp example14FilterComplex a = 0 :=
  (main_complex example14FilterComplex).mpr example14FilterComplex_exists_fourierCoeffChar_eq_zero

end Papers.arxiv_2505_06757
