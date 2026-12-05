module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Weights.Cartan
public import Mathlib.Algebra.Lie.Weights.IsSimple
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2505_00726.Defs
public import Papers.arxiv_2505_00726.RealCTModels

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.Reduced
import TauCeti.Algebra.Lie.Weights.Dimension

/-!
# Complexified Cartan Subalgebras and Conjugation Symmetry for Real CT Lie Algebras

Construction of the complexified Cartan subalgebra $\mathbb{C} \otimes_{\mathbb{R}} H$ inside
$\mathbb{C} \otimes_{\mathbb{R}} L$, injectivity of root evaluations on $H$ for a real CT Lie
algebra $L$, and the exclusion of $\dim_{\mathbb{R}} H = 2$ when $\mathbb{C} \otimes_{\mathbb{R}} L$
is simple (the rank-$2$ case of Gorbatsevich 2017, Lemma 1).

## Main declarations

- `Papers.arxiv_2505_00726.baseChangeCartan`: complexified Lie subalgebra
  $\mathbb{C} \otimes_{\mathbb{R}} H \subseteq \mathbb{C} \otimes_{\mathbb{R}} L$.
- `Papers.arxiv_2505_00726.isCartan_baseChangeCartan`: when $H$ is a Cartan subalgebra of a
  real Lie algebra with nondegenerate Killing form, `baseChangeCartan H` is a Cartan subalgebra
  of $\mathbb{C} \otimes_{\mathbb{R}} L$.
- `Papers.arxiv_2505_00726.evalRoot_injective`: nonzero roots restrict injectively to $H$
  when $L$ is CT.
- `Papers.arxiv_2505_00726.finrank_cartan_ne_two_of_isSimple_baseChange`: when
  $\mathbb{C} \otimes_{\mathbb{R}} L$ is simple and $L$ is CT, $\dim_{\mathbb{R}} H \neq 2$.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Subsection `\ref{CT}`:
  supporting Cartan root-system step for Gorbatsevich (2017), Lemmas 1 and 2, used in
  Corollary 3.10 (lines 550--563).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00726

open scoped TensorProduct

section BaseChangeCartan

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma mem_submod_baseChange_iff (H : Submodule ℝ L) (z : ℂ ⊗[ℝ] L) :
    z ∈ H.baseChange ℂ ↔ reMap L z ∈ H ∧ imMap L z ∈ H := by
  refine ⟨fun hz ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem _ h => rcases h with ⟨u, hu, rfl⟩; exact ⟨by simpa using hu, by simp⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, map_add]; exact ⟨H.add_mem ha.1 hb.1, H.add_mem ha.2 hb.2⟩
    | smul c _ _ ha =>
      rw [reMap_smul_eq, imMap_smul_eq]
      exact ⟨H.sub_mem (H.smul_mem _ ha.1) (H.smul_mem _ ha.2),
        H.add_mem (H.smul_mem _ ha.2) (H.smul_mem _ ha.1)⟩
  · rw [eq_tmul_reMap_add_I_tmul_imMap z]
    exact (H.baseChange ℂ).add_mem (Submodule.tmul_mem_baseChange_of_mem 1 hre)
      (Submodule.tmul_mem_baseChange_of_mem Complex.I him)

/-- The complexification $\mathbb{C} \otimes_{\mathbb{R}} H$ of a real Lie subalgebra
$H \subseteq L$ inside $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
noncomputable def baseChangeCartan (H : LieSubalgebra ℝ L) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] L) where
  __ := (H : Submodule ℝ L).baseChange ℂ
  lie_mem' {x y} hx hy := by
    change x ∈ (H : Submodule ℝ L).baseChange ℂ at hx
    change y ∈ (H : Submodule ℝ L).baseChange ℂ at hy
    change ⁅x, y⁆ ∈ (H : Submodule ℝ L).baseChange ℂ
    rw [mem_submod_baseChange_iff] at hx hy ⊢; rw [reMap_bracket, imMap_bracket]
    exact ⟨H.sub_mem (H.lie_mem hx.1 hy.1) (H.lie_mem hx.2 hy.2),
      H.add_mem (H.lie_mem hx.1 hy.2) (H.lie_mem hx.2 hy.1)⟩

/-- Membership in `baseChangeCartan H` in terms of real and imaginary parts. -/
theorem mem_baseChangeCartan_iff (H : LieSubalgebra ℝ L) (z : ℂ ⊗[ℝ] L) :
    z ∈ baseChangeCartan H ↔ reMap L z ∈ H ∧ imMap L z ∈ H :=
  mem_submod_baseChange_iff (H : Submodule ℝ L) z

/-- A pure tensor $1 \otimes h$ with $h \in H$ belongs to `baseChangeCartan H`. -/
theorem tmul_mem_baseChangeCartan {H : LieSubalgebra ℝ L} {h : L} (hh : h ∈ H) :
    (1 : ℂ) ⊗ₜ[ℝ] h ∈ baseChangeCartan H := by
  rw [mem_baseChangeCartan_iff]; simp [hh, H.zero_mem]

/-- If $H$ is a Cartan subalgebra of a finite-dimensional real Killing Lie algebra $L$, then
`baseChangeCartan H` is a Cartan subalgebra of $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem isCartan_baseChangeCartan [FiniteDimensional ℝ L] [LieAlgebra.IsKilling ℝ L]
    (H : LieSubalgebra ℝ L) [H.IsCartanSubalgebra] :
    (baseChangeCartan H).IsCartanSubalgebra :=
  have : IsLieAbelian H := LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℝ L H
  have : IsLieAbelian (baseChangeCartan H) := ⟨fun x y ↦ Subtype.ext (by
    have hx := (mem_baseChangeCartan_iff H x.1).mp x.2
    have hy := (mem_baseChangeCartan_iff H y.1).mp y.2
    rw [LieSubalgebra.coe_bracket, eq_tmul_reMap_add_I_tmul_imMap ⁅x.1, y.1⁆, reMap_bracket,
      imMap_bracket, LieSubalgebra.lie_eq_zero_of_mem hx.1 hy.1,
      LieSubalgebra.lie_eq_zero_of_mem hx.2 hy.2, LieSubalgebra.lie_eq_zero_of_mem hx.1 hy.2,
      LieSubalgebra.lie_eq_zero_of_mem hx.2 hy.1]
    simp only [sub_self, add_zero, TensorProduct.tmul_zero]; rfl)⟩
  { nilpotent := inferInstance
    self_normalizing := le_antisymm (fun z hz ↦ by
      rw [LieSubalgebra.mem_normalizer_iff] at hz; rw [mem_baseChangeCartan_iff]
      have hnorm : ∀ h ∈ H, ⁅reMap L z, h⁆ ∈ H ∧ ⁅imMap L z, h⁆ ∈ H := fun h hh ↦ by
        simpa [reMap_bracket, imMap_bracket] using
          (mem_baseChangeCartan_iff H _).mp (hz _ (tmul_mem_baseChangeCartan hh))
      have hre : reMap L z ∈ H.normalizer :=
        (LieSubalgebra.mem_normalizer_iff _ _).mpr fun h hh ↦ (hnorm h hh).1
      have him : imMap L z ∈ H.normalizer :=
        (LieSubalgebra.mem_normalizer_iff _ _).mpr fun h hh ↦ (hnorm h hh).2
      rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hre him; exact ⟨hre, him⟩)
      (LieSubalgebra.le_normalizer _) }

/-- Complex dimension of `baseChangeCartan H` equals the real dimension of $H$. -/
theorem finrank_baseChangeCartan [FiniteDimensional ℝ L] (H : LieSubalgebra ℝ L) :
    Module.finrank ℂ (baseChangeCartan H) = Module.finrank ℝ H := by
  let e : baseChangeCartan H ≃ₗ[ℝ] (H × H) :=
    { toFun z := (⟨reMap L z.1, ((mem_baseChangeCartan_iff H z.1).mp z.2).1⟩,
        ⟨imMap L z.1, ((mem_baseChangeCartan_iff H z.1).mp z.2).2⟩)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp
      invFun p := ⟨1 ⊗ₜ[ℝ] (p.1 : L) + Complex.I ⊗ₜ[ℝ] (p.2 : L),
        (mem_baseChangeCartan_iff H _).mpr (by simp [p.1.2, p.2.2])⟩
      left_inv z := Subtype.ext (eq_tmul_reMap_add_I_tmul_imMap z.1).symm
      right_inv p := by ext <;> simp }
  have h1 : Module.finrank ℝ (baseChangeCartan H) = 2 * Module.finrank ℝ H := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod, ← two_mul]
  have h2 : Module.finrank ℝ (baseChangeCartan H) = 2 * Module.finrank ℂ (baseChangeCartan H) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (baseChangeCartan H), Complex.finrank_real_complex]
  omega

/-- Canonical real linear embedding $H \to \text{baseChangeCartan } H$, $h \mapsto 1 \otimes h$. -/
noncomputable def toCartan (H : LieSubalgebra ℝ L) : H →ₗ[ℝ] baseChangeCartan H where
  toFun h := ⟨(1 : ℂ) ⊗ₜ[ℝ] (h : L), tmul_mem_baseChangeCartan h.2⟩
  map_add' _ _ := Subtype.ext (TensorProduct.tmul_add _ _ _)
  map_smul' r h := Subtype.ext (by
    change (1 : ℂ) ⊗ₜ[ℝ] (r • (h : L)) = r • ((1 : ℂ) ⊗ₜ[ℝ] (h : L))
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul'])

/-- Underlying tensor value of `toCartan H h` in $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
@[simp] theorem coe_toCartan (H : LieSubalgebra ℝ L) (h : H) :
    (toCartan H h : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (h : L) := by
  simp [toCartan]

private noncomputable def conjCartan (H : LieSubalgebra ℝ L) (z : baseChangeCartan H) :
    baseChangeCartan H :=
  ⟨conjLieHom L z.1, (mem_baseChangeCartan_iff H _).mpr
    ⟨by simpa using ((mem_baseChangeCartan_iff H z.1).mp z.2).1,
     by simpa using H.neg_mem ((mem_baseChangeCartan_iff H z.1).mp z.2).2⟩⟩

@[simp] private lemma conjCartan_conjCartan (H : LieSubalgebra ℝ L) (z : baseChangeCartan H) :
    conjCartan H (conjCartan H z) = z := Subtype.ext (conjLieHom_conjLieHom z.1)

@[simp] private lemma conjCartan_toCartan (H : LieSubalgebra ℝ L) (h : H) :
    conjCartan H (toCartan H h) = toCartan H h := by ext; simp [conjCartan, toCartan]

/-- Restriction of a complex weight on `baseChangeCartan H` to the real Cartan subalgebra $H$. -/
noncomputable def evalRoot [FiniteDimensional ℝ L] {H : LieSubalgebra ℝ L}
    (hCartan : (baseChangeCartan H).IsCartanSubalgebra)
    (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) : H →ₗ[ℝ] ℂ :=
  have _ := hCartan
  ((α : baseChangeCartan H →ₗ[ℂ] ℂ).restrictScalars ℝ).comp (toCartan H)

@[simp] private lemma evalRoot_apply [FiniteDimensional ℝ L] {H : LieSubalgebra ℝ L}
    (hCartan : (baseChangeCartan H).IsCartanSubalgebra)
    (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) (h : H) :
    evalRoot hCartan α h = α (toCartan H h) := rfl

/-- If $L$ is a real CT Lie algebra, every nonzero root $\alpha$ of `baseChangeCartan H` is
injective when restricted to $H$. -/
theorem evalRoot_injective [FiniteDimensional ℝ L]
    [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)] {H : LieSubalgebra ℝ L}
    (hCartan : (baseChangeCartan H).IsCartanSubalgebra) (hCT : IsCTLieAlgebra L)
    (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) (hα : α.IsNonZero) :
    Function.Injective (evalRoot hCartan α) := by
  have _ := hCartan
  rw [injective_iff_map_eq_zero]; intro h₀ hh₀; by_contra hh₀_ne
  obtain ⟨h₁, hh₁_val⟩ : ∃ h₁ : H, evalRoot hCartan α h₁ ≠ 0 := by
    by_contra hall; push Not at hall; apply hα; funext z
    have hzm := (mem_baseChangeCartan_iff H z.1).mp z.2
    have hz_eq : z =
        toCartan H ⟨reMap L z.1, hzm.1⟩ + Complex.I • toCartan H ⟨imMap L z.1, hzm.2⟩ :=
      Subtype.ext (by
        change z.1 = (1 : ℂ) ⊗ₜ[ℝ] reMap L z.1 + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] imMap L z.1)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        exact eq_tmul_reMap_add_I_tmul_imMap z.1)
    rw [hz_eq, map_add α, map_smul α, ← evalRoot_apply hCartan α, ← evalRoot_apply hCartan α,
      hall, hall]
    simp
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hh₁_val (by rw [h0, map_zero])
  obtain ⟨e, he_mem, he_ne⟩ := LieModule.Weight.exists_ne_zero α
  have hact : ∀ h : H, ⁅(1 : ℂ) ⊗ₜ[ℝ] (h : L), e⁆ = evalRoot hCartan α h • e := fun h ↦ by
    simpa [evalRoot_apply, toCartan, LieSubalgebra.coe_bracket_of_module] using
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he_mem (toCartan H h)
  have hsm_h₀ : ⁅(1 : ℂ) ⊗ₜ[ℝ] (h₀ : L), e⁆ = 0 := by rw [hact, hh₀, zero_smul]
  have hh₀u : ⁅(h₀ : L), reMap L e⁆ = 0 := by simpa [reMap_bracket] using congrArg (reMap L) hsm_h₀
  have hh₀v : ⁅(h₀ : L), imMap L e⁆ = 0 := by simpa [imMap_bracket] using congrArg (imMap L) hsm_h₀
  have _ : IsLieAbelian (baseChangeCartan H) :=
    LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℂ (ℂ ⊗[ℝ] L) (baseChangeCartan H)
  have hh₁h₀ : ⁅(h₁ : L), (h₀ : L)⁆ = 0 := by
    simpa [toCartan] using congrArg (reMap L)
      (LieSubalgebra.lie_eq_zero_of_mem (toCartan H h₁).2 (toCartan H h₀).2)
  have hcomm_h₁ : ∀ w : L, ⁅(h₀ : L), w⁆ = 0 → ⁅(h₁ : L), w⁆ = 0 := fun w hw ↦ by
    by_cases hw0 : w = 0; · rw [hw0, lie_zero]
    · exact (isCTLieAlgebra_iff L).mp hCT (h₁ : L) (h₀ : L) w
        (by simp [hh₁_ne]) (by simp [hh₀_ne]) hw0 hh₁h₀ hw
  have hbr_h₁ : ⁅(1 : ℂ) ⊗ₜ[ℝ] (h₁ : L), e⁆ = 0 := by
    conv_lhs => rw [eq_tmul_reMap_add_I_tmul_imMap e]
    rw [lie_add, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      hcomm_h₁ _ hh₀u, hcomm_h₁ _ hh₀v, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  rw [hact, smul_eq_zero] at hbr_h₁; exact hbr_h₁.elim hh₁_val he_ne

end BaseChangeCartan

section ConjHelpers

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)] {H : LieSubalgebra ℝ L}

private lemma conjLieHom_mem_rootSpace [(baseChangeCartan H).IsCartanSubalgebra]
    {χ : baseChangeCartan H → ℂ} {e : ℂ ⊗[ℝ] L}
    (he : e ∈ LieAlgebra.rootSpace (baseChangeCartan H) χ) :
    conjLieHom L e ∈ LieAlgebra.rootSpace (baseChangeCartan H)
      (fun z ↦ star (χ (conjCartan H z))) := by
  rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; intro z; refine ⟨1, ?_⟩
  have hσ := congrArg (conjLieHom L)
    (LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he (conjCartan H z))
  rw [LieSubalgebra.coe_bracket_of_module, LieHom.map_lie, conjLieHom_smul] at hσ
  simpa [conjCartan, LieSubalgebra.coe_bracket_of_module, sub_eq_zero] using hσ

private noncomputable def conjWeight [(baseChangeCartan H).IsCartanSubalgebra]
    (γ : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) :
    LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L) where
  toFun z := star (γ (conjCartan H z))
  genWeightSpace_ne_bot' hbot := by
    obtain ⟨e, he_mem, he_ne⟩ := LieModule.Weight.exists_ne_zero γ
    have hσe : conjLieHom L e ∈ LieAlgebra.rootSpace (baseChangeCartan H) _ :=
      conjLieHom_mem_rootSpace he_mem
    rw [LieAlgebra.rootSpace, hbot, LieSubmodule.mem_bot] at hσe
    exact he_ne (by simpa using congrArg (conjLieHom L) hσe)

@[simp] private lemma conjWeight_apply [(baseChangeCartan H).IsCartanSubalgebra]
    (γ : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) (z : baseChangeCartan H) :
    conjWeight γ z = star (γ (conjCartan H z)) := rfl

private lemma conjWeight_isNonZero_iff [(baseChangeCartan H).IsCartanSubalgebra]
    (γ : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) :
    (conjWeight γ).IsNonZero ↔ γ.IsNonZero := by
  simp only [LieModule.Weight.IsNonZero, not_iff_not, LieModule.Weight.IsZero]
  exact ⟨fun h ↦ funext fun z ↦ by simpa using congr_fun h (conjCartan H z),
    fun h ↦ funext fun z ↦ by simp [h]⟩

private lemma evalRoot_conjWeight {hCartan : (baseChangeCartan H).IsCartanSubalgebra}
    (γ : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) (h : H) :
    evalRoot hCartan (conjWeight γ) h = star (evalRoot hCartan γ h) := by
  have _ := hCartan
  simp [evalRoot]

private lemma conjLieHom_coroot_eq [(baseChangeCartan H).IsCartanSubalgebra]
    (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) :
    conjCartan H (LieAlgebra.IsKilling.coroot α) =
      LieAlgebra.IsKilling.coroot (conjWeight α) := by
  by_cases hα : α.IsZero
  · have hαc : (conjWeight α).IsZero := by_contra fun h ↦ (conjWeight_isNonZero_iff α).mp h hα
    apply Subtype.ext; change conjLieHom L _ = _
    simp [LieAlgebra.IsKilling.coroot_eq_zero_iff.mpr hα,
      LieAlgebra.IsKilling.coroot_eq_zero_iff.mpr hαc]
  · apply LieAlgebra.IsKilling.eq_coroot_of_mem_corootSpace_of_two
    · rw [LieAlgebra.mem_corootSpace]
      have hmem := LieAlgebra.IsKilling.coroot_mem_corootSpace α
      rw [LieAlgebra.mem_corootSpace] at hmem
      change conjLieHom L (LieAlgebra.IsKilling.coroot α : ℂ ⊗[ℝ] L) ∈ _
      generalize (LieAlgebra.IsKilling.coroot α : ℂ ⊗[ℝ] L) = z at hmem ⊢
      induction hmem using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨y, hy, w, hw, rfl⟩ := h; rw [LieHom.map_lie]
        refine Submodule.subset_span ⟨_, conjLieHom_mem_rootSpace hy, _, ?_, rfl⟩
        rw [show (-(conjWeight α : baseChangeCartan H → ℂ)) =
          fun v ↦ star ((-(α : _)) (conjCartan H v)) by ext v; simp]
        exact conjLieHom_mem_rootSpace hw
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [conjLieHom_smul]; exact Submodule.smul_mem _ (star c) ha
    · rw [conjWeight_apply, conjCartan_conjCartan, LieAlgebra.IsKilling.root_apply_coroot hα]; simp

private noncomputable def conjRoot [(baseChangeCartan H).IsCartanSubalgebra] :
    (baseChangeCartan H).root ≃ (baseChangeCartan H).root where
  toFun a := ⟨conjWeight a.1,
    by simpa [LieSubalgebra.root, conjWeight_isNonZero_iff] using
      (baseChangeCartan H).isNonZero_coe_root a⟩
  invFun a := ⟨conjWeight a.1,
    by simpa [LieSubalgebra.root, conjWeight_isNonZero_iff] using
      (baseChangeCartan H).isNonZero_coe_root a⟩
  left_inv _ := Subtype.ext (by ext z; simp)
  right_inv _ := Subtype.ext (by ext z; simp)

private lemma root_apply_coroot_eq_pairingIn [(baseChangeCartan H).IsCartanSubalgebra]
    (x y : (baseChangeCartan H).root) :
    x.1 (LieAlgebra.IsKilling.coroot y.1) =
      (((LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)).pairingIn ℤ x y : ℤ) : ℂ) := by
  let P := LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)
  change _ = algebraMap ℤ ℂ (P.pairingIn ℤ x y)
  rw [P.algebraMap_pairingIn ℤ x y, LieAlgebra.IsKilling.rootSystem_pairing_apply]

private lemma pairingIn_conjRoot [(baseChangeCartan H).IsCartanSubalgebra]
    (a b : (baseChangeCartan H).root) :
    (LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)).pairingIn ℤ (conjRoot a) (conjRoot b) =
      (LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)).pairingIn ℤ a b := by
  apply Int.cast_injective (α := ℂ)
  rw [← root_apply_coroot_eq_pairingIn (conjRoot a) (conjRoot b), ← root_apply_coroot_eq_pairingIn]
  change conjWeight a.1 (LieAlgebra.IsKilling.coroot (conjWeight b.1)) = _
  rw [← conjLieHom_coroot_eq b.1, conjWeight_apply, conjCartan_conjCartan,
    root_apply_coroot_eq_pairingIn, ← Complex.ofReal_intCast, Complex.star_def, Complex.conj_ofReal]

private lemma pairingIn_set_trichotomy [(baseChangeCartan H).IsCartanSubalgebra]
    {x y : (baseChangeCartan H).root} (hxy : x ≠ y) (hxy_neg : x ≠ -y)
    (hp0 : (LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)).pairingIn ℤ x y ≠ 0) :
    let P := LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)
    (P.pairingIn ℤ x y * P.pairingIn ℤ y x = 1 ∧ P.pairingIn ℤ x y * P.pairingIn ℤ x y = 1) ∨
    P.pairingIn ℤ x y * P.pairingIn ℤ y x = 2 ∨
    (P.pairingIn ℤ x y * P.pairingIn ℤ y x = 3 ∧
      (P.pairingIn ℤ x y * P.pairingIn ℤ x y = 1 ∨ P.pairingIn ℤ x y * P.pairingIn ℤ x y = 9)) := by
  dsimp only; let P := LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)
  have hm := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' x y (P.root.injective.ne hxy)
    fun h ↦ hxy_neg (Subtype.ext (by ext z; exact congrArg (fun f : Module.Dual ℂ _ ↦ f z) h))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (rw [h1] at hp0; rw [h1, h2]; first | exact absurd rfl hp0 | decide)

private lemma cartan_ne_two_zero_extra (hCartan : (baseChangeCartan H).IsCartanSubalgebra)
    (hCT : IsCTLieAlgebra L) (hH_C_dim : Module.finrank ℂ (baseChangeCartan H) = 2)
    {a c : (baseChangeCartan H).root} {hI h1 : H} (hhI_ne : hI ≠ 0) (hh1_ne : h1 ≠ 0)
    (hhI : evalRoot hCartan a.1 hI = Complex.I) (hh1 : evalRoot hCartan a.1 h1 = 1)
    (h0ab : a.1 (LieAlgebra.IsKilling.coroot (conjRoot a).1) = 0)
    (h0ba : (conjRoot a).1 (LieAlgebra.IsKilling.coroot a.1) = 0)
    (hca : c ≠ a) (hcan : c ≠ -a) (hcb : c ≠ conjRoot a) (hcbn : c ≠ -conjRoot a) : False := by
  have _ := hCartan
  let P := LieAlgebra.IsKilling.rootSystem (baseChangeCartan H); let b := conjRoot a
  have hα_nz := (baseChangeCartan H).isNonZero_coe_root a
  have hβ_nz := (baseChangeCartan H).isNonZero_coe_root b
  have hγ_nz := (baseChangeCartan H).isNonZero_coe_root c
  have hli : LinearIndependent ℂ
      ![LieAlgebra.IsKilling.coroot a.1, LieAlgebra.IsKilling.coroot b.1] :=
    Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
      have ha := congrArg (fun z ↦ a.1 z) hf; have hb := congrArg (fun z ↦ b.1 z) hf
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        smul_eq_mul, map_zero, LieAlgebra.IsKilling.root_apply_coroot hα_nz,
        LieAlgebra.IsKilling.root_apply_coroot hβ_nz,
        show b.1 (LieAlgebra.IsKilling.coroot a.1) = 0 from h0ba,
        show a.1 (LieAlgebra.IsKilling.coroot b.1) = 0 from h0ab,
        mul_zero, zero_add, add_zero] at ha hb
      fin_cases i <;> [exact (mul_eq_zero.mp ha).resolve_right (by norm_num);
        exact (mul_eq_zero.mp hb).resolve_right (by norm_num)]
  let m₁ := P.pairingIn ℤ c a; let m₂ := P.pairingIn ℤ c b
  let n₁ := P.pairingIn ℤ a c; let n₂ := P.pairingIn ℤ b c
  let cb := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, hH_C_dim])).ge
  have hrel : ∀ z, 2 * c.1 z = (m₁ : ℂ) * a.1 z + (m₂ : ℂ) * b.1 z := fun z ↦ by
    have hz : ((2 : ℂ) • (c.1 : Module.Dual ℂ _) - (m₁ : ℂ) • (a.1 : Module.Dual ℂ _) -
        (m₂ : ℂ) • (b.1 : Module.Dual ℂ _)) = 0 := cb.ext fun i ↦ by
      fin_cases i
      · simp [cb, m₁, m₂, P, root_apply_coroot_eq_pairingIn,
          LieAlgebra.IsKilling.root_apply_coroot hα_nz,
          show b.1 (LieAlgebra.IsKilling.coroot a.1) = 0 from h0ba, mul_comm]
      · simp [cb, m₁, m₂, P, root_apply_coroot_eq_pairingIn,
          LieAlgebra.IsKilling.root_apply_coroot hβ_nz,
          show a.1 (LieAlgebra.IsKilling.coroot b.1) = 0 from h0ab, mul_comm]
    have := LinearMap.congr_fun hz z; simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.zero_apply] at this
    change 2 * (c.1 : Module.Dual ℂ _) z =
      (m₁ : ℂ) * (a.1 : Module.Dual ℂ _) z + (m₂ : ℂ) * (b.1 : Module.Dual ℂ _) z
    linear_combination this
  have hns : ∀ {x : (baseChangeCartan H).root} (r : ℤ),
      (∀ z, 2 * c.1 z = (r : ℂ) * x.1 z) → c = x ∨ c = -x := fun {x} r hd ↦ by
    rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul x.1 c.1 hγ_nz ((r : ℂ) / 2)
        (funext fun z ↦ by change c.1 z = ((r : ℂ) / 2) * x.1 z; linear_combination hd z / 2)
      with h | h <;> [right; left] <;> ext z <;>
        exact congrArg (fun w : LieModule.Weight ℂ _ _ ↦ w z) h
  have hm₁_nz : m₁ ≠ 0 := fun h ↦ (hns m₂ fun z ↦ by simpa [h] using hrel z).elim hcb hcbn
  have hm₂_nz : m₂ ≠ 0 := fun h ↦ (hns m₁ fun z ↦ by simpa [h] using hrel z).elim hca hcan
  have hev : ∀ {h : H}, h ≠ 0 →
      (m₁ : ℂ) * evalRoot hCartan a.1 h + m₂ * evalRoot hCartan b.1 h = 0 → False :=
    fun {h} hh0 hs ↦ hh0 (evalRoot_injective hCartan hCT c.1 hγ_nz <| by
      have hz := hrel (toCartan H h)
      change 2 * evalRoot hCartan c.1 h =
        (m₁ : ℂ) * evalRoot hCartan a.1 h + m₂ * evalRoot hCartan b.1 h at hz
      rw [hs] at hz; rw [map_zero]; linear_combination hz / 2)
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hev hhI_ne
    (by rw [← h, show b.1 = conjWeight a.1 from rfl, evalRoot_conjWeight, hhI]; simp)
  have hm_neg : m₁ ≠ -m₂ := fun h ↦ hev hh1_ne
    (by rw [h, show b.1 = conjWeight a.1 from rfl, evalRoot_conjWeight, hh1]; simp)
  have hsum4 : m₁ * n₁ + m₂ * n₂ = 4 := Int.cast_injective (α := ℂ) <| by
    have hz := hrel (LieAlgebra.IsKilling.coroot c.1)
    rw [LieAlgebra.IsKilling.root_apply_coroot hγ_nz, root_apply_coroot_eq_pairingIn a c,
      root_apply_coroot_eq_pairingIn b c] at hz; push_cast; linear_combination -hz
  let B := P.posRootForm ℤ
  have hLa : B.rootLength a = B.rootLength b := by
    change B.posForm (P.rootSpanMem ℤ a) (P.rootSpanMem ℤ a) =
      B.posForm (P.rootSpanMem ℤ (conjRoot a)) (P.rootSpanMem ℤ (conjRoot a))
    dsimp only [B]; simp_rw [RootPairing.posRootForm_posForm_apply_apply,
      RootPairing.coroot'In_rootSpanMem_eq_pairingIn]
    exact Fintype.sum_equiv conjRoot _ _ fun j ↦ by rw [pairingIn_conjRoot a j]
  have hsq : (m₁ * n₁) * (m₂ * m₂) = (m₂ * n₂) * (m₁ * m₁) := by
    have hcross : n₁ * m₂ = m₁ * n₂ := mul_right_cancel₀ (B.rootLength_pos c).ne' <| by
      have h1' := B.pairingIn_mul_eq_pairingIn_mul_swap c a
      have h2' := B.pairingIn_mul_eq_pairingIn_mul_swap c b; rw [hLa] at h1'
      linear_combination m₂ * h1' - m₁ * h2'
    linear_combination m₁ * m₂ * hcross
  have hsq3 : ∀ x : ℤ, x * x ≠ 3 := fun x hx ↦ by
    rcases (by omega : x ≤ -2 ∨ -1 ≤ x ∧ x ≤ 1 ∨ 2 ≤ x) with h | ⟨h1, h2⟩ | h <;> nlinarith
  rcases pairingIn_set_trichotomy hca hcan hm₁_nz with ⟨h1, h1s⟩ | h1 | ⟨h1, _⟩ <;>
    rcases pairingIn_set_trichotomy hcb hcbn hm₂_nz with ⟨h2, h2s⟩ | h2 | ⟨h2, _⟩ <;>
    change m₁ * n₁ = _ at h1 <;> change m₂ * n₂ = _ at h2 <;> rw [h1, h2] at hsum4 hsq
  all_goals first | omega | (rw [h1s] at hsq; exact hsq3 m₂ (by linarith)) |
    (rw [h2s] at hsq; exact hsq3 m₁ (by linarith)) |
    (rcases mul_eq_zero.mp (show (m₁ - m₂) * (m₁ + m₂) = 0 by linarith) with h | h <;>
      [exact hm_ne (sub_eq_zero.mp h); exact hm_neg (eq_neg_of_add_eq_zero_left h)])

private lemma cartan_ne_two_zero_none [(baseChangeCartan H).IsCartanSubalgebra]
    [LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] L)] {a : (baseChangeCartan H).root} (hba : conjRoot a ≠ a)
    (hb_neg_a : (LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)).root (conjRoot a) ≠
      -(LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)).root a)
    (h0ab : a.1 (LieAlgebra.IsKilling.coroot (conjRoot a).1) = 0)
    (hnone : ∀ c : (baseChangeCartan H).root,
      c = a ∨ c = -a ∨ c = conjRoot a ∨ c = -conjRoot a) : False := by
  let P := LieAlgebra.IsKilling.rootSystem (baseChangeCartan H); let b := conjRoot a
  have hα_nz := (baseChangeCartan H).isNonZero_coe_root a
  have hβ_nz := (baseChangeCartan H).isNonZero_coe_root b
  let q := Submodule.span ℂ {(a.1 : Module.Dual ℂ (baseChangeCartan H))}
  have hα_q : P.root a ∈ q := Submodule.subset_span (Set.mem_singleton _)
  have hq_inv : ∀ i : (baseChangeCartan H).root, q ∈ Module.End.invtSubmodule (P.reflection i) :=
    fun i ↦ by
      rw [Module.End.mem_invtSubmodule]; intro f hf
      rw [Submodule.mem_comap, LinearEquiv.coe_coe]
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hf; rw [map_smul]; refine q.smul_mem s ?_
      have hrefl : ∀ x : (baseChangeCartan H).root, P.reflection x (P.root a) =
          P.root a - a.1 (LieAlgebra.IsKilling.coroot x.1) • P.root x :=
        fun x ↦ by rw [RootPairing.reflection_apply, RootPairing.root_coroot'_eq_pairing,
          LieAlgebra.IsKilling.rootSystem_pairing_apply]
      rcases hnone i with hi | hi | hi | hi <;> rw [hi]
      · change P.reflection a (P.root a) ∈ q; rw [RootPairing.reflection_apply_self]
        exact q.neg_mem hα_q
      · change P.reflection (-a) (P.root a) ∈ q; rw [hrefl (-a)]
        change P.root a - a.1 (LieAlgebra.IsKilling.coroot (-a.1)) • P.root (-a) ∈ q
        rw [LieAlgebra.IsKilling.coroot_neg, map_neg, LieAlgebra.IsKilling.root_apply_coroot hα_nz,
          show P.root (-a) = -P.root a from rfl,
          show P.root a - (-2 : ℂ) • -P.root a = -P.root a by module]
        exact q.neg_mem hα_q
      · change P.reflection b (P.root a) ∈ q; rw [hrefl b, h0ab, zero_smul, sub_zero]; exact hα_q
      · change P.reflection (-b) (P.root a) ∈ q; rw [hrefl (-b)]
        change P.root a - a.1 (LieAlgebra.IsKilling.coroot (-b.1)) • P.root (-b) ∈ q
        rw [LieAlgebra.IsKilling.coroot_neg, map_neg, h0ab, neg_zero, zero_smul, sub_zero]
        exact hα_q
  have hq_top := (LieAlgebra.instIsIrreducibleRootSystem_of_isSimple (K := ℂ) (L := ℂ ⊗[ℝ] L)
    (H := baseChangeCartan H)).eq_top_of_invtSubmodule_reflection q hq_inv fun hbot ↦ by
      have hαm : (a.1 : Module.Dual ℂ (baseChangeCartan H)) ∈ (⊥ : Submodule ℂ _) := hbot ▸ hα_q
      rw [Submodule.mem_bot] at hαm
      exact hα_nz (funext fun z ↦ congrArg (fun f : Module.Dual ℂ _ ↦ f z) hαm)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (show (b.1 : Module.Dual ℂ (baseChangeCartan H)) ∈ q by rw [hq_top]; trivial)
  rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul a.1 b.1 hβ_nz s
      (funext fun z ↦ (congrArg (fun f : Module.Dual ℂ _ ↦ f z) hs).symm) with hneg | heq
  · exact hb_neg_a (by ext z; exact congrArg (fun w : LieModule.Weight ℂ _ _ ↦ w z) hneg)
  · exact hba (by ext z; exact congrArg (fun w : LieModule.Weight ℂ _ _ ↦ w z) heq)

/-- If $L$ is a real CT Lie algebra whose complexification $\mathbb{C} \otimes_{\mathbb{R}} L$
is simple, then no Cartan subalgebra $H \subseteq L$ has real dimension $2$. -/
theorem finrank_cartan_ne_two_of_isSimple_baseChange
    {H : LieSubalgebra ℝ L} (hCartan : (baseChangeCartan H).IsCartanSubalgebra)
    [LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] L)] (hCT : IsCTLieAlgebra L)
    (α : LieModule.Weight ℂ (baseChangeCartan H) (ℂ ⊗[ℝ] L)) (hα_nz : α.IsNonZero)
    (hdim2 : Module.finrank ℝ H = 2) : False := by
  have _ := hCartan
  have hH_C_dim : Module.finrank ℂ (baseChangeCartan H) = 2 := by
    simpa [hdim2] using finrank_baseChangeCartan H
  let P := LieAlgebra.IsKilling.rootSystem (baseChangeCartan H)
  let a : (baseChangeCartan H).root := ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα_nz⟩⟩
  let b := conjRoot a
  have hinj_α := evalRoot_injective hCartan hCT α ((baseChangeCartan H).isNonZero_coe_root a)
  have hsurj_α : Function.Surjective (evalRoot hCartan α) := fun z ↦ LinearMap.mem_range.mp
    ((Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj hinj_α, hdim2,
      Complex.finrank_real_complex])) ▸ Submodule.mem_top)
  obtain ⟨hI, hhI⟩ := hsurj_α Complex.I; obtain ⟨h1, hh1⟩ := hsurj_α (1 : ℂ)
  have hhI_ne : hI ≠ 0 := fun h0 ↦ Complex.I_ne_zero (by rw [← hhI, h0, map_zero])
  have hh1_ne : h1 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hh1, h0, map_zero])
  have hba : b ≠ a := fun h ↦ by
    have hval : evalRoot hCartan b.1 hI = evalRoot hCartan α hI := by rw [h]
    rw [show b.1 = conjWeight α from rfl, evalRoot_conjWeight, hhI] at hval
    have := congrArg Complex.im hval; norm_num at this
  have hb_neg_a : P.root b ≠ -P.root a := fun h ↦ by
    have hβeq : b.1 = -α := by
      ext z; simpa [P, a] using congrArg (fun f : Module.Dual ℂ (baseChangeCartan H) ↦ f z) h
    have hval : evalRoot hCartan b.1 h1 = -evalRoot hCartan α h1 := by
      change b.1 (toCartan H h1) = -α (toCartan H h1); rw [hβeq]; rfl
    rw [show b.1 = conjWeight α from rfl, evalRoot_conjWeight, hh1] at hval; norm_num at hval
  have hpair_symm : P.pairingIn ℤ a b = P.pairingIn ℤ b a := Int.cast_injective (α := ℂ) <| by
    have hβ_eq : b.1 (LieAlgebra.IsKilling.coroot α) = star (α (LieAlgebra.IsKilling.coroot b.1)) :=
      by rw [show b.1 = conjWeight α from rfl, conjWeight_apply, conjLieHom_coroot_eq α]
    rw [← root_apply_coroot_eq_pairingIn a b, ← root_apply_coroot_eq_pairingIn b a]
    change α (LieAlgebra.IsKilling.coroot b.1) = b.1 (LieAlgebra.IsKilling.coroot α)
    rw [hβ_eq, root_apply_coroot_eq_pairingIn a b, ← Complex.ofReal_intCast, Complex.star_def,
      Complex.conj_ofReal]
  let k := P.pairingIn ℤ a b
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' a b
      (P.root.injective.ne hba.symm) (fun h ↦ hb_neg_a (by rw [h, neg_neg]))
    change (k, P.pairingIn ℤ b a) ∈ _ at hmem; rw [← hpair_symm] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; omega
  have hcontra : ∀ {c : (baseChangeCartan H).root} {h : H} (s : ℂ), h ≠ 0 →
      (c.1 : baseChangeCartan H → ℂ) = α + s • b.1 →
      evalRoot hCartan α h + s * evalRoot hCartan b.1 h = 0 → False := fun {c} {h} s hh0 hfun hz ↦
    hh0 ((evalRoot_injective hCartan hCT c.1 ((baseChangeCartan H).isNonZero_coe_root c)) (by
      rw [map_zero]; change c.1 (toCartan H h) = 0; rw [hfun]; exact hz))
  rcases hk_cases with hk_neg | hk_zero | hk_one
  · obtain ⟨c, hc⟩ := P.root_add_root_mem_of_pairingIn_neg (by change k < 0; omega)
      (fun h ↦ hb_neg_a (by rw [h, neg_neg]))
    exact hcontra (1 : ℂ) hhI_ne
      (by ext z; simpa [P, a, b] using
        congrArg (fun f : Module.Dual ℂ (baseChangeCartan H) ↦ f z) hc)
      (by rw [show b.1 = conjWeight α from rfl, evalRoot_conjWeight, hhI]; simp)
  · have h0ab : α (LieAlgebra.IsKilling.coroot b.1) = 0 := by
      rw [root_apply_coroot_eq_pairingIn a b, show P.pairingIn ℤ a b = k from rfl, hk_zero,
        Int.cast_zero]
    have h0ba : b.1 (LieAlgebra.IsKilling.coroot α) = 0 := by
      rw [root_apply_coroot_eq_pairingIn b a, ← hpair_symm, show P.pairingIn ℤ a b = k from rfl,
        hk_zero, Int.cast_zero]
    by_cases hex : ∃ c : (baseChangeCartan H).root, c ≠ a ∧ c ≠ -a ∧ c ≠ b ∧ c ≠ -b
    · obtain ⟨c, hca, hcan, hcb, hcbn⟩ := hex
      exact cartan_ne_two_zero_extra hCartan hCT hH_C_dim hhI_ne hh1_ne hhI hh1 h0ab h0ba
        hca hcan hcb hcbn
    · push Not at hex
      exact cartan_ne_two_zero_none hba hb_neg_a h0ab fun c ↦ by
        by_contra h; push Not at h; exact h.2.2.2 (hex c h.1 h.2.1 h.2.2.1)
  · obtain ⟨c, hc⟩ := P.root_sub_root_mem_of_pairingIn_pos (by change (0 : ℤ) < k; omega) hba.symm
    exact hcontra (-1 : ℂ) hh1_ne
      (by ext z; simpa [P, a, b, sub_eq_add_neg] using
        congrArg (fun f : Module.Dual ℂ (baseChangeCartan H) ↦ f z) hc)
      (by rw [show b.1 = conjWeight α from rfl, evalRoot_conjWeight, hh1]; simp)

end ConjHelpers

end Papers.arxiv_2505_00726
