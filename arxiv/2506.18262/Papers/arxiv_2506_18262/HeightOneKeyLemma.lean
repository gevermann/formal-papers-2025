module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.Defs
public import PaperLib.Algebra.Lie.WittAlgebra.TensorModule
public import TauCeti.Algebra.Lie.GeneralLinear.Twist
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Height-One Key Submodule Intersection Lemma and Induced-Tensor Isomorphism

This module formalizes the core Weyl-module, `gl_n`-finiteness, submodule-intersection, and
induced-to-tensor isomorphism lemmas of Section 5 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms:

* **Co-polynomial Weyl module `P_0` properties**: multi-index factorial/binomial action formulas on
  `WeylAlgebra.CoPolyModule`, lexicographical vanishing under `Finsupp.Lex`, simplicity and
  polynomial identification, and unconditional scalar endomorphisms
  `End_{WeylAlgebra K σ}(CoPolyModule K σ) = K` over any characteristic-zero field `K`.
* **Dixmier countable-dimension Schur lemma and Jacobson density separation**: over an uncountable
  algebraically closed field `K`, every simple `WeylAlgebra K σ`-module (`Countable σ`) has
  countable `K`-dimension and scalar `WeylAlgebra`-endomorphisms, yielding coordinate separation
  `u • p_i = δ_{i, k} q` for linearly independent families via `jacobson_density`.
* **Elementary PBW/inversion finiteness criterion** (`[LZ, Lemma 2.3]`): if a cyclic
  `gl_n(K)`-submodule `N = U(gl_n) w` satisfies `(δ_{l, i} E_{l, j} - E_{l, i} E_{l, j}) N = 0` for
  all `l, i, j`, then `N` is finite-dimensional over `K`.
* **Key intersection lemma** (Lemma 5.3): for a `gl_n(K)`-module `M` with no
  nonzero finite-dimensional `gl_n(K)`-submodule, any `0 ≠ p_0 ∈ P`, and any nonzero `W_n^+`-Lie
  submodule `V` of `F(P, M)`, `V ∩ (p_0 ⊗ M) ≠ 0`, proved both for general simple `P` over
  `[Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]` and unconditionally for `P = P_0` over
  any `[Field K] [CharZero K]`.
* **Induced-to-tensor isomorphism** (Lemma 5.4): for any `𝔤_{≥ 0}`-module `M`
  annihilated by `𝔤_{≥ 1}`, `Ind_{𝔤_{≥ 0}}^{W_n^+} M ≃ₗ⁅K, W_n^+⁆ F(P_0, M^τ)` sending
  `of m ↦ \overline{1} ⊗ m^τ`, where `M^τ` is the trace twist `TauCeti.GlTraceTwist`.

## Main declarations

* `Papers.arxiv_2506_18262.multiFactorial`,
  `Papers.arxiv_2506_18262.multiChoose`,
  `Papers.arxiv_2506_18262.XMonomial_smul_dMonomial_eq`,
  `Papers.arxiv_2506_18262.XMonomial_smul_dMonomial_eq_zero_of_lex_lt`,
  `Papers.arxiv_2506_18262.isSimpleModule_coPolyModule_and_nonempty_mvPolynomialEquiv`,
  `Papers.arxiv_2506_18262.exists_forall_apply_eq_smul_coPolyModule`
* `Papers.arxiv_2506_18262.exists_forall_apply_eq_smul_of_countable_weylAlgebra`,
  `Papers.arxiv_2506_18262.exists_smul_eq_ite_of_linearIndependent`
* `Papers.arxiv_2506_18262.glQuadEnd`,
  `Papers.arxiv_2506_18262.finiteDimensional_lieSpan_of_forall_glQuadEnd_eq_zero`
* `Papers.arxiv_2506_18262.tmulSlice`,
  `Papers.arxiv_2506_18262.inf_tmulSlice_ne_bot_of_forall_finiteDimensional_eq_bot`,
  `Papers.arxiv_2506_18262.inf_tmulSlice_coPolyModule_ne_bot_of_forall_finiteDimensional_eq_bot`
* `Papers.arxiv_2506_18262.WittZeroGlModule`,
  `Papers.arxiv_2506_18262.coPolyFinsuppEquiv`,
  `Papers.arxiv_2506_18262.inducedEquivWittTensorCoPoly`

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 5, first Lemma (L578–635): `multiFactorial`, `multiChoose`,
  `XMonomial_smul_dMonomial_eq`, `XMonomial_smul_dMonomial_eq_zero_of_lex_lt`,
  `XMonomial_smul_dMonomial_self`, `isSimpleModule_coPolyModule_and_nonempty_mvPolynomialEquiv`,
  `exists_forall_apply_eq_smul_coPolyModule`.
* Section 5, Lemma `\label{key-l=1}` (L716–764, Claims 1–3 & `[LZ, Lemma 2.3]`):
  `glQuadEnd`, `finiteDimensional_lieSpan_of_forall_glQuadEnd_eq_zero`,
  `mem_submodule_weyl_smul_glQuadEnd`, `glQuadEnd_eq_zero_of_inf_tmulSlice_eq_bot`,
  `glQuadEnd_mem_lieSpan_eq_zero_of_inf_tmulSlice_eq_bot`,
  `inf_tmulSlice_ne_bot_of_forall_finiteDimensional_eq_bot`,
  `inf_tmulSlice_coPolyModule_ne_bot_of_forall_finiteDimensional_eq_bot`.
* Section 5, Lemma `\label{iso}` (L766–779): `WittZeroGlModule`,
  `inducedEquivWittTensorCoPoly`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial
open scoped TensorProduct

/-! ## Part 1: Co-polynomial Weyl module `P_0` formulas, lexicographical order, and endomorphisms -/

section CoPolyFormulas

/-- Multi-index factorial `α! = ∏ i, (α i)!` for `α : σ →₀ ℕ` over a finite index type `σ`. -/
def multiFactorial {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) : ℕ :=
  ∏ i : σ, (α i).factorial

theorem multiFactorial_def {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) :
    multiFactorial α = ∏ i : σ, (α i).factorial := by
  rfl

/-- Multi-index binomial coefficient `∏ i, (α i).choose (β i)` for `α β : σ →₀ ℕ`. -/
def multiChoose {σ : Type*} [Fintype σ] (α β : σ →₀ ℕ) : ℕ :=
  ∏ i : σ, (α i).choose (β i)

theorem multiChoose_def {σ : Type*} [Fintype σ] (α β : σ →₀ ℕ) :
    multiChoose α β = ∏ i : σ, (α i).choose (β i) := by
  rfl

theorem multiFactorial_ne_zero {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) :
    multiFactorial α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (α i)

@[simp]
theorem multiChoose_self {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) :
    multiChoose α α = 1 :=
  Finset.prod_eq_one fun i _ ↦ Nat.choose_self (α i)

theorem multiChoose_eq_zero_of_not_le {σ : Type*} [Fintype σ] {α β : σ →₀ ℕ} (h : ¬ β ≤ α) :
    multiChoose α β = 0 := by
  rw [Finsupp.le_def, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt (not_le.mp hi))

/-- Explicit multi-index action formula `t^β \overline{∂^α} = (-1)^{|β|} β! \binom{α}{β}
\overline{∂^{α - β}}` in `WeylAlgebra.CoPolyModule R σ` for all `α β : σ →₀ ℕ`. -/
theorem XMonomial_smul_dMonomial_eq (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    (β α : σ →₀ ℕ) :
    WeylAlgebra.XMonomial R β • WeylAlgebra.CoPolyModule.dMonomial R α =
      (-1 : R) ^ β.degree •
        (multiFactorial β * multiChoose α β) •
        WeylAlgebra.CoPolyModule.dMonomial R (α - β) := by
  classical
  rw [WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial]
  split_ifs with hle
  · suffices hprod : (∏ i ∈ β.support, (β i).factorial * (α i).choose (β i)) =
        multiFactorial β * multiChoose α β by
      rw [hprod]
    rw [multiFactorial_def, multiChoose_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_subset (Finset.subset_univ β.support) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  · rw [multiChoose_eq_zero_of_not_le hle, mul_zero, zero_smul, smul_zero]

/-- If `α` is strictly smaller than `β` in the lexicographical order `Finsupp.Lex` (`β ≻ α`), then
`XMonomial R β` annihilates `dMonomial R α` in `CoPolyModule R σ`. -/
theorem XMonomial_smul_dMonomial_eq_zero_of_lex_lt (R : Type*) [CommRing R] {σ : Type*}
    [LinearOrder σ] {α β : σ →₀ ℕ} (h : toLex α < toLex β) :
    WeylAlgebra.XMonomial R β • WeylAlgebra.CoPolyModule.dMonomial R α = 0 := by
  rw [WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial, ite_eq_right_iff]
  intro hle
  obtain ⟨j, _, hj⟩ := Finsupp.Lex.lt_iff.mp h
  exact absurd (hle j) (not_le_of_gt hj)

/-- Top-term evaluation `t^β \overline{∂^β} = (-1)^{|β|} β! \overline{1}` in `CoPolyModule R σ`. -/
theorem XMonomial_smul_dMonomial_self (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    (β : σ →₀ ℕ) :
    WeylAlgebra.XMonomial R β • WeylAlgebra.CoPolyModule.dMonomial R β =
      (-1 : R) ^ β.degree • multiFactorial β • WeylAlgebra.CoPolyModule.gen R σ := by
  rw [XMonomial_smul_dMonomial_eq, multiChoose_self, mul_one, tsub_self,
    WeylAlgebra.CoPolyModule.dMonomial_zero]

/-- Simplicity and polynomial identification of the co-polynomial `WeylAlgebra`-module
`P_0 = CoPolyModule K (Fin n)` over any characteristic-zero field `K`. -/
theorem isSimpleModule_coPolyModule_and_nonempty_mvPolynomialEquiv (K : Type*) [Field K]
    [CharZero K] (n : ℕ) :
    IsSimpleModule (WeylAlgebra K (Fin n)) (WeylAlgebra.CoPolyModule K (Fin n)) ∧
      Nonempty (WeylAlgebra.CoPolyModule K (Fin n) ≃ₗ[K] MvPolynomial (Fin n) K) :=
  ⟨inferInstance, ⟨WeylAlgebra.CoPolyModule.mvPolynomialEquiv K (Fin n)⟩⟩

/-- Unconditional Schur endomorphism lemma for `CoPolyModule K σ`: over any characteristic-zero
field `K` and arbitrary index type `σ`, every `WeylAlgebra K σ`-linear endomorphism of
`CoPolyModule K σ` is scalar multiplication by an element of `K`. -/
theorem exists_forall_apply_eq_smul_coPolyModule (K σ : Type*) [Field K] [CharZero K]
    (φ : Module.End (WeylAlgebra K σ) (WeylAlgebra.CoPolyModule K σ)) :
    ∃ c : K, ∀ p : WeylAlgebra.CoPolyModule K σ, φ p = c • p := by
  let g₀ := WeylAlgebra.CoPolyModule.gen K σ
  let f : MvPolynomial σ K := WeylAlgebra.CoPolyModule.mvPolynomialEquiv K σ (φ g₀)
  have hpderiv : ∀ i : σ, MvPolynomial.pderiv i f = 0 := fun i ↦ by
    have hX : WeylAlgebra.X K i • φ g₀ = 0 := by
      rw [← φ.map_smul, WeylAlgebra.CoPolyModule.X_smul_gen, map_zero]
    have hmv := congrArg (WeylAlgebra.CoPolyModule.mvPolynomialEquiv K σ) hX
    rwa [WeylAlgebra.CoPolyModule.mvPolynomialEquiv_X_smul, map_zero, neg_eq_zero] at hmv
  obtain ⟨c, hc⟩ := (MvPolynomial.forall_pderiv_eq_zero_iff (R := K) (σ := σ)).mp hpderiv
  have hφg : φ g₀ = c • g₀ := (WeylAlgebra.CoPolyModule.mvPolynomialEquiv K σ).injective <| by
    rw [map_smul, WeylAlgebra.CoPolyModule.mvPolynomialEquiv_gen, MvPolynomial.smul_eq_C_mul,
      mul_one]
    exact hc.symm
  refine ⟨c, fun p ↦ ?_⟩
  obtain ⟨w, rfl⟩ := WeylAlgebra.CoPolyModule.mk_surjective K σ p
  rw [WeylAlgebra.CoPolyModule.mk_eq_smul_gen, φ.map_smul, hφg,
    ← algebraMap_smul (WeylAlgebra K σ) c g₀, smul_smul, ← Algebra.commutes,
    ← smul_smul, algebraMap_smul]

end CoPolyFormulas

/-! ## Part 2: Dixmier countable-dimension Schur lemma and Jacobson density separation -/

section DixmierAndDensity

/-- Canonical `K`-algebra structure on `Module.End A P` when `A` is a `K`-algebra and
`IsScalarTower K A P`. -/
@[instance_reducible]
private def endAlgebra (K A P : Type*) [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup P] [Module K P] [Module A P] [IsScalarTower K A P] :
    Algebra K (Module.End A P) :=
  Algebra.ofModule
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)
    (fun r f g ↦ LinearMap.ext fun p ↦ by
      change f (r • g p) = r • f (g p)
      rw [← algebraMap_smul A r (g p), f.map_smul, algebraMap_smul])

private lemma aeval_ne_zero_of_forall_sub_ne_zero {K D : Type*} [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] {φ : D} (hφ : ∀ c : K, φ - algebraMap K D c ≠ 0) :
    ∀ f : Polynomial K, f ≠ 0 → Polynomial.aeval φ f ≠ 0 := by
  intro f
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    intro hf
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hf ⊢
      have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf (by simp [h0])
      rw [Polynomial.aeval_C]
      exact (map_ne_zero_iff (algebraMap K D) (RingHom.injective _)).mpr hc0
    · have hdeg_ne : f.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hf]
        exact Nat.cast_ne_zero.mpr (hdeg ▸ hn)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f hdeg_ne
      have hmon : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
      have hmul : (Polynomial.X - Polynomial.C c) * (f /ₘ (Polynomial.X - Polynomial.C c)) = f :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
      set q := f /ₘ (Polynomial.X - Polynomial.C c)
      have hq_ne : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hmul; exact hf hmul.symm
      have hq_deg : q.natDegree < n := by
        have hadd := Polynomial.natDegree_mul hmon.ne_zero hq_ne
        rw [hmul, hdeg, Polynomial.natDegree_X_sub_C] at hadd; omega
      rw [← hmul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact mul_ne_zero (hφ c) (ih q.natDegree hq_deg q rfl hq_ne)

private lemma linearIndependent_inv_sub_algebraMap {K D : Type*} [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] {φ : D} (hφ : ∀ c : K, φ - algebraMap K D c ≠ 0) :
    LinearIndependent K (fun c : K ↦ (φ - algebraMap K D c)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum c₀ hc₀
  let P_all : Polynomial K := ∏ c ∈ s, (Polynomial.X - Polynomial.C c)
  let Q : K → Polynomial K := fun c ↦ ∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)
  have hPQ : ∀ c ∈ s, Polynomial.aeval φ P_all * (φ - algebraMap K D c)⁻¹ =
      Polynomial.aeval φ (Q c) := fun c hc ↦ by
    have hfac : P_all = Q c * (Polynomial.X - Polynomial.C c) := by
      dsimp only [P_all, Q]
      rw [mul_comm, Finset.mul_prod_erase s (fun d ↦ Polynomial.X - Polynomial.C d) hc]
    rw [hfac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_assoc,
      mul_inv_cancel₀ (hφ c), mul_one]
  have haeval_sum : Polynomial.aeval φ (∑ c ∈ s, g c • Q c) = 0 := by
    rw [map_sum]
    have hmul0 := congrArg (Polynomial.aeval φ P_all * ·) hsum
    rw [mul_zero, Finset.mul_sum] at hmul0
    refine Eq.trans (Finset.sum_congr rfl fun c hc ↦ ?_) hmul0
    rw [map_smul, Algebra.mul_smul_comm, hPQ c hc]
  have hpoly_zero : (∑ c ∈ s, g c • Q c) = 0 := by
    by_contra hne
    exact aeval_ne_zero_of_forall_sub_ne_zero hφ _ hne haeval_sum
  have heval := congrArg (Polynomial.evalRingHom c₀) hpoly_zero
  rw [map_zero, map_sum, Finset.sum_eq_single c₀] at heval
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Q] at heval
    have hprod_ne : (∏ x ∈ s.erase c₀, (c₀ - x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦
        sub_ne_zero.mpr (Finset.ne_of_mem_erase hx).symm
    exact (mul_eq_zero.mp heval).resolve_right hprod_ne
  · intro c _ hne
    have hc₀_mem : c₀ ∈ s.erase c := Finset.mem_erase.mpr ⟨hne.symm, hc₀⟩
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, Q]
    rw [← Finset.mul_prod_erase (s.erase c) _ hc₀_mem, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero]
  · intro hnot; exact absurd hc₀ hnot

/-- General Dixmier countable-dimension Schur lemma: over an uncountable algebraically closed field
`K`, if a simple `A`-module `P` is `K`-spanned by a countable subset, then every `A`-linear
endomorphism of `P` is a `K`-scalar. -/
theorem exists_forall_apply_eq_smul_of_countable_span {K A P : Type*} [Field K] [IsAlgClosed K]
    [Uncountable K] [Ring A] [Algebra K A] [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [IsSimpleModule A P] {S : Set P} (hS_cnt : S.Countable)
    (hS_span : Submodule.span K S = ⊤) (φ : Module.End A P) :
    ∃ c : K, ∀ p : P, φ p = c • p := by
  classical
  let _ : Algebra K (Module.End A P) := endAlgebra K A P
  by_contra! hnot
  have hφ : ∀ c : K, φ - algebraMap K (Module.End A P) c ≠ 0 := fun c hc ↦ by
    obtain ⟨p, hp⟩ := hnot c
    exact hp (LinearMap.congr_fun (sub_eq_zero.mp hc) p)
  have hli_D : LinearIndependent K (fun c : K ↦ (φ - algebraMap K (Module.End A P) c)⁻¹) :=
    linearIndependent_inv_sub_algebraMap hφ
  have _ : Nontrivial P := IsSimpleModule.nontrivial A P
  obtain ⟨p₀, hp₀⟩ := exists_ne (0 : P)
  let ev : Module.End A P →ₗ[K] P :=
    { toFun := fun f ↦ f p₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rcases LinearMap.injective_or_eq_zero f with hinj | rfl
    · exact absurd (hinj (hf.trans (map_zero f).symm)) hp₀
    · rfl
  have hli_P : LinearIndependent K (fun c : K ↦ ev ((φ - algebraMap K (Module.End A P) c)⁻¹)) :=
    hli_D.map' ev (LinearMap.ker_eq_bot.mpr hev_inj)
  have hrank_le : Module.rank K P ≤ Cardinal.aleph0 := by
    have _ : Countable S := hS_cnt.to_subtype
    calc Module.rank K P
        = Module.rank K (⊤ : Submodule K P) := (rank_top K P).symm
      _ = Module.rank K (Submodule.span K S) := by rw [hS_span]
      _ ≤ Cardinal.mk S := rank_span_le S
      _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hcard_le : Cardinal.mk K ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mp
      (hli_P.cardinal_lift_le_rank.trans (Cardinal.lift_le_aleph0.mpr hrank_le))
  exact not_countable_iff.mpr ‹Uncountable K› (Cardinal.mk_le_aleph0_iff.mp hcard_le)

/-- Dixmier's endomorphism lemma for simple `WeylAlgebra K σ`-modules with `[Countable σ]`: over an
uncountable algebraically closed field `K`, every `WeylAlgebra K σ`-endomorphism of a simple module
`P` is scalar multiplication by an element of `K`. -/
theorem exists_forall_apply_eq_smul_of_countable_weylAlgebra {K σ P : Type*} [Field K]
    [IsAlgClosed K] [Uncountable K] [Countable σ] [AddCommGroup P] [Module K P]
    [Module (WeylAlgebra K σ) P] [IsScalarTower K (WeylAlgebra K σ) P]
    [IsSimpleModule (WeylAlgebra K σ) P] (φ : Module.End (WeylAlgebra K σ) P) :
    ∃ c : K, ∀ p : P, φ p = c • p := by
  classical
  have _ : Nontrivial P := IsSimpleModule.nontrivial (WeylAlgebra K σ) P
  obtain ⟨p₀, hp₀⟩ := exists_ne (0 : P)
  let gen : ((σ →₀ ℕ) × (σ →₀ ℕ)) → P := fun ab ↦
    (WeylAlgebra.XMonomial K ab.1 * WeylAlgebra.DMonomial K ab.2) • p₀
  have hcnt : (Set.range gen).Countable := Set.countable_range gen
  have hspan : Submodule.span K (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro z hz; clear hz
    obtain ⟨u, rfl⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
      (inferInstance : IsSimpleModule (WeylAlgebra K σ) P)).2 p₀ hp₀ z
    change u • p₀ ∈ Submodule.span K (Set.range gen)
    obtain ⟨c, rfl⟩ := WeylAlgebra.pbwLinearMap_surjective K σ u
    induction c using MvPolynomial.induction_on' with
    | monomial β f =>
      rw [WeylAlgebra.pbwLinearMap_monomial]
      induction f using MvPolynomial.induction_on' with
      | monomial α r =>
        rw [WeylAlgebra.ofMvPolynomialX_monomial, smul_mul_assoc, smul_assoc]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(α, β), rfl⟩)
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, add_mul, add_smul]
        exact Submodule.add_mem _ ih₁ ih₂
    | add c₁ c₂ ih₁ ih₂ =>
      rw [map_add, add_smul]
      exact Submodule.add_mem _ ih₁ ih₂
  exact exists_forall_apply_eq_smul_of_countable_span hcnt hspan φ

/-- Jacobson density coordinate separation: if `P` is a simple `A`-module whose `A`-endomorphisms
are all `K`-scalars, then for any `K`-linearly independent family `p : ι → P`, any finite set
`s : Finset ι`, any `k ∈ s`, and any `q : P`, some `u : A` satisfies `u • p i = δ_{i, k} q` on
`s`. -/
theorem exists_smul_eq_ite_of_linearIndependent {K A P ι : Type*} [Field K] [Ring A]
    [AddCommGroup P] [Module K P] [Module A P]
    [IsSimpleModule A P] (hscalar : ∀ φ : Module.End A P, ∃ c : K, ∀ x : P, φ x = c • x)
    [DecidableEq ι] {p : ι → P} (hp : LinearIndependent K p) (s : Finset ι) (k : ι) (q : P) :
    ∃ u : A, ∀ i ∈ s, u • p i = if i = k then q else 0 := by
  classical
  let W : Submodule K P := Submodule.span K (Set.range p)
  let bW : Module.Basis ι K W := Module.Basis.span hp
  let gW : W →ₗ[K] P := bW.constr K fun i ↦ if i = k then q else 0
  obtain ⟨gK, hgK⟩ := gW.exists_extend
  have hgK_apply : ∀ i : ι, gK (p i) = if i = k then q else 0 := fun i ↦ by
    have hmem : p i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hsub := LinearMap.congr_fun hgK ⟨p i, hmem⟩
    have hbW : (⟨p i, hmem⟩ : W) = bW i := (Module.Basis.span_apply hp i).symm
    rw [LinearMap.comp_apply, Submodule.coe_subtype] at hsub
    rw [hsub, hbW]
    exact bW.constr_basis K _ i
  let gEnd : Module.End (Module.End A P) P :=
    { toFun := gK
      map_add' := gK.map_add
      map_smul' := fun φ x ↦ by
        obtain ⟨c, hc⟩ := hscalar φ
        change gK (φ x) = φ (gK x)
        rw [hc x, hc (gK x), gK.map_smul] }
  obtain ⟨u, hu⟩ := jacobson_density gEnd (s.image p)
  exact ⟨u, fun i hi ↦ (hu (p i) (Finset.mem_image_of_mem p hi)).symm.trans (hgK_apply i)⟩

end DixmierAndDensity

/-! ## Part 3: Elementary PBW/inversion proof of `[LZ, Lemma 2.3]` -/

section GlQuadraticFiniteness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The quadratic `gl_σ`-endomorphism `m ↦ δ_{l, i} ⁅E_{l, j}, m⁆ - ⁅E_{l, i}, ⁅E_{l, j}, m⁆⁆`
appearing in Claims 1–3 of Lemma 5.3. -/
def glQuadEnd (R : Type*) [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Type*)
    [AddCommGroup M] [Module R M] [LieRingModule (Matrix σ σ R) M] [LieModule R (Matrix σ σ R) M]
    (l i j : σ) : Module.End R M :=
  (if l = i then LieModule.toEnd R (Matrix σ σ R) M (Matrix.single l j (1 : R)) else 0) -
    (LieModule.toEnd R (Matrix σ σ R) M (Matrix.single l i (1 : R))).comp
      (LieModule.toEnd R (Matrix σ σ R) M (Matrix.single l j (1 : R)))

theorem glQuadEnd_def (R : Type*) [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Type*)
    [AddCommGroup M] [Module R M] [LieRingModule (Matrix σ σ R) M] [LieModule R (Matrix σ σ R) M]
    (l i j : σ) :
    glQuadEnd R M l i j =
      (if l = i then LieModule.toEnd R (Matrix σ σ R) M (Matrix.single l j (1 : R)) else 0) -
        (LieModule.toEnd R (Matrix σ σ R) M (Matrix.single l i (1 : R))).comp
          (LieModule.toEnd R (Matrix σ σ R) M (Matrix.single l j (1 : R))) := by
  rfl

@[simp, grind =]
theorem glQuadEnd_apply (R : Type*) [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Type*)
    [AddCommGroup M] [Module R M] [LieRingModule (Matrix σ σ R) M] [LieModule R (Matrix σ σ R) M]
    (l i j : σ) (m : M) :
    glQuadEnd R M l i j m =
      (if l = i then ⁅Matrix.single l j (1 : R), m⁆ else 0) -
        ⁅Matrix.single l i (1 : R), ⁅Matrix.single l j (1 : R), m⁆⁆ := by
  simp only [glQuadEnd_def, LinearMap.sub_apply, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
  split_ifs <;> rfl

private def nonStrictInvCount {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | r :: xs => (xs.countP fun s ↦ decide (¬ r < s)) + nonStrictInvCount xs

private lemma exists_adj_not_lt_of_not_pairwise {m : ℕ} :
    ∀ {l : List (Fin m)}, ¬ l.Pairwise (· < ·) →
      ∃ (p₁ : List (Fin m)) (r s : Fin m) (p₂ : List (Fin m)),
        l = p₁ ++ r :: s :: p₂ ∧ ¬ r < s
  | [], h => absurd List.Pairwise.nil h
  | [_], h => absurd (List.pairwise_singleton _ _) h
  | r :: s :: rest, h => by
    by_cases hrs : r < s
    · have hrest : ¬ (s :: rest).Pairwise (· < ·) := fun hpw ↦ h <| by
        rw [List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hpw⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrs
        · exact lt_trans hrs ((List.pairwise_cons.mp hpw).1 x hx')
      obtain ⟨p₁, a, b, p₂, heq, hab⟩ := exists_adj_not_lt_of_not_pairwise hrest
      exact ⟨r :: p₁, a, b, p₂, congrArg (r :: ·) heq, hab⟩
    · exact ⟨[], r, s, rest, rfl, hrs⟩

private lemma countP_swap_adj {m : ℕ} (p : Fin m → Bool) (r s : Fin m) (p₂ : List (Fin m)) :
    (r :: s :: p₂).countP p = (s :: r :: p₂).countP p := by
  simp only [List.countP_cons]; omega

private lemma nonStrictInvCount_swap_lt {m : ℕ} (p₁ : List (Fin m)) {r s : Fin m} (hsr : s < r)
    (p₂ : List (Fin m)) :
    nonStrictInvCount (p₁ ++ s :: r :: p₂) < nonStrictInvCount (p₁ ++ r :: s :: p₂) := by
  induction p₁ with
  | nil =>
    simp [nonStrictInvCount, hsr, le_of_lt hsr]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, nonStrictInvCount, List.countP_append]
    rw [countP_swap_adj (fun y ↦ decide (¬ x < y)) r s p₂]
    omega

/-- Elementary proof of `[LZ, Lemma 2.3]`: if a cyclic `gl_n(K)`-submodule
`N = LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) {w}` satisfies `glQuadEnd K M l i j u = 0`
for all `u ∈ N` and `l i j : Fin n`, then `N` is finite-dimensional over `K`. -/
theorem finiteDimensional_lieSpan_of_forall_glQuadEnd_eq_zero {K : Type*} [Field K] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] (w : M)
    (hquad : ∀ u ∈ LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) ({w} : Set M),
      ∀ l i j : Fin n, glQuadEnd K M l i j u = 0) :
    FiniteDimensional K (LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) ({w} : Set M)) := by
  set N := LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) ({w} : Set M)
  have hdiag : ∀ u ∈ N, ∀ a : Fin n,
      ⁅Matrix.single a a (1 : K), ⁅Matrix.single a a (1 : K), u⁆⁆ =
        ⁅Matrix.single a a (1 : K), u⁆ := fun u hu a ↦ by
    have h := hquad u hu a a a
    rw [glQuadEnd_apply, ite_eq_left rfl, sub_eq_zero] at h
    exact h.symm
  have hoff : ∀ u ∈ N, ∀ {a b : Fin n}, a ≠ b →
      ⁅Matrix.single a b (1 : K), ⁅Matrix.single a b (1 : K), u⁆⁆ = 0 := fun u hu {a b} hab ↦ by
    have h := hquad u hu a b b
    rwa [glQuadEnd_apply, ite_eq_right hab, zero_sub, neg_eq_zero] at h
  let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let X : Fin (n * n) → Matrix (Fin n) (Fin n) K := fun r ↦ Matrix.single (e r).1 (e r).2 1
  let c : Fin (n * n) → K := fun r ↦ if (e r).1 = (e r).2 then 1 else 0
  have hX_sq : ∀ r : Fin (n * n), ∀ u ∈ N, ⁅X r, ⁅X r, u⁆⁆ = c r • ⁅X r, u⁆ := fun r u hu ↦ by
    dsimp only [X, c]
    by_cases h : (e r).1 = (e r).2
    · rw [ite_eq_left h, one_smul, h]; exact hdiag u hu (e r).2
    · rw [ite_eq_right h, zero_smul]; exact hoff u hu h
  have hmat_eq : ∀ A : Matrix (Fin n) (Fin n) K,
      A = ∑ r : Fin (n * n), A (e r).1 (e r).2 • X r := fun A ↦ by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, X, Matrix.single_apply, smul_ite, smul_zero]
    rw [Finset.sum_eq_single (e.symm (i, j))]
    · simp
    · intro r _ hr
      refine ite_eq_right fun h : (e r).1 = i ∧ (e r).2 = j ↦ hr ?_
      have he : e r = (i, j) := Prod.ext h.1 h.2
      rw [← he, e.symm_apply_apply]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let wordEnd : List (Fin (n * n)) → Module.End K M := fun p₁ ↦
    p₁.foldr (fun r f ↦ (LieModule.toEnd K (Matrix (Fin n) (Fin n) K) M (X r)).comp f)
      LinearMap.id
  let wordAct : List (Fin (n * n)) → M := fun l ↦ wordEnd l w
  have hwordEnd_append : ∀ p₁ p₂ u, wordEnd (p₁ ++ p₂) u = wordEnd p₁ (wordEnd p₂ u) := by
    intro p₁ p₂ u; induction p₁ with
    | nil => rfl
    | cons r xs ih =>
      simp only [List.cons_append, wordEnd, List.foldr_cons, LinearMap.comp_apply, ih]
  have hword_mem : ∀ l : List (Fin (n * n)), wordAct l ∈ N := by
    intro l; induction l with
    | nil => exact LieSubmodule.subset_lieSpan (Set.mem_singleton w)
    | cons r xs ih => exact N.lie_mem ih
  let S_strict : Set M := wordAct '' { l : List (Fin (n * n)) | l.Pairwise (· < ·) }
  let W_strict : Submodule K M := Submodule.span K S_strict
  have hword_in_W : ∀ (t : ℕ) (l : List (Fin (n * n))), l.length ≤ t → wordAct l ∈ W_strict := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t iht =>
      intro l hlt
      rcases lt_or_eq_of_le hlt with hstrict | rfl
      · exact iht l.length hstrict l le_rfl
      · suffices hinv : ∀ (inv : ℕ) (l' : List (Fin (n * n))),
            l'.length = l.length → nonStrictInvCount l' = inv → wordAct l' ∈ W_strict from
          hinv (nonStrictInvCount l) l rfl rfl
        intro inv
        induction inv using Nat.strong_induction_on with
        | _ inv ihinv =>
          intro l' hlen hcnt
          by_cases hpw : l'.Pairwise (· < ·)
          · exact Submodule.subset_span ⟨l', hpw, rfl⟩
          · obtain ⟨p₁, r, s, p₂, rfl, hnrs⟩ := exists_adj_not_lt_of_not_pairwise hpw
            rcases eq_or_lt_of_le (le_of_not_gt hnrs) with hrs_eq | hsr
            · subst hrs_eq
              have hact : wordAct (p₁ ++ s :: s :: p₂) = c s • wordAct (p₁ ++ s :: p₂) := by
                change wordEnd (p₁ ++ s :: s :: p₂) w = c s • wordEnd (p₁ ++ s :: p₂) w
                rw [hwordEnd_append, hwordEnd_append]
                change wordEnd p₁ ⁅X s, ⁅X s, wordAct p₂⁆⁆ = c s • wordEnd p₁ ⁅X s, wordAct p₂⁆
                rw [hX_sq s _ (hword_mem p₂), map_smul]
              rw [hact]
              refine W_strict.smul_mem (c s) (iht (p₁ ++ s :: p₂).length ?_ _ le_rfl)
              rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
            · have hact : wordAct (p₁ ++ r :: s :: p₂) =
                  (∑ k : Fin (n * n), (⁅X r, X s⁆ (e k).1 (e k).2) • wordAct (p₁ ++ k :: p₂)) +
                    wordAct (p₁ ++ s :: r :: p₂) := by
                change wordEnd (p₁ ++ r :: s :: p₂) w = _
                rw [hwordEnd_append]
                change wordEnd p₁ ⁅X r, ⁅X s, wordAct p₂⁆⁆ = _
                rw [leibniz_lie (X r) (X s), map_add]
                congr 1
                · conv_lhs => rw [hmat_eq ⁅X r, X s⁆, sum_lie, map_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [smul_lie, map_smul]
                  exact congrArg (_ • ·) (hwordEnd_append p₁ (k :: p₂) w).symm
                · exact (hwordEnd_append p₁ (s :: r :: p₂) w).symm
              rw [hact]
              refine W_strict.add_mem (W_strict.sum_mem fun k _ ↦ W_strict.smul_mem _ ?_) ?_
              · refine iht (p₁ ++ k :: p₂).length ?_ _ le_rfl
                rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
              · refine ihinv (nonStrictInvCount (p₁ ++ s :: r :: p₂)) ?_
                  (p₁ ++ s :: r :: p₂) ?_ rfl
                · rw [← hcnt]; exact nonStrictInvCount_swap_lt p₁ hsr p₂
                · rw [← hlen]; simp only [List.length_append, List.length_cons]
  have hW_eq_range : W_strict = Submodule.span K (Set.range wordAct) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr <| by rintro _ ⟨l, rfl⟩; exact hword_in_W l.length l le_rfl)
  have hW_lie : ∀ (A : Matrix (Fin n) (Fin n) K), ∀ v ∈ W_strict, ⁅A, v⁆ ∈ W_strict := by
    intro A v hv; rw [hmat_eq A, sum_lie]
    refine W_strict.sum_mem fun r _ ↦ ?_
    rw [smul_lie]; refine W_strict.smul_mem _ ?_
    rw [hW_eq_range] at hv ⊢
    induction hv using Submodule.span_induction with
    | mem _ hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨r :: l, rfl⟩
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul a _ _ hx => rw [lie_smul]; exact Submodule.smul_mem _ a hx
  let W_lie : LieSubmodule K (Matrix (Fin n) (Fin n) K) M :=
    { W_strict with lie_mem := fun {A v} hv ↦ hW_lie A v hv }
  have hN_le : N ≤ W_lie :=
    LieSubmodule.lieSpan_le.mpr <| by rintro _ rfl; exact hword_in_W 0 [] le_rfl
  have hS_fin : S_strict.Finite := by
    let f : (Σ k : Fin (n * n + 1), (Fin k.1 → Fin (n * n))) → M :=
      fun p ↦ wordAct (List.ofFn p.2)
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨l, hpw, rfl⟩
    have hnd : l.Nodup := hpw.imp ne_of_lt
    have hcard := hnd.length_le_card
    rw [Fintype.card_fin] at hcard
    exact ⟨⟨⟨l.length, by omega⟩, l.get⟩, by dsimp only [f]; rw [List.ofFn_get]⟩
  have _ : Module.Finite K W_strict := Module.Finite.iff_fg.mpr (Submodule.fg_span hS_fin)
  let inc : N →ₗ[K] W_strict :=
    { toFun := fun x ↦ ⟨x.1, hN_le x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective inc fun _ _ hxy ↦
    Subtype.ext (congrArg (fun z : W_strict ↦ z.1) hxy)

end GlQuadraticFiniteness

/-! ## Part 4: Key height-one intersection lemma (Lemma 5.3) -/

section KeyLemma

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `R`-linear embedding `m ↦ p_0 ⊗ m` (`p_0 ⊗ M`) into `WittTensorModule R σ P M`. -/
def tmulSlice (R σ P M : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (p₀ : P) : M →ₗ[R] WittTensorModule R σ P M where
  toFun m := WittTensorModule.tmul p₀ m
  map_add' := WittTensorModule.tmul_add_right p₀
  map_smul' r m := WittTensorModule.tmul_smul_right r p₀ m

theorem tmulSlice_def (R σ P M : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (p₀ : P) :
    (tmulSlice R σ P M p₀ : M → WittTensorModule R σ P M) = WittTensorModule.tmul p₀ := by
  rfl

@[simp, grind =]
theorem tmulSlice_apply (R σ P M : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (p₀ : P) (m : M) :
    tmulSlice R σ P M p₀ m = WittTensorModule.tmul p₀ m := by
  rfl

theorem tmulSlice_injective {K σ P M : Type*} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup M] [Module K M] {p₀ : P} (hp₀ : p₀ ≠ 0) :
    Function.Injective (tmulSlice K σ P M p₀) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro m hm
  let bP := Module.Basis.ofVectorSpace K P
  have hp₀_repr : bP.repr p₀ ≠ 0 := fun h0 ↦ hp₀ (bP.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hp₀_repr
  have hci : bP.repr p₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have ht : p₀ ⊗ₜ[K] m = 0 := congrArg WittTensorModule.ofTensor hm
  have hcoord := congrArg (fun x ↦ TensorProduct.equivFinsuppOfBasisLeft bP x i) ht
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_zero, Finsupp.zero_apply]
    at hcoord
  exact (smul_eq_zero.mp hcoord).resolve_left hci

/-- **Claim 1 of Lemma 5.3**: for any `W_n^+`-Lie submodule `V` of `WittTensorModule K σ P M`
(`IsUnit (2 : K)`), if `∑ k ∈ s, tmul (p k) (m k) ∈ V`, then
`∑ k ∈ s, tmul (u • p k) (glQuadEnd K M l i j (m k)) ∈ V` for all `u : WeylAlgebra K σ` and
`l i j : σ`. -/
theorem mem_submodule_weyl_smul_glQuadEnd {K σ P M ι : Type*} [CommRing K] [Fintype σ]
    [DecidableEq σ] [AddCommGroup P] [Module K P] [Module (WeylAlgebra K σ) P]
    [IsScalarTower K (WeylAlgebra K σ) P] [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M] (h2 : IsUnit (2 : K))
    (V : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ P M))
    (s : Finset ι) (p : ι → P) (m : ι → M)
    (hw : (∑ k ∈ s, (WittTensorModule.tmul (p k) (m k) : WittTensorModule K σ P M)) ∈ V)
    (u : WeylAlgebra K σ) (l i j : σ) :
    (∑ k ∈ s, (WittTensorModule.tmul (u • p k) (glQuadEnd K M l i j (m k)) :
      WittTensorModule K σ P M)) ∈ V := by
  simpa only [glQuadEnd_apply] using
    WittTensorModule.mem_submodule_weyl_smul_gl_quad h2 V s p m hw u l i j

/-- **Claim 2 of Lemma 5.3**: if `P` is a simple `WeylAlgebra K σ`-module whose endomorphisms are
`K`-scalars, `V ∩ (p_0 ⊗ M) = ⊥` for some `p_0 ≠ 0`, and `∑ k ∈ s, tmul (p k) (m k) ∈ V` with
`LinearIndependent K p`, then `glQuadEnd K M l i j (m k) = 0` for every `k ∈ s` and `l i j : σ`. -/
theorem glQuadEnd_eq_zero_of_inf_tmulSlice_eq_bot {K σ P M ι : Type*} [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] [AddCommGroup P] [Module K P]
    [Module (WeylAlgebra K σ) P] [IsScalarTower K (WeylAlgebra K σ) P]
    [IsSimpleModule (WeylAlgebra K σ) P]
    (hscalar : ∀ φ : Module.End (WeylAlgebra K σ) P, ∃ c : K, ∀ x : P, φ x = c • x)
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M]
    {p₀ : P} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ P M))
    (hdisj : V.toSubmodule ⊓ (tmulSlice K σ P M p₀).range = ⊥)
    {p : ι → P} (hp : LinearIndependent K p) (s : Finset ι) (m : ι → M)
    (hw : (∑ k ∈ s, (WittTensorModule.tmul (p k) (m k) : WittTensorModule K σ P M)) ∈ V)
    {k : ι} (hk : k ∈ s) (l i j : σ) :
    glQuadEnd K M l i j (m k) = 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_smul_eq_ite_of_linearIndependent hscalar hp s k p₀
  have h2 : IsUnit (2 : K) := Ne.isUnit two_ne_zero
  have hmem := mem_submodule_weyl_smul_glQuadEnd h2 V s p m hw u l i j
  have hsum : (∑ a ∈ s, (WittTensorModule.tmul (u • p a) (glQuadEnd K M l i j (m a)) :
      WittTensorModule K σ P M)) = WittTensorModule.tmul p₀ (glQuadEnd K M l i j (m k)) := by
    rw [Finset.sum_eq_single k]
    · rw [hu k hk, ite_eq_left rfl]
    · intro a ha hne; rw [hu a ha, ite_eq_right hne, WittTensorModule.tmul_zero_left]
    · intro hnot; exact absurd hk hnot
  rw [hsum] at hmem
  have hinf : WittTensorModule.tmul p₀ (glQuadEnd K M l i j (m k)) ∈
      V.toSubmodule ⊓ (tmulSlice K σ P M p₀).range :=
    ⟨hmem, ⟨glQuadEnd K M l i j (m k), rfl⟩⟩
  rw [hdisj, Submodule.mem_bot] at hinf
  exact tmulSlice_injective hp₀ (hinf.trans (map_zero _).symm)

private theorem exists_slice_glSubmodule_of_inf_tmulSlice_eq_bot {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P M : Type*} [AddCommGroup P] [Module K P] [Module (WeylAlgebra K (Fin n)) P]
    [IsScalarTower K (WeylAlgebra K (Fin n)) P] [IsSimpleModule (WeylAlgebra K (Fin n)) P]
    (hscalar : ∀ φ : Module.End (WeylAlgebra K (Fin n)) P, ∃ c : K, ∀ x : P, φ x = c • x)
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] {p₀ : P} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) P M))
    (hdisj : V.toSubmodule ⊓ (tmulSlice K (Fin n) P M p₀).range = ⊥) :
    ∃ U : LieSubmodule K (Matrix (Fin n) (Fin n) K) M,
      (∀ u ∈ U, ∀ l i j : Fin n, glQuadEnd K M l i j u = 0) ∧
      (∀ z ∈ V, z ≠ 0 → ∃ u ∈ U, u ≠ 0) ∧
      (∀ (f : P →ₗ[K] K) (z : WittTensorModule K (Fin n) P M), z ∈ V →
        (TensorProduct.lid K M).toLinearMap
          (TensorProduct.map f LinearMap.id (WittTensorModule.ofTensor z)) ∈ U) := by
  classical
  let bP := Module.Basis.ofVectorSpace K P
  let eF : WittTensorModule K (Fin n) P M ≃ₗ[K] (Module.Basis.ofVectorSpaceIndex K P →₀ M) :=
    (WittTensorModule.linearEquiv K (Fin n) P M).trans (TensorProduct.equivFinsuppOfBasisLeft bP)
  have heF_symm : ∀ g, eF.symm g = ∑ i ∈ g.support, WittTensorModule.tmul (bP i) (g i) := fun g ↦ by
    apply WittTensorModule.ofTensor_injective
    change (TensorProduct.equivFinsuppOfBasisLeft bP).symm g = _
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum,
      WittTensorModule.ofTensor_sum]; rfl
  let proj : Module.Basis.ofVectorSpaceIndex K P → WittTensorModule K (Fin n) P M →ₗ[K] M :=
    fun i ↦ (Finsupp.lapply i).comp eF.toLinearMap
  have hproj_tmul : ∀ i p m, proj i (WittTensorModule.tmul p m) = (bP.repr p i) • m :=
    fun i p m ↦ TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply bP p m i
  let U_sub : Submodule K M := ⨆ k, V.toSubmodule.map (proj k)
  have hquad_U : ∀ u ∈ U_sub, ∀ l i j : Fin n, glQuadEnd K M l i j u = 0 := by
    intro u hu l i j
    refine Submodule.iSup_induction (p := fun k ↦ V.toSubmodule.map (proj k))
      (motive := fun x ↦ glQuadEnd K M l i j x = 0) hu ?_ (map_zero _)
      (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
    rintro k _ ⟨z, hz, rfl⟩
    by_cases hk : k ∈ (eF z).support
    · have hz_eq : (∑ a ∈ (eF z).support, WittTensorModule.tmul (bP a) (eF z a)) ∈ V := by
        rwa [← heF_symm (eF z), LinearEquiv.symm_apply_apply]
      exact glQuadEnd_eq_zero_of_inf_tmulSlice_eq_bot hscalar hp₀ V hdisj bP.linearIndependent
        (eF z).support (eF z) hz_eq hk l i j
    · rw [show proj k z = 0 from Finsupp.notMem_support_iff.mp hk, map_zero]
  have hU_single : ∀ (a b : Fin n), ∀ u ∈ U_sub, ⁅Matrix.single a b (1 : K), u⁆ ∈ U_sub := by
    intro a b u hu
    refine Submodule.iSup_induction (p := fun k ↦ V.toSubmodule.map (proj k))
      (motive := fun x ↦ ⁅Matrix.single a b (1 : K), x⁆ ∈ U_sub) hu ?_
      (by rw [lie_zero]; exact U_sub.zero_mem)
      (fun x y hx hy ↦ by rw [lie_add]; exact U_sub.add_mem hx hy)
    rintro k _ ⟨z, hz, rfl⟩
    let s := insert k (eF z).support
    have hz_sum : z = ∑ idx ∈ s, WittTensorModule.tmul (bP idx) (proj idx z) := by
      conv_lhs => rw [← eF.symm_apply_apply z, heF_symm]
      change (∑ idx ∈ (eF z).support, WittTensorModule.tmul (bP idx) (proj idx z)) = _
      refine Finset.sum_subset (Finset.subset_insert _ _) fun idx _ hnot ↦ ?_
      rw [show proj idx z = 0 from Finsupp.notMem_support_iff.mp hnot,
        WittTensorModule.tmul_zero_right]
    let D_ab := derivationMonomial K (Finsupp.single a 1) b
    have hproj_z' : proj k ⁅D_ab, z⁆ ∈ U_sub :=
      Submodule.mem_iSup_of_mem k ⟨⁅D_ab, z⁆, V.lie_mem hz, rfl⟩
    have hexp : proj k ⁅D_ab, z⁆ =
        (∑ idx ∈ s, (bP.repr ((WeylAlgebra.X K a * WeylAlgebra.D K b) • bP idx) k) • proj idx z) +
          ⁅Matrix.single a b (1 : K), proj k z⁆ := by
      conv_lhs => rw [hz_sum]
      rw [lie_sum, map_sum]
      have hterm : ∀ idx ∈ s, proj k ⁅D_ab, WittTensorModule.tmul (bP idx) (proj idx z)⁆ =
          (bP.repr ((WeylAlgebra.X K a * WeylAlgebra.D K b) • bP idx) k) • proj idx z +
            (bP.repr (bP idx) k) • ⁅Matrix.single a b (1 : K), proj idx z⁆ := fun idx _ ↦ by
        dsimp only [D_ab]
        rw [WittTensorModule.lie_single_tmul, map_add, hproj_tmul, hproj_tmul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single k]
      · simp
      · intro idx _ hne
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, zero_smul]
      · intro hnot; exact absurd (Finset.mem_insert_self k _) hnot
    have hsum_mem :
        (∑ idx ∈ s, (bP.repr ((WeylAlgebra.X K a * WeylAlgebra.D K b) • bP idx) k) • proj idx z) ∈
          U_sub :=
      U_sub.sum_mem fun idx _ ↦ U_sub.smul_mem _ (Submodule.mem_iSup_of_mem idx ⟨z, hz, rfl⟩)
    have hsub := U_sub.sub_mem hproj_z' hsum_mem
    rwa [hexp, add_sub_cancel_left] at hsub
  let U_lie : LieSubmodule K (Matrix (Fin n) (Fin n) K) M :=
    { U_sub with
      lie_mem := fun {A u} hu ↦ by
        have hA : A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : K) := by
          ext p q; rw [Matrix.sum_apply]; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
        rw [hA, sum_lie]
        refine U_sub.sum_mem fun i _ ↦ ?_
        rw [sum_lie]
        refine U_sub.sum_mem fun j _ ↦ ?_
        rw [smul_lie]; exact U_sub.smul_mem _ (hU_single i j u hu) }
  refine ⟨U_lie, hquad_U, fun z hz hne ↦ ?_, fun f z hz ↦ ?_⟩
  · have heFz : eF z ≠ 0 := fun h0 ↦ hne (eF.injective (h0.trans (map_zero _).symm))
    obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr heFz
    exact ⟨proj k₀ z, Submodule.mem_iSup_of_mem k₀ ⟨z, hz, rfl⟩, Finsupp.mem_support_iff.mp hk₀⟩
  · have hz_eq : z = ∑ idx ∈ (eF z).support, WittTensorModule.tmul (bP idx) (proj idx z) := by
      conv_lhs => rw [← eF.symm_apply_apply z, heF_symm]
      rfl
    rw [hz_eq, WittTensorModule.ofTensor_sum, map_sum, map_sum]
    refine U_sub.sum_mem fun idx _ ↦ ?_
    simp only [WittTensorModule.ofTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    exact U_sub.smul_mem (f (bP idx)) (Submodule.mem_iSup_of_mem idx ⟨z, hz, rfl⟩)

private theorem inf_tmulSlice_ne_bot_core {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P M : Type*} [AddCommGroup P] [Module K P] [Module (WeylAlgebra K (Fin n)) P]
    [IsScalarTower K (WeylAlgebra K (Fin n)) P] [IsSimpleModule (WeylAlgebra K (Fin n)) P]
    (hscalar : ∀ φ : Module.End (WeylAlgebra K (Fin n)) P, ∃ c : K, ∀ x : P, φ x = c • x)
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M]
    (hM : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M, FiniteDimensional K N → N = ⊥)
    {p₀ : P} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) P M))
    (hV : V ≠ ⊥) :
    V.toSubmodule ⊓ (tmulSlice K (Fin n) P M p₀).range ≠ ⊥ := by
  intro hdisj
  obtain ⟨U, hquad, hne_U, _⟩ :=
    exists_slice_glSubmodule_of_inf_tmulSlice_eq_bot hscalar hp₀ V hdisj
  have hV_sub : V.toSubmodule ≠ ⊥ := fun h0 ↦ hV (LieSubmodule.toSubmodule_injective h0)
  obtain ⟨w, hwV, hw_ne⟩ := (Submodule.ne_bot_iff V.toSubmodule).mp hV_sub
  obtain ⟨w₁, hw₁U, hw₁_ne⟩ := hne_U w hwV hw_ne
  let M' := LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) ({w₁} : Set M)
  have hM'_le : M' ≤ U := LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hw₁U)
  have hM'_fin : FiniteDimensional K M' :=
    finiteDimensional_lieSpan_of_forall_glQuadEnd_eq_zero w₁
      (fun u hu l i j ↦ hquad u (hM'_le hu) l i j)
  have hw₁_mem : w₁ ∈ M' := LieSubmodule.subset_lieSpan (Set.mem_singleton w₁)
  rw [hM M' hM'_fin, LieSubmodule.mem_bot] at hw₁_mem
  exact hw₁_ne hw₁_mem

/-- **Claim 3 of Lemma 5.3**: under the hypotheses of Claim 2, `glQuadEnd K M l i j` vanishes on
the entire cyclic `gl_n(K)`-submodule `U(gl_n) (m k)` generated by each `m k` (`k ∈ s`). -/
theorem glQuadEnd_mem_lieSpan_eq_zero_of_inf_tmulSlice_eq_bot {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P M ι : Type*} [AddCommGroup P] [Module K P]
    [Module (WeylAlgebra K (Fin n)) P] [IsScalarTower K (WeylAlgebra K (Fin n)) P]
    [IsSimpleModule (WeylAlgebra K (Fin n)) P]
    (hscalar : ∀ φ : Module.End (WeylAlgebra K (Fin n)) P, ∃ c : K, ∀ x : P, φ x = c • x)
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] {p₀ : P} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) P M))
    (hdisj : V.toSubmodule ⊓ (tmulSlice K (Fin n) P M p₀).range = ⊥)
    {p : ι → P} (hp : LinearIndependent K p) (s : Finset ι) (m : ι → M)
    (hw : (∑ k ∈ s, (WittTensorModule.tmul (p k) (m k) : WittTensorModule K (Fin n) P M)) ∈ V)
    {k : ι} (hk : k ∈ s)
    {u : M} (hu : u ∈ LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) ({m k} : Set M))
    (l i j : Fin n) :
    glQuadEnd K M l i j u = 0 := by
  classical
  obtain ⟨U, hquad, _, hlin_U⟩ :=
    exists_slice_glSubmodule_of_inf_tmulSlice_eq_bot hscalar hp₀ V hdisj
  let W : Submodule K P := Submodule.span K (Set.range p)
  let bW : Module.Basis ι K W := Module.Basis.span hp
  obtain ⟨coord_k, hcoord_ext⟩ := (bW.coord k).exists_extend
  have hcoord_apply : ∀ a : ι, coord_k (p a) = if a = k then 1 else 0 := fun a ↦ by
    have hmem : p a ∈ W := Submodule.subset_span ⟨a, rfl⟩
    have hsub := LinearMap.congr_fun hcoord_ext ⟨p a, hmem⟩
    have hbW : (⟨p a, hmem⟩ : W) = bW a := (Module.Basis.span_apply hp a).symm
    rw [LinearMap.comp_apply, Submodule.coe_subtype] at hsub
    rw [hsub, hbW, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hmk_U : m k ∈ U := by
    have hmem := hlin_U coord_k _ hw
    rw [WittTensorModule.ofTensor_sum, map_sum, map_sum, Finset.sum_eq_single k] at hmem
    · simpa [hcoord_apply k] using hmem
    · intro a _ hne; simp [hcoord_apply a, hne]
    · intro hnot; exact absurd hk hnot
  have hle : LieSubmodule.lieSpan K (Matrix (Fin n) (Fin n) K) ({m k} : Set M) ≤ U :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmk_U)
  exact hquad u (hle hu) l i j

/-- **Key intersection lemma** (Lemma 5.3) for a general simple
`WeylAlgebra K (Fin n)`-module `P` over an uncountable algebraically closed field `K` of
characteristic zero: if `M` has no nonzero finite-dimensional `gl_n(K)`-submodule, then for every
`p_0 ≠ 0` in `P` and every nonzero `W_n^+`-submodule `V` of `F(P, M)`, `V ∩ (p_0 ⊗ M) ≠ ⊥`. -/
theorem inf_tmulSlice_ne_bot_of_forall_finiteDimensional_eq_bot {K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [Uncountable K] {n : ℕ} {P M : Type*} [AddCommGroup P]
    [Module K P] [Module (WeylAlgebra K (Fin n)) P] [IsScalarTower K (WeylAlgebra K (Fin n)) P]
    [IsSimpleModule (WeylAlgebra K (Fin n)) P] [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    (hM : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M, FiniteDimensional K N → N = ⊥)
    {p₀ : P} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) P M))
    (hV : V ≠ ⊥) :
    V.toSubmodule ⊓ (tmulSlice K (Fin n) P M p₀).range ≠ ⊥ :=
  inf_tmulSlice_ne_bot_core exists_forall_apply_eq_smul_of_countable_weylAlgebra hM hp₀ V hV

/-- Existential form of Lemma 5.3 for a general simple `WeylAlgebra K (Fin n)`-module `P`. -/
theorem exists_ne_zero_tmul_mem_of_forall_finiteDimensional_eq_bot {K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [Uncountable K] {n : ℕ} {P M : Type*} [AddCommGroup P]
    [Module K P] [Module (WeylAlgebra K (Fin n)) P] [IsScalarTower K (WeylAlgebra K (Fin n)) P]
    [IsSimpleModule (WeylAlgebra K (Fin n)) P] [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    (hM : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M, FiniteDimensional K N → N = ⊥)
    {p₀ : P} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) P M))
    (hV : V ≠ ⊥) :
    ∃ m : M, m ≠ 0 ∧ WittTensorModule.tmul p₀ m ∈ V := by
  have hne := inf_tmulSlice_ne_bot_of_forall_finiteDimensional_eq_bot hM hp₀ V hV
  obtain ⟨x, ⟨hxV, m, rfl⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  refine ⟨m, fun hm0 ↦ hx0 ?_, hxV⟩
  rw [hm0, map_zero]

/-- **Key intersection lemma specialized to `P_0 = CoPolyModule K (Fin n)`** over *any*
characteristic-zero field `K` (needing neither `[IsAlgClosed K]` nor `[Uncountable K]`): if `M`
has no nonzero finite-dimensional `gl_n(K)`-submodule, then for every `p_0 ≠ 0` in
`CoPolyModule K (Fin n)` and every nonzero `W_n^+`-submodule `V` of `F(P_0, M)`,
`V ∩ (p_0 ⊗ M) ≠ ⊥`. -/
theorem inf_tmulSlice_coPolyModule_ne_bot_of_forall_finiteDimensional_eq_bot {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    (hM : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M, FiniteDimensional K N → N = ⊥)
    {p₀ : WeylAlgebra.CoPolyModule K (Fin n)} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M))
    (hV : V ≠ ⊥) :
    V.toSubmodule ⊓
      (tmulSlice K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M p₀).range ≠ ⊥ :=
  inf_tmulSlice_ne_bot_core (exists_forall_apply_eq_smul_coPolyModule K (Fin n)) hM hp₀ V hV

/-- Existential form of Lemma 5.3 for `P_0 = CoPolyModule K (Fin n)` over any characteristic-zero
field `K`. -/
theorem exists_ne_zero_tmul_coPolyModule_mem_of_forall_finiteDimensional_eq_bot {K : Type*}
    [Field K] [CharZero K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    (hM : ∀ N : LieSubmodule K (Matrix (Fin n) (Fin n) K) M, FiniteDimensional K N → N = ⊥)
    {p₀ : WeylAlgebra.CoPolyModule K (Fin n)} (hp₀ : p₀ ≠ 0)
    (V : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M))
    (hV : V ≠ ⊥) :
    ∃ m : M, m ≠ 0 ∧ WittTensorModule.tmul p₀ m ∈ V := by
  have hne := inf_tmulSlice_coPolyModule_ne_bot_of_forall_finiteDimensional_eq_bot hM hp₀ V hV
  obtain ⟨x, ⟨hxV, m, rfl⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  refine ⟨m, fun hm0 ↦ hx0 ?_, hxV⟩
  rw [hm0, map_zero]

end KeyLemma

/-! ## Part 5: `CoPolyModule` coordinates and Lemma 5.4 -/

section InducedTensorIso

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical `R`-basis `α ↦ dMonomial R α` of `WeylAlgebra.CoPolyModule R σ`. -/
def coPolyBasis (R σ : Type*) [CommRing R] :
    Module.Basis (σ →₀ ℕ) R (WeylAlgebra.CoPolyModule R σ) :=
  (MvPolynomial.basisMonomials σ R).map (WeylAlgebra.CoPolyModule.mvPolynomialEquiv R σ).symm

@[simp, grind =]
theorem coPolyBasis_apply (R σ : Type*) [CommRing R] (α : σ →₀ ℕ) :
    coPolyBasis R σ α = WeylAlgebra.CoPolyModule.dMonomial R α := by
  rw [coPolyBasis, Module.Basis.map_apply, MvPolynomial.coe_basisMonomials,
    WeylAlgebra.CoPolyModule.mvPolynomialEquiv_symm_monomial, one_smul]

@[simp, grind =]
theorem coPolyBasis_repr_apply (R σ : Type*) [CommRing R] (p : WeylAlgebra.CoPolyModule R σ)
    (α : σ →₀ ℕ) :
    (coPolyBasis R σ).repr p α =
      (WeylAlgebra.CoPolyModule.mvPolynomialEquiv R σ p).coeff α := by
  rw [coPolyBasis, Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  rfl

/-- Canonical `R`-linear equivalence `((σ →₀ ℕ) →₀ M) ≃ₗ[R] F(P_0, M)` sending
`Finsupp.single α m ↦ tmul (dMonomial R α) m`. -/
def coPolyFinsuppEquiv (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ((σ →₀ ℕ) →₀ M) ≃ₗ[R] WittTensorModule R σ (WeylAlgebra.CoPolyModule R σ) M :=
  let _ := Classical.decEq (σ →₀ ℕ)
  (TensorProduct.equivFinsuppOfBasisLeft (coPolyBasis R σ)).symm.trans
    (WittTensorModule.linearEquiv R σ (WeylAlgebra.CoPolyModule R σ) M).symm

@[simp, grind =]
theorem coPolyFinsuppEquiv_single (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (α : σ →₀ ℕ) (m : M) :
    coPolyFinsuppEquiv R σ M (Finsupp.single α m) =
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial R α) m := by
  let _ := Classical.decEq (σ →₀ ℕ)
  apply WittTensorModule.ofTensor_injective
  change (TensorProduct.equivFinsuppOfBasisLeft (coPolyBasis R σ)).symm (Finsupp.single α m) =
    WeylAlgebra.CoPolyModule.dMonomial R α ⊗ₜ[R] m
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_single_index]
  · exact congrArg (· ⊗ₜ[R] m) (coPolyBasis_apply R σ α)
  · exact TensorProduct.tmul_zero M (coPolyBasis R σ α)

@[simp, grind =]
theorem coPolyFinsuppEquiv_symm_tmul_apply (R σ M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] (p : WeylAlgebra.CoPolyModule R σ) (m : M) (α : σ →₀ ℕ) :
    (coPolyFinsuppEquiv R σ M).symm (WittTensorModule.tmul p m) α =
      (WeylAlgebra.CoPolyModule.mvPolynomialEquiv R σ p).coeff α • m := by
  let _ := Classical.decEq (σ →₀ ℕ)
  change TensorProduct.equivFinsuppOfBasisLeft (coPolyBasis R σ) (p ⊗ₜ[R] m) α = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, coPolyBasis_repr_apply]

@[simp, grind =]
theorem coPolyFinsuppEquiv_symm_tmul_dMonomial (R σ M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] (α : σ →₀ ℕ) (m : M) :
    (coPolyFinsuppEquiv R σ M).symm
        (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial R α) m) =
      Finsupp.single α m := by
  rw [← coPolyFinsuppEquiv_single, LinearEquiv.symm_apply_apply]

/-- The `α`-coordinate projection `F(P_0, M) →ₗ[R] M` sending `tmul (dMonomial α) m ↦ m` and
annihilating `tmul (dMonomial β) m` for `β ≠ α`. -/
def coPolyCoeff (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (α : σ →₀ ℕ) :
    WittTensorModule R σ (WeylAlgebra.CoPolyModule R σ) M →ₗ[R] M :=
  (Finsupp.lapply α).comp (coPolyFinsuppEquiv R σ M).symm.toLinearMap

theorem coPolyCoeff_def (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (α : σ →₀ ℕ) :
    coPolyCoeff R σ M α =
      (Finsupp.lapply α).comp (coPolyFinsuppEquiv R σ M).symm.toLinearMap := by
  rfl

@[simp, grind =]
theorem coPolyCoeff_tmul (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (α : σ →₀ ℕ) (p : WeylAlgebra.CoPolyModule R σ) (m : M) :
    coPolyCoeff R σ M α (WittTensorModule.tmul p m) =
      (WeylAlgebra.CoPolyModule.mvPolynomialEquiv R σ p).coeff α • m :=
  coPolyFinsuppEquiv_symm_tmul_apply R σ M p m α

@[grind =]
theorem coPolyCoeff_tmul_dMonomial (R σ M : Type*) [CommRing R] [DecidableEq σ] [AddCommGroup M]
    [Module R M] (α β : σ →₀ ℕ) (m : M) :
    coPolyCoeff R σ M α (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial R β) m) =
      if β = α then m else 0 := by
  change (coPolyFinsuppEquiv R σ M).symm
    (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial R β) m) α = _
  rw [coPolyFinsuppEquiv_symm_tmul_dMonomial, Finsupp.single_apply]

/-- Canonical Lie algebra embedding `Matrix σ σ R →ₗ⁅R⁆ wittGe R σ 0` sending `E_{i, j} ↦ t_i ∂_j`
via `(wittZeroLieEquivMatrix R σ).symm`. -/
def matrixToWittGeZero (R σ : Type*) [CommRing R] [Fintype σ] [DecidableEq σ] :
    Matrix σ σ R →ₗ⁅R⁆ wittGe R σ 0 :=
  (LieSubalgebra.inclusion (R := R) (L := Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (fun _ hD ↦ wittPiece_le_wittGe R σ le_rfl ((mem_wittZero_iff R σ).mp hD))).comp
      (wittZeroLieEquivMatrix R σ).symm.toLieHom

@[simp, grind =]
theorem coe_matrixToWittGeZero_apply (R σ : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ R) :
    (matrixToWittGeZero R σ A : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) =
      ∑ i : σ, ∑ j : σ, A i j • derivationMonomial R (Finsupp.single i 1) j :=
  wittZeroLieEquivMatrix_symm_apply R σ A

@[grind =]
theorem coe_matrixToWittGeZero_single (R σ : Type*) [CommRing R] [Fintype σ] [DecidableEq σ]
    (i j : σ) :
    (matrixToWittGeZero R σ (Matrix.single i j (1 : R)) :
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) =
      derivationMonomial R (Finsupp.single i 1) j := by
  have h := (wittZeroLieEquivMatrix R σ).symm_apply_apply
    ⟨derivationMonomial R (Finsupp.single i 1) j, derivationMonomial_single_mem_wittZero R σ i j⟩
  rw [wittZeroLieEquivMatrix_derivationMonomial] at h
  exact congrArg Subtype.val h

@[simp, grind =]
theorem wittGeZeroToMatrix_matrixToWittGeZero (R σ : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] (A : Matrix σ σ R) :
    wittGeZeroToMatrix R σ (matrixToWittGeZero R σ A) = A := by
  ext i j
  rw [wittGeZeroToMatrix_apply]
  change wittZeroLieEquivMatrix R σ ((wittZeroLieEquivMatrix R σ).symm A) i j = A i j
  rw [LieEquiv.apply_symm_apply]

theorem sub_matrixToWittGeZero_mem_wittGeIdeal_one (R σ : Type*) [CommRing R] [Fintype σ]
    [DecidableEq σ] (D : wittGe R σ 0) :
    D - matrixToWittGeZero R σ (wittGeZeroToMatrix R σ D) ∈ wittGeIdeal R σ 1 := by
  rw [← ker_wittGeZeroToMatrix R σ, LieHom.mem_ker, map_sub,
    wittGeZeroToMatrix_matrixToWittGeZero, sub_self]

/-- Nominal one-field wrapper endowing a `wittGe R σ 0`-module `M` with its degree-zero
`Matrix σ σ R`-module structure via `E_{i, j} ↦ t_i ∂_j` (identifying `M` as a `gl_σ(R)`-module
via `𝔤_{≥ 0} / 𝔤_{≥ 1} ≃ 𝔤_0 ≃ gl_σ(R)` when `𝔤_{≥ 1}` annihilates `M`). -/
@[ext]
structure WittZeroGlModule (R σ M : Type*) where
  /-- Wrap an element of `M` into `WittZeroGlModule R σ M`. -/
  toGl ::
  /-- Extract the underlying element of `M`. -/
  ofGl : M

namespace WittZeroGlModule

/-- Underlying type equivalence `WittZeroGlModule R σ M ≃ M`. -/
protected def equiv (R σ M : Type*) : WittZeroGlModule R σ M ≃ M where
  toFun := ofGl; invFun := toGl; left_inv _ := rfl; right_inv _ := rfl

instance instNontrivial {R σ M : Type*} [Nontrivial M] : Nontrivial (WittZeroGlModule R σ M) :=
  (WittZeroGlModule.equiv R σ M).nontrivial

instance instAddCommGroup {R σ M : Type*} [AddCommGroup M] :
    AddCommGroup (WittZeroGlModule R σ M) :=
  (WittZeroGlModule.equiv R σ M).addCommGroup

/-- Underlying additive equivalence `WittZeroGlModule R σ M ≃+ M`. -/
protected def addEquiv (R σ M : Type*) [AddCommGroup M] : WittZeroGlModule R σ M ≃+ M where
  __ := WittZeroGlModule.equiv R σ M; map_add' _ _ := rfl

instance instModule {R σ M : Type*} [Semiring R] [AddCommGroup M] [Module R M] :
    Module R (WittZeroGlModule R σ M) :=
  (WittZeroGlModule.addEquiv R σ M).module R

/-- Underlying `R`-linear equivalence `WittZeroGlModule R σ M ≃ₗ[R] M`. -/
protected def linearEquiv (R σ M : Type*) [Semiring R] [AddCommGroup M] [Module R M] :
    WittZeroGlModule R σ M ≃ₗ[R] M where
  __ := WittZeroGlModule.addEquiv R σ M; map_smul' _ _ := rfl

theorem ofGl_injective {R σ M : Type*} :
    Function.Injective (ofGl : WittZeroGlModule R σ M → M) :=
  (WittZeroGlModule.equiv R σ M).injective

@[simp] theorem ofGl_toGl {R σ M : Type*} (m : M) : ofGl (toGl (R := R) (σ := σ) m) = m := by rfl
@[simp] theorem toGl_ofGl {R σ M : Type*} (x : WittZeroGlModule R σ M) : toGl (ofGl x) = x := by rfl
@[simp] theorem ofGl_zero {R σ M : Type*} [AddCommGroup M] :
    ofGl (0 : WittZeroGlModule R σ M) = 0 :=
  (WittZeroGlModule.addEquiv R σ M).map_zero
@[simp] theorem ofGl_add {R σ M : Type*} [AddCommGroup M] (x y : WittZeroGlModule R σ M) :
    ofGl (x + y) = ofGl x + ofGl y :=
  (WittZeroGlModule.addEquiv R σ M).map_add x y
@[simp] theorem ofGl_sub {R σ M : Type*} [AddCommGroup M] (x y : WittZeroGlModule R σ M) :
    ofGl (x - y) = ofGl x - ofGl y :=
  (WittZeroGlModule.addEquiv R σ M).map_sub x y
@[simp] theorem ofGl_neg {R σ M : Type*} [AddCommGroup M] (x : WittZeroGlModule R σ M) :
    ofGl (-x) = -ofGl x :=
  (WittZeroGlModule.addEquiv R σ M).map_neg x
@[simp] theorem ofGl_smul {R σ M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (r : R) (x : WittZeroGlModule R σ M) : ofGl (r • x) = r • ofGl x :=
  (WittZeroGlModule.linearEquiv R σ M).map_smul r x

instance instLieRingModule {R σ M : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [LieRingModule (wittGe R σ 0) M] :
    LieRingModule (Matrix σ σ R) (WittZeroGlModule R σ M) where
  bracket A x := toGl ⁅matrixToWittGeZero R σ A, ofGl x⁆
  add_lie A B x := ofGl_injective <| by simp [map_add, add_lie]
  lie_add A x y := ofGl_injective <| by simp [lie_add]
  leibniz_lie A B x := ofGl_injective <| by
    change ⁅matrixToWittGeZero R σ A, ⁅matrixToWittGeZero R σ B, ofGl x⁆⁆ =
      ⁅matrixToWittGeZero R σ ⁅A, B⁆, ofGl x⁆ +
      ⁅matrixToWittGeZero R σ B, ⁅matrixToWittGeZero R σ A, ofGl x⁆⁆
    rw [LieHom.map_lie, leibniz_lie]

@[simp, grind =]
theorem ofGl_lie {R σ M : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [LieRingModule (wittGe R σ 0) M] (A : Matrix σ σ R)
    (x : WittZeroGlModule R σ M) :
    ofGl ⁅A, x⁆ = ⁅matrixToWittGeZero R σ A, ofGl x⁆ := by
  rfl

instance instLieModule {R σ M : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module R M] [LieRingModule (wittGe R σ 0) M] [LieModule R (wittGe R σ 0) M] :
    LieModule R (Matrix σ σ R) (WittZeroGlModule R σ M) where
  smul_lie r A x := ofGl_injective <| by
    change ⁅matrixToWittGeZero R σ (r • A), ofGl x⁆ = r • ⁅matrixToWittGeZero R σ A, ofGl x⁆
    rw [map_smul, smul_lie]
  lie_smul r A x := ofGl_injective <| by
    change ⁅matrixToWittGeZero R σ A, r • ofGl x⁆ = r • ⁅matrixToWittGeZero R σ A, ofGl x⁆
    rw [lie_smul]

instance instModuleFinite {R σ M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Module.Finite R (WittZeroGlModule R σ M) :=
  Module.Finite.equiv (WittZeroGlModule.linearEquiv R σ M).symm

end WittZeroGlModule

private lemma XMonomial_smul_gen_eq_zero_of_ne_zero {R σ : Type*} [CommRing R] {α : σ →₀ ℕ}
    (hα : α ≠ 0) :
    WeylAlgebra.XMonomial R α • WeylAlgebra.CoPolyModule.gen R σ = 0 := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
  have hsplit : α = (α - Finsupp.single i 1) + Finsupp.single i 1 :=
    (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)).symm
  rw [hsplit, WeylAlgebra.XMonomial_add, WeylAlgebra.XMonomial_single_one, mul_smul,
    WeylAlgebra.CoPolyModule.X_smul_gen, smul_zero]

private lemma lie_wittGe_one_tmul_gen_eq_zero {R σ N : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] [AddCommGroup N] [Module R N] [LieRingModule (Matrix σ σ R) N]
    [LieModule R (Matrix σ σ R) N] {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : D ∈ wittGe R σ 1) (v : N) :
    ⁅D, (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen R σ) v :
      WittTensorModule R σ (WeylAlgebra.CoPolyModule R σ) N)⁆ = 0 := by
  classical
  conv_lhs => rw [← (derivationBasis R σ).linearCombination_repr D]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_lie]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases p with ⟨α, j⟩
  rw [derivationBasis_apply, smul_lie]
  have hcoeff_ne : (D (X j)).coeff α ≠ 0 := by
    simpa only [Finsupp.mem_support_iff, derivationBasis_repr_apply] using hp
  have hdeg2 : 2 ≤ α.degree := by
    by_contra hlt
    exact hcoeff_ne (((mem_wittGe_iff R σ).mp hD) j α (by omega))
  suffices hzero : ⁅derivationMonomial R α j,
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen R σ) v :
        WittTensorModule R σ (WeylAlgebra.CoPolyModule R σ) N)⁆ = 0 by
    rw [hzero, smul_zero]
  rw [WittTensorModule.lie_derivationMonomial_tmul]
  have h1 : (WeylAlgebra.XMonomial R α * WeylAlgebra.D R j) •
      WeylAlgebra.CoPolyModule.gen R σ = 0 := by
    rw [mul_smul, ← WeylAlgebra.CoPolyModule.dMonomial_zero,
      WeylAlgebra.CoPolyModule.D_smul_dMonomial, zero_add,
      WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial, ite_eq_right_iff]
    intro hle
    have hle_deg : α.degree ≤ (Finsupp.single j 1 : σ →₀ ℕ).degree := by
      simp only [Finsupp.degree]
      calc ∑ x ∈ α.support, α x
          ≤ ∑ x ∈ α.support, (Finsupp.single j 1 : σ →₀ ℕ) x :=
            Finset.sum_le_sum fun x _ ↦ hle x
        _ ≤ ∑ x ∈ Finset.univ, (Finsupp.single j 1 : σ →₀ ℕ) x :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ x ∈ (Finsupp.single j 1 : σ →₀ ℕ).support, (Finsupp.single j 1 : σ →₀ ℕ) x :=
            (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
              Finsupp.notMem_support_iff.mp hx).symm
    rw [Finsupp.degree_single] at hle_deg
    omega
  rw [h1, WittTensorModule.tmul_zero_left, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hαi : α i = 0
  · have hp0 : pderiv i (monomial α (1 : R)) = 0 := by simp [pderiv_monomial, hαi]
    rw [hp0, map_zero, zero_smul, WittTensorModule.tmul_zero_left]
  · have hsub_ne : α - Finsupp.single i 1 ≠ 0 := fun h0 ↦ by
      have hsum := Finsupp.sub_add_single_one_cancel hαi
      rw [h0, zero_add] at hsum
      rw [← hsum, Finsupp.degree_single] at hdeg2
      omega
    rw [pderiv_monomial, one_mul, WeylAlgebra.ofMvPolynomialX_monomial, smul_assoc,
      XMonomial_smul_gen_eq_zero_of_ne_zero hsub_ne, smul_zero, WittTensorModule.tmul_zero_left]

private def toTwistedGlLinearEquiv (K σ M : Type*) [Semiring K] [AddCommGroup M] [Module K M] :
    M ≃ₗ[K] TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M) where
  toFun m := TauCeti.GlTraceTwist.toTwist σ (1 : K) (WittZeroGlModule.toGl m)
  invFun x := WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := TauCeti.GlTraceTwist.ofTwist_injective <|
    WittZeroGlModule.ofGl_injective <| by simp
  map_smul' _ _ := TauCeti.GlTraceTwist.ofTwist_injective <|
    WittZeroGlModule.ofGl_injective <| by simp

private def wittZeroToTensorHom (K σ M : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (wittGe K σ 0) M] [LieModule K (wittGe K σ 0) M]
    (hM : ∀ x ∈ wittGeIdeal K σ 1, ∀ m : M, ⁅x, m⁆ = 0) :
    M →ₗ⁅K,wittGe K σ 0⁆
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ)
        (TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M)) where
  toLinearMap :=
    (tmulSlice K σ (WeylAlgebra.CoPolyModule K σ)
      (TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M))
      (WeylAlgebra.CoPolyModule.gen K σ)).comp (toTwistedGlLinearEquiv K σ M).toLinearMap
  map_lie' {D m} := by
    let P₀ := WeylAlgebra.CoPolyModule K σ
    let Mτ := TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M)
    let eMτ := toTwistedGlLinearEquiv K σ M
    let L_emb : M →ₗ[K] WittTensorModule K σ P₀ Mτ :=
      (tmulSlice K σ P₀ Mτ (WeylAlgebra.CoPolyModule.gen K σ)).comp eMτ.toLinearMap
    have hsingle_gen : ∀ (a b : σ) (v : M),
        ⁅derivationMonomial K (Finsupp.single a 1) b,
          (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (eMτ v) :
            WittTensorModule K σ P₀ Mτ)⁆ =
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ)
            (eMτ ⁅matrixToWittGeZero K σ (Matrix.single a b (1 : K)), v⁆) := by
      intro a b v
      rw [WittTensorModule.lie_single_tmul]
      have hXD : (WeylAlgebra.X K a * WeylAlgebra.D K b) • WeylAlgebra.CoPolyModule.gen K σ =
          if b = a then -WeylAlgebra.CoPolyModule.gen K σ else 0 := by
        rw [mul_smul, ← WeylAlgebra.CoPolyModule.dMonomial_zero,
          WeylAlgebra.CoPolyModule.D_smul_dMonomial, zero_add,
          WeylAlgebra.CoPolyModule.X_smul_dMonomial]
        by_cases hba : b = a
        · subst hba; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm hba), hba]
      have htr : (Matrix.single a b (1 : K)).trace = if b = a then 1 else 0 := by
        simp only [Matrix.trace, Matrix.diag_apply]
        by_cases hba : b = a
        · subst hba; simp [Matrix.single_apply]
        · rw [ite_eq_right hba]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [Matrix.single_apply]
            exact ite_eq_right fun ⟨hai, hbi⟩ ↦ hba (hbi.trans hai.symm)
      have htwist : ⁅Matrix.single a b (1 : K), eMτ v⁆ =
          eMτ ⁅matrixToWittGeZero K σ (Matrix.single a b (1 : K)), v⁆ +
            if b = a then eMτ v else 0 := by
        apply TauCeti.GlTraceTwist.ofTwist_injective
        apply WittZeroGlModule.ofGl_injective
        have heMτ : ∀ u : M, WittZeroGlModule.ofGl (TauCeti.GlTraceTwist.ofTwist (eMτ u)) = u :=
          fun _ ↦ rfl
        rw [TauCeti.GlTraceTwist.ofTwist_lie, TauCeti.GlTraceTwist.ofTwist_add,
          WittZeroGlModule.ofGl_add, WittZeroGlModule.ofGl_add, WittZeroGlModule.ofGl_lie,
          WittZeroGlModule.ofGl_smul, heMτ, heMτ, one_mul, htr]
        by_cases hba : b = a
        · subst hba; simp [heMτ]
        · simp [hba]
      rw [hXD, htwist, WittTensorModule.tmul_add_right]
      by_cases hba : b = a
      · subst hba; simp [WittTensorModule.tmul_neg_left]
      · simp [hba]
    let A := wittGeZeroToMatrix K σ D
    let D₁ := D - matrixToWittGeZero K σ A
    have hD₁ : D₁ ∈ wittGeIdeal K σ 1 := sub_matrixToWittGeZero_mem_wittGeIdeal_one K σ D
    have hD_sub : ⁅D, m⁆ = ⁅matrixToWittGeZero K σ A, m⁆ := by
      rw [← sub_eq_zero, ← sub_lie]; exact hM D₁ hD₁ m
    have hD_decomp : (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) =
        (D₁ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) +
          (matrixToWittGeZero K σ A : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) := by
      simp [D₁]
    change L_emb ⁅D, m⁆ = ⁅(D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)), L_emb m⁆
    rw [hD_sub]
    have hA : A = ∑ i : σ, ∑ j : σ, A i j • Matrix.single i j (1 : K) := by
      ext p q; rw [Matrix.sum_apply]; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs =>
      rw [hA, map_sum, sum_lie, map_sum]
    rw [hD_decomp, add_lie,
      show L_emb m = WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (eMτ m) from rfl,
      lie_wittGe_one_tmul_gen_eq_zero ((mem_wittGeIdeal_iff K σ).mp hD₁), zero_add,
      coe_matrixToWittGeZero_apply, sum_lie]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, sum_lie, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_lie, map_smul, show L_emb ⁅matrixToWittGeZero K σ (Matrix.single i j 1), m⁆ =
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ)
        (eMτ ⁅matrixToWittGeZero K σ (Matrix.single i j 1), m⁆) from rfl, ← hsingle_gen]
    exact (smul_lie (A i j) (derivationMonomial K (Finsupp.single i 1) j)
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (eMτ m))).symm

/-- **Lemma 5.4**: for any `𝔤_{≥ 0}`-module `M` annihilated by `𝔤_{≥ 1}`
(`wittGeIdeal K σ 1`), there is a natural `W_σ`-Lie module isomorphism
`Ind_{𝔤_{≥ 0}}^{W_σ} M ≃ₗ⁅K,W_σ⁆ F(P_0, M^τ)` sending `of m ↦ \overline{1} ⊗ m^τ`. -/
def inducedEquivWittTensorCoPoly (K σ M : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (wittGe K σ 0) M] [LieModule K (wittGe K σ 0) M]
    (hM : ∀ x ∈ wittGeIdeal K σ 1, ∀ m : M, ⁅x, m⁆ = 0) :
    LieModule.Induced K (wittGe K σ 0) M ≃ₗ⁅K,Derivation K (MvPolynomial σ K) (MvPolynomial σ K)⁆
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ)
        (TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M)) :=
  let e_ind : ((σ →₀ ℕ) →₀ M) ≃ₗ[K] LieModule.Induced K (wittGe K σ 0) M :=
    LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
      (wittNegOneBasis K σ)
  let e_tar : ((σ →₀ ℕ) →₀ M) ≃ₗ[K]
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ)
        (TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M)) :=
    (Finsupp.lcongr (Equiv.refl _) (toTwistedGlLinearEquiv K σ M)).trans
      (coPolyFinsuppEquiv K σ (TauCeti.GlTraceTwist σ (1 : K) (WittZeroGlModule K σ M)))
  let linIso := e_ind.symm.trans e_tar
  have hψ_eq : ∀ w, LieModule.Induced.lift (wittZeroToTensorHom K σ M hM) w = linIso w := by
    let ψ := LieModule.Induced.lift (wittZeroToTensorHom K σ M hM)
    have hψ_single : ∀ (α : σ →₀ ℕ) (m : M),
        ψ (e_ind (Finsupp.single α m)) = e_tar (Finsupp.single α m) := by
      intro α m
      induction α using Finsupp.induction with
      | zero =>
        dsimp only [e_ind, e_tar]
        rw [LieModule.Induced.finsuppEquiv_single_zero, LieModule.Induced.lift_of,
          LinearEquiv.trans_apply, Finsupp.lcongr_single, Equiv.refl_apply,
          coPolyFinsuppEquiv_single, WeylAlgebra.CoPolyModule.dMonomial_zero]
        rfl
      | single_add i d β _ _ ih =>
        have hstep : ∀ (k : ℕ) (γ : σ →₀ ℕ),
            ψ (e_ind (Finsupp.single γ m)) = e_tar (Finsupp.single γ m) →
            ψ (e_ind (Finsupp.single (Finsupp.single i k + γ) m)) =
              e_tar (Finsupp.single (Finsupp.single i k + γ) m) := by
          intro k; induction k with
          | zero => intro γ hγ; simpa using hγ
          | succ k ihk =>
            intro γ hγ
            have hadd : Finsupp.single i (k + 1) + γ =
                (Finsupp.single i k + γ) + Finsupp.single i 1 := by
              ext j; by_cases hji : j = i
              · subst hji; simp; omega
              · simp [Finsupp.single_eq_of_ne hji]
            dsimp only [e_ind] at ihk ⊢
            rw [hadd, ← LieModule.Induced.lie_finsuppEquiv_single, wittNegOneBasis_apply,
              ψ.map_lie, ihk γ hγ]
            dsimp only [e_tar]
            rw [LinearEquiv.trans_apply, Finsupp.lcongr_single, Equiv.refl_apply,
              coPolyFinsuppEquiv_single, LinearEquiv.trans_apply, Finsupp.lcongr_single,
              Equiv.refl_apply, coPolyFinsuppEquiv_single]
            change ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)), _⁆ = _
            rw [WittTensorModule.lie_pderiv_tmul, WeylAlgebra.CoPolyModule.D_smul_dMonomial]
        exact hstep d β ih
    have hcomp_eq : ψ.toLinearMap.comp e_ind.toLinearMap = e_tar.toLinearMap := by
      apply Finsupp.lhom_ext'; intro α; apply LinearMap.ext; intro m; exact hψ_single α m
    intro w
    obtain ⟨g, rfl⟩ := e_ind.surjective w
    have hg := LinearMap.congr_fun hcomp_eq g
    simpa [linIso] using hg
  { toLieModuleHom := LieModule.Induced.lift (wittZeroToTensorHom K σ M hM)
    invFun := linIso.symm
    left_inv := fun w ↦ (congrArg linIso.symm (hψ_eq w)).trans (linIso.symm_apply_apply w)
    right_inv := fun z ↦ (hψ_eq (linIso.symm z)).trans (linIso.apply_symm_apply z) }

@[simp, grind =]
theorem inducedEquivWittTensorCoPoly_of {K σ M : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (wittGe K σ 0) M] [LieModule K (wittGe K σ 0) M]
    (hM : ∀ x ∈ wittGeIdeal K σ 1, ∀ m : M, ⁅x, m⁆ = 0) (m : M) :
    inducedEquivWittTensorCoPoly K σ M hM (LieModule.Induced.of K (wittGe K σ 0) M m) =
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ)
        (TauCeti.GlTraceTwist.toTwist σ (1 : K) (WittZeroGlModule.toGl m)) :=
  LieModule.Induced.lift_of (wittZeroToTensorHom K σ M hM) m

@[simp, grind =]
theorem inducedEquivWittTensorCoPoly_finsuppEquiv_single {K σ M : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] [AddCommGroup M] [Module K M] [LieRingModule (wittGe K σ 0) M]
    [LieModule K (wittGe K σ 0) M] (hM : ∀ x ∈ wittGeIdeal K σ 1, ∀ m : M, ⁅x, m⁆ = 0)
    (α : σ →₀ ℕ) (m : M) :
    inducedEquivWittTensorCoPoly K σ M hM
        (LieModule.Induced.finsuppEquiv (wittNegOne K σ) (isCompl_wittNegOne_wittGe_zero K σ)
          (wittNegOneBasis K σ) (Finsupp.single α m)) =
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K α)
        (TauCeti.GlTraceTwist.toTwist σ (1 : K) (WittZeroGlModule.toGl m)) := by
  let ψ := (inducedEquivWittTensorCoPoly K σ M hM).toLieModuleHom
  change ψ (LieModule.Induced.finsuppEquiv (E := M) (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) (Finsupp.single α m)) = _
  induction α using Finsupp.induction with
  | zero =>
    rw [LieModule.Induced.finsuppEquiv_single_zero]
    exact (inducedEquivWittTensorCoPoly_of hM m).trans
      (by rw [WeylAlgebra.CoPolyModule.dMonomial_zero])
  | single_add i d β _ _ ih =>
    have hstep : ∀ (k : ℕ) (γ : σ →₀ ℕ),
        ψ (LieModule.Induced.finsuppEquiv (E := M) (wittNegOne K σ)
          (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) (Finsupp.single γ m)) =
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K γ)
            (TauCeti.GlTraceTwist.toTwist σ (1 : K) (WittZeroGlModule.toGl m)) →
        ψ (LieModule.Induced.finsuppEquiv (E := M) (wittNegOne K σ)
          (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
            (Finsupp.single (Finsupp.single i k + γ) m)) =
          WittTensorModule.tmul
            (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i k + γ))
            (TauCeti.GlTraceTwist.toTwist σ (1 : K) (WittZeroGlModule.toGl m)) := by
      intro k; induction k with
      | zero => intro γ hγ; simpa using hγ
      | succ k ihk =>
        intro γ hγ
        have hadd : Finsupp.single i (k + 1) + γ =
            (Finsupp.single i k + γ) + Finsupp.single i 1 := by
          ext j; by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Finsupp.single_eq_of_ne hji]
        rw [hadd, ← LieModule.Induced.lie_finsuppEquiv_single, wittNegOneBasis_apply,
          ψ.map_lie, ihk γ hγ]
        change ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)), _⁆ = _
        rw [WittTensorModule.lie_pderiv_tmul, WeylAlgebra.CoPolyModule.D_smul_dMonomial]
    exact hstep d β ih

end InducedTensorIso

end Papers.arxiv_2506_18262
