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

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2506_18262.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Locally Finite Actions, Common Eigenvectors, and Univariate Witt Tail Vanishing

This module formalizes the locally finite action setup and the common-eigenvector tail-vanishing
lemma from the first half of Section 6 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms:

* Locally finite action of an element `x : L` on a `K`-Lie module `V` (`IsLocallyFiniteElem`), its
  characterization via finite-dimensional `x`-invariant subspaces, and invariance under surjective
  `K`-Lie module homomorphisms and equivalences.
* Existence of a nonzero common eigenvector for any finite commuting family of locally finite
  endomorphisms of a nontrivial vector space over an algebraically closed field
  (`exists_common_eigenvector_of_commute_locallyFinite`).
* Positive and negative witnesses for `IsLocallyFiniteElem` on polynomial Witt modules
  (`isLocallyFiniteElem_wittEuler`, `not_isLocallyFiniteElem_derivationMonomial_sq`).
* Self-contained univariate Witt tail vanishing (`exists_tail_eq_zero_of_isLocallyFinite_wittOne`),
  shifted monomial tail vanishing from multiple-index vanishing
  (`exists_tail_monomial_eq_zero_of_multiples`), and the common-eigenvector univariate tail
  vanishing lemma (`exists_common_eigenvector_tail_zero`).

## Main declarations

* `Papers.arxiv_2506_18262.IsLocallyFiniteElem`,
  `Papers.arxiv_2506_18262.isLocallyFiniteElem_def`,
  `Papers.arxiv_2506_18262.isLocallyFiniteElem_iff`,
  `Papers.arxiv_2506_18262.isLocallyFiniteElem_iff_exists_invariant`,
  `Papers.arxiv_2506_18262.IsLocallyFiniteElem.of_surjective`,
  `Papers.arxiv_2506_18262.IsLocallyFiniteElem.equiv_iff`
* `Papers.arxiv_2506_18262.exists_common_eigenvector_of_commute_locallyFinite`
* `Papers.arxiv_2506_18262.isLocallyFiniteElem_wittEuler`,
  `Papers.arxiv_2506_18262.not_isLocallyFiniteElem_derivationMonomial_sq`
* `Papers.arxiv_2506_18262.exists_tail_eq_zero_of_isLocallyFinite_wittOne`
* `Papers.arxiv_2506_18262.exists_tail_monomial_eq_zero_of_multiples`
* `Papers.arxiv_2506_18262.exists_common_eigenvector_tail_zero`

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 6, locally finite setup and common eigenvector step (L834–848): `IsLocallyFiniteElem`,
  `exists_common_eigenvector_of_commute_locallyFinite`.
* Section 6, Lemma `\label{L5.1}` (L834–854): `exists_common_eigenvector_tail_zero` (proved
  self-containedly via `exists_tail_eq_zero_of_isLocallyFinite_wittOne` and
  `exists_tail_monomial_eq_zero_of_multiples`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial

/-! ## Section 6.1: Locally finite Lie algebra elements and common eigenvectors -/

private lemma map_mem_span_range_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (v : V) {u : V}
    (hu : u ∈ Submodule.span K (Set.range fun n : ℕ ↦ (f ^ n) v)) :
    f u ∈ Submodule.span K (Set.range fun n : ℕ ↦ (f ^ n) v) := by
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨n, rfl⟩ := hx
    exact Submodule.subset_span ⟨n + 1, by dsimp only; rw [pow_succ', mul_apply_eq_comp]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

section Basic

variable (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- An element `x` of a Lie algebra `L` acts *locally finitely* on a `K`-Lie module `V` if for
every vector `v : V`, the `K`-span of the orbit `{(toEnd K L V x)^n v | n ∈ ℕ}` is
finite-dimensional. -/
def IsLocallyFiniteElem (x : L) : Prop :=
  ∀ v : V, FiniteDimensional K
    (Submodule.span K (Set.range fun n : ℕ ↦ ((LieModule.toEnd K L V x) ^ n) v))

/-- Definitional unfolding of `IsLocallyFiniteElem`. -/
theorem isLocallyFiniteElem_def (x : L) :
    IsLocallyFiniteElem K L V x =
      ∀ v : V, FiniteDimensional K
        (Submodule.span K (Set.range fun n : ℕ ↦ ((LieModule.toEnd K L V x) ^ n) v)) := by
  rfl

@[simp, grind =]
theorem isLocallyFiniteElem_iff (x : L) :
    IsLocallyFiniteElem K L V x ↔
      ∀ v : V, FiniteDimensional K
        (Submodule.span K (Set.range fun n : ℕ ↦ ((LieModule.toEnd K L V x) ^ n) v)) := by
  rfl

/-- An element `x` acts locally finitely on `V` if and only if every vector `v : V` lies in some
finite-dimensional `x`-invariant `K`-subspace of `V`. -/
theorem isLocallyFiniteElem_iff_exists_invariant (x : L) :
    IsLocallyFiniteElem K L V x ↔
      ∀ v : V, ∃ N : Submodule K V,
        FiniteDimensional K N ∧ (∀ u ∈ N, ⁅x, u⁆ ∈ N) ∧ v ∈ N := by
  rw [isLocallyFiniteElem_iff]
  refine ⟨fun hx v ↦ ⟨_, hx v, fun _ hu ↦ map_mem_span_range_pow (LieModule.toEnd K L V x) v hu,
    Submodule.subset_span ⟨0, by simp⟩⟩, fun h v ↦ ?_⟩
  obtain ⟨N, _, hinv, hv⟩ := h v
  have hle : Submodule.span K (Set.range fun n : ℕ ↦ ((LieModule.toEnd K L V x) ^ n) v) ≤ N := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      dsimp only
      rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply]
      exact hinv _ ih
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

variable {K L V}

/-- Local finiteness of an element `x` passes to any surjective image of a `K`-Lie module. -/
theorem IsLocallyFiniteElem.of_surjective {W : Type*} [AddCommGroup W] [Module K W]
    [LieRingModule L W] [LieModule K L W] {φ : V →ₗ⁅K,L⁆ W} (hφ : Function.Surjective φ)
    {x : L} (hx : IsLocallyFiniteElem K L V x) :
    IsLocallyFiniteElem K L W x := by
  rw [isLocallyFiniteElem_iff_exists_invariant] at hx ⊢
  intro w; obtain ⟨v, rfl⟩ := hφ w; obtain ⟨N, _, hinv, hv⟩ := hx v
  refine ⟨N.map φ.toLinearMap, inferInstance, ?_, Submodule.mem_map_of_mem hv⟩
  rintro _ ⟨u, hu, rfl⟩; exact ⟨⁅x, u⁆, hinv u hu, φ.map_lie x u⟩

/-- Local finiteness of an element `x` is invariant under `K`-Lie module equivalences. -/
theorem IsLocallyFiniteElem.equiv_iff {W : Type*} [AddCommGroup W] [Module K W]
    [LieRingModule L W] [LieModule K L W] (e : V ≃ₗ⁅K,L⁆ W) (x : L) :
    IsLocallyFiniteElem K L V x ↔ IsLocallyFiniteElem K L W x :=
  ⟨IsLocallyFiniteElem.of_surjective e.surjective,
    IsLocallyFiniteElem.of_surjective e.symm.surjective⟩

end Basic

section CommonEigenvector

private lemma exists_finDim_invariant_of_commute_locallyFinite {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] :
    ∀ {n : ℕ} (f : Fin n → Module.End K V), (∀ i j, f i * f j = f j * f i) →
      (∀ i v, FiniteDimensional K (Submodule.span K (Set.range fun m : ℕ ↦ (f i ^ m) v))) →
      ∀ v₀ : V, ∃ W : Submodule K V, FiniteDimensional K W ∧ v₀ ∈ W ∧ ∀ i, ∀ w ∈ W, f i w ∈ W
  | 0, _, _, _, v₀ =>
    ⟨Submodule.span K {v₀}, inferInstance, Submodule.subset_span (Set.mem_singleton v₀),
      fun i ↦ Fin.elim0 i⟩
  | n + 1, f, hcomm, hlf, v₀ => by
    obtain ⟨W₀, _, hv₀, hW₀inv⟩ :=
      exists_finDim_invariant_of_commute_locallyFinite (fun i : Fin n ↦ f i.castSucc)
        (fun i j ↦ hcomm i.castSucc j.castSucc) (fun i ↦ hlf i.castSucc) v₀
    let g := f (Fin.last n)
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := W₀)
    let W : Submodule K V := ⨆ u : S, Submodule.span K (Set.range fun m : ℕ ↦ (g ^ m) u.1.1)
    have _ : ∀ u : S,
        FiniteDimensional K (Submodule.span K (Set.range fun m : ℕ ↦ (g ^ m) u.1.1)) :=
      fun u ↦ hlf (Fin.last n) u.1.1
    have hW₀_le : W₀ ≤ W := by
      have hmap : (⊤ : Submodule K W₀).map W₀.subtype = W₀ := by simp
      rw [← hmap, ← hS, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.mem_iSup_of_mem ⟨u, hu⟩ (Submodule.subset_span ⟨0, by simp⟩)
    have hg_inv : ∀ w ∈ W, g w ∈ W := fun w hw ↦
      (show W.map g ≤ W by
        rw [Submodule.map_iSup]; refine iSup_le fun u _ ⟨x, hx, h⟩ ↦
          h ▸ Submodule.mem_iSup_of_mem u (map_mem_span_range_pow g u.1.1 hx))
        (Submodule.mem_map_of_mem hw)
    have hcast_inv : ∀ (i : Fin n), ∀ w ∈ W, f i.castSucc w ∈ W := fun i w hw ↦ by
      refine (show W.map (f i.castSucc) ≤ W by
        rw [Submodule.map_iSup]; refine iSup_le fun u ↦ ?_
        rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        have hcm : f i.castSucc ((g ^ m) u.1.1) = (g ^ m) (f i.castSucc u.1.1) :=
          LinearMap.congr_fun (Commute.pow_right (hcomm i.castSucc (Fin.last n)) m) u.1.1
        rw [hcm]
        have hfuW : f i.castSucc u.1.1 ∈ W := hW₀_le (hW₀inv i u.1.1 u.1.2)
        clear hcm; induction m with
        | zero => simpa using hfuW
        | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hg_inv _ ih)
        (Submodule.mem_map_of_mem hw)
    exact ⟨W, inferInstance, hW₀_le hv₀, Fin.lastCases hg_inv hcast_inv⟩

private lemma exists_common_eigenvector_of_commute_finDim {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ {n : ℕ} {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
      (g : Fin n → Module.End K W), (∀ i j, g i * g j = g j * g i) →
      ∃ w : W, w ≠ 0 ∧ ∃ μ : Fin n → K, ∀ i, g i w = μ i • w
  | 0, W, _, _, _, _, _, _ => by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact ⟨w, hw, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | n + 1, W, _, _, _, _, g, hcomm => by
    obtain ⟨μn, hμn⟩ := Module.End.exists_eigenvalue (g (Fin.last n))
    let E : Submodule K W := (g (Fin.last n)).eigenspace μn
    obtain ⟨x₀, hx₀E, hx₀⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot ((Module.End.hasEigenvalue_iff).mp hμn)
    have _ : Nontrivial E := ⟨⟨⟨x₀, hx₀E⟩, 0, fun h ↦ hx₀ (congr_arg Subtype.val h)⟩⟩
    have hE_inv : ∀ i : Fin n, ∀ x ∈ E, g i.castSucc x ∈ E := fun i x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hc : g (Fin.last n) (g i.castSucc x) = g i.castSucc (g (Fin.last n) x) :=
        LinearMap.congr_fun (hcomm (Fin.last n) i.castSucc) x
      rw [hc, hx, map_smul]
    let g' : Fin n → Module.End K E := fun i ↦ (g i.castSucc).restrict (hE_inv i)
    obtain ⟨w, hw0, μ', hμ'⟩ := exists_common_eigenvector_of_commute_finDim g'
      fun i j ↦ LinearMap.ext fun ⟨x, _⟩ ↦
        Subtype.ext (LinearMap.congr_fun (hcomm i.castSucc j.castSucc) x)
    refine ⟨w.1, fun h ↦ hw0 (Subtype.ext h), Fin.snoc μ' μn, Fin.lastCases ?_ fun j ↦ ?_⟩
    · rw [Fin.snoc_last]; exact (Module.End.mem_eigenspace_iff).mp w.2
    · rw [Fin.snoc_castSucc]; exact congr_arg Subtype.val (hμ' j)

/-- Common eigenvector theorem: over an algebraically closed field `K`, any finite family of
pairwise commuting locally finite endomorphisms of a nontrivial `K`-vector space admits a nonzero
common eigenvector. -/
theorem exists_common_eigenvector_of_commute_locallyFinite {K V : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] [Nontrivial V] {n : ℕ}
    (f : Fin n → Module.End K V) (hcomm : ∀ i j, f i * f j = f j * f i)
    (hlf : ∀ i v, FiniteDimensional K
      (Submodule.span K (Set.range fun m : ℕ ↦ (f i ^ m) v))) :
    ∃ v : V, v ≠ 0 ∧ ∃ μ : Fin n → K, ∀ i, f i v = μ i • v := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨W, _, hv₀W, hWinv⟩ := exists_finDim_invariant_of_commute_locallyFinite f hcomm hlf v₀
  have _ : Nontrivial W := ⟨⟨⟨v₀, hv₀W⟩, 0, fun h ↦ hv₀ (congr_arg Subtype.val h)⟩⟩
  let g : Fin n → Module.End K W := fun i ↦ (f i).restrict (hWinv i)
  obtain ⟨w, hw0, μ, hμ⟩ := exists_common_eigenvector_of_commute_finDim g
    fun i j ↦ LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (LinearMap.congr_fun (hcomm i j) x)
  exact ⟨w.1, fun h ↦ hw0 (Subtype.ext h), μ, fun i ↦ congr_arg Subtype.val (hμ i)⟩

end CommonEigenvector

/-! ## Section 6.2: Witnesses and univariate Witt tail vanishing -/

section Witnesses

/-- Positive witness: the Euler derivation `wittEuler ℚ (Fin 2)` acts locally finitely on the
infinite-dimensional polynomial module `MvPolynomial (Fin 2) ℚ`. -/
theorem isLocallyFiniteElem_wittEuler :
    IsLocallyFiniteElem ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (MvPolynomial (Fin 2) ℚ) (wittEuler ℚ (Fin 2)) := by
  rw [isLocallyFiniteElem_iff_exists_invariant]; intro p
  let S : Finset (MvPolynomial (Fin 2) ℚ) := p.support.image fun α ↦ monomial α (1 : ℚ)
  refine ⟨Submodule.span ℚ (S : Set (MvPolynomial (Fin 2) ℚ)),
    FiniteDimensional.span_of_finite ℚ S.finite_toSet, ?_, ?_⟩
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx
      change wittEuler ℚ (Fin 2) (monomial α (1 : ℚ)) ∈ _
      rw [wittEuler_monomial]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hα))
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx
  · rw [p.as_sum]; refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [show monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℚ) by simp [smul_monomial]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hα))

/-- Negative witness: the derivation `t_0^2 ∂_0` does not act locally finitely on
`MvPolynomial (Fin 2) ℚ`. -/
theorem not_isLocallyFiniteElem_derivationMonomial_sq :
    ¬ IsLocallyFiniteElem ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (MvPolynomial (Fin 2) ℚ) (derivationMonomial ℚ (Finsupp.single (0 : Fin 2) 2) 0) := by
  rw [isLocallyFiniteElem_iff]
  intro hlf
  let D := derivationMonomial ℚ (Finsupp.single (0 : Fin 2) 2) 0
  set S := Submodule.span ℚ
    (Set.range fun n : ℕ ↦ ((LieModule.toEnd ℚ _ (MvPolynomial (Fin 2) ℚ) D) ^ n) (X 0))
  have _ : FiniteDimensional ℚ S := hlf (X 0)
  have hpow : ∀ n : ℕ, ((LieModule.toEnd ℚ _ (MvPolynomial (Fin 2) ℚ) D) ^ n) (X 0) =
      (n.factorial : ℚ) • monomial (Finsupp.single (0 : Fin 2) (n + 1)) (1 : ℚ) := fun n ↦ by
    induction n with
    | zero => simp [X]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LieModule.toEnd_apply_apply]
      change (n.factorial : ℚ) • D (monomial (Finsupp.single 0 (n + 1)) (1 : ℚ)) = _
      rw [derivationMonomial_monomial, Finsupp.single_eq_same, one_mul, Nat.factorial_succ,
        Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℚ),
        show monomial (Finsupp.single (0 : Fin 2) 2 +
            (Finsupp.single 0 (n + 1) - Finsupp.single 0 1)) ((n + 1 : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) • monomial (Finsupp.single 0 (n + 1 + 1)) (1 : ℚ) by
          rw [smul_monomial, smul_eq_mul, mul_one]
          refine congrArg (fun e ↦ monomial e ((n + 1 : ℕ) : ℚ)) (Finsupp.ext fun j ↦ ?_)
          fin_cases j <;>
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Fin.zero_eta, Fin.mk_one] <;>
            omega,
        smul_smul]
  have hmem : ∀ n : ℕ, monomial (Finsupp.single (0 : Fin 2) (n + 1)) (1 : ℚ) ∈ S := fun n ↦ by
    have hmem0 : ((LieModule.toEnd ℚ _ (MvPolynomial (Fin 2) ℚ) D) ^ n) (X 0) ∈ S :=
      Submodule.subset_span ⟨n, rfl⟩
    rw [hpow n] at hmem0
    have h1 := Submodule.smul_mem S (n.factorial : ℚ)⁻¹ hmem0
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      one_smul] at h1
  have hinj : Function.Injective (fun n : ℕ ↦ Finsupp.single (0 : Fin 2) (n + 1)) := fun a b h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hli : LinearIndependent ℚ
      fun n : ℕ ↦ (⟨monomial (Finsupp.single 0 (n + 1)) 1, hmem n⟩ : S) :=
    LinearIndependent.of_comp S.subtype
      ((basisMonomials (Fin 2) ℚ).linearIndependent.comp _ hinj)
  have _ : Finite ℕ := hli.finite
  exact not_finite ℕ

end Witnesses

section WittOneTailVanishing

private lemma aeval_end_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (p : Polynomial K) (v : V) :
    (Polynomial.aeval f p) v = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (f ^ k) v := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ LinearMap.smul_apply _ _ _

private lemma factorial_mul_prod_Icc (a r : ℕ) :
    (a + r).factorial = a.factorial * ∏ t ∈ Finset.Icc 1 r, (a + t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by omega, Nat.factorial_succ, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1)]; ring

private lemma wittOne_T_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : ℕ → Module.End K V)
    (he : ∀ r ≥ 1, ∀ s ≥ 1, e r * e s - e s * e r = ((s : K) - (r : K)) • e (r + s))
    {v : V} {μ : K} (hv : e 1 v = μ • v) {s : ℕ} (hs : 1 ≤ s) :
    (e 1 - μ • (1 : Module.End K V)) (e s v) = ((s - 1 : ℕ) : K) • e (s + 1) v := by
  have hbr := LinearMap.congr_fun (he 1 le_rfl s hs) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hbr
  rw [hv, map_smul, Nat.cast_one, add_comm 1 s] at hbr
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    Nat.cast_sub hs, Nat.cast_one] using hbr

private lemma wittOne_T_pow_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : ℕ → Module.End K V)
    (he : ∀ r ≥ 1, ∀ s ≥ 1, e r * e s - e s * e r = ((s : K) - (r : K)) • e (r + s))
    {v : V} {μ : K} (hv : e 1 v = μ • v) {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    ((s - 2).factorial : K) • ((e 1 - μ • (1 : Module.End K V)) ^ k) (e s v) =
      ((s + k - 2).factorial : K) • e (s + k) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← map_smul, ih, map_smul, wittOne_T_apply e he hv (by omega),
      smul_smul, show s + k + 1 = s + (k + 1) by omega]
    congr 1; norm_cast
    rw [show s + (k + 1) - 2 = (s + k - 2) + 1 by omega,
      show s + k - 1 = (s + k - 2) + 1 by omega, Nat.factorial_succ, mul_comm]

private lemma wittOne_cyclic_span_natDegree {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {T : Module.End K U} {u₀ : U} (hcyc : Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) u₀) = ⊤)
    {P : Polynomial K} (hP : P.Monic) (hPT : Polynomial.aeval T P = 0) (hd : 0 < P.natDegree) :
    Submodule.span K (Set.range fun j : Fin P.natDegree ↦ (T ^ j.1) u₀) = ⊤ := by
  set d := P.natDegree
  let Sd : Submodule K U := Submodule.span K (Set.range fun j : Fin d ↦ (T ^ j.1) u₀)
  have hSd_inv : ∀ u ∈ Sd, T u ∈ Sd := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨j, rfl⟩ := hx; rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases hj : j.1 + 1 < d
      · exact Submodule.subset_span ⟨⟨j.1 + 1, hj⟩, rfl⟩
      · have h0 := LinearMap.congr_fun hPT u₀
        rw [aeval_end_apply, Finset.sum_range_succ, hP.coeff_natDegree, one_smul,
          LinearMap.zero_apply] at h0
        rw [show j.1 + 1 = d by omega, eq_neg_of_add_eq_zero_right h0]
        exact neg_mem (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩))
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff, ← hcyc, Submodule.span_le]; rintro _ ⟨k, rfl⟩
  induction k with
  | zero => exact Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩
  | succ k ih => dsimp only; rw [pow_succ', mul_apply_eq_comp]; exact hSd_inv _ ih

private lemma wittOne_dual_eigenvector {K U : Type*} [Field K] [IsAlgClosed K] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] [Nontrivial U] {T : Module.End K U}
    (hsurj : Function.Surjective T) {u₀ : U}
    (hcyc : Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) u₀) = ⊤) :
    ∃ (c₁ : K) (φ : Module.Dual K U),
      c₁ ≠ 0 ∧ φ u₀ ≠ 0 ∧ ∀ k : ℕ, φ ((T ^ k) u₀) = c₁ ^ k * φ u₀ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton K U x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun a b hab ↦ sub_eq_zero.mp <|
      (smul_eq_zero.mp <| by rw [sub_smul, sub_eq_zero]; exact hab).resolve_right hx)
  have _ : Nontrivial (Module.Dual K U) := ⟨⟨g, 0, fun h ↦ one_ne_zero (α := K) <| by
    have h1 := LinearMap.congr_fun hg 1
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.id_apply, h, LinearMap.zero_apply] at h1
    exact h1.symm⟩⟩
  obtain ⟨c₁, hc₁⟩ := Module.End.exists_eigenvalue T.dualMap
  obtain ⟨φ, hφ_mem, hφ_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((Module.End.hasEigenvalue_iff).mp hc₁)
  have hφT : ∀ u : U, φ (T u) = c₁ * φ u := fun u ↦ by
    simpa only [LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] using
      LinearMap.congr_fun ((Module.End.mem_eigenspace_iff).mp hφ_mem) u
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hφ_ne <| LinearMap.ext fun w ↦ by
    obtain ⟨u, rfl⟩ := hsurj w; rw [hφT u, h0, zero_mul, LinearMap.zero_apply]
  have hpow : ∀ k : ℕ, ∀ u : U, φ ((T ^ k) u) = c₁ ^ k * φ u := fun k u ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, hφT, ih, pow_succ']; ring
  have hφu₀ : φ u₀ ≠ 0 := fun h0 ↦ hφ_ne <| LinearMap.ext fun u ↦ by
    simp only [LinearMap.zero_apply]
    have hu : u ∈ Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) u₀) := by rw [hcyc]; trivial
    induction hu using Submodule.span_induction with
    | mem _ hx => obtain ⟨k, rfl⟩ := hx; rw [hpow, h0, mul_zero]
    | zero => exact map_zero φ
    | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [map_smul, hx, smul_zero]
  exact ⟨c₁, φ, hc₁_ne, hφu₀, fun k ↦ hpow k u₀⟩

private lemma wittOne_poly_contradiction {K : Type*} [Field K] [CharZero K]
    {P Q : Polynomial K} (hP : P.Monic) (hQ : Q.Monic)
    {c₁ : K} (hc₁ : c₁ ≠ 0) {r₀ N₀ : ℕ} (hr₀ : 2 ≤ r₀) (hN₀ : 2 ≤ N₀)
    (hvan : ∀ s ≥ N₀,
      ∑ j ∈ Finset.range (Q.natDegree + 1), ∑ k ∈ Finset.range (P.natDegree + 1),
        Q.coeff j * P.coeff k * ((s + j + k - 2).factorial : K) *
          ((r₀ : K) - ((s + j + k : ℕ) : K)) *
          (((r₀ + s + j + k - 2).factorial : K)⁻¹ * c₁ ^ (s + j + k)) = 0) :
    False := by
  classical
  set d := P.natDegree; set q := Q.natDegree
  set Sall : Finset ℕ := Finset.Icc 1 (q + d + r₀)
  let I (j k : ℕ) : Finset ℕ := Finset.Icc (j + k + 1) (j + k + r₀)
  let lin (u : ℕ) : Polynomial K := Polynomial.X + Polynomial.C (((u : ℤ) - 2 : ℤ) : K)
  let H : Polynomial K :=
    ∑ j ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (Q.coeff j * P.coeff k * c₁ ^ (j + k)) *
        (Polynomial.C (r₀ : K) - (Polynomial.X + Polynomial.C ((j + k : ℕ) : K))) *
        ∏ u ∈ Sall \ I j k, lin u
  have hHeval : ∀ x : K, H.eval x =
      ∑ j ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (d + 1),
        Q.coeff j * P.coeff k * c₁ ^ (j + k) * ((r₀ : K) - (x + ((j + k : ℕ) : K))) *
          ∏ u ∈ Sall \ I j k, (x + (((u : ℤ) - 2 : ℤ) : K)) := fun x ↦ by
    change Polynomial.evalRingHom x H = _
    simp only [H, lin, map_sum, map_mul, map_sub, map_add, map_prod,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hH_zero : H = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot H <|
      (Set.infinite_range_of_injective fun m₁ m₂ (h : ((N₀ + m₁ : ℕ) : K) = _) ↦ by
        have := Nat.cast_injective h; omega).mono ?_
    rintro _ ⟨m, rfl⟩; set s := N₀ + m; have hs : N₀ ≤ s := by omega
    have hrem : ∀ j ≤ q, ∀ k ≤ d,
        ∏ u ∈ Sall \ I j k, ((s : K) + (((u : ℤ) - 2 : ℤ) : K)) =
          (∏ u ∈ Sall, ((s : K) + (((u : ℤ) - 2 : ℤ) : K))) *
            (((s + j + k - 2).factorial : K) * ((r₀ + s + j + k - 2).factorial : K)⁻¹) := by
      intro j hj k hk
      have hsub : I j k ⊆ Sall := fun u hu ↦ by
        simp only [I, Sall, Finset.mem_Icc] at hu ⊢; omega
      have hfac_prod : ∏ u ∈ I j k, ((s : K) + (((u : ℤ) - 2 : ℤ) : K)) =
          ((r₀ + s + j + k - 2).factorial : K) * ((s + j + k - 2).factorial : K)⁻¹ := by
        have hshift : ∏ u ∈ I j k, ((s : K) + (((u : ℤ) - 2 : ℤ) : K)) =
            ∏ t ∈ Finset.Icc 1 r₀, (((s + j + k - 2 + t : ℕ) : K)) :=
          Finset.prod_bij (fun u _ ↦ u - (j + k))
            (fun u hu ↦ by simp only [I, Finset.mem_Icc] at hu ⊢; omega)
            (fun u₁ hu₁ u₂ hu₂ heq ↦ by simp only [I, Finset.mem_Icc] at hu₁ hu₂; omega)
            (fun t ht ↦ ⟨j + k + t, by simp only [I, Finset.mem_Icc] at ht ⊢; omega, by omega⟩)
            fun u hu ↦ by
              simp only [I, Finset.mem_Icc] at hu
              rw [show s + j + k - 2 + (u - (j + k)) = s + u - 2 by omega,
                Nat.cast_sub (by omega : 2 ≤ s + u)]; push_cast; ring
        have hfacK : (((r₀ + s + j + k - 2).factorial : ℕ) : K) =
            (((s + j + k - 2).factorial : ℕ) : K) *
              ∏ t ∈ Finset.Icc 1 r₀, (((s + j + k - 2 + t : ℕ) : K)) := by
          have := factorial_mul_prod_Icc (s + j + k - 2) r₀
          rw [show s + j + k - 2 + r₀ = r₀ + s + j + k - 2 by omega] at this; exact_mod_cast this
        rw [hshift, hfacK, mul_comm (((s + j + k - 2).factorial : K)), mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]
      have hne1 : ((r₀ + s + j + k - 2).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((s + j + k - 2).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsd : (∏ u ∈ Sall \ I j k, ((s : K) + (((u : ℤ) - 2 : ℤ) : K))) *
          (∏ u ∈ I j k, ((s : K) + (((u : ℤ) - 2 : ℤ) : K))) =
          ∏ u ∈ Sall, ((s : K) + (((u : ℤ) - 2 : ℤ) : K)) := Finset.prod_sdiff hsub
      rw [hfac_prod] at hsd; rw [← hsd]; field_simp
    have hmul : c₁ ^ s * H.eval (s : K) = 0 := by
      rw [hHeval, Finset.mul_sum]
      have heq :
          ∑ j ∈ Finset.range (q + 1), c₁ ^ s * ∑ k ∈ Finset.range (d + 1),
              Q.coeff j * P.coeff k * c₁ ^ (j + k) * ((r₀ : K) - ((s : K) + ((j + k : ℕ) : K))) *
                ∏ u ∈ Sall \ I j k, ((s : K) + (((u : ℤ) - 2 : ℤ) : K)) =
            (∏ u ∈ Sall, ((s : K) + (((u : ℤ) - 2 : ℤ) : K))) *
              ∑ j ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (d + 1),
                Q.coeff j * P.coeff k * ((s + j + k - 2).factorial : K) *
                  ((r₀ : K) - ((s + j + k : ℕ) : K)) *
                  (((r₀ + s + j + k - 2).factorial : K)⁻¹ * c₁ ^ (s + j + k)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hrem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_add]; push_cast; ring
      rw [heq, hvan s hs, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero s hc₁)
  let x₀ : K := ((2 - (q + d + r₀ : ℤ) : ℤ) : K)
  have hx₀ : ∀ u : ℕ, x₀ + (((u : ℤ) - 2 : ℤ) : K) = (((u : ℤ) - (q + d + r₀ : ℤ) : ℤ) : K) :=
    fun u ↦ by simp only [x₀]; push_cast; ring
  have hkill : ∀ j ∈ Finset.range (q + 1), ∀ k ∈ Finset.range (d + 1), (j ≠ q ∨ k ≠ d) →
      ∏ u ∈ Sall \ I j k, (x₀ + (((u : ℤ) - 2 : ℤ) : K)) = 0 := fun j hj k hk hne ↦
    Finset.prod_eq_zero (i := q + d + r₀) (by
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_range, Sall, I] at hj hk ⊢; omega)
      (by rw [hx₀]; simp)
  have hval : H.eval x₀ ≠ 0 := by
    rw [hHeval, Finset.sum_eq_single q
      (fun j hj hjq ↦ Finset.sum_eq_zero fun k hk ↦ by rw [hkill j hj k hk (.inl hjq), mul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) h),
      Finset.sum_eq_single d
      (fun k hk hkd ↦ by
        rw [hkill q (Finset.mem_range.mpr (Nat.lt_succ_self q)) k hk (.inr hkd), mul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h),
      hQ.coeff_natDegree, hP.coeff_natDegree, one_mul, one_mul]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₁) ?_)
      (Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_)
    · rw [show (r₀ : K) - (x₀ + ((q + d : ℕ) : K)) = (((2 * r₀ - 2 : ℕ) : K)) by
        simp only [x₀]; rw [Nat.cast_sub (by omega : 2 ≤ 2 * r₀)]; push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    · rw [hx₀]; simp only [Finset.mem_sdiff, Finset.mem_Icc, Sall, I] at hu
      exact Int.cast_ne_zero.mpr (by omega)
  exact hval (by rw [hH_zero, Polynomial.eval_zero])

private lemma wittOne_double_action_contradiction {K V : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [AddCommGroup V] [Module K V] (e : ℕ → Module.End K V)
    (he : ∀ r ≥ 1, ∀ s ≥ 1, e r * e s - e s * e r = ((s : K) - (r : K)) • e (r + s))
    (hlf : ∀ v : V, FiniteDimensional K
      (Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) v)))
    {v : V} {μ : K} {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {U : Submodule K V} [FiniteDimensional K U] [Nontrivial U]
    (hmemU : ∀ s ≥ N₀, e s v ∈ U)
    (hTU : ∀ x ∈ U, (e 1 - μ • (1 : Module.End K V)) x ∈ U)
    (hTsurj : Function.Surjective ((e 1 - μ • (1 : Module.End K V)).restrict hTU))
    {vN₀ u₀ : U} (hvN₀ : vN₀.1 = e N₀ v)
    (hTu₀ : ∀ s (hs : N₀ ≤ s),
      (((e 1 - μ • (1 : Module.End K V)).restrict hTU) ^ (s - N₀)) u₀ =
        ((s - 2).factorial : K) • ⟨e s v, hmemU s hs⟩)
    (hcyc : Submodule.span K
      (Set.range fun k : ℕ ↦ (((e 1 - μ • (1 : Module.End K V)).restrict hTU) ^ k) u₀) = ⊤)
    {P : Polynomial K} (hPmon : P.Monic)
    (hPsum : ∀ m : ℕ, ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k * ((N₀ + m + k - 2).factorial : K)) • e (N₀ + m + k) v = 0)
    (hUspan : U = Submodule.span K (Set.range fun j : Fin P.natDegree ↦ e (N₀ + j.1) v)) :
    False := by
  classical
  let Top : Module.End K V := e 1 - μ • (1 : Module.End K V)
  let T : Module.End K U := Top.restrict hTU
  set d : ℕ := P.natDegree
  let Mtilde : Submodule K V := U ⊔ ⨆ p : Fin d × Fin d,
    Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) (e (N₀ + p.1.1) (e (N₀ + p.2.1) v)))
  have _ : ∀ p : Fin d × Fin d, FiniteDimensional K
      (Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) (e (N₀ + p.1.1) (e (N₀ + p.2.1) v)))) :=
    fun p ↦ hlf _
  have hTM : ∀ x ∈ Mtilde, Top x ∈ Mtilde := fun x hx ↦
    (show Mtilde.map Top ≤ Mtilde by
      rw [Submodule.map_sup, Submodule.map_iSup]
      refine sup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ Submodule.mem_sup_left (hTU y hy)) (iSup_le fun p ↦ ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.mem_sup_right <| Submodule.mem_iSup_of_mem p <|
        sub_mem (map_mem_span_range_pow (e 1) _ hy) (Submodule.smul_mem _ μ hy))
      (Submodule.mem_map_of_mem hx)
  let TM : Module.End K Mtilde := Top.restrict hTM
  have hes_mem : ∀ s ≥ N₀, ∀ u ∈ U, e s u ∈ Mtilde := fun s hs u hu ↦ by
    rw [hUspan] at hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      have hcomm := LinearMap.congr_fun (he s (by omega) (N₀ + i.1) (by omega)) v
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
      rw [eq_add_of_sub_eq' hcomm]
      refine add_mem ?_ (Submodule.mem_sup_left <| Submodule.smul_mem U _ <|
        hmemU (s + (N₀ + i.1)) (by omega))
      have hesU : e s v ∈ Submodule.span K (Set.range fun j : Fin d ↦ e (N₀ + j.1) v) :=
        hUspan ▸ hmemU s hs
      generalize e s v = y at hesU
      induction hesU using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨j, rfl⟩ := hy
        exact Submodule.mem_sup_right <| Submodule.mem_iSup_of_mem (i, j) <|
          Submodule.subset_span ⟨0, by simp⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx1 hx2 => rw [map_add]; exact add_mem hx1 hx2
      | smul _ _ _ hx1 => rw [map_smul]; exact Submodule.smul_mem _ _ hx1
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx1 hx2 => rw [map_add]; exact add_mem hx1 hx2
    | smul _ _ _ hx1 => rw [map_smul]; exact Submodule.smul_mem _ _ hx1
  let L (s : ℕ) (hs : N₀ ≤ s) : U →ₗ[K] Mtilde :=
    { toFun := fun u ↦ ⟨e s u.1, hes_mem s hs u.1 u.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (e s) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (e s) _ _) }
  have hLeq : ∀ {s₁ s₂} (h₁ : N₀ ≤ s₁) (h₂ : N₀ ≤ s₂), s₁ = s₂ → L s₁ h₁ = L s₂ h₂ :=
    fun _ _ h ↦ by subst h; rfl
  let D : Module.End K (U →ₗ[K] Mtilde) :=
    { toFun := fun f ↦ TM.comp f - f.comp T
      map_add' := fun _ _ ↦ by ext u; simp [sub_add_sub_comm]
      map_smul' := fun _ _ ↦ by ext u; simp [smul_sub] }
  have hDL : ∀ s (hs : N₀ ≤ s), D (L s hs) = ((s - 1 : ℕ) : K) • L (s + 1) (by omega) :=
    fun s hs ↦ by
      ext u; change Top (e s u.1) - e s (Top u.1) = ((s - 1 : ℕ) : K) • e (s + 1) u.1
      have hbr := LinearMap.congr_fun (he 1 le_rfl s (by omega)) u.1
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Nat.cast_one,
        add_comm 1 s] at hbr
      have hlhs : Top (e s u.1) - e s (Top u.1) = e 1 (e s u.1) - e s (e 1 u.1) := by
        simp only [Top, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
          map_smul]; abel
      rw [hlhs, hbr, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hDpowL : ∀ k : ℕ, ((N₀ - 2).factorial : K) • (D ^ k) (L N₀ le_rfl) =
      ((N₀ + k - 2).factorial : K) • L (N₀ + k) (by omega) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← map_smul, ih, map_smul, hDL (N₀ + k) (by omega),
        smul_smul]
      congr 1; norm_cast
      rw [show N₀ + (k + 1) - 2 = (N₀ + k - 2) + 1 by omega,
        show N₀ + k - 1 = (N₀ + k - 2) + 1 by omega, Nat.factorial_succ, mul_comm]
  let w₀ : U →ₗ[K] Mtilde :=
    ((N₀ - 2).factorial : K) • ∑ k ∈ Finset.range (d + 1), P.coeff k • (D ^ k) (L N₀ le_rfl)
  have hDpow_w₀ : ∀ m : ℕ, (((D ^ m) w₀) vN₀).1 = ∑ k ∈ Finset.range (d + 1),
      (P.coeff k * ((N₀ + m + k - 2).factorial : K) *
        ((N₀ : K) - ((N₀ + m + k : ℕ) : K))) • e (N₀ + (N₀ + m) + k) v := fun m ↦ by
    have hDm : (D ^ m) w₀ = ∑ k ∈ Finset.range (d + 1),
        (P.coeff k * ((N₀ + m + k - 2).factorial : K)) • L (N₀ + m + k) (by omega) := by
      simp only [w₀, map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_comm, ← mul_apply_eq_comp, ← pow_add, hDpowL (m + k), smul_smul,
        show N₀ + (m + k) - 2 = N₀ + m + k - 2 by omega,
        hLeq (s₁ := N₀ + (m + k)) (s₂ := N₀ + m + k) (by omega) (by omega) (by omega)]
    rw [hDm, LinearMap.sum_apply, Submodule.coe_sum]
    have hsplit : ∑ k ∈ Finset.range (d + 1),
          (P.coeff k * ((N₀ + m + k - 2).factorial : K)) • e (N₀ + m + k) (e N₀ v) =
        e N₀ (∑ k ∈ Finset.range (d + 1),
            (P.coeff k * ((N₀ + m + k - 2).factorial : K)) • e (N₀ + m + k) v) +
          ∑ k ∈ Finset.range (d + 1), (P.coeff k * ((N₀ + m + k - 2).factorial : K) *
            ((N₀ : K) - ((N₀ + m + k : ℕ) : K))) • e (N₀ + (N₀ + m) + k) v := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, mul_smul (P.coeff k * ((N₀ + m + k - 2).factorial : K)), ← smul_add]; congr 1
      have hbr := LinearMap.congr_fun (he (N₀ + m + k) (by omega) N₀ (by omega)) v
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hbr
      rw [show N₀ + m + k + N₀ = N₀ + (N₀ + m) + k by omega] at hbr
      exact eq_add_of_sub_eq' hbr
    change ∑ k ∈ Finset.range (d + 1),
        (P.coeff k * ((N₀ + m + k - 2).factorial : K)) • e (N₀ + m + k) vN₀.1 = _
    rw [hvN₀, hsplit, hPsum m, map_zero, zero_add]
  obtain ⟨c₁, φ, hc₁_ne, hφu₀, hφpow⟩ := wittOne_dual_eigenvector hTsurj hcyc
  have hφ_es : ∀ t (ht : N₀ ≤ t), φ ⟨e t v, hmemU t ht⟩ =
      ((t - 2).factorial : K)⁻¹ * c₁ ^ (t - N₀) * φ u₀ := fun t ht ↦ by
    have h1 := congr_arg φ (hTu₀ t ht); rw [hφpow, map_smul, smul_eq_mul] at h1
    have hne : ((t - 2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  obtain ⟨π, hπ⟩ := (Submodule.inclusion (le_sup_left : U ≤ Mtilde)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let φtilde : Module.Dual K Mtilde := φ.comp π
  have hφtilde_U : ∀ u : U, φtilde ⟨u.1, Submodule.mem_sup_left u.2⟩ = φ u := fun u ↦ by
    change φ ((π.comp (Submodule.inclusion (le_sup_left : U ≤ Mtilde))) u) = φ u
    rw [hπ, LinearMap.id_apply]
  have hDint : IsIntegral K D :=
    (Algebra.IsIntegral.of_finite K (Module.End K (U →ₗ[K] Mtilde))).isIntegral D
  let Q : Polynomial K := minpoly K D
  refine wittOne_poly_contradiction hPmon (minpoly.monic hDint) hc₁_ne hN₀ hN₀ fun s hs ↦ ?_
  have hQ0 := congr_arg (fun f : U →ₗ[K] Mtilde ↦ φtilde (f vN₀))
    (LinearMap.congr_fun (minpoly.aeval K D) ((D ^ (s - N₀)) w₀))
  rw [aeval_end_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.sum_apply,
    map_sum] at hQ0
  have hmul :
      (∑ j ∈ Finset.range (Q.natDegree + 1), ∑ k ∈ Finset.range (d + 1),
          Q.coeff j * P.coeff k * ((s + j + k - 2).factorial : K) *
            ((N₀ : K) - ((s + j + k : ℕ) : K)) *
            (((N₀ + s + j + k - 2).factorial : K)⁻¹ * c₁ ^ (s + j + k))) * φ u₀ = 0 := by
    rw [Finset.sum_mul, ← hQ0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_apply_eq_comp, ← pow_add,
      show j + (s - N₀) = s - N₀ + j by omega]
    let u_j : U := ∑ k ∈ Finset.range (d + 1),
      (P.coeff k * ((s + j + k - 2).factorial : K) * ((N₀ : K) - ((s + j + k : ℕ) : K))) •
        ⟨e (N₀ + s + j + k) v, hmemU (N₀ + s + j + k) (by omega)⟩
    have hu_eq : ((D ^ (s - N₀ + j)) w₀) vN₀ = ⟨u_j.1, Submodule.mem_sup_left u_j.2⟩ :=
      Subtype.ext <| by
        rw [hDpow_w₀ (s - N₀ + j), show N₀ + (s - N₀ + j) = s + j by omega]
        simp only [u_j, Submodule.coe_sum, SetLike.val_smul, add_assoc]
    rw [hu_eq, hφtilde_U]
    simp only [u_j, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hφ_es (N₀ + s + j + k) (by omega), show N₀ + s + j + k - N₀ = s + j + k by omega]; ring
  exact (mul_eq_zero.mp hmul).resolve_right hφu₀

/-- Univariate Witt tail vanishing: if `e : ℕ → Module.End K V` satisfies the positive Witt
commutation relations `[e r, e s] = (s - r) • e (r + s)` over an algebraically closed field of
characteristic zero, `e 1` acts locally finitely on `V`, and `v` is an eigenvector of `e 1`, then
`e s v = 0` for all sufficiently large `s`. -/
theorem exists_tail_eq_zero_of_isLocallyFinite_wittOne {K V : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [AddCommGroup V] [Module K V] (e : ℕ → Module.End K V)
    (he : ∀ r ≥ 1, ∀ s ≥ 1, e r * e s - e s * e r = ((s : K) - (r : K)) • e (r + s))
    (hlf : ∀ v : V, FiniteDimensional K
      (Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) v)))
    {v : V} {μ : K} (hv : e 1 v = μ • v) :
    ∃ N : ℕ, ∀ s ≥ N, e s v = 0 := by
  classical
  let Top : Module.End K V := e 1 - μ • (1 : Module.End K V)
  let W : Submodule K V := Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) (e 2 v))
  have _ : FiniteDimensional K W := hlf (e 2 v)
  have hTW : ∀ x ∈ W, Top x ∈ W := fun x hx ↦
    sub_mem (map_mem_span_range_pow (e 1) (e 2 v) hx) (Submodule.smul_mem W μ hx)
  have he_mem_W : ∀ s ≥ 2, e s v ∈ W := fun s hs ↦ by
    have hpow := wittOne_T_pow_apply e he hv le_rfl (s - 2)
    rw [show 2 + (s - 2) = s by omega, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      one_smul] at hpow
    have hmem : (Top ^ (s - 2)) (e 2 v) ∈ W := by
      have h0 : e 2 v ∈ W := Submodule.subset_span ⟨0, by simp⟩
      induction (s - 2) with
      | zero => simpa using h0
      | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hTW _ ih
    rw [hpow] at hmem
    have hsc := Submodule.smul_mem W ((s - 2).factorial : K)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      one_smul] at hsc
  let Uc (N : ℕ) : Submodule K V := Submodule.span K { x : V | ∃ s ≥ N, x = e s v }
  have hUcW : ∀ N ≥ 2, Uc N ≤ W := fun N hN ↦
    Submodule.span_le.mpr fun _ ⟨s, hs, h⟩ ↦ h ▸ he_mem_W s (by omega)
  obtain ⟨m₀, hm₀⟩ := Nat.sInf_mem
    (⟨_, ⟨0, rfl⟩⟩ : (Set.range fun m : ℕ ↦ Module.finrank K (Uc (m + 2))).Nonempty)
  dsimp only at hm₀
  let N₀ : ℕ := m₀ + 2; have hN₀ : 2 ≤ N₀ := by omega
  have hstab : ∀ N ≥ N₀, Uc N = Uc N₀ := fun N hN ↦ by
    have _ : FiniteDimensional K (Uc N₀) :=
      FiniteDimensional.of_injective (Submodule.inclusion (hUcW N₀ hN₀))
        (Submodule.inclusion_injective _)
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono fun _ ⟨s, hs, h⟩ ↦ ⟨s, le_trans hN hs, h⟩) ?_
    rw [show Uc N₀ = Uc (m₀ + 2) from rfl, hm₀]
    exact Nat.sInf_le ⟨N - 2, by dsimp only; rw [show N - 2 + 2 = N by omega]⟩
  let U : Submodule K V := Uc N₀
  have hmemU : ∀ s ≥ N₀, e s v ∈ U := fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩
  by_cases hUbot : U = ⊥
  · exact ⟨N₀, fun s hs ↦ by
      have hmem := hmemU s hs
      rwa [hUbot, Submodule.mem_bot] at hmem⟩
  exfalso
  have _ : FiniteDimensional K U :=
    FiniteDimensional.of_injective (Submodule.inclusion (hUcW N₀ hN₀))
      (Submodule.inclusion_injective _)
  obtain ⟨x₀, hx₀U, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
  have _ : Nontrivial U := ⟨⟨⟨x₀, hx₀U⟩, 0, fun h ↦ hx₀ (congr_arg Subtype.val h)⟩⟩
  have hTU : ∀ x ∈ U, Top x ∈ U := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨s, hs, rfl⟩ := hx; rw [wittOne_T_apply e he hv (by omega)]
      exact Submodule.smul_mem U _ (hmemU (s + 1) (by omega))
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  let T : Module.End K U := Top.restrict hTU
  have hTpow : ∀ (k : ℕ) (u : U), ((T ^ k) u).1 = (Top ^ k) u.1 := fun k u ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change Top ((T ^ k) u).1 = _
      rw [ih, pow_succ', mul_apply_eq_comp]
  have hTsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff]; rintro ⟨x, hx⟩ _
    have hle : Uc (N₀ + 1) ≤ (LinearMap.range T).map U.subtype :=
      Submodule.span_le.mpr fun _ ⟨s, hs, h⟩ ↦ by
        subst h
        let y : U := ((s - 2 : ℕ) : K)⁻¹ • ⟨e (s - 1) v, hmemU (s - 1) (by omega)⟩
        refine ⟨T y, ⟨y, rfl⟩, ?_⟩
        change Top (((s - 2 : ℕ) : K)⁻¹ • e (s - 1) v) = e s v
        have h1 : s - 1 - 1 = s - 2 := by omega
        have h2 : s - 1 + 1 = s := by omega
        rw [map_smul, wittOne_T_apply e he hv (by omega), h1, h2, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
    have hx' : x ∈ Uc (N₀ + 1) := by rw [hstab (N₀ + 1) (by omega)]; exact hx
    obtain ⟨u, hu, hux⟩ := hle hx'
    rwa [show (⟨x, hx⟩ : U) = u from Subtype.ext hux.symm]
  let vN₀ : U := ⟨e N₀ v, hmemU N₀ le_rfl⟩
  let u₀ : U := ((N₀ - 2).factorial : K) • vN₀
  have hTu₀ : ∀ s (hs : N₀ ≤ s), (T ^ (s - N₀)) u₀ =
      ((s - 2).factorial : K) • ⟨e s v, hmemU s hs⟩ := fun s hs ↦
    Subtype.ext <| by
      rw [hTpow, SetLike.val_smul, map_smul, wittOne_T_pow_apply e he hv hN₀ (s - N₀),
        show N₀ + (s - N₀) = s by omega, SetLike.val_smul]
  have hcyc : Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) u₀) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hle : U ≤ (Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) u₀)).map U.subtype :=
      Submodule.span_le.mpr fun _ ⟨s, hs, h⟩ ↦ by
        subst h
        refine ⟨((s - 2).factorial : K)⁻¹ • (T ^ (s - N₀)) u₀,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s - N₀, rfl⟩), ?_⟩
        rw [hTu₀ s hs, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
          one_smul]; rfl
    obtain ⟨u, hu, hux⟩ := hle hx
    rwa [show (⟨x, hx⟩ : U) = u from Subtype.ext hux.symm]
  have hTint : IsIntegral K T := (Algebra.IsIntegral.of_finite K (Module.End K U)).isIntegral T
  let P : Polynomial K := minpoly K T; have hPmon : P.Monic := minpoly.monic hTint
  set d : ℕ := P.natDegree
  have hPsum : ∀ m : ℕ, ∑ k ∈ Finset.range (d + 1),
      (P.coeff k * ((N₀ + m + k - 2).factorial : K)) • e (N₀ + m + k) v = 0 := fun m ↦ by
    have h0 := congr_arg Subtype.val (LinearMap.congr_fun (minpoly.aeval K T) ((T ^ m) u₀))
    rw [aeval_end_apply, Submodule.coe_sum, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_apply_eq_comp, ← pow_add, show k + m = N₀ + m + k - N₀ by omega,
      hTu₀ (N₀ + m + k) (by omega), smul_smul]; rfl
  have hUspan : U = Submodule.span K (Set.range fun j : Fin d ↦ e (N₀ + j.1) v) := by
    have hSd := wittOne_cyclic_span_natDegree hcyc hPmon (minpoly.aeval K T)
      (minpoly.natDegree_pos hTint)
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨j, h⟩ ↦
      h ▸ hmemU (N₀ + j.1) (by omega))
    have hle : (Submodule.span K (Set.range fun j : Fin d ↦ (T ^ j.1) u₀)).map U.subtype ≤
        Submodule.span K (Set.range fun j : Fin d ↦ e (N₀ + j.1) v) := by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj := hTu₀ (N₀ + j.1) (by omega); rw [show N₀ + j.1 - N₀ = j.1 by omega] at hj
      change ((T ^ j.1) u₀).1 ∈ _; rw [hj, SetLike.val_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact hle ⟨⟨x, hx⟩, hSd ▸ trivial, rfl⟩
  exact wittOne_double_action_contradiction e he hlf hN₀ hmemU hTU hTsurj (vN₀ := vN₀) rfl hTu₀
    hcyc hPmon hPsum hUspan

end WittOneTailVanishing

/-! ## Section 6.3: Common eigenvector with univariate tail vanishing -/

section MonomialTailVanishing

private lemma derivationMonomial_lie_single_add {K : Type*} [CommRing K] {n : ℕ}
    {p q : Fin n} {α : Fin n →₀ ℕ} (hαp : α p = 0) (r m : ℕ) :
    ⁅derivationMonomial K (Finsupp.single p (r + 1)) p,
        derivationMonomial K (α + Finsupp.single p (m + 1)) q⁆ =
      (((m + 1 : ℕ) : K) - (if p = q then ((r + 1 : ℕ) : K) else 0)) •
        derivationMonomial K (α + Finsupp.single p (r + m + 1)) q := by
  classical
  rw [derivationMonomial_lie]
  have hexp1 : Finsupp.single p (r + 1) +
      ((α + Finsupp.single p (m + 1)) - Finsupp.single p 1) =
        α + Finsupp.single p (r + m + 1) := by
    ext i; rcases eq_or_ne i p with rfl | hi
    · simp [hαp]; omega
    · simp [Finsupp.single_eq_of_ne hi]
  rw [show (α + Finsupp.single p (m + 1)) p = m + 1 by simp [hαp], hexp1]
  by_cases hpq : p = q
  · subst hpq
    have hexp2 : (α + Finsupp.single p (m + 1)) +
        (Finsupp.single p (r + 1) - Finsupp.single p 1) = α + Finsupp.single p (r + m + 1) := by
      ext i; rcases eq_or_ne i p with rfl | hi
      · simp [hαp]; omega
      · simp [Finsupp.single_eq_of_ne hi]
    rw [Finsupp.single_eq_same, hexp2, ite_eq_left rfl, ← sub_smul]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hpq), Nat.cast_zero, zero_smul, sub_zero,
      ite_eq_right hpq, sub_zero]

private lemma exists_top_nonzero_relation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D : ℕ} (v : ℕ → V) {b : Fin D → K} (hsum : ∑ l : Fin D, b l • v l.1 = 0)
    (hne : ∃ i : Fin D, b i ≠ 0) :
    ∃ m < D, ∃ a : Fin (m + 1) → K,
      a ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧ ∑ l : Fin (m + 1), a l • v l.1 = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  let S : Finset (Fin D) := Finset.univ.filter (fun l ↦ b l ≠ 0)
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let lmax : Fin D := S.max' hS
  have hlmax_ne : b lmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hb_gt : ∀ l : Fin D, lmax < l → b l = 0 := fun l hl ↦ by
    by_contra h
    exact not_le_of_gt hl (Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  refine ⟨lmax.1, lmax.2, fun l ↦ b ⟨l.1, by omega⟩, hlmax_ne, ?_⟩
  rw [← hsum]; symm
  refine Finset.sum_bij_ne_zero (fun l _ hl ↦ ⟨l.1, Nat.lt_succ_of_le (by
      by_contra hgt; exact hl (by rw [hb_gt l (lt_of_not_ge hgt), zero_smul]))⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun l _ hl ↦ ⟨⟨l.1, by omega⟩, Finset.mem_univ _, hl, rfl⟩)
    (fun _ _ _ ↦ rfl)

private lemma cl1_poly_ne_zero {K : Type*} [Field K] [CharZero K]
    {kp j m : ℕ} (hkp : 0 < kp) (hj : kp + 1 ≤ j) (hm : 0 < m)
    {a : K} (ha : a ≠ 0) (eq_pq : Bool) :
    let δ : ℕ := if eq_pq then kp + 1 else 0
    let f₁ : Polynomial K :=
      Polynomial.C a *
        (Polynomial.X * Polynomial.C (kp : K) + Polynomial.C ((j + 1 : ℕ) : K) -
          if eq_pq then Polynomial.X * Polynomial.C (kp : K) + 1 else 0) *
        ∏ i ∈ Finset.range m,
          ((Polynomial.C (2 : K) * Polynomial.X + Polynomial.C (i : K)) *
            Polynomial.C (kp : K) + Polynomial.C ((j + 1 : ℕ) : K) - Polynomial.C (δ : K))
    let f₂ : Polynomial K :=
      Polynomial.C a *
        ((Polynomial.X + Polynomial.C (m : K)) * Polynomial.C (kp : K) +
          Polynomial.C ((j + 1 : ℕ) : K) -
          if eq_pq then Polynomial.X * Polynomial.C (kp : K) + 1 else 0) *
        ∏ i ∈ Finset.range m,
          ((Polynomial.X + Polynomial.C (i : K)) * Polynomial.C (kp : K) +
            Polynomial.C ((j + 1 : ℕ) : K) - Polynomial.C (δ : K))
    f₂ - f₁ ≠ 0 := by
  intro δ f₁ f₂ hzero
  have hkp_ne : (kp : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let y₀ : K := ((δ : K) - ((j + 1 : ℕ) : K)) / ((2 : K) * (kp : K))
  have hy₀ : (2 : K) * y₀ * (kp : K) = (δ : K) - ((j + 1 : ℕ) : K) := by
    simp only [y₀]; field_simp
  have hf₁ : f₁.eval y₀ = 0 := by
    simp only [f₁, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_)
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Nat.cast_zero, add_zero]
    rw [hy₀]; ring
  have hδ_lt : δ < j + 1 := by
    cases eq_pq <;> simp only [δ, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hf₂ : f₂.eval y₀ ≠ 0 := by
    simp only [f₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_ne_zero (mul_ne_zero ha ?_) (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_)
    · cases eq_pq
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        intro h0; have h2 := congr_arg ((2 : K) * ·) h0
        have hval : (2 : K) * ((y₀ + (m : K)) * (kp : K) + ((j + 1 : ℕ) : K)) =
            (((j + 1 + 2 * m * kp : ℕ) : K)) := by
          have : (2 : K) * ((y₀ + (m : K)) * (kp : K) + ((j + 1 : ℕ) : K)) =
              (2 : K) * y₀ * (kp : K) + (2 : K) * (m : K) * (kp : K) +
                (2 : K) * ((j + 1 : ℕ) : K) := by ring
          rw [this, hy₀, show (δ : K) = 0 by simp [δ]]; push_cast; ring
        rw [hval, mul_zero] at h2; exact Nat.cast_ne_zero.mpr (by omega) h2
      · simp only [↓reduceIte, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        rw [show (y₀ + (m : K)) * (kp : K) + ((j + 1 : ℕ) : K) - (y₀ * (kp : K) + 1) =
            ((m * kp + j : ℕ) : K) by push_cast; ring]
        exact Nat.cast_ne_zero.mpr (by omega)
    · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] at h0
      have h2 := congr_arg ((2 : K) * ·) h0
      have hrhs : (((j + 1 - δ + 2 * i * kp : ℕ) : K)) =
          ((j + 1 : ℕ) : K) - (δ : K) + (2 : K) * (i : K) * (kp : K) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : δ ≤ j + 1)]; push_cast; ring
      have hval : (2 : K) * ((y₀ + (i : K)) * (kp : K) + ((j + 1 : ℕ) : K) - (δ : K)) =
          (((j + 1 - δ + 2 * i * kp : ℕ) : K)) := by
        have : (2 : K) * ((y₀ + (i : K)) * (kp : K) + ((j + 1 : ℕ) : K) - (δ : K)) =
            (2 : K) * y₀ * (kp : K) + (2 : K) * (i : K) * (kp : K) +
              (2 : K) * ((j + 1 : ℕ) : K) - (2 : K) * (δ : K) := by ring
        rw [this, hy₀, hrhs]; ring
      rw [hval, mul_zero] at h2; exact Nat.cast_ne_zero.mpr (by omega) h2
  have hval := congr_arg (Polynomial.eval y₀) hzero
  rw [Polynomial.eval_sub, Polynomial.eval_zero, hf₁, sub_zero] at hval
  exact hf₂ hval

private lemma cl1_minimal_relation_contradiction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {p q : Fin n} {kp j N : ℕ} (hkp : 0 < kp) (hj : kp + 1 ≤ j)
    {v : V} (hmult : ∀ s : ℕ, N < s * kp →
      ⁅derivationMonomial K (Finsupp.single p (s * kp + 1)) p, v⁆ = 0)
    {α : Fin n →₀ ℕ} (hαp : α p = 0)
    {Tp : Module.End K V} {m s₀ : ℕ} (hm : 0 < m) {a : Fin (m + 1) → K}
    (ha_top : a ⟨m, Nat.lt_succ_self m⟩ ≠ 0)
    (ha0 : a ⟨0, Nat.zero_lt_succ m⟩ ≠ 0)
    (hm_min : ∀ k < m, ¬ ∃ (t₀ : ℕ) (b : Fin (k + 1) → K),
      b ⟨k, Nat.lt_succ_self k⟩ ≠ 0 ∧ ∑ l : Fin (k + 1),
        b l • (Tp ^ l.1) ⁅derivationMonomial K (α + Finsupp.single p (t₀ * kp + j + 1)) q, v⁆ = 0)
    (hTp_pow : ∀ s l : ℕ,
      (Tp ^ l) ⁅derivationMonomial K (α + Finsupp.single p (s * kp + j + 1)) q, v⁆ =
        (∏ i ∈ Finset.range l,
          ((((s + i) * kp + j + 1 : ℕ) : K) - ((if p = q then kp + 1 else 0 : ℕ) : K))) •
          ⁅derivationMonomial K (α + Finsupp.single p ((s + l) * kp + j + 1)) q, v⁆)
    (hprod_ne : ∀ s l : ℕ, ∏ i ∈ Finset.range l,
      ((((s + i) * kp + j + 1 : ℕ) : K) - ((if p = q then kp + 1 else 0 : ℕ) : K)) ≠ 0)
    (hrel_all : ∀ s ≥ s₀, ∑ l : Fin (m + 1),
      (a l * ∏ i ∈ Finset.range l.1,
        ((((s + i) * kp + j + 1 : ℕ) : K) - ((if p = q then kp + 1 else 0 : ℕ) : K))) •
        ⁅derivationMonomial K (α + Finsupp.single p ((s + l.1) * kp + j + 1)) q, v⁆ = 0) :
    False := by
  classical
  let dvec (s : ℕ) := derivationMonomial K (α + Finsupp.single p (s * kp + j + 1)) q
  let w (s : ℕ) : V := ⁅dvec s, v⁆
  let δ : ℕ := if p = q then kp + 1 else 0
  let γ (s : ℕ) : K := ((s * kp + j + 1 : ℕ) : K) - (δ : K)
  let F : Polynomial K :=
    let eq_pq : Bool := decide (p = q)
    Polynomial.C (a ⟨m, Nat.lt_succ_self m⟩) *
      ((Polynomial.X + Polynomial.C (m : K)) * Polynomial.C (kp : K) +
        Polynomial.C ((j + 1 : ℕ) : K) -
        if eq_pq then Polynomial.X * Polynomial.C (kp : K) + 1 else 0) *
      (∏ i ∈ Finset.range m,
        ((Polynomial.X + Polynomial.C (i : K)) * Polynomial.C (kp : K) +
          Polynomial.C ((j + 1 : ℕ) : K) - Polynomial.C (δ : K))) -
    Polynomial.C (a ⟨m, Nat.lt_succ_self m⟩) *
      (Polynomial.X * Polynomial.C (kp : K) + Polynomial.C ((j + 1 : ℕ) : K) -
        if eq_pq then Polynomial.X * Polynomial.C (kp : K) + 1 else 0) *
      (∏ i ∈ Finset.range m,
        ((Polynomial.C (2 : K) * Polynomial.X + Polynomial.C (i : K)) *
          Polynomial.C (kp : K) + Polynomial.C ((j + 1 : ℕ) : K) - Polynomial.C (δ : K)))
  have hF_ne : F ≠ 0 := by
    have hδ_eq : (if decide (p = q) then kp + 1 else 0) = δ := by
      by_cases h : p = q <;> simp [δ, h]
    simpa only [F, hδ_eq] using
      cl1_poly_ne_zero (K := K) hkp hj hm ha_top (decide (p = q))
  have hex_s : ∃ s : ℕ, s₀ ≤ s ∧ N < s * kp ∧ F.eval (s : K) ≠ 0 := by
    by_contra hall; push Not at hall
    refine hF_ne (Polynomial.eq_zero_of_infinite_isRoot F ?_)
    let sb := max s₀ (N + 1)
    refine (Set.infinite_range_of_injective fun t₁ t₂ (h : ((sb + t₁ : ℕ) : K) = _) ↦ by
      have := Nat.cast_injective h; omega).mono ?_
    rintro _ ⟨t, rfl⟩
    exact hall (sb + t) (by omega)
      (lt_of_lt_of_le (by omega : N < sb + t) (Nat.le_mul_of_pos_right _ hkp))
  obtain ⟨s, hs₀, hsN, hFs⟩ := hex_s
  let b (l : Fin (m + 1)) : K := a l * ∏ i ∈ Finset.range l.1, γ (2 * s + i)
  let c (l : Fin (m + 1)) : K :=
    a l * ((((s + l.1) * kp + j + 1 : ℕ) : K) -
      (if p = q then ((s * kp + 1 : ℕ) : K) else 0)) * ∏ i ∈ Finset.range l.1, γ (s + i)
  have hE1 : ∑ l : Fin m, b l.castSucc • w (2 * s + l.1) +
      b (Fin.last m) • w (2 * s + m) = 0 := by
    have h := hrel_all (2 * s) (by omega); rw [Fin.sum_univ_castSucc] at h; exact h
  have hE2 : ∑ l : Fin m, c l.castSucc • w (2 * s + l.1) +
      c (Fin.last m) • w (2 * s + m) = 0 := by
    let ys := derivationMonomial K (Finsupp.single p (s * kp + 1)) p
    have hact := congr_arg (fun u : V ↦ ⁅ys, u⁆) (hrel_all s hs₀)
    rw [lie_zero, lie_sum] at hact
    have hsum : ∑ l : Fin (m + 1), c l • w (2 * s + l.1) = 0 := by
      rw [← hact]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [lie_smul, leibniz_lie, hmult s hsN, lie_zero, add_zero]
      have hbr := derivationMonomial_lie_single_add (K := K) (q := q) hαp (s * kp)
        ((s + l.1) * kp + j)
      rw [show s * kp + ((s + l.1) * kp + j) + 1 = (2 * s + l.1) * kp + j + 1 by ring] at hbr
      change c l • w (2 * s + l.1) = _
      simp only [c, w, dvec, ys]; rw [hbr, smul_lie, smul_smul]; congr 1; ring
    rw [Fin.sum_univ_castSucc] at hsum; exact hsum
  let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let dcoeff (l : Fin m) : K := c top * b l.castSucc - b top * c l.castSucc
  have helim : ∑ l : Fin m, dcoeff l • w (2 * s + l.1) = 0 := by
    have hcomb := congr_arg₂ (· - ·) (congr_arg (c top • ·) hE1) (congr_arg (b top • ·) hE2)
    simp only [smul_zero, sub_self, smul_add, Finset.smul_sum] at hcomb
    rw [add_sub_add_comm, show Fin.last m = top from rfl, smul_smul, smul_smul,
      mul_comm (c top), sub_self, add_zero, ← Finset.sum_sub_distrib] at hcomb
    rw [← hcomb]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [dcoeff, smul_smul, sub_smul]
  have hd0_ne : dcoeff ⟨0, hm⟩ ≠ 0 := by
    have hcast0 : (⟨0, hm⟩ : Fin m).castSucc = ⟨0, Nat.zero_lt_succ m⟩ := rfl
    have heval : dcoeff ⟨0, hm⟩ = a ⟨0, Nat.zero_lt_succ m⟩ * F.eval (s : K) := by
      simp only [dcoeff, hcast0, b, c, top, F, Finset.range_zero, Finset.prod_empty, mul_one,
        add_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_prod]
      have hite : Polynomial.eval (s : K)
          (if decide (p = q) = true then Polynomial.X * Polynomial.C (kp : K) + 1 else 0) =
          if p = q then ((s * kp + 1 : ℕ) : K) else 0 := by by_cases h : p = q <;> simp [h]
      have hprod1 : ∏ i ∈ Finset.range m, (((2 : K) * (s : K) + (i : K)) * (kp : K) +
          ((j + 1 : ℕ) : K) - (δ : K)) = ∏ i ∈ Finset.range m, γ (2 * s + i) :=
        Finset.prod_congr rfl fun i _ ↦ by simp only [γ]; push_cast; ring
      have hprod2 : ∏ i ∈ Finset.range m, (((s : K) + (i : K)) * (kp : K) +
          ((j + 1 : ℕ) : K) - (δ : K)) = ∏ i ∈ Finset.range m, γ (s + i) :=
        Finset.prod_congr rfl fun i _ ↦ by simp only [γ]; push_cast; ring
      rw [hite, hprod1, hprod2]; push_cast; ring
    rw [heval]; exact mul_ne_zero ha0 hFs
  let a' (l : Fin m) : K := dcoeff l * (∏ i ∈ Finset.range l.1, γ (2 * s + i))⁻¹
  have ha'_sum : ∑ l : Fin m, a' l • (Tp ^ l.1) (w (2 * s)) = 0 := by
    rw [← helim]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [hTp_pow (2 * s) l.1, smul_smul, mul_assoc,
        inv_mul_cancel₀ (hprod_ne (2 * s) l.1), mul_one]
  obtain ⟨k, hkm, a'', ha'', hrel''⟩ := exists_top_nonzero_relation (fun l ↦ (Tp ^ l) (w (2 * s)))
    ha'_sum ⟨⟨0, hm⟩, by
      simpa only [a', Finset.range_zero, Finset.prod_empty, inv_one, mul_one] using hd0_ne⟩
  exact hm_min k hkm ⟨2 * s, a'', ha'', hrel''⟩

private lemma cl1_fixed_residue {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {p q : Fin n} {kp j N : ℕ} (hkp : 0 < kp) (hj : kp + 1 ≤ j)
    (hlf : IsLocallyFiniteElem K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
      (derivationMonomial K (Finsupp.single p (kp + 1)) p))
    {v : V} {μ : K}
    (heig : ⁅derivationMonomial K (Finsupp.single p (kp + 1)) p, v⁆ = μ • v)
    (hmult : ∀ s : ℕ, N < s * kp →
      ⁅derivationMonomial K (Finsupp.single p (s * kp + 1)) p, v⁆ = 0)
    {α : Fin n →₀ ℕ} (hαp : α p = 0) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ⁅derivationMonomial K (α + Finsupp.single p (s * kp + j + 1)) q, v⁆ = 0 := by
  classical
  let xp := derivationMonomial K (Finsupp.single p (kp + 1)) p
  let Tp : Module.End K V := LieModule.toEnd K _ V xp - μ • (1 : Module.End K V)
  let dvec (s : ℕ) := derivationMonomial K (α + Finsupp.single p (s * kp + j + 1)) q
  let w (s : ℕ) : V := ⁅dvec s, v⁆
  let δ : ℕ := if p = q then kp + 1 else 0
  let γ (s : ℕ) : K := ((s * kp + j + 1 : ℕ) : K) - (δ : K)
  have hγ_ne : ∀ s : ℕ, γ s ≠ 0 := fun s ↦ by
    have hgt : δ < s * kp + j + 1 := by
      by_cases h : p = q <;> simp only [δ, h, ↓reduceIte] <;> omega
    rw [show γ s = (((s * kp + j + 1 - δ : ℕ) : K)) by
      simp only [γ, Nat.cast_sub (le_of_lt hgt)]]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hTp_w : ∀ s : ℕ, Tp (w s) = γ s • w (s + 1) := fun s ↦ by
    simp only [Tp, w, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    rw [leibniz_lie, heig, lie_smul, add_sub_cancel_right]
    have hbr := derivationMonomial_lie_single_add (K := K) (q := q) hαp kp (s * kp + j)
    rw [show kp + (s * kp + j) + 1 = (s + 1) * kp + j + 1 by ring,
      show (if p = q then ((kp + 1 : ℕ) : K) else 0) = (δ : K) by
        by_cases h : p = q <;> simp [δ, h]] at hbr
    change ⁅⁅xp, dvec s⁆, v⁆ = _; rw [hbr, smul_lie]
  have hTp_pow : ∀ s l : ℕ, (Tp ^ l) (w s) = (∏ i ∈ Finset.range l, γ (s + i)) • w (s + l) :=
    fun s l ↦ by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hTp_w (s + l), smul_smul,
          Finset.prod_range_succ, show s + l + 1 = s + (l + 1) by omega]
  have hprod_ne : ∀ s l : ℕ, ∏ i ∈ Finset.range l, γ (s + i) ≠ 0 :=
    fun s l ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hγ_ne (s + i)
  let Pdep (m : ℕ) : Prop :=
    ∃ (s₀ : ℕ) (a : Fin (m + 1) → K),
      a ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧ ∑ l : Fin (m + 1), a l • (Tp ^ l.1) (w s₀) = 0
  have hex_dep : ∃ m : ℕ, Pdep m := by
    let W := Submodule.span K (Set.range fun r : ℕ ↦ ((LieModule.toEnd K _ V xp) ^ r) (w 0))
    have _ : FiniteDimensional K W := (isLocallyFiniteElem_iff K _ V xp).mp hlf (w 0)
    have hmemW : ∀ l : ℕ, (Tp ^ l) (w 0) ∈ W := fun l ↦ by
      induction l with
      | zero => exact Submodule.subset_span ⟨0, by simp⟩
      | succ l ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact sub_mem (map_mem_span_range_pow _ (w 0) ih) (Submodule.smul_mem W μ ih)
    let D := Module.finrank K W
    have hnot_li :
        ¬ LinearIndependent K (fun l : Fin (D + 1) ↦ (⟨(Tp ^ l.1) (w 0), hmemW l.1⟩ : W)) :=
      fun hli ↦ by
        have hle := hli.fintype_card_le_finrank; simp only [Fintype.card_fin] at hle; omega
    rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
    obtain ⟨b, hb_sum, i₀, hi₀⟩ := hnot_li
    have hsumV : ∑ l : Fin (D + 1), b l • (Tp ^ l.1) (w 0) = 0 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congr_arg Subtype.val hb_sum
    obtain ⟨m, _, a, ha, hrel⟩ :=
      exists_top_nonzero_relation (fun l ↦ (Tp ^ l) (w 0)) hsumV ⟨i₀, hi₀⟩
    exact ⟨m, 0, a, ha, hrel⟩
  rcases hm_eq : Nat.find hex_dep with _ | m'
  · have hspec : Pdep 0 := hm_eq ▸ Nat.find_spec hex_dep
    obtain ⟨s₀, a, ha, hrel₀⟩ := hspec
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have h0 : a 0 • w s₀ = 0 := by
      rw [Fin.sum_univ_one] at hrel₀
      simpa only [Fin.val_zero, pow_zero, one_apply_eq_self] using hrel₀
    have hw₀ : w s₀ = 0 := (smul_eq_zero.mp h0).resolve_left ha
    have hpow := hTp_pow s₀ (s - s₀)
    rw [hw₀, map_zero, show s₀ + (s - s₀) = s by omega] at hpow
    exact (smul_eq_zero.mp hpow.symm).resolve_left (hprod_ne s₀ (s - s₀))
  exfalso
  set m := m' + 1
  have hm_min : ∀ k < m, ¬ Pdep k := fun k hlt ↦ Nat.find_min hex_dep (hm_eq ▸ hlt)
  have hspec : Pdep m := hm_eq ▸ Nat.find_spec hex_dep
  obtain ⟨s₀, a, ha_top, hrel₀⟩ := hspec
  have ha0 : a ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := fun h0 ↦ by
    have hrel' : ∑ l : Fin m, a l.succ • (Tp ^ l.1) (w (s₀ + 1)) = 0 := by
      rw [Fin.sum_univ_succ, show (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ from rfl,
        h0, zero_smul, zero_add] at hrel₀
      have hfac : γ s₀ • ∑ l : Fin m, a l.succ • (Tp ^ l.1) (w (s₀ + 1)) = 0 := by
        rw [Finset.smul_sum, ← hrel₀]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Fin.val_succ, pow_succ, mul_apply_eq_comp, hTp_w s₀, map_smul, smul_comm]
      exact (smul_eq_zero.mp hfac).resolve_left (hγ_ne s₀)
    exact hm_min m' (Nat.lt_succ_self m') ⟨s₀ + 1, fun l ↦ a l.succ, ha_top, hrel'⟩
  have hrel_all : ∀ s ≥ s₀,
      ∑ l : Fin (m + 1), (a l * ∏ i ∈ Finset.range l.1, γ (s + i)) • w (s + l.1) = 0 :=
    fun s hs ↦ by
      have hact := congr_arg (Tp ^ (s - s₀)) hrel₀; rw [map_zero, map_sum] at hact
      have hfac : (∏ i ∈ Finset.range (s - s₀), γ (s₀ + i)) •
          ∑ l : Fin (m + 1), (a l * ∏ i ∈ Finset.range l.1, γ (s + i)) • w (s + l.1) = 0 := by
        rw [Finset.smul_sum, ← hact]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_smul, ← mul_apply_eq_comp, ← pow_add, add_comm (s - s₀) l.1, pow_add,
          mul_apply_eq_comp, hTp_pow s₀ (s - s₀), show s₀ + (s - s₀) = s by omega,
          map_smul, hTp_pow s l.1, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      exact (smul_eq_zero.mp hfac).resolve_left (hprod_ne s₀ (s - s₀))
  exact cl1_minimal_relation_contradiction hkp hj hmult hαp (Nat.succ_pos m') ha_top ha0 hm_min
    hTp_pow hprod_ne hrel_all

/-- Shifted monomial tail vanishing from vanishing along multiples of `kp`: if `t_p^{kp + 1} ∂_p`
(`0 < kp`) acts locally finitely on `V`, `v` is an eigenvector of `t_p^{kp + 1} ∂_p`, and
`t_p^{s * kp + 1} ∂_p` annihilates `v` for all `s * kp > N`, then for every `q : Fin n` and every
`α : Fin n →₀ ℕ`, `t^α t_p^{m + 1} ∂_q` annihilates `v` for all sufficiently large `m`. -/
theorem exists_tail_monomial_eq_zero_of_multiples {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {p : Fin n} {kp : ℕ} (hkp : 0 < kp)
    (hlf : IsLocallyFiniteElem K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
      (derivationMonomial K (Finsupp.single p (kp + 1)) p))
    {v : V} {μ : K} {N : ℕ}
    (heig : ⁅derivationMonomial K (Finsupp.single p (kp + 1)) p, v⁆ = μ • v)
    (hmult : ∀ s : ℕ, N < s * kp →
      ⁅derivationMonomial K (Finsupp.single p (s * kp + 1)) p, v⁆ = 0)
    (q : Fin n) (α : Fin n →₀ ℕ) :
    ∃ M : ℕ, ∀ m > M,
      ⁅derivationMonomial K (α + Finsupp.single p (m + 1)) q, v⁆ = 0 := by
  classical
  let α' : Fin n →₀ ℕ := α.erase p
  have hres : ∀ j ∈ Finset.Icc (kp + 1) (2 * kp), ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ⁅derivationMonomial K (α' + Finsupp.single p (s * kp + j + 1)) q, v⁆ = 0 :=
    fun j hj ↦ cl1_fixed_residue hkp (Finset.mem_Icc.mp hj).1 hlf heig hmult Finsupp.erase_same
  choose s_of hs_of using hres
  let Smax : ℕ := (Finset.Icc (kp + 1) (2 * kp)).sup fun j ↦
    if hj : j ∈ Finset.Icc (kp + 1) (2 * kp) then s_of j hj else 0
  refine ⟨(Smax + 2) * kp, fun m hm ↦ ?_⟩
  let qd : ℕ := (m + α p - (kp + 1)) / kp
  let j : ℕ := kp + 1 + (m + α p - (kp + 1)) % kp
  have hj_mem : j ∈ Finset.Icc (kp + 1) (2 * kp) :=
    Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (m + α p - (kp + 1)) hkp; omega⟩
  have hdecomp : qd * kp + j = m + α p := by
    have hdiv := Nat.div_add_mod (m + α p - (kp + 1)) kp
    have : 2 * kp ≤ (Smax + 2) * kp := Nat.mul_le_mul_right kp (by omega)
    dsimp only [qd, j]; rw [mul_comm _ kp]; omega
  have hq_ge : s_of j hj_mem ≤ qd := by
    have hle_sup : s_of j hj_mem ≤ Smax := by
      simpa only [dite_eq_left hj_mem] using Finset.le_sup (f := fun j ↦
        if hj : j ∈ Finset.Icc (kp + 1) (2 * kp) then s_of j hj else 0) hj_mem
    have hmul_gt : Smax * kp < qd * kp := by
      have : (Smax + 2) * kp = Smax * kp + 2 * kp := by ring
      have := (Finset.mem_Icc.mp hj_mem).2; omega
    exact le_trans hle_sup (le_of_lt (lt_of_mul_lt_mul_right hmul_gt (Nat.zero_le kp)))
  have hexp : α + Finsupp.single p (m + 1) = α' + Finsupp.single p (qd * kp + j + 1) := by
    ext i; rcases eq_or_ne i p with rfl | hi
    · simp [α', hdecomp]; omega
    · simp [α', Finsupp.erase_ne hi, Finsupp.single_eq_of_ne hi]
  rw [hexp]; exact hs_of j hj_mem qd hq_ge

/-- Over an algebraically closed field `K` of characteristic zero, if `V` is a nontrivial module
over the polynomial Witt Lie algebra `W_n(K)` on which `t_i^{k_i + 1} ∂_i` (`0 < k_i`) acts
locally finitely for every `i : Fin n`, then there exist a nonzero vector `v : V`, eigenvalues
`μ : Fin n → K`, and a positive integer `N` such that `t_i^{k_i + 1} ∂_i · v = μ i • v` and
`t_i^{r + 1} ∂_i · v = 0` for all `r ≥ N` and all `i : Fin n`. -/
theorem exists_common_eigenvector_tail_zero {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (hlf : ∀ i, IsLocallyFiniteElem K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
      (derivationMonomial K (Finsupp.single i (k i + 1)) i)) :
    ∃ (v : V) (μ : Fin n → K) (N : ℕ),
      v ≠ 0 ∧ 0 < N ∧
        (∀ i : Fin n, ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i, v⁆ = μ i • v) ∧
        (∀ i : Fin n, ∀ r ≥ N, ⁅derivationMonomial K (Finsupp.single i (r + 1)) i, v⁆ = 0) := by
  classical
  let f : Fin n → Module.End K V :=
    fun i ↦ LieModule.toEnd K _ V (derivationMonomial K (Finsupp.single i (k i + 1)) i)
  have hcomm : ∀ i j, f i * f j = f j * f i := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have hbr : ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i,
          derivationMonomial K (Finsupp.single j (k j + 1)) j⁆ = 0 := by
        rw [derivationMonomial_lie, Finsupp.single_eq_of_ne hij,
          Finsupp.single_eq_of_ne hij.symm]; simp
      ext x
      simp only [f, mul_apply_eq_comp, LieModule.toEnd_apply_apply]
      exact sub_eq_zero.mp (by rw [← lie_lie, hbr, zero_lie])
  obtain ⟨v, hv0, μ, hμ⟩ := exists_common_eigenvector_of_commute_locallyFinite f hcomm
    fun i u ↦ (isLocallyFiniteElem_iff K _ V _).mp (hlf i) u
  have htail_i : ∀ i : Fin n,
      ∃ M : ℕ, ∀ m > M, ⁅derivationMonomial K (Finsupp.single i (m + 1)) i, v⁆ = 0 := fun i ↦ by
    have hki_ne : (k i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hk i))
    let e (r : ℕ) : Module.End K V :=
      (k i : K)⁻¹ • LieModule.toEnd K _ V (derivationMonomial K (Finsupp.single i (r * k i + 1)) i)
    have he_br : ∀ r ≥ 1, ∀ s ≥ 1,
        e r * e s - e s * e r = ((s : K) - (r : K)) • e (r + s) := fun r _ s _ ↦ by
      have hbr := derivationMonomial_lie_single_add (K := K) (p := i) (q := i) (α := 0) rfl
        (r * k i) (s * k i)
      simp only [zero_add, ↓reduceIte,
        show r * k i + s * k i + 1 = (r + s) * k i + 1 by ring] at hbr
      ext x
      simp only [e, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        LieModule.toEnd_apply_apply, lie_smul, smul_smul]
      rw [← smul_sub, ← lie_lie, hbr, smul_lie, smul_smul]
      congr 1; push_cast; field_simp; ring
    have he1_lf : ∀ u : V, FiniteDimensional K
        (Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) u)) := fun u ↦ by
      have hle : Submodule.span K (Set.range fun m : ℕ ↦ (e 1 ^ m) u) ≤
          Submodule.span K (Set.range fun m : ℕ ↦ (f i ^ m) u) :=
        Submodule.span_le.mpr fun _ ⟨m, h⟩ ↦ by
          subst h; dsimp only
          rw [show e 1 = (k i : K)⁻¹ • f i by simp [e, f], smul_pow, LinearMap.smul_apply]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      have _ := (isLocallyFiniteElem_iff K _ V _).mp (hlf i) u
      exact FiniteDimensional.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective _)
    have he1_v : e 1 v = ((k i : K)⁻¹ * μ i) • v := by
      have heig : ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i, v⁆ = μ i • v := hμ i
      simp only [e, one_mul, LinearMap.smul_apply, LieModule.toEnd_apply_apply, heig, smul_smul]
    obtain ⟨N₁, hN₁⟩ := exists_tail_eq_zero_of_isLocallyFinite_wittOne e he_br he1_lf he1_v
    have hmult : ∀ s : ℕ, N₁ * k i < s * k i →
        ⁅derivationMonomial K (Finsupp.single i (s * k i + 1)) i, v⁆ = 0 := fun s hs ↦ by
      have h0 := hN₁ s (le_of_lt (lt_of_mul_lt_mul_right hs (Nat.zero_le (k i))))
      simp only [e, LinearMap.smul_apply, LieModule.toEnd_apply_apply] at h0
      exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hki_ne)
    obtain ⟨M, hM⟩ := exists_tail_monomial_eq_zero_of_multiples (hk i) (hlf i) (hμ i) hmult i 0
    exact ⟨M, fun m hm ↦ by simpa only [zero_add] using hM m hm⟩
  choose M_of hM_of using htail_i
  refine ⟨v, μ, Finset.univ.sup M_of + 1, hv0, Nat.succ_pos _, hμ, fun i r hr ↦ ?_⟩
  exact hM_of i r (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hr)

end MonomialTailVanishing

end Papers.arxiv_2506_18262
