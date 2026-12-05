module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.FreeComTri
public import Papers.arxiv_2512_19322.TensorEnvelope
public import Papers.arxiv_2512_19322.TriDendriformCoboundary

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The Tri-dendriform-to-Hochschild Cochain Embedding and Cochain Complex

Let $R$ be a commutative semiring (or ring), $(A, \ast, \bullet)$ a commutative triassociative
algebra (`C : RotaBaxter.ComTriAlgebra R A`), $(B, \prec, \succ, \cdot)$ a Loday–Ronco
tri-dendriform algebra (`T : TridendriformAlgebra R B`), and $N$ an $R$-module equipped with a
tri-dendriform $B$-bimodule structure `M : Bimodule T N`. This module formalizes Section III
(Theorem 6) of H. Alhussein, *A New Approach to Defining Cochain Complexes for
Tri-dendriform algebra* (`arXiv:2512.19322v1`), all under standard Lean axioms:

1. **Multilinear box-tensor pairing and pure-tensor extensionality**: recursive construction of the
   $R$-bilinear pairing `boxTensor C T N n` sending $(\alpha, \beta)$ to the $n$-multilinear map
   $(a_0 \otimes b_0, \dots, a_{n-1} \otimes b_{n-1}) \mapsto \alpha(a) \otimes \beta(b)$ on
   `TensorEnvelope C T`, together with multilinear pure-tensor extensionality
   `multilinearMap_tensorEnvelope_ext`.
2. **The cochain map $\Psi^n$ (`cochainEmbed`)**: the $R$-linear map from degree-$n$ tri-dendriform
   cochains $C^n_{\mathrm{tri}}(B, N)$ to degree-$n$ Hochschild cochains of `TensorEnvelope C T`
   with coefficients in $A \otimes_R N$, defined by summing `boxTensor` against
   `C.subsetMonomial I` over all nonempty subsets $I \subseteq \{0, \dots, n - 1\}$, with explicit
   evaluation formulas in degrees $0$, $1$, and $2$.
3. **Commutation with coboundaries**: for every commutative triassociative algebra $C$,
   tri-dendriform algebra $T$, and tri-dendriform bimodule $M$,
   $\delta_{\mathrm{HH}}^n(\Psi^n g) = \Psi^{n+1}(\delta_{\mathrm{tri}}^n g)$
   (`hochschildCoboundary_cochainEmbed`, `hochschildCoboundary_comp_cochainEmbed`).
4. **Injectivity on free commutative triassociative algebras**: when $A =
   \mathrm{FreeComTriAlgebra}(R, X)$, $\Psi^n$ is injective without flatness assumptions whenever
   `Fin n ↪ X` (`cochainEmbed_free_injective_of_embedding`) or `[Nonempty X]`
   (`cochainEmbed_free_injective`, via dyadic $\bullet$-powers of a single generator).
5. **Square-zero law $\delta_{\mathrm{tri}}^2 = 0$ and the categorical tri-dendriform cochain
   complex**: deducing `coboundary_coboundary` from $\delta_{\mathrm{HH}}^2 = 0$ and injectivity of
   $\Psi^{n+2}$ on `FreeComTriAlgebra R PUnit`, and assembling `triCocycles`, `triCoboundaries`,
   `triCochainComplex`, `triCohomology`, and `triCohomologyMk`.

## Main declarations

- `Papers.«arxiv-2512.19322».boxTensor`, `Papers.«arxiv-2512.19322».boxTensor_tmul`,
  `Papers.«arxiv-2512.19322».multilinearMap_tensorEnvelope_ext`: multilinear box-tensor pairing and
  pure-tensor extensionality on `TensorEnvelope C T`.
- `Papers.«arxiv-2512.19322».cochainEmbed`, `Papers.«arxiv-2512.19322».cochainEmbed_tmul`,
  `Papers.«arxiv-2512.19322».cochainEmbed_zero`, `Papers.«arxiv-2512.19322».cochainEmbed_one_tmul`,
  `Papers.«arxiv-2512.19322».cochainEmbed_two_tmul`: the cochain map $\Psi^n$ and its low-degree
  formulas.
- `Papers.«arxiv-2512.19322».hochschildCoboundary_cochainEmbed`,
  `Papers.«arxiv-2512.19322».hochschildCoboundary_comp_cochainEmbed`: intertwining of Hochschild
  and tri-dendriform coboundaries.
- `Papers.«arxiv-2512.19322».cochainEmbed_free_injective_of_embedding`,
  `Papers.«arxiv-2512.19322».cochainEmbed_free_injective`: injectivity of $\Psi^n$ for free
  commutative triassociative algebras.
- `Papers.«arxiv-2512.19322».coboundary_coboundary`,
  `Papers.«arxiv-2512.19322».coboundary_comp_coboundary`,
  `Papers.«arxiv-2512.19322».triCocycles`, `Papers.«arxiv-2512.19322».triCoboundaries`,
  `Papers.«arxiv-2512.19322».triCochainComplex`, `Papers.«arxiv-2512.19322».triCohomology`,
  `Papers.«arxiv-2512.19322».triCohomologyMk`: $\delta_{\mathrm{tri}}^{n+1} \circ
  \delta_{\mathrm{tri}}^n = 0$ and the categorical tri-dendriform cochain complex and cohomology.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`):
  - Section III, Theorem 6 cochain map $\Psi^n$ and low-degree formulas (lines 354–400, 452–490,
    700–716): `boxTensor`, `cochainEmbed`, `cochainEmbed_tmul`, `cochainEmbed_one_tmul`,
    `cochainEmbed_two_tmul`.
  - Section III, Theorem 6 differential intertwining $\delta_{\mathrm{HH}}(\Psi g) =
    \Psi(\delta_{\mathrm{tri}} g)$ across $T_0$, interior contractions $T_1, \dots, T_n$, and
    $T_{n+1}$ (lines 384–387, 719–1038): `hochschildCoboundary_cochainEmbed`,
    `hochschildCoboundary_comp_cochainEmbed`.
  - Section III, Theorem 6 injectivity of $\Psi$ on free commutative tri-algebras and induced
    tri-dendriform cochain complex / cocycle classes (lines 360–366, 1041–1044):
    `cochainEmbed_free_injective_of_embedding`, `cochainEmbed_free_injective`,
    `coboundary_coboundary`, `coboundary_comp_coboundary`, `triCocycles`, `triCoboundaries`,
    `triCochainComplex`, `triCohomology`, `triCohomologyMk`.
-/

public section

namespace Papers.arxiv_2512_19322

open CategoryTheory
open scoped TensorProduct
open RotaBaxter TridendriformAlgebra

/-! ### 1. Multilinear box-tensor pairing and pure-tensor extensionality -/

section BoxTensor

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

private def liftLinear (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (M : Type*) [AddCommMonoid M] [Module R M] :
    (A →ₗ[R] B →ₗ[R] M) →ₗ[R] (TensorEnvelope C T →ₗ[R] M) where
  toFun := TensorEnvelope.lift C T
  map_add' _ _ := TensorEnvelope.lhom_ext fun _ _ ↦ by simp
  map_smul' _ _ := TensorEnvelope.lhom_ext fun _ _ ↦ by simp

/-- Recursive $R$-bilinear pairing sending an $n$-multilinear operation $\alpha : A^n \to A$ and an
$n$-multilinear map $\beta : B^n \to N$ to the $n$-multilinear map on `TensorEnvelope C T` taking
pure-tensor tuples $(a_0 \otimes b_0, \dots, a_{n-1} \otimes b_{n-1})$ to
$\alpha(a_0, \dots, a_{n-1}) \otimes \beta(b_0, \dots, b_{n-1})$. -/
def boxTensor (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (N : Type*) [AddCommMonoid N] [Module R N] :
    (n : ℕ) →
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N →ₗ[R]
          MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N)
  | 0 =>
    LinearMap.mk₂ R
      (fun α β ↦
        { toFun := fun _ ↦ α 0 ⊗ₜ[R] β 0
          map_update_add' := by intro _ _ i _ _; exact i.elim0
          map_update_smul' := by intro _ _ i _ _; exact i.elim0 })
      (fun α₁ α₂ β ↦ by ext x; exact TensorProduct.add_tmul ..)
      (fun c α β ↦ by ext x; exact TensorProduct.smul_tmul' ..)
      (fun α β₁ β₂ ↦ by ext x; exact TensorProduct.tmul_add ..)
      (fun c α β ↦ by ext x; exact TensorProduct.tmul_smul ..)
  | n + 1 =>
    let ih := boxTensor C T N n
    let cA := (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) A).toLinearMap
    let cB := (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N).toLinearMap
    let uncurry :=
      (multilinearCurryLeftEquiv (RingHom.id R)
        (fun _ : Fin (n + 1) ↦ TensorEnvelope C T) (A ⊗[R] N)).symm.toLinearMap ∘ₗ
        liftLinear C T
          (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N))
    LinearMap.mk₂ R
      (fun α β ↦ uncurry (ih.compl₁₂ (cA α) (cB β)))
      (fun α₁ α₂ β ↦ by
        rw [← map_add]
        refine congrArg uncurry (LinearMap.ext fun a₀ ↦ LinearMap.ext fun b₀ ↦ ?_)
        simp only [LinearMap.compl₁₂_apply, map_add, LinearMap.add_apply])
      (fun c α β ↦ by
        rw [← map_smul]
        refine congrArg uncurry (LinearMap.ext fun a₀ ↦ LinearMap.ext fun b₀ ↦ ?_)
        simp only [LinearMap.compl₁₂_apply, map_smul, LinearMap.smul_apply])
      (fun α β₁ β₂ ↦ by
        rw [← map_add]
        refine congrArg uncurry (LinearMap.ext fun a₀ ↦ LinearMap.ext fun b₀ ↦ ?_)
        simp only [LinearMap.compl₁₂_apply, map_add, LinearMap.add_apply])
      (fun c α β ↦ by
        rw [← map_smul]
        refine congrArg uncurry (LinearMap.ext fun a₀ ↦ LinearMap.ext fun b₀ ↦ ?_)
        simp only [LinearMap.compl₁₂_apply, map_smul, LinearMap.smul_apply])

/-- Evaluating `boxTensor C T N n α β` on a tuple of pure tensors `i ↦ tmul C T (a i) (b i)` yields
`α a ⊗ₜ[R] β b`. -/
@[simp]
theorem boxTensor_tmul (C : ComTriAlgebra R A) (T : TridendriformAlgebra R B)
    (N : Type*) [AddCommMonoid N] [Module R N] {n : ℕ}
    (α : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A)
    (β : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N)
    (a : Fin n → A) (b : Fin n → B) :
    boxTensor C T N n α β (fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
      α a ⊗ₜ[R] β b := by
  induction n with
  | zero =>
    change α 0 ⊗ₜ[R] β 0 = α a ⊗ₜ[R] β b
    rw [Subsingleton.elim (0 : Fin 0 → A) a, Subsingleton.elim (0 : Fin 0 → B) b]
  | succ n ih =>
    simp only [boxTensor, LinearMap.mk₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, multilinearCurryLeftEquiv_symm_apply, LinearMap.uncurryLeft_apply,
      liftLinear, LinearMap.coe_mk, AddHom.coe_mk, TensorEnvelope.lift_tmul,
      LinearMap.compl₁₂_apply, multilinearCurryLeftEquiv_apply]
    change boxTensor C T N n (α.curryLeft (a 0)) (β.curryLeft (b 0))
        (fun i : Fin n ↦ TensorEnvelope.tmul C T (Fin.tail a i) (Fin.tail b i)) =
      α a ⊗ₜ[R] β b
    rw [ih, MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply,
      Fin.cons_self_tail, Fin.cons_self_tail]

/-- Two $n$-multilinear maps out of `TensorEnvelope C T` are equal if they agree on all tuples of
pure tensors `i ↦ TensorEnvelope.tmul C T (a i) (b i)`. -/
theorem multilinearMap_tensorEnvelope_ext {C : ComTriAlgebra R A} {T : TridendriformAlgebra R B}
    {M : Type*} [AddCommMonoid M] [Module R M] {n : ℕ}
    {Φ Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) M}
    (h : ∀ (a : Fin n → A) (b : Fin n → B),
      Φ (fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
        Ψ (fun i ↦ TensorEnvelope.tmul C T (a i) (b i))) :
    Φ = Ψ := by
  induction n with
  | zero =>
    ext x
    rw [Subsingleton.elim x (fun i : Fin 0 ↦ TensorEnvelope.tmul C T i.elim0 i.elim0)]
    exact h _ _
  | succ n ih =>
    apply (multilinearCurryLeftEquiv (RingHom.id R)
      (fun _ : Fin (n + 1) ↦ TensorEnvelope C T) M).injective
    apply TensorEnvelope.lhom_ext
    intro a₀ b₀
    apply ih
    intro a b
    have hcons :
        Fin.cons (TensorEnvelope.tmul C T a₀ b₀)
          (fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
          fun i ↦ TensorEnvelope.tmul C T
            (Fin.cons (α := fun _ ↦ A) a₀ a i) (Fin.cons (α := fun _ ↦ B) b₀ b i) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    change Φ.curryLeft (TensorEnvelope.tmul C T a₀ b₀)
        (fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
      Ψ.curryLeft (TensorEnvelope.tmul C T a₀ b₀)
        (fun i ↦ TensorEnvelope.tmul C T (a i) (b i))
    rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, hcons]
    exact h (Fin.cons a₀ a) (Fin.cons b₀ b)

end BoxTensor

/-! ### 2. The tri-dendriform-to-Hochschild cochain map `cochainEmbed` -/

section CochainEmbed

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

/-- The degree-$n$ cochain map $\Psi^n : C^n_{\mathrm{tri}}(B, N) \to_R
C^n_{\mathrm{Hoch}}(A \otimes_R B, A \otimes_R N)$ sending a tri-dendriform cochain $g$ to
$\sum_{I \in \mathrm{NonemptyFinset}(n)} P_C(I) \boxtimes g_I$. -/
noncomputable def cochainEmbed (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    Cochain R B N n →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TensorEnvelope C T) (A ⊗[R] N) :=
  ∑ I : NonemptyFinset n, boxTensor C T N n (C.subsetMonomial I) ∘ₗ LinearMap.proj I

theorem cochainEmbed_def (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    cochainEmbed C (T := T) N n =
      ∑ I : NonemptyFinset n, boxTensor C T N n (C.subsetMonomial I) ∘ₗ LinearMap.proj I := by
  rfl

/-- Pure-tensor evaluation of `cochainEmbed`:
$(\Psi^n g)(a_0 \otimes b_0, \dots, a_{n-1} \otimes b_{n-1}) =
\sum_I P_C(I)(a) \otimes g_I(b)$. -/
@[simp]
theorem cochainEmbed_tmul (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (g : Cochain R B N n) (a : Fin n → A) (b : Fin n → B) :
    cochainEmbed C (T := T) N n g (fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
      ∑ I : NonemptyFinset n, C.subsetMonomial I a ⊗ₜ[R] g I b := by
  simp [cochainEmbed]

/-- In degree $0$, `cochainEmbed` is zero because `NonemptyFinset 0` is empty. -/
@[simp, grind =]
theorem cochainEmbed_zero (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (N : Type*) [AddCommGroup N] [Module R N] :
    cochainEmbed C (T := T) N 0 = 0 := by
  simp [cochainEmbed]

/-- In degree $1$, $(\Psi^1 g)(a_0 \otimes b_0) = a_0 \otimes g(\{0\}; b_0)$. -/
theorem cochainEmbed_one_tmul (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    {N : Type*} [AddCommGroup N] [Module R N]
    (g : Cochain R B N 1) (a₀ : A) (b₀ : B) :
    cochainEmbed C (T := T) N 1 g (fun _ ↦ TensorEnvelope.tmul C T a₀ b₀) =
      a₀ ⊗ₜ[R] g default (fun _ ↦ b₀) := by
  rw [cochainEmbed_tmul, Finset.univ_unique, Finset.sum_singleton, C.subsetMonomial_one]

/-- In degree $2$, $(\Psi^2 g)(a_0 \otimes b_0, a_1 \otimes b_1) =
(a_0 \ast a_1) \otimes g(\{0\}; b_0, b_1) + (a_1 \ast a_0) \otimes g(\{1\}; b_0, b_1) +
(a_0 \bullet a_1) \otimes g(\{0, 1\}; b_0, b_1)$. -/
theorem cochainEmbed_two_tmul (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    {N : Type*} [AddCommGroup N] [Module R N]
    (g : Cochain R B N 2) (a₀ a₁ : A) (b₀ b₁ : B) :
    cochainEmbed C (T := T) N 2 g
        ![TensorEnvelope.tmul C T a₀ b₀, TensorEnvelope.tmul C T a₁ b₁] =
      C.star a₀ a₁ ⊗ₜ[R] g idxPrec ![b₀, b₁] +
        C.star a₁ a₀ ⊗ₜ[R] g idxSucc ![b₀, b₁] +
        C.bullet a₀ a₁ ⊗ₜ[R] g idxDot ![b₀, b₁] := by
  have hvec :
      ![TensorEnvelope.tmul C T a₀ b₀, TensorEnvelope.tmul C T a₁ b₁] =
        fun i : Fin 2 ↦ TensorEnvelope.tmul C T (![a₀, a₁] i) (![b₀, b₁] i) := by
    funext i
    fin_cases i <;> rfl
  have hdot : C.subsetMonomial idxDot ![a₀, a₁] = C.bullet a₀ a₁ := by
    have heq : idxDot = ⟨Finset.univ, Finset.univ_nonempty⟩ := Subtype.ext idxDot_val_eq_univ
    rw [heq]
    exact C.subsetMonomial_two_univ ![a₀, a₁]
  rw [hvec, cochainEmbed_tmul, sum_nonemptyFinset_two, hdot]
  simp [idxPrec_def, idxSucc_def]

end CochainEmbed

/-! ### 3. Intertwining of Hochschild and tri-dendriform coboundaries -/

section DifferentialIntertwining

private noncomputable def leftSplitEquiv (n : ℕ) :
    Unit ⊕ NonemptyFinset n ⊕ NonemptyFinset n ≃ NonemptyFinset (n + 1) where
  toFun
    | .inl () => ⟨{0}, Finset.singleton_nonempty 0⟩
    | .inr (.inl I') => ⟨I'.1.map (Fin.succEmb n), I'.2.map⟩
    | .inr (.inr I') => ⟨insert 0 (I'.1.map (Fin.succEmb n)), Finset.insert_nonempty _ _⟩
  invFun K :=
    if h0 : K.1 = {0} then .inl ()
    else if (0 : Fin (n + 1)) ∉ K.1 then
      .inr (.inl ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn, preimage_succ_nonempty h0⟩)
    else
      .inr (.inr ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn, preimage_succ_nonempty h0⟩)
  left_inv := by
    rintro (⟨⟩ | I' | I')
    · simp
    · have hmem : (0 : Fin (n + 1)) ∉ I'.1.map (Fin.succEmb n) := by simp
      have h0 : I'.1.map (Fin.succEmb n) ≠ {0} :=
        fun h ↦ hmem (h ▸ Finset.mem_singleton_self 0)
      simp only [h0, ↓reduceDIte, hmem, not_false_eq_true, ↓reduceIte, Sum.inr.injEq,
        Sum.inl.injEq]
      apply Subtype.ext
      ext k
      simp
    · rcases I'.2 with ⟨k₀, hk₀⟩
      have h0 : insert (0 : Fin (n + 1)) (I'.1.map (Fin.succEmb n)) ≠ {0} := by
        intro h
        have hmem : k₀.succ ∈ ({0} : Finset (Fin (n + 1))) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem (Fin.succEmb n) hk₀)
        exact Fin.succ_ne_zero k₀ (Finset.mem_singleton.mp hmem)
      have hmem0 : (0 : Fin (n + 1)) ∈ insert 0 (I'.1.map (Fin.succEmb n)) :=
        Finset.mem_insert_self _ _
      simp only [h0, ↓reduceDIte, hmem0, not_true_eq_false, ↓reduceIte, Sum.inr.injEq]
      apply Subtype.ext
      ext k
      simp
  right_inv K := by
    by_cases h0 : K.1 = {0}
    · simp only [h0, ↓reduceDIte]
      exact Subtype.ext h0.symm
    · by_cases hmem : (0 : Fin (n + 1)) ∉ K.1
      · simp only [h0, ↓reduceDIte, hmem, not_false_eq_true, ↓reduceIte]
        apply Subtype.ext
        ext x
        exact Fin.cases (by simp [hmem]) (fun k ↦ by simp) x
      · have hmem' : (0 : Fin (n + 1)) ∈ K.1 := not_not.mp hmem
        simp only [h0, ↓reduceDIte, hmem', not_true_eq_false, ↓reduceIte]
        apply Subtype.ext
        ext x
        exact Fin.cases (by simp [hmem']) (fun k ↦ by simp) x

private noncomputable def rightSplitEquiv (n : ℕ) :
    Unit ⊕ NonemptyFinset n ⊕ NonemptyFinset n ≃ NonemptyFinset (n + 1) where
  toFun
    | .inl () => ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
    | .inr (.inl I'') => ⟨I''.1.map Fin.castSuccEmb, I''.2.map⟩
    | .inr (.inr I'') =>
      ⟨insert (Fin.last n) (I''.1.map Fin.castSuccEmb), Finset.insert_nonempty _ _⟩
  invFun K :=
    if hlast : K.1 = {Fin.last n} then .inl ()
    else if Fin.last n ∉ K.1 then
      .inr (.inl ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
        preimage_castSucc_nonempty hlast⟩)
    else
      .inr (.inr ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
        preimage_castSucc_nonempty hlast⟩)
  left_inv := by
    rintro (⟨⟩ | I'' | I'')
    · simp
    · have hmem : Fin.last n ∉ I''.1.map Fin.castSuccEmb := by simp
      have hlast : I''.1.map Fin.castSuccEmb ≠ {Fin.last n} :=
        fun h ↦ hmem (h ▸ Finset.mem_singleton_self _)
      simp only [hlast, ↓reduceDIte, hmem, not_false_eq_true, ↓reduceIte, Sum.inr.injEq,
        Sum.inl.injEq]
      apply Subtype.ext
      ext k
      simp
    · rcases I''.2 with ⟨k₀, hk₀⟩
      have hlast : insert (Fin.last n) (I''.1.map Fin.castSuccEmb) ≠ {Fin.last n} := by
        intro h
        have hmem : k₀.castSucc ∈ ({Fin.last n} : Finset (Fin (n + 1))) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem Fin.castSuccEmb hk₀)
        exact Fin.castSucc_ne_last k₀ (Finset.mem_singleton.mp hmem)
      have hmeml : Fin.last n ∈ insert (Fin.last n) (I''.1.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      simp only [hlast, ↓reduceDIte, hmeml, not_true_eq_false, ↓reduceIte, Sum.inr.injEq]
      apply Subtype.ext
      ext k
      simp
  right_inv K := by
    by_cases hlast : K.1 = {Fin.last n}
    · simp only [hlast, ↓reduceDIte]
      exact Subtype.ext hlast.symm
    · by_cases hmem : Fin.last n ∉ K.1
      · simp only [hlast, ↓reduceDIte, hmem, not_false_eq_true, ↓reduceIte]
        apply Subtype.ext
        ext x
        exact Fin.lastCases (by simp [hmem]) (fun k ↦ by simp) x
      · have hmem' : Fin.last n ∈ K.1 := not_not.mp hmem
        simp only [hlast, ↓reduceDIte, hmem', not_true_eq_false, ↓reduceIte]
        apply Subtype.ext
        ext x
        exact Fin.lastCases (by simp [hmem']) (fun k ↦ by simp) x

private lemma succAboveEmb_succ_self {n : ℕ} (j : Fin n) :
    j.succ.succAboveEmb j = j.castSucc := by
  rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt]
  exact Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)

private lemma castSucc_ne_succ {n : ℕ} (j : Fin n) : j.castSucc ≠ j.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hv
  omega

private lemma castSucc_notMem_map_succAboveEmb {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) : j.castSucc ∉ S.map j.succ.succAboveEmb := by
  rw [← succAboveEmb_succ_self j, Finset.mem_map']
  exact hj

private lemma succ_notMem_map_succAboveEmb {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    j.succ ∉ S.map j.succ.succAboveEmb := by
  intro h
  rcases Finset.mem_map.mp h with ⟨k, _, hk⟩
  exact Fin.succAbove_ne j.succ k hk

private lemma erase_map_succAboveEmb_contractNonemptyFinset {n : ℕ} (j : Fin n)
    (K : NonemptyFinset (n + 1)) :
    ((contractNonemptyFinset j K).1.erase j).map j.succ.succAboveEmb =
      (K.1.erase j.castSucc).erase j.succ := by
  ext x
  by_cases hxs : x = j.succ
  · subst hxs
    exact iff_of_false (succ_notMem_map_succAboveEmb _ j) (by simp)
  · by_cases hxc : x = j.castSucc
    · subst hxc
      exact iff_of_false (castSucc_notMem_map_succAboveEmb (Finset.notMem_erase j _)) (by simp)
    · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hxs
      have hsj : s ≠ j := by
        rintro rfl
        exact hxc (hs.symm.trans (succAboveEmb_succ_self s))
      rw [← hs, ← Fin.succAboveEmb_apply, Finset.mem_map', Finset.mem_erase,
        Finset.mem_erase, Finset.mem_erase, Fin.succAboveEmb_apply,
        mem_contractNonemptyFinset_of_ne_iff j K hsj]
      simp [hsj, hs, hxs, hxc]

private lemma contractNonemptyFinset_insert_castSucc_erase {n : ℕ} (j : Fin n)
    {I' : NonemptyFinset n} (hj : j ∈ I'.1) :
    contractNonemptyFinset j
        ⟨insert j.castSucc ((I'.1.erase j).map j.succ.succAboveEmb),
          Finset.insert_nonempty _ _⟩ = I' := by
  apply Subtype.ext
  ext s
  simp only [contractNonemptyFinset_val, Finset.image_insert, contractIdx_castSucc,
    Finset.mem_insert, Finset.mem_image, Finset.mem_map, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨_, ⟨t, ⟨_, ht⟩, rfl⟩, hst⟩)
    · exact hj
    · rw [Fin.succAboveEmb_apply, contractIdx_succAbove] at hst
      exact hst ▸ ht
  · intro hs
    by_cases hsj : s = j
    · exact Or.inl hsj
    · exact Or.inr ⟨j.succ.succAbove s, ⟨s, ⟨hsj, hs⟩, rfl⟩, contractIdx_succAbove j s⟩

private lemma contractNonemptyFinset_insert_castSucc_succ_erase {n : ℕ} (j : Fin n)
    {I' : NonemptyFinset n} (hj : j ∈ I'.1) :
    contractNonemptyFinset j
        ⟨insert j.castSucc (insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb)),
          Finset.insert_nonempty _ _⟩ = I' := by
  apply Subtype.ext
  ext s
  simp only [contractNonemptyFinset_val, Finset.image_insert, contractIdx_castSucc,
    contractIdx_succ, Finset.mem_insert, Finset.mem_image, Finset.mem_map, Finset.mem_erase]
  constructor
  · rintro (rfl | rfl | ⟨_, ⟨t, ⟨_, ht⟩, rfl⟩, hst⟩)
    · exact hj
    · exact hj
    · rw [Fin.succAboveEmb_apply, contractIdx_succAbove] at hst
      exact hst ▸ ht
  · intro hs
    by_cases hsj : s = j
    · exact Or.inl hsj
    · exact Or.inr (Or.inr ⟨j.succ.succAbove s, ⟨s, ⟨hsj, hs⟩, rfl⟩,
        contractIdx_succAbove j s⟩)

private noncomputable def innerSplitEquiv {n : ℕ} (j : Fin n) :
    {I' : NonemptyFinset n // j ∉ I'.1} ⊕
        {I' : NonemptyFinset n // j ∈ I'.1} ⊕
        {I' : NonemptyFinset n // j ∈ I'.1} ⊕
        {I' : NonemptyFinset n // j ∈ I'.1} ≃
      NonemptyFinset (n + 1) where
  toFun
    | .inl I' => ⟨I'.1.1.map j.succ.succAboveEmb, I'.1.2.map⟩
    | .inr (.inl I') =>
      ⟨insert j.castSucc ((I'.1.1.erase j).map j.succ.succAboveEmb),
        Finset.insert_nonempty _ _⟩
    | .inr (.inr (.inl I')) =>
      ⟨insert j.succ ((I'.1.1.erase j).map j.succ.succAboveEmb),
        Finset.insert_nonempty _ _⟩
    | .inr (.inr (.inr I')) =>
      ⟨insert j.castSucc (insert j.succ ((I'.1.1.erase j).map j.succ.succAboveEmb)),
        Finset.insert_nonempty _ _⟩
  invFun K :=
    if hc : j.castSucc ∈ K.1 then
      if j.succ ∈ K.1 then
        .inr (.inr (.inr ⟨contractNonemptyFinset j K,
          (mem_contractNonemptyFinset_self_iff j K).mpr (Or.inl hc)⟩))
      else
        .inr (.inl ⟨contractNonemptyFinset j K,
          (mem_contractNonemptyFinset_self_iff j K).mpr (Or.inl hc)⟩)
    else
      if hs : j.succ ∈ K.1 then
        .inr (.inr (.inl ⟨contractNonemptyFinset j K,
          (mem_contractNonemptyFinset_self_iff j K).mpr (Or.inr hs)⟩))
      else
        .inl ⟨contractNonemptyFinset j K,
          fun hm ↦ ((mem_contractNonemptyFinset_self_iff j K).mp hm).elim hc hs⟩
  left_inv := by
    rintro (⟨I', hj⟩ | ⟨I', hj⟩ | ⟨I', hj⟩ | ⟨I', hj⟩)
    · have hc : j.castSucc ∉ I'.1.map j.succ.succAboveEmb :=
        castSucc_notMem_map_succAboveEmb hj
      have hs : j.succ ∉ I'.1.map j.succ.succAboveEmb := succ_notMem_map_succAboveEmb _ j
      simp only [hc, ↓reduceDIte, hs, Sum.inl.injEq, Subtype.mk.injEq]
      simpa only [Finset.map_eq_image, Fin.coe_succAboveEmb] using
        contractNonemptyFinset_image_succAbove j I'
    · have hc : j.castSucc ∈ insert j.castSucc ((I'.1.erase j).map j.succ.succAboveEmb) :=
        Finset.mem_insert_self _ _
      have hs : j.succ ∉ insert j.castSucc ((I'.1.erase j).map j.succ.succAboveEmb) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨(castSucc_ne_succ j).symm, succ_notMem_map_succAboveEmb _ j⟩
      simp only [hc, ↓reduceDIte, hs, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
        Subtype.mk.injEq]
      exact contractNonemptyFinset_insert_castSucc_erase j hj
    · have hc : j.castSucc ∉ insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨castSucc_ne_succ j, castSucc_notMem_map_succAboveEmb (Finset.notMem_erase j _)⟩
      have hs : j.succ ∈ insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb) :=
        Finset.mem_insert_self _ _
      simp only [hc, ↓reduceDIte, hs, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq]
      simpa only [Finset.map_eq_image, Fin.coe_succAboveEmb] using
        contractNonemptyFinset_insert_succ_image_erase j hj
    · have hc : j.castSucc ∈
          insert j.castSucc (insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb)) :=
        Finset.mem_insert_self _ _
      have hs : j.succ ∈
          insert j.castSucc (insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      simp only [hc, ↓reduceDIte, hs, ↓reduceIte, Sum.inr.injEq, Subtype.mk.injEq]
      exact contractNonemptyFinset_insert_castSucc_succ_erase j hj
  right_inv K := by
    have herase := erase_map_succAboveEmb_contractNonemptyFinset j K
    by_cases hc : j.castSucc ∈ K.1
    · by_cases hs : j.succ ∈ K.1
      · simp only [hc, ↓reduceDIte, hs, ↓reduceIte]
        apply Subtype.ext
        change insert j.castSucc (insert j.succ
          (((contractNonemptyFinset j K).1.erase j).map j.succ.succAboveEmb)) = K.1
        have hs' : j.succ ∈ K.1.erase j.castSucc :=
          Finset.mem_erase.mpr ⟨(castSucc_ne_succ j).symm, hs⟩
        rw [herase, Finset.insert_erase hs', Finset.insert_erase hc]
      · simp only [hc, ↓reduceDIte, hs, ↓reduceIte]
        apply Subtype.ext
        change insert j.castSucc
          (((contractNonemptyFinset j K).1.erase j).map j.succ.succAboveEmb) = K.1
        rw [herase, Finset.erase_eq_of_notMem (by simp [hs]), Finset.insert_erase hc]
    · by_cases hs : j.succ ∈ K.1
      · simp only [hc, ↓reduceDIte, hs]
        apply Subtype.ext
        change insert j.succ
          (((contractNonemptyFinset j K).1.erase j).map j.succ.succAboveEmb) = K.1
        rw [herase, Finset.erase_eq_of_notMem hc, Finset.insert_erase hs]
      · simp only [hc, ↓reduceDIte, hs]
        apply Subtype.ext
        change ((contractNonemptyFinset j K).1).map j.succ.succAboveEmb = K.1
        have hj : j ∉ (contractNonemptyFinset j K).1 :=
          fun hm ↦ ((mem_contractNonemptyFinset_self_iff j K).mp hm).elim hc hs
        rw [← Finset.erase_eq_of_notMem hj, herase,
          Finset.erase_eq_of_notMem (by simp [hs]), Finset.erase_eq_of_notMem hc]

private lemma contractNth_eq_update_succAboveEmb {α : Type*} {n : ℕ} (j : Fin n)
    (op : α → α → α) (x : Fin (n + 1) → α) :
    Fin.contractNth j.castSucc op x =
      Function.update (fun r : Fin n ↦ x (j.succ.succAboveEmb r)) j
        (op (x j.castSucc) (x j.succ)) := by
  funext r
  by_cases hr : r = j
  · subst hr
    rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
  · rw [Function.update_of_ne hr]
    rcases lt_trichotomy (r : ℕ) (j : ℕ) with hlt | heq | hgt
    · rw [Fin.contractNth_apply_of_lt j.castSucc op x r (by simpa using hlt),
        Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
    · exact absurd (Fin.ext heq) hr
    · rw [Fin.contractNth_apply_of_gt j.castSucc op x r (by simpa using hgt),
        Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc _ _
          (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))]

section CommRing

variable {R A B N : Type*} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

private lemma left_boundary_cochainEmbed (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) {n : ℕ} (g : Cochain R B N n)
    (a : Fin (n + 1) → A) (b : Fin (n + 1) → B) :
    (tensorBimodule C M).lsmul (TensorEnvelope.tmul C T (a 0) (b 0))
        (cochainEmbed C (T := T) N n g
          (Fin.tail fun i ↦ TensorEnvelope.tmul C T (a i) (b i))) =
      ∑ K : NonemptyFinset (n + 1), C.subsetMonomial K a ⊗ₜ[R] leftCoface M K g b := by
  have htail :
      (Fin.tail fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
        fun i : Fin n ↦ TensorEnvelope.tmul C T (Fin.tail a i) (Fin.tail b i) := rfl
  rw [htail, cochainEmbed_tmul, map_sum]
  simp only [tensorBimodule_lsmul_tmul, Finset.sum_add_distrib,
    C.star_zero_subsetMonomial_tail, C.subsetMonomial_tail_star_zero,
    C.bullet_zero_subsetMonomial_tail, ← TensorProduct.tmul_sum]
  rw [← (leftSplitEquiv n).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, leftSplitEquiv, Equiv.coe_fn_mk]
  have h1 :
      leftCoface M ⟨{0}, Finset.singleton_nonempty 0⟩ g b =
        ∑ I' : NonemptyFinset n, M.lprec (b 0) (g I' (Fin.tail b)) :=
    leftCoface_of_eq_singleton_zero M rfl g b
  have h2 : ∀ I' : NonemptyFinset n,
      leftCoface M ⟨I'.1.map (Fin.succEmb n), I'.2.map⟩ g b =
        M.lsucc (b 0) (g I' (Fin.tail b)) := by
    intro I'
    rw [leftCoface_of_zero_notMem M (by simp)]
    exact congrArg (fun J ↦ M.lsucc (b 0) (g J (Fin.tail b))) (Subtype.ext (by ext k; simp))
  have h3 : ∀ I' : NonemptyFinset n,
      leftCoface M ⟨insert 0 (I'.1.map (Fin.succEmb n)), Finset.insert_nonempty _ _⟩ g b =
        M.ldot (b 0) (g I' (Fin.tail b)) := by
    intro I'
    rcases I'.2 with ⟨k₀, hk₀⟩
    have h0 : insert (0 : Fin (n + 1)) (I'.1.map (Fin.succEmb n)) ≠ {0} := by
      intro h
      have hm : k₀.succ ∈ ({0} : Finset (Fin (n + 1))) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem (Fin.succEmb n) hk₀)
      exact Fin.succ_ne_zero k₀ (Finset.mem_singleton.mp hm)
    rw [leftCoface_of_zero_mem_of_ne M (Finset.mem_insert_self _ _) h0]
    exact congrArg (fun J ↦ M.ldot (b 0) (g J (Fin.tail b))) (Subtype.ext (by ext k; simp))
  simp only [h1, h2, h3, add_assoc]

private lemma right_boundary_cochainEmbed (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) {n : ℕ} (g : Cochain R B N n)
    (a : Fin (n + 1) → A) (b : Fin (n + 1) → B) :
    (tensorBimodule C M).rsmul
        (cochainEmbed C (T := T) N n g
          (Fin.init fun i ↦ TensorEnvelope.tmul C T (a i) (b i)))
        (TensorEnvelope.tmul C T (a (Fin.last n)) (b (Fin.last n))) =
      ∑ K : NonemptyFinset (n + 1), C.subsetMonomial K a ⊗ₜ[R] rightCoface M K g b := by
  have hinit :
      (Fin.init fun i ↦ TensorEnvelope.tmul C T (a i) (b i)) =
        fun i : Fin n ↦ TensorEnvelope.tmul C T (Fin.init a i) (Fin.init b i) := rfl
  rw [hinit, cochainEmbed_tmul, map_sum, LinearMap.sum_apply]
  simp only [tensorBimodule_rsmul_tmul, Finset.sum_add_distrib,
    C.subsetMonomial_init_star_last, C.star_last_subsetMonomial_init,
    C.bullet_subsetMonomial_init_last, ← TensorProduct.tmul_sum]
  rw [← (rightSplitEquiv n).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, rightSplitEquiv, Equiv.coe_fn_mk]
  have h1 :
      rightCoface M ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ g b =
        ∑ I'' : NonemptyFinset n, M.rsucc (g I'' (Fin.init b)) (b (Fin.last n)) :=
    rightCoface_of_eq_singleton_last M rfl g b
  have h2 : ∀ I'' : NonemptyFinset n,
      rightCoface M ⟨I''.1.map Fin.castSuccEmb, I''.2.map⟩ g b =
        M.rprec (g I'' (Fin.init b)) (b (Fin.last n)) := by
    intro I''
    rw [rightCoface_of_last_notMem M (by simp)]
    exact congrArg (fun J ↦ M.rprec (g J (Fin.init b)) (b (Fin.last n)))
      (Subtype.ext (by ext k; simp))
  have h3 : ∀ I'' : NonemptyFinset n,
      rightCoface M
          ⟨insert (Fin.last n) (I''.1.map Fin.castSuccEmb), Finset.insert_nonempty _ _⟩ g b =
        M.rdot (g I'' (Fin.init b)) (b (Fin.last n)) := by
    intro I''
    rcases I''.2 with ⟨k₀, hk₀⟩
    have hlast : insert (Fin.last n) (I''.1.map Fin.castSuccEmb) ≠ {Fin.last n} := by
      intro h
      have hm : k₀.castSucc ∈ ({Fin.last n} : Finset (Fin (n + 1))) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem Fin.castSuccEmb hk₀)
      exact Fin.castSucc_ne_last k₀ (Finset.mem_singleton.mp hm)
    rw [rightCoface_of_last_mem_of_ne M (Finset.mem_insert_self _ _) hlast]
    exact congrArg (fun J ↦ M.rdot (g J (Fin.init b)) (b (Fin.last n)))
      (Subtype.ext (by ext k; simp))
  simp only [h1, h2, h3]
  abel

private lemma inner_contraction_cochainEmbed (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} {n : ℕ} (j : Fin n) (g : Cochain R B N n)
    (a : Fin (n + 1) → A) (b : Fin (n + 1) → B) :
    cochainEmbed C (T := T) N n g
        (Fin.contractNth j.castSucc (· * ·)
          (fun i ↦ TensorEnvelope.tmul C T (a i) (b i))) =
      ∑ K : NonemptyFinset (n + 1), C.subsetMonomial K a ⊗ₜ[R] innerCoface T K j g b := by
  let x : Fin (n + 1) → TensorEnvelope C T := fun i ↦ TensorEnvelope.tmul C T (a i) (b i)
  let y₀ : Fin n → TensorEnvelope C T := fun r ↦ x (j.succ.succAboveEmb r)
  have hupd_tmul : ∀ (opA : A → A → A) (opB : B → B → B),
      Function.update y₀ j
          (TensorEnvelope.tmul C T (opA (a j.castSucc) (a j.succ))
            (opB (b j.castSucc) (b j.succ))) =
        fun r : Fin n ↦
          TensorEnvelope.tmul C T (Fin.contractNth j.castSucc opA a r)
            (Fin.contractNth j.castSucc opB b r) := by
    intro opA opB
    rw [contractNth_eq_update_succAboveEmb j opA a, contractNth_eq_update_succAboveEmb j opB b]
    funext r
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr, y₀, x]
  change cochainEmbed C (T := T) N n g (Fin.contractNth j.castSucc (· * ·) x) = _
  rw [contractNth_eq_update_succAboveEmb j (· * ·) x]
  change cochainEmbed C (T := T) N n g
      (Function.update y₀ j
        (TensorEnvelope.tmul C T (a j.castSucc) (b j.castSucc) *
          TensorEnvelope.tmul C T (a j.succ) (b j.succ))) = _
  rw [TensorEnvelope.tmul_mul_tmul, MultilinearMap.map_update_add, MultilinearMap.map_update_add,
    hupd_tmul (fun u v ↦ C.star u v) (fun u v ↦ T.prec u v),
    hupd_tmul (fun u v ↦ C.star v u) (fun u v ↦ T.succ u v),
    hupd_tmul (fun u v ↦ C.bullet u v) (fun u v ↦ T.dot u v),
    cochainEmbed_tmul, cochainEmbed_tmul, cochainEmbed_tmul]
  let splitMem := Equiv.sumCompl (fun I' : NonemptyFinset n ↦ j ∈ I'.1)
  rw [← splitMem.sum_comp, ← splitMem.sum_comp, ← splitMem.sum_comp]
  simp only [Fintype.sum_sum_type, splitMem, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  have hnot1 : ∀ I' : {I' : NonemptyFinset n // j ∉ I'.1},
      C.subsetMonomial I'.1 (Fin.contractNth j.castSucc (fun u v ↦ C.star u v) a) =
        C.subsetMonomial ⟨I'.1.1.map j.succ.succAboveEmb, I'.1.2.map⟩ a :=
    fun I' ↦ C.subsetMonomial_contractNth_star_of_notMem I'.1 j I'.2 a
  have hnot2 : ∀ I' : {I' : NonemptyFinset n // j ∉ I'.1},
      C.subsetMonomial I'.1 (Fin.contractNth j.castSucc (fun u v ↦ C.star v u) a) =
        C.subsetMonomial ⟨I'.1.1.map j.succ.succAboveEmb, I'.1.2.map⟩ a :=
    fun I' ↦ C.subsetMonomial_contractNth_star_flip_of_notMem I'.1 j I'.2 a
  have hnot3 : ∀ I' : {I' : NonemptyFinset n // j ∉ I'.1},
      C.subsetMonomial I'.1 (Fin.contractNth j.castSucc (fun u v ↦ C.bullet u v) a) =
        C.subsetMonomial ⟨I'.1.1.map j.succ.succAboveEmb, I'.1.2.map⟩ a :=
    fun I' ↦ C.subsetMonomial_contractNth_bullet_of_notMem I'.1 j I'.2 a
  have hmem1 : ∀ I' : {I' : NonemptyFinset n // j ∈ I'.1},
      C.subsetMonomial I'.1 (Fin.contractNth j.castSucc (fun u v ↦ C.star u v) a) =
        C.subsetMonomial
          ⟨insert j.castSucc ((I'.1.1.erase j).map j.succ.succAboveEmb),
            Finset.insert_nonempty _ _⟩ a :=
    fun I' ↦ C.subsetMonomial_contractNth_star_of_mem I'.1 j I'.2 a
  have hmem2 : ∀ I' : {I' : NonemptyFinset n // j ∈ I'.1},
      C.subsetMonomial I'.1 (Fin.contractNth j.castSucc (fun u v ↦ C.star v u) a) =
        C.subsetMonomial
          ⟨insert j.succ ((I'.1.1.erase j).map j.succ.succAboveEmb),
            Finset.insert_nonempty _ _⟩ a :=
    fun I' ↦ C.subsetMonomial_contractNth_star_flip_of_mem I'.1 j I'.2 a
  have hmem3 : ∀ I' : {I' : NonemptyFinset n // j ∈ I'.1},
      C.subsetMonomial I'.1 (Fin.contractNth j.castSucc (fun u v ↦ C.bullet u v) a) =
        C.subsetMonomial
          ⟨insert j.castSucc (insert j.succ ((I'.1.1.erase j).map j.succ.succAboveEmb)),
            Finset.insert_nonempty _ _⟩ a :=
    fun I' ↦ C.subsetMonomial_contractNth_bullet_of_mem I'.1 j I'.2 a
  simp only [hnot1, hnot2, hnot3, hmem1, hmem2, hmem3]
  rw [← (innerSplitEquiv j).sum_comp]
  simp only [Fintype.sum_sum_type, innerSplitEquiv, Equiv.coe_fn_mk]
  have hq0 : ∀ I' : {I' : NonemptyFinset n // j ∉ I'.1},
      innerCoface T ⟨I'.1.1.map j.succ.succAboveEmb, I'.1.2.map⟩ j g b =
        g I'.1 (Fin.contractNth j.castSucc (fun u v ↦ T.prec u v) b) +
          g I'.1 (Fin.contractNth j.castSucc (fun u v ↦ T.succ u v) b) +
          g I'.1 (Fin.contractNth j.castSucc (fun u v ↦ T.dot u v) b) := by
    intro ⟨I', hj⟩
    have hc : j.castSucc ∉ I'.1.map j.succ.succAboveEmb := castSucc_notMem_map_succAboveEmb hj
    have hs : j.succ ∉ I'.1.map j.succ.succAboveEmb := succ_notMem_map_succAboveEmb _ j
    have hcont :
        contractNonemptyFinset j ⟨I'.1.map j.succ.succAboveEmb, I'.2.map⟩ = I' := by
      simpa only [Finset.map_eq_image, Fin.coe_succAboveEmb] using
        contractNonemptyFinset_image_succAbove j I'
    rw [innerCoface_apply, hcont, innerOp_of_notMem_of_notMem T hc hs, ← compContractNth_apply,
      T.totalMul_def, compContractNth_add, compContractNth_add]
    simp only [compContractNth_apply]
  have hq1 : ∀ I' : {I' : NonemptyFinset n // j ∈ I'.1},
      innerCoface T
          ⟨insert j.castSucc ((I'.1.1.erase j).map j.succ.succAboveEmb),
            Finset.insert_nonempty _ _⟩ j g b =
        g I'.1 (Fin.contractNth j.castSucc (fun u v ↦ T.prec u v) b) := by
    intro ⟨I', hj⟩
    have hc : j.castSucc ∈ insert j.castSucc ((I'.1.erase j).map j.succ.succAboveEmb) :=
      Finset.mem_insert_self _ _
    have hs : j.succ ∉ insert j.castSucc ((I'.1.erase j).map j.succ.succAboveEmb) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨(castSucc_ne_succ j).symm, succ_notMem_map_succAboveEmb _ j⟩
    rw [innerCoface_apply, contractNonemptyFinset_insert_castSucc_erase j hj,
      innerOp_of_mem_of_notMem T hc hs]
  have hq2 : ∀ I' : {I' : NonemptyFinset n // j ∈ I'.1},
      innerCoface T
          ⟨insert j.succ ((I'.1.1.erase j).map j.succ.succAboveEmb),
            Finset.insert_nonempty _ _⟩ j g b =
        g I'.1 (Fin.contractNth j.castSucc (fun u v ↦ T.succ u v) b) := by
    intro ⟨I', hj⟩
    have hc : j.castSucc ∉ insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨castSucc_ne_succ j, castSucc_notMem_map_succAboveEmb (Finset.notMem_erase j _)⟩
    have hs : j.succ ∈ insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb) :=
      Finset.mem_insert_self _ _
    have hcont :
        contractNonemptyFinset j
          ⟨insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb),
            Finset.insert_nonempty _ _⟩ = I' := by
      simpa only [Finset.map_eq_image, Fin.coe_succAboveEmb] using
        contractNonemptyFinset_insert_succ_image_erase j hj
    rw [innerCoface_apply, hcont, innerOp_of_notMem_of_mem T hc hs]
  have hq3 : ∀ I' : {I' : NonemptyFinset n // j ∈ I'.1},
      innerCoface T
          ⟨insert j.castSucc (insert j.succ ((I'.1.1.erase j).map j.succ.succAboveEmb)),
            Finset.insert_nonempty _ _⟩ j g b =
        g I'.1 (Fin.contractNth j.castSucc (fun u v ↦ T.dot u v) b) := by
    intro ⟨I', hj⟩
    have hc : j.castSucc ∈
        insert j.castSucc (insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb)) :=
      Finset.mem_insert_self _ _
    have hs : j.succ ∈
        insert j.castSucc (insert j.succ ((I'.1.erase j).map j.succ.succAboveEmb)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [innerCoface_apply, contractNonemptyFinset_insert_castSucc_succ_erase j hj,
      innerOp_of_mem_of_mem T hc hs]
  simp only [hq0, hq1, hq2, hq3, TensorProduct.tmul_add, Finset.sum_add_distrib]
  abel

/-- For every commutative triassociative algebra `C`, tri-dendriform algebra `T`, tri-dendriform
bimodule `M`, and degree `n`, the cochain map `cochainEmbed` intertwines the Hochschild coboundary
of `tensorBimodule C M` with the Loday–Ronco tri-dendriform coboundary of `M`:
$\delta_{\mathrm{HH}}^n(\Psi^n g) = \Psi^{n+1}(\delta_{\mathrm{tri}}^n g)$. -/
theorem hochschildCoboundary_cochainEmbed (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B}
    (M : Bimodule T N) (n : ℕ) (g : Cochain R B N n) :
    (tensorBimodule C M).hochschildCoboundary n (cochainEmbed C (T := T) N n g) =
      cochainEmbed C (T := T) N (n + 1) (coboundary M n g) := by
  apply multilinearMap_tensorEnvelope_ext
  intro a b
  rw [(tensorBimodule C M).hochschildCoboundary_apply_eq_add_sum_add,
    left_boundary_cochainEmbed C M g a b, right_boundary_cochainEmbed C M g a b,
    cochainEmbed_tmul]
  have hmid :
      (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
        cochainEmbed C (T := T) N n g
          (Fin.contractNth j.castSucc (· * ·)
            (fun i ↦ TensorEnvelope.tmul C T (a i) (b i)))) =
        ∑ K : NonemptyFinset (n + 1),
          C.subsetMonomial K a ⊗ₜ[R]
            (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T K j g b) := by
    simp only [inner_contraction_cochainEmbed C _ g a b, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (map_zsmul (TensorProduct.mk R A N (C.subsetMonomial K a)) _ _).symm
  have hright :
      (-1 : ℤ) ^ (n + 1) •
          (∑ K : NonemptyFinset (n + 1), C.subsetMonomial K a ⊗ₜ[R] rightCoface M K g b) =
        ∑ K : NonemptyFinset (n + 1),
          C.subsetMonomial K a ⊗ₜ[R] ((-1 : ℤ) ^ (n + 1) • rightCoface M K g b) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun K _ ↦
      (map_zsmul (TensorProduct.mk R A N (C.subsetMonomial K a)) _ _).symm
  rw [hmid, hright, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [coboundary_apply_apply, TensorProduct.tmul_add, TensorProduct.tmul_add]

/-- Linear-map composition form of `hochschildCoboundary_cochainEmbed`:
$\delta_{\mathrm{HH}}^n \circ_R \Psi^n = \Psi^{n+1} \circ_R \delta_{\mathrm{tri}}^n$. -/
theorem hochschildCoboundary_comp_cochainEmbed (C : ComTriAlgebra R A)
    {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (tensorBimodule C M).hochschildCoboundary n ∘ₗ cochainEmbed C (T := T) N n =
      cochainEmbed C (T := T) N (n + 1) ∘ₗ coboundary M n :=
  LinearMap.ext (hochschildCoboundary_cochainEmbed C M n)

end CommRing

end DifferentialIntertwining

/-! ### 4. Injectivity of `cochainEmbed` on free commutative tri-algebras -/

section FreeInjectivity

variable {R X B N : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommGroup N] [Module R N]

private noncomputable def tensorCoord (m : ComTriMonomial X) :
    (FreeComTriAlgebra R X ⊗[R] N) →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap ∘ₗ
    TensorProduct.map (FreeComTriAlgebra.coord m) LinearMap.id

@[simp]
private lemma tensorCoord_tmul (m : ComTriMonomial X) (u : FreeComTriAlgebra R X) (v : N) :
    tensorCoord m (u ⊗ₜ[R] v) = FreeComTriAlgebra.coord m u • v := by
  simp [tensorCoord]

private lemma cochainEmbed_free_injective_aux {T : TridendriformAlgebra R B} {n : ℕ}
    (a : Fin n → FreeComTriAlgebra R X) (μ : NonemptyFinset n → ComTriMonomial X)
    (ha : ∀ I : NonemptyFinset n,
      (FreeComTriAlgebra.comTriAlgebra R X).subsetMonomial I a =
        FreeComTriAlgebra.single (μ I) 1)
    (hμ : Function.Injective μ) :
    Function.Injective (cochainEmbed (FreeComTriAlgebra.comTriAlgebra R X) (T := T) N n) := by
  intro g₁ g₂ h
  funext I₀
  ext b
  let C := FreeComTriAlgebra.comTriAlgebra R X
  have heval := DFunLike.congr_fun h (fun r ↦ TensorEnvelope.tmul C T (a r) (b r))
  have hcoord := congrArg (tensorCoord (R := R) (N := N) (μ I₀)) heval
  have hextract : ∀ g : Cochain R B N n,
      tensorCoord (μ I₀)
        (cochainEmbed C (T := T) N n g (fun r ↦ TensorEnvelope.tmul C T (a r) (b r))) =
        g I₀ b := by
    intro g
    rw [cochainEmbed_tmul, map_sum, Finset.sum_eq_single I₀]
    · rw [ha I₀, tensorCoord_tmul, FreeComTriAlgebra.coord_single_same, one_smul]
    · intro I _ hne
      have hm : μ I₀ ≠ μ I := fun heq ↦ hne (hμ heq).symm
      rw [ha I, tensorCoord_tmul, FreeComTriAlgebra.coord_single_of_ne hm, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ I₀) hnot
  rwa [hextract g₁, hextract g₂] at hcoord

/-- Whenever `f : Fin n ↪ X` embeds the $n$ argument indices into the generator set $X$, the
degree-$n$ cochain map `cochainEmbed (FreeComTriAlgebra.comTriAlgebra R X) N n` is injective
without flatness assumptions on $B$ or $N$. -/
theorem cochainEmbed_free_injective_of_embedding {T : TridendriformAlgebra R B} {n : ℕ}
    (f : Fin n ↪ X) :
    Function.Injective (cochainEmbed (FreeComTriAlgebra.comTriAlgebra R X) (T := T) N n) :=
  cochainEmbed_free_injective_aux (fun r ↦ FreeComTriAlgebra.ι R (f r))
    (FreeComTriAlgebra.genSubsetMonomial f)
    (FreeComTriAlgebra.subsetMonomial_ι R f)
    (FreeComTriAlgebra.genSubsetMonomial_injective f)

/-- Over any nonempty generator type `X`, the cochain map
`cochainEmbed (FreeComTriAlgebra.comTriAlgebra R X) N n` is injective in every degree `n : ℕ`
without flatness assumptions on $B$ or $N$. -/
theorem cochainEmbed_free_injective [Nonempty X] {T : TridendriformAlgebra R B} (n : ℕ) :
    Function.Injective (cochainEmbed (FreeComTriAlgebra.comTriAlgebra R X) (T := T) N n) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact cochainEmbed_free_injective_aux (FreeComTriAlgebra.dyadicGen R x₀)
    (FreeComTriAlgebra.dyadicSubsetMonomial x₀)
    (FreeComTriAlgebra.subsetMonomial_dyadicGen R x₀)
    (FreeComTriAlgebra.dyadicSubsetMonomial_injective x₀)

end FreeInjectivity

/-! ### 5. Square-zero law $\delta_{\mathrm{tri}}^2 = 0$ and the tri-dendriform cochain complex -/

section TriCochainComplex

variable {R B N : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- The Loday–Ronco tri-dendriform coboundary squares to zero in every degree:
$\delta_{\mathrm{tri}}^{n+1}(\delta_{\mathrm{tri}}^n g) = 0$, deduced from
$\delta_{\mathrm{HH}}^{n+1} \circ \delta_{\mathrm{HH}}^n = 0$ via injectivity of `cochainEmbed` on
`FreeComTriAlgebra R Unit`. -/
@[simp]
theorem coboundary_coboundary {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N n) :
    coboundary M (n + 1) (coboundary M n g) = 0 := by
  let C := FreeComTriAlgebra.comTriAlgebra R Unit
  apply cochainEmbed_free_injective (R := R) (X := Unit) (T := T) (N := N) (n + 2)
  rw [← hochschildCoboundary_cochainEmbed C M (n + 1), ← hochschildCoboundary_cochainEmbed C M n,
    (tensorBimodule C M).hochschildCoboundary_hochschildCoboundary, map_zero]

/-- Linear-map composition form of `coboundary_coboundary`:
$\delta_{\mathrm{tri}}^{n+1} \circ_R \delta_{\mathrm{tri}}^n = 0$. -/
@[simp]
theorem coboundary_comp_coboundary {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    coboundary M (n + 1) ∘ₗ coboundary M n = 0 :=
  LinearMap.ext (coboundary_coboundary M n)

/-- The submodule $Z^n_{\mathrm{tri}}(B, N) = \ker \delta_{\mathrm{tri}}^n$ of degree-$n$
tri-dendriform cocycles with coefficients in `M : Bimodule T N`. -/
noncomputable def triCocycles {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    Submodule R (Cochain R B N n) :=
  LinearMap.ker (coboundary M n)

theorem triCocycles_def {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    triCocycles M n = LinearMap.ker (coboundary M n) := by
  rfl

/-- A cochain belongs to `triCocycles M n` if and only if `coboundary M n g = 0`. -/
@[simp, grind =]
theorem mem_triCocycles_iff {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {g : Cochain R B N n} :
    g ∈ triCocycles M n ↔ coboundary M n g = 0 :=
  LinearMap.mem_ker

/-- The submodule $B^n_{\mathrm{tri}}(B, N)$ of degree-$n$ tri-dendriform coboundaries with
coefficients in `M : Bimodule T N`: $\bot$ in degree $0$, and $\mathrm{im}\,\delta_{\mathrm{tri}}^n$
in degree $n + 1$. -/
noncomputable def triCoboundaries {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    (n : ℕ) → Submodule R (Cochain R B N n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (coboundary M n)

/-- In degree $0$, `triCoboundaries M 0 = ⊥`. -/
@[simp, grind =]
theorem triCoboundaries_zero {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    triCoboundaries M 0 = ⊥ := by
  rfl

/-- In degree $n + 1$, `triCoboundaries M (n + 1)` is `LinearMap.range (coboundary M n)`. -/
theorem triCoboundaries_succ {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    triCoboundaries M (n + 1) = LinearMap.range (coboundary M n) := by
  rfl

/-- An $(n + 1)$-cochain belongs to `triCoboundaries M (n + 1)` if and only if it lies in the image
of `coboundary M n`. -/
@[simp, grind =]
theorem mem_triCoboundaries_succ_iff {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {g : Cochain R B N (n + 1)} :
    g ∈ triCoboundaries M (n + 1) ↔ ∃ f, coboundary M n f = g :=
  LinearMap.mem_range

/-- Every tri-dendriform coboundary is a tri-dendriform cocycle:
$B^n_{\mathrm{tri}}(B, N) \le Z^n_{\mathrm{tri}}(B, N)$. -/
theorem triCoboundaries_le_triCocycles {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (n : ℕ) :
    triCoboundaries M n ≤ triCocycles M n := by
  cases n with
  | zero => simp
  | succ n => exact LinearMap.range_le_ker_iff.mpr (coboundary_comp_coboundary M n)

/-- `cochainEmbed` sends every tri-dendriform cocycle to a Hochschild cocycle of
`tensorBimodule C M`. -/
theorem cochainEmbed_mem_hochschildCocycles {A : Type*} [AddCommGroup A] [Module R A]
    (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {g : Cochain R B N n} (hg : g ∈ triCocycles M n) :
    cochainEmbed C (T := T) N n g ∈ (tensorBimodule C M).hochschildCocycles n := by
  rw [(tensorBimodule C M).mem_hochschildCocycles_iff, hochschildCoboundary_cochainEmbed,
    (mem_triCocycles_iff M).mp hg, map_zero]

/-- `cochainEmbed` sends every tri-dendriform coboundary to a Hochschild coboundary of
`tensorBimodule C M`. -/
theorem cochainEmbed_mem_hochschildCoboundaries {A : Type*} [AddCommGroup A] [Module R A]
    (C : ComTriAlgebra R A) {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {g : Cochain R B N n} (hg : g ∈ triCoboundaries M n) :
    cochainEmbed C (T := T) N n g ∈ (tensorBimodule C M).hochschildCoboundaries n := by
  cases n with
  | zero =>
    rw [triCoboundaries_zero, Submodule.mem_bot] at hg
    simp [hg]
  | succ n =>
    rcases (mem_triCoboundaries_succ_iff M).mp hg with ⟨f, rfl⟩
    exact ((tensorBimodule C M).mem_hochschildCoboundaries_succ_iff).mpr
      ⟨cochainEmbed C (T := T) N n f, hochschildCoboundary_cochainEmbed C M n f⟩

/-- The categorical tri-dendriform cochain complex $C^\bullet_{\mathrm{tri}}(B, N)$ in
`CochainComplex (ModuleCat R) ℕ` associated to `M : Bimodule T N`, with degree-$n$ object
`ModuleCat.of R (Cochain R B N n)` and differential `ModuleCat.ofHom (coboundary M n)`. -/
noncomputable def triCochainComplex {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (Cochain R B N n))
    (fun n ↦ ModuleCat.ofHom (coboundary M n))
    fun n ↦ ModuleCat.hom_ext (coboundary_comp_coboundary M n)

/-- Canonical identification of the degree-$n$ object of `triCochainComplex M` with
`ModuleCat.of R (Cochain R B N n)`. -/
noncomputable def triCochainComplexXIso {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (n : ℕ) :
    (triCochainComplex M).X n ≅ ModuleCat.of R (Cochain R B N n) :=
  Iso.refl _

/-- Under `triCochainComplexXIso`, the differential $d^n : C^n \to C^{n+1}$ of
`triCochainComplex M` is `ModuleCat.ofHom (coboundary M n)`. -/
@[reassoc, elementwise]
theorem triCochainComplex_d {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    (triCochainComplex M).d n (n + 1) ≫ (triCochainComplexXIso M (n + 1)).hom =
      (triCochainComplexXIso M n).hom ≫ ModuleCat.ofHom (coboundary M n) := by
  simp [triCochainComplex, triCochainComplexXIso]

/-- The degree-$n$ tri-dendriform cohomology module $H^n_{\mathrm{tri}}(B, N)$ of a tri-dendriform
$R$-algebra $B$ with coefficients in `M : Bimodule T N`, defined as the $n$-th cohomology of
`triCochainComplex M`. -/
noncomputable abbrev triCohomology {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    ModuleCat R :=
  (triCochainComplex M).homology n

private theorem mem_triCocycles_iff_complex {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (n : ℕ) (g : Cochain R B N n) :
    g ∈ triCocycles M n ↔
      (triCochainComplex M).d n (n + 1) ((triCochainComplexXIso M n).inv g) = 0 := by
  rw [mem_triCocycles_iff, (triCochainComplex M).moduleCat_d_inv_eq_zero_iff
    (coboundary M) (triCochainComplex_d M)]

private theorem mem_triCoboundaries_iff_complex {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (n : ℕ) (g : Cochain R B N n) :
    g ∈ triCoboundaries M n ↔
      ∃ y : (triCochainComplex M).X ((ComplexShape.up ℕ).prev n),
        (triCochainComplex M).d ((ComplexShape.up ℕ).prev n) n y =
          (triCochainComplexXIso M n).inv g :=
  (triCochainComplex M).moduleCat_mem_iff_exists_d_eq_inv
    (triCoboundaries M) (coboundary M) (triCochainComplex_d M)
    (triCoboundaries_zero M) (triCoboundaries_succ M) n g

/-- The $R$-linear cohomology class map $Z^n_{\mathrm{tri}}(B, N) \to_R H^n_{\mathrm{tri}}(B, N)$
sending a degree-$n$ tri-dendriform cocycle to its cohomology class in `triCohomology M n`. -/
noncomputable def triCohomologyMk {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    triCocycles M n →ₗ[R] triCohomology M n :=
  (triCochainComplex M).moduleCatCohomologyClassOfIso
    (Cochain R B N) (triCocycles M) (triCochainComplexXIso M)
    (mem_triCocycles_iff_complex M) n

/-- Compatibility of `triCohomologyMk` with the categorical projection
`HomologicalComplex.homologyπ`. -/
theorem triCohomologyMk_eq_homologyπ {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (g : triCocycles M n) (z : (triCochainComplex M).cycles n)
    (hz : (triCochainComplexXIso M n).hom ((triCochainComplex M).iCycles n z) = g) :
    triCohomologyMk M n g = (triCochainComplex M).homologyπ n z :=
  (triCochainComplex M).moduleCatCohomologyClassOfIso_eq_homologyπ
    (Cochain R B N) (triCocycles M) (triCochainComplexXIso M)
    (mem_triCocycles_iff_complex M) g z hz

/-- Every tri-dendriform cohomology class is represented by a tri-dendriform cocycle. -/
theorem triCohomologyMk_surjective {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    Function.Surjective (triCohomologyMk M n) :=
  (triCochainComplex M).moduleCatCohomologyClassOfIso_surjective
    (Cochain R B N) (triCocycles M) (triCochainComplexXIso M)
    (mem_triCocycles_iff_complex M) n

/-- A tri-dendriform cocycle represents the zero cohomology class if and only if it is a
tri-dendriform coboundary. -/
@[simp]
theorem triCohomologyMk_eq_zero_iff {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (g : triCocycles M n) :
    triCohomologyMk M n g = 0 ↔ (g : Cochain R B N n) ∈ triCoboundaries M n :=
  (triCochainComplex M).moduleCatCohomologyClassOfIso_eq_zero_iff
    (Cochain R B N) (triCocycles M) (triCoboundaries M) (triCochainComplexXIso M)
    (mem_triCocycles_iff_complex M) (mem_triCoboundaries_iff_complex M) n g

/-- Two tri-dendriform cocycles represent the same cohomology class if and only if their difference
is a tri-dendriform coboundary. -/
theorem triCohomologyMk_eq_iff {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (g₁ g₂ : triCocycles M n) :
    triCohomologyMk M n g₁ = triCohomologyMk M n g₂ ↔
      (g₁ : Cochain R B N n) - g₂ ∈ triCoboundaries M n :=
  (triCochainComplex M).moduleCatCohomologyClassOfIso_eq_iff
    (Cochain R B N) (triCocycles M) (triCoboundaries M) (triCochainComplexXIso M)
    (mem_triCocycles_iff_complex M) (mem_triCoboundaries_iff_complex M) n g₁ g₂

end TriCochainComplex

end Papers.arxiv_2512_19322
