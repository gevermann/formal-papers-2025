module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Papers.arxiv_2506_12341.CocycleProperties

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Additive Free-Magma Cocycle Construction

First stage of the recursive cocycle construction on a left brace $H$ with finite abelian
multiplicative group $(H, \times)$ via the free additive magma
$\mathcal{M}_Z = \mathrm{FreeAddMagma}(\mathrm{Fin}\,n)$: canonical additive projection
$\pi_Z$, multiplicity map `wordCountZ`, recursive map $f_1 : Y \times \mathcal{M}_Z \to I$,
commutativity and associativity on $\mathcal{M}_Z$, explicit evaluation formulas `[2.16]`–`[2.18]`
on generator-count tuples, characterization `[2.19]` of factorization through $Y \times H$, the
induced map `f1Induced`, its $\alpha$-quasi-linearity, and nontrivial separation witnesses.

## Main declarations

- `piZ`, `f1Magma`, `f1MagmaG`, `f1Magma_add_comm`, `f1Magma_add_assoc`: canonical additive magma
  projection $\pi_Z : \mathcal{M}_Z \to H$, recursive map $f_1 : Y \times \mathcal{M}_Z \to I$,
  and its commutativity and associativity.
- `wordCountZ`, `f1Magma_eq_of_wordCountZ_eq`, `f1OnCounts`, `f1OnCounts_single_of_lt`,
  `f1OnCounts_eq_sum_single`, `f1OnCounts_single_period`, `quasiLinearAt_eq_quasiLinearEval`:
  factorization of $f_1$ through multiplicity vectors, explicit evaluation identities
  `[2.16]`–`[2.18]`, and pointwise $\alpha$-quasi-linear determination.
- `f1Magma_factors_iff`, `f1Induced`, `f1Induced_piZ`, `isAlphaQuasiLinear_f1Induced`,
  `exists_nontrivial_f1Magma_factors`, `exists_nontrivial_f1Magma_not_factors`: necessary and
  sufficient condition `[2.19]` for $f_1$ to factor through $Y \times H$, the induced map
  $f_1 : Y \times H \to I$, its $\alpha$-quasi-linearity, and nontrivial witnesses.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 2.2.2
(`Construction of cocycles`, lines 804–924):
- Definition (`\label{def de f_{1r}}`) & Remark:
  `piZ`, `f1Magma`, `f1MagmaG`, `f1Magma_add`.
- Proposition: `f1Magma_add_assoc`,
  `f1Magma_add_comm`.
- Corollary & Proposition (`\label{casi dependencia de f}`,
  `[2.16]`–`[2.18]`): `wordCountZ`, `f1Magma_eq_of_wordCountZ_eq`, `f1OnCounts`,
  `f1OnCounts_single_of_lt`, `f1OnCounts_eq_sum_single`, `f1OnCounts_single_period`.
- Corollary (`\label{coro casi dependencia de f}`, `[2.19]`), Notation, & Remark:
  `f1Magma_factors_iff`, `f1Induced`, `f1Induced_piZ`, `isAlphaQuasiLinear_f1Induced`.

## Formalization Notes

None.
-/

public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section Helpers

private lemma sigma_zero_left {A : Type*} [LeftBrace A] (b : A) : sigma (0 : A) b = b := by
  rw [LeftBrace.sigma_apply, ← LeftBrace.one_eq_zero, inv_one, LeftBrace.lambda_one_apply]

private lemma sigma_zero_right {A : Type*} [LeftBrace A] (a : A) : sigma a (0 : A) = 0 := by
  rw [LeftBrace.sigma_apply, map_zero]

private lemma sigma_mul {A : Type*} [LeftBrace A] (a b c : A) :
    sigma (a * b) c = sigma b (sigma a c) := by
  rw [LeftBrace.sigma_apply, LeftBrace.sigma_apply, LeftBrace.sigma_apply, mul_inv_rev,
    LeftBrace.lambda_mul_apply]

private lemma sigma_nsmul {A : Type*} [LeftBrace A] (h : A) (k : ℕ) (l : A) :
    sigma h (k • l) = k • sigma h l :=
  map_nsmul (AddMonoidHom.mk' (sigma h) (LeftBrace.sigma_add_right h)) k l

private lemma sigma_sum {A ι : Type*} [LeftBrace A] (h : A) (s : Finset ι) (g : ι → A) :
    sigma h (∑ i ∈ s, g i) = ∑ i ∈ s, sigma h (g i) :=
  map_sum (AddMonoidHom.mk' (sigma h) (LeftBrace.sigma_add_right h)) g s


private lemma nsmul_addBasis_eq {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : ℕ) (i : Fin n) :
    k • addBasis eAdd i = eAdd (Pi.single i (k : ZMod (d i))) := by
  apply eAdd.symm.injective
  rw [addBasis_apply, map_nsmul, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma d_nsmul_addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) : d i • addBasis eAdd i = 0 := by
  rw [nsmul_addBasis_eq, ZMod.natCast_self, Pi.single_zero, map_zero]

private lemma stdSymmCocycleOn_zero_left {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (0, x) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 x).1

private lemma stdSymmCocycleOn_zero_right {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (x, 0) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 x).2

private lemma stdSymmCocycleOn_comm {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x y : H) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (x, y) = (stdSymmCocycleOn eAdd hd γ).1.1 (y, x) :=
  (AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).2 x y

private lemma stdSymmCocycleOn_cocycle {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x y z : H) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (x, y) + (stdSymmCocycleOn eAdd hd γ).1.1 (x + y, z) =
      (stdSymmCocycleOn eAdd hd γ).1.1 (y, z) + (stdSymmCocycleOn eAdd hd γ).1.1 (x, y + z) := by
  have h := (AddGroup.mem_harrisonTwoCocycles_iff.mp (stdSymmCocycleOn eAdd hd γ).2) x y z
  exact sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel)

private lemma finset_sum_nsmul {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → ℕ)
    (x : M) : (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_nsmul, ih]

private def countsToList {m : ℕ} (c : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i ↦ List.replicate (c i) i)

private lemma flatMap_replicate_count {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    ∀ l : List (Fin m),
      (l.flatMap (fun k ↦ List.replicate (c k) k)).count i =
        (l.map (fun k ↦ if k = i then c k else 0)).sum
  | [] => rfl
  | k :: l => by
    rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons,
      flatMap_replicate_count c i l]
    congr 1; by_cases hki : k = i
    · subst hki; simp
    · rw [List.count_replicate]; simp [hki]

private lemma countsToList_count {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    (countsToList c).count i = c i := by
  rw [countsToList, flatMap_replicate_count, ← Fin.sum_univ_def]; simp

private lemma countsToList_zero {m : ℕ} : countsToList (0 : Fin m → ℕ) = [] := by
  simp [countsToList]

private lemma flatMap_replicate_map_sum {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin m → M)
    (c : Fin m → ℕ) :
    ∀ l : List (Fin m),
      ((l.flatMap (fun k ↦ List.replicate (c k) k)).map g).sum =
        (l.map (fun k ↦ c k • g k)).sum
  | [] => rfl
  | k :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      flatMap_replicate_map_sum g c l]; simp

private lemma countsToList_map_sum {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin m → M)
    (c : Fin m → ℕ) : ((countsToList c).map g).sum = ∑ i : Fin m, c i • g i := by
  rw [countsToList, flatMap_replicate_map_sum, ← Fin.sum_univ_def]

private lemma sum_pi_single_smul_addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) (lam : ℕ) :
    (∑ k : Fin n, (Pi.single (M := fun _ : Fin n ↦ ℕ) i lam k) • addBasis eAdd k) =
      lam • addBasis eAdd i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; rw [Pi.single_eq_of_ne hki, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma reduceCountsMod {m : ℕ} {Q : Type*} (p : Fin m → ℕ) {F : (Fin m → ℕ) → Q}
    (hstep : ∀ (i : Fin m) (c' : Fin m → ℕ), F (Pi.single i (p i) + c') = F c')
    (c : Fin m → ℕ) : F c = F (fun i ↦ c i % p i) := by
  have hmul : ∀ (i : Fin m) (q : ℕ) (c' : Fin m → ℕ),
      F (Pi.single i (q * p i) + c') = F c' := fun i q ↦ by
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro c'
      have hsp : Pi.single (M := fun _ : Fin m ↦ ℕ) i ((q + 1) * p i) + c' =
          Pi.single i (p i) + (Pi.single i (q * p i) + c') := by
        rw [← add_assoc, ← Pi.single_add, add_mul, one_mul, add_comm (p i)]
      rw [hsp, hstep, ih]
  have hred : ∀ k ≤ m, ∀ c' : Fin m → ℕ,
      F ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
        Pi.single i ((c i / p i) * p i)) + c') = F c' := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk c'
      let i₀ : Fin m := ⟨k, hk⟩
      have hsplit : Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i₀]; omega
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by simp [i₀]
      rw [hsplit, Finset.sum_insert hnotmem, add_assoc, hmul, ih (by omega)]
  have hcdecomp : c = (∑ i : Fin m, Pi.single i ((c i / p i) * p i)) + fun i ↦ c i % p i := by
    ext i; simp [mul_comm (c i / p i) (p i), Nat.div_add_mod]
  have huniv : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
  have h1 := hred m le_rfl (fun i ↦ c i % p i)
  rwa [huniv, ← hcdecomp] at h1

private def toListZ {α : Type*} : FreeAddMagma α → List α
  | .of x => [x]
  | .add x y => toListZ x ++ toListZ y


private def repeatAddOf {α : Type*} (x : α) : ℕ → FreeAddMagma α
  | 0 => .of x
  | 1 => .of x
  | k + 2 => .of x + repeatAddOf x (k + 1)


end Helpers

section MagmaProjections

/-- Canonical additive magma homomorphism $\pi_Z : \mathrm{FreeAddMagma}(\mathrm{Fin}\,n) \to H$
sending generator $i$ to $e_i = \mathrm{addBasis}\;e_{\mathrm{add}}\;i$. -/
def piZ {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) : FreeAddMagma (Fin n) →ₙ+ H :=
  FreeAddMagma.lift (addBasis eAdd)

/-- Definitional equality for `piZ`. -/
theorem piZ_def {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) : piZ eAdd = FreeAddMagma.lift (addBasis eAdd) := by rfl

@[simp, grind =]
theorem piZ_of {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) :
    piZ eAdd (FreeAddMagma.of i) = addBasis eAdd i := by rfl

/-- Generator-multiplicity homomorphism $\mathrm{wordCountZ} :
\mathrm{FreeAddMagma}(\mathrm{Fin}\,n) \to_{\mathrm{n}+} (\mathrm{Fin}\,n \to \mathbb{N})$ whose
nonzero image realizes the free abelian semigroup $\mathcal{AS}_Z$. -/
def wordCountZ {n : ℕ} : FreeAddMagma (Fin n) →ₙ+ (Fin n → ℕ) :=
  FreeAddMagma.lift (fun i ↦ Pi.single i 1)

/-- Definitional equality for `wordCountZ`. -/
theorem wordCountZ_def {n : ℕ} :
    wordCountZ (n := n) = FreeAddMagma.lift (fun i ↦ Pi.single i 1) := by rfl

@[simp, grind =]
theorem wordCountZ_of {n : ℕ} (i : Fin n) : wordCountZ (FreeAddMagma.of i) = Pi.single i 1 := by
  rfl


private lemma toListZ_count_eq_wordCountZ {n : ℕ} (w : FreeAddMagma (Fin n)) (i : Fin n) :
    (toListZ w).count i = wordCountZ w i := by
  induction w with
  | ih1 k =>
    change (if k == i then 1 else 0) = Pi.single (M := fun _ : Fin n ↦ ℕ) k 1 i
    by_cases hik : i = k
    · subst hik; simp
    · rw [Pi.single_eq_of_ne hik]; simp [Ne.symm hik]
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change (toListZ w₁ ++ toListZ w₂).count i = (wordCountZ w₁ + wordCountZ w₂) i
    rw [List.count_append, Pi.add_apply, ih₁, ih₂]

private lemma toListZ_map_sum_eq_piZ {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (w : FreeAddMagma (Fin n)) :
    ((toListZ w).map (addBasis eAdd)).sum = piZ eAdd w := by
  induction w with
  | ih1 i => exact add_zero (addBasis eAdd i)
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change ((toListZ w₁ ++ toListZ w₂).map (addBasis eAdd)).sum = piZ eAdd (w₁ + w₂)
    rw [List.map_append, List.sum_append, ih₁, ih₂, map_add]

private lemma piZ_eq_sum_wordCountZ {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (w : FreeAddMagma (Fin n)) :
    piZ eAdd w = ∑ i : Fin n, wordCountZ w i • addBasis eAdd i := by
  induction w with
  | ih1 i => rw [piZ_of, wordCountZ_of, sum_pi_single_smul_addBasis, one_smul]
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, add_nsmul]

private lemma wordCountZ_repeatAddOf {n : ℕ} (i : Fin n) :
    ∀ {k : ℕ}, 1 ≤ k → wordCountZ (repeatAddOf i k) = Pi.single i k
  | 1, _ => rfl
  | k + 2, _ => by
    change wordCountZ (FreeAddMagma.of i + repeatAddOf i (k + 1)) = Pi.single i (k + 2)
    rw [map_add, wordCountZ_of, wordCountZ_repeatAddOf i (by omega), ← Pi.single_add]
    congr 1; omega


end MagmaProjections

section FreeMagmaDefs

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ}

/-- Recursive map $f_1 : \mathrm{Fin}\,s \to \mathrm{FreeAddMagma}(\mathrm{Fin}\,n) \to I$
constructed from $f_{11} : \mathrm{Fin}\,s \to \mathrm{Fin}\,n \to I$ and
$\alpha = \mathrm{stdSymmCocycleOn}\;e_{\mathrm{add}}\;hd\;\gamma$. -/
def f1Magma (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) : FreeAddMagma (Fin n) → I
  | .of i => f11 j i
  | .add w₁ w₂ =>
    f1Magma bd eAdd hd eMul γ f11 j w₁ + f1Magma bd eAdd hd eMul γ f11 j w₂ +
      (stdSymmCocycleOn eAdd hd γ).1.1
        (sigma (mulBasis eMul j) (piZ eAdd w₁), sigma (mulBasis eMul j) (piZ eAdd w₂)) -
      bd (mulBasis eMul j) ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₁, piZ eAdd w₂))

/-- Definitional equality for `f1Magma` on generators. -/
theorem f1Magma_def (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1Magma bd eAdd hd eMul γ f11 j (FreeAddMagma.of i) = f11 j i := by rfl

@[simp, grind =]
theorem f1Magma_of (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1Magma bd eAdd hd eMul γ f11 j (FreeAddMagma.of i) = f11 j i := by rfl

/-- Binary step map $G : \mathrm{Fin}\,s \to \mathcal{M}_Z \to \mathcal{M}_Z \to I$ accompanying
`f1Magma`. -/
def f1MagmaG (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w₁ w₂ : FreeAddMagma (Fin n)) : I :=
  f1Magma bd eAdd hd eMul γ f11 j (w₁ + w₂)

/-- Definitional equality for `f1MagmaG`. -/
theorem f1MagmaG_def (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) :
    f1MagmaG bd eAdd hd eMul γ f11 j =
      fun w₁ w₂ ↦ f1Magma bd eAdd hd eMul γ f11 j (w₁ + w₂) := by rfl

@[simp, grind =]
theorem f1MagmaG_apply (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w₁ w₂ : FreeAddMagma (Fin n)) :
    f1MagmaG bd eAdd hd eMul γ f11 j w₁ w₂ =
      f1Magma bd eAdd hd eMul γ f11 j w₁ + f1Magma bd eAdd hd eMul γ f11 j w₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (piZ eAdd w₁), sigma (mulBasis eMul j) (piZ eAdd w₂)) -
        bd (mulBasis eMul j) ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₁, piZ eAdd w₂)) := by
  rfl

/-- Quasi-linearity recursion identity `f1Magma ... j (w₁ + w₂) = f1MagmaG ... j w₁ w₂`. -/
@[simp, grind =]
theorem f1Magma_add (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w₁ w₂ : FreeAddMagma (Fin n)) :
    f1Magma bd eAdd hd eMul γ f11 j (w₁ + w₂) =
      f1Magma bd eAdd hd eMul γ f11 j w₁ + f1Magma bd eAdd hd eMul γ f11 j w₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (piZ eAdd w₁), sigma (mulBasis eMul j) (piZ eAdd w₂)) -
        bd (mulBasis eMul j) ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₁, piZ eAdd w₂)) := by
  rfl

/-- Commutativity of `f1Magma` on `FreeAddMagma (Fin n)` (`f_1(a_j, h + l) = f_1(a_j, l + h)`). -/
theorem f1Magma_add_comm (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w₁ w₂ : FreeAddMagma (Fin n)) :
    f1Magma bd eAdd hd eMul γ f11 j (w₁ + w₂) = f1Magma bd eAdd hd eMul γ f11 j (w₂ + w₁) := by
  rw [f1Magma_add, f1Magma_add,
    stdSymmCocycleOn_comm eAdd hd γ (sigma _ (piZ eAdd w₁)) (sigma _ (piZ eAdd w₂)),
    stdSymmCocycleOn_comm eAdd hd γ (piZ eAdd w₁) (piZ eAdd w₂)]
  abel

private def f1List (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) : List (Fin n) → I
  | [] => 0
  | i :: l =>
    let a := mulBasis eMul j
    let hl := (l.map (addBasis eAdd)).sum
    f11 j i + f1List bd eAdd hd eMul γ f11 j l +
      (stdSymmCocycleOn eAdd hd γ).1.1 (sigma a (addBasis eAdd i), sigma a hl) -
      bd a ((stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, hl))

/-- Induced map $f_1 : \mathrm{Fin}\,s \to (\mathrm{Fin}\,n \to \mathbb{N}) \to I$ on the free
abelian semigroup $\mathcal{AS}_Z$ of generator counts (extended by $0 \mapsto 0$). -/
def f1OnCounts (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (c : Fin n → ℕ) : I :=
  f1List bd eAdd hd eMul γ f11 j (countsToList c)

@[simp, grind =]
theorem f1OnCounts_zero (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) :
    f1OnCounts bd eAdd hd eMul γ f11 j 0 = 0 := by
  rw [f1OnCounts, countsToList_zero]; rfl

/-- Map $f_1 : \mathrm{Fin}\,s \to H \to I$ induced on $Y \times H$ via `[2.16]`–`[2.17]`
(`quasiLinearEval`). When `[2.19]` holds, `f1Induced_piZ` shows this factors `f1Magma` along `piZ`.
-/
def f1Induced (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (l : H) : I :=
  quasiLinearEval eAdd hd (mulBasis eMul j) l (γ, f11 j)

/-- Definitional equality for `f1Induced`. -/
theorem f1Induced_def (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) :
    f1Induced eAdd hd eMul γ f11 j =
      fun l ↦ quasiLinearEval eAdd hd (mulBasis eMul j) l (γ, f11 j) := by rfl

/-- Evaluation of `f1Induced` via `quasiLinearEval`. -/
theorem f1Induced_apply (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (l : H) :
    f1Induced eAdd hd eMul γ f11 j l =
      quasiLinearEval eAdd hd (mulBasis eMul j) l (γ, f11 j) := by rfl

@[simp, grind =]
theorem f1Induced_zero (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) :
    f1Induced eAdd hd eMul γ f11 j 0 = 0 := by
  rw [f1Induced_apply, quasiLinearEval_apply, map_zero]
  have hs3 : (∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
      (∑ i ∈ Finset.univ.filter (· < k),
          ((0 : ∀ i, ZMod (d i)) i).val • sigma (mulBasis eMul j) (addBasis eAdd i),
        ((0 : ∀ i, ZMod (d i)) k).val • sigma (mulBasis eMul j) (addBasis eAdd k))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Pi.zero_apply, ZMod.val_zero, zero_smul, stdSymmCocycleOn_zero_right]
  have hs1 : (∑ i : Fin n, ((0 : ∀ i, ZMod (d i)) i).val • f11 j i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Pi.zero_apply, ZMod.val_zero, zero_smul]
  have hs2 : (∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 ((0 : ∀ i, ZMod (d i)) i).val,
      (stdSymmCocycleOn eAdd hd γ).1.1
        (sigma (mulBasis eMul j) (addBasis eAdd i),
          ℓ • sigma (mulBasis eMul j) (addBasis eAdd i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hs3, hs1, hs2, add_zero, add_zero]

@[simp, grind =]
theorem f1Induced_eAdd_single_one (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1Induced eAdd hd eMul γ f11 j (eAdd (Pi.single i 1)) = f11 j i := by
  rw [f1Induced_apply, quasiLinearEval_apply, eAdd.symm_apply_apply]
  have h1val : (1 : ZMod (d i)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
  have hs1 :
      (∑ k : Fin n, (Pi.single (M := fun k ↦ ZMod (d k)) i 1 k).val • f11 j k) = f11 j i := by
    rw [Finset.sum_eq_single i]
    · simp [h1val]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs2 : (∑ k : Fin n, ∑ ℓ ∈ Finset.Ico 1 (Pi.single (M := fun k ↦ ZMod (d k)) i 1 k).val,
      (stdSymmCocycleOn eAdd hd γ).1.1
        (sigma (mulBasis eMul j) (addBasis eAdd k),
          ℓ • sigma (mulBasis eMul j) (addBasis eAdd k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [h1val]
    · simp [hki]
  have hs3 : (∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
      (∑ m ∈ Finset.univ.filter (· < k),
          (Pi.single (M := fun k ↦ ZMod (d k)) i 1 m).val •
            sigma (mulBasis eMul j) (addBasis eAdd m),
        (Pi.single (M := fun k ↦ ZMod (d k)) i 1 k).val •
          sigma (mulBasis eMul j) (addBasis eAdd k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      have h0 : (∑ m ∈ Finset.univ.filter (· < k),
          (Pi.single (M := fun k ↦ ZMod (d k)) k 1 m).val •
            sigma (mulBasis eMul j) (addBasis eAdd m)) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2.ne]
      rw [h0, stdSymmCocycleOn_zero_left]
    · rw [Pi.single_eq_of_ne hki, ZMod.val_zero, zero_smul, stdSymmCocycleOn_zero_right]
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-- Evaluation of `f1Induced` on `addBasis eAdd i`. -/
@[grind =]
theorem f1Induced_addBasis (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1Induced eAdd hd eMul γ f11 j (addBasis eAdd i) = f11 j i := by
  rw [addBasis_apply, f1Induced_eAdd_single_one]


end FreeMagmaDefs

section ActionTheorems

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable (hAct : LeftBrace.IsExtensionAction H I bd yl)
variable {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ}
include hAct

/-- Associativity of `f1Magma` on `FreeAddMagma (Fin n)`
(`f_1(a_j, (h + l) + m) = f_1(a_j, h + (l + m))`). -/
theorem f1Magma_add_assoc (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w₁ w₂ w₃ : FreeAddMagma (Fin n)) :
    f1Magma bd eAdd hd eMul γ f11 j (w₁ + w₂ + w₃) =
      f1Magma bd eAdd hd eMul γ f11 j (w₁ + (w₂ + w₃)) := by
  let a := mulBasis eMul j
  simp only [f1Magma_add, map_add (piZ eAdd), LeftBrace.sigma_add_right]
  have h1 := stdSymmCocycleOn_cocycle eAdd hd γ
    (sigma a (piZ eAdd w₁)) (sigma a (piZ eAdd w₂)) (sigma a (piZ eAdd w₃))
  have h2 := congrArg (bd a)
    (stdSymmCocycleOn_cocycle eAdd hd γ (piZ eAdd w₁) (piZ eAdd w₂) (piZ eAdd w₃))
  rw [hAct.bd_add, hAct.bd_add] at h2
  exact sub_eq_zero.mp (by
    calc _ = ((stdSymmCocycleOn eAdd hd γ).1.1 (sigma a (piZ eAdd w₁), sigma a (piZ eAdd w₂)) +
          (stdSymmCocycleOn eAdd hd γ).1.1
            (sigma a (piZ eAdd w₁) + sigma a (piZ eAdd w₂), sigma a (piZ eAdd w₃)) -
          ((stdSymmCocycleOn eAdd hd γ).1.1 (sigma a (piZ eAdd w₂), sigma a (piZ eAdd w₃)) +
            (stdSymmCocycleOn eAdd hd γ).1.1
              (sigma a (piZ eAdd w₁), sigma a (piZ eAdd w₂) + sigma a (piZ eAdd w₃)))) -
        (bd a ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₁, piZ eAdd w₂)) +
          bd a ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₁ + piZ eAdd w₂, piZ eAdd w₃)) -
          (bd a ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₂, piZ eAdd w₃)) +
            bd a ((stdSymmCocycleOn eAdd hd γ).1.1 (piZ eAdd w₁, piZ eAdd w₂ + piZ eAdd w₃)))) := by
          abel
      _ = 0 := by rw [h1, h2, sub_self, sub_self, sub_zero])

private lemma f1List_append (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (l₁ l₂ : List (Fin n)) :
    f1List bd eAdd hd eMul γ f11 j (l₁ ++ l₂) =
      f1List bd eAdd hd eMul γ f11 j l₁ + f1List bd eAdd hd eMul γ f11 j l₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) ((l₁.map (addBasis eAdd)).sum),
            sigma (mulBasis eMul j) ((l₂.map (addBasis eAdd)).sum)) -
        bd (mulBasis eMul j)
          ((stdSymmCocycleOn eAdd hd γ).1.1
            ((l₁.map (addBasis eAdd)).sum, (l₂.map (addBasis eAdd)).sum)) := by
  let a := mulBasis eMul j
  induction l₁ with
  | nil =>
    dsimp only [f1List, List.nil_append]
    rw [List.map_nil, List.sum_nil, sigma_zero_right, stdSymmCocycleOn_zero_left,
      stdSymmCocycleOn_zero_left, hAct.bd_zero_right, zero_add, add_zero, sub_zero]
  | cons i l₁ ih =>
    simp only [List.cons_append, f1List, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, LeftBrace.sigma_add_right, ih]
    have h1 := stdSymmCocycleOn_cocycle eAdd hd γ (sigma a (addBasis eAdd i))
      (sigma a ((l₁.map (addBasis eAdd)).sum)) (sigma a ((l₂.map (addBasis eAdd)).sum))
    have h2 := congrArg (bd a) (stdSymmCocycleOn_cocycle eAdd hd γ (addBasis eAdd i)
      ((l₁.map (addBasis eAdd)).sum) ((l₂.map (addBasis eAdd)).sum))
    rw [hAct.bd_add, hAct.bd_add] at h2
    exact sub_eq_zero.mp (by
      calc _ = ((stdSymmCocycleOn eAdd hd γ).1.1
              (sigma a ((l₁.map (addBasis eAdd)).sum), sigma a ((l₂.map (addBasis eAdd)).sum)) +
            (stdSymmCocycleOn eAdd hd γ).1.1
              (sigma a (addBasis eAdd i),
                sigma a ((l₁.map (addBasis eAdd)).sum) + sigma a ((l₂.map (addBasis eAdd)).sum)) -
            ((stdSymmCocycleOn eAdd hd γ).1.1
                (sigma a (addBasis eAdd i), sigma a ((l₁.map (addBasis eAdd)).sum)) +
              (stdSymmCocycleOn eAdd hd γ).1.1
                (sigma a (addBasis eAdd i) + sigma a ((l₁.map (addBasis eAdd)).sum),
                  sigma a ((l₂.map (addBasis eAdd)).sum)))) -
          (bd a ((stdSymmCocycleOn eAdd hd γ).1.1
              ((l₁.map (addBasis eAdd)).sum, (l₂.map (addBasis eAdd)).sum)) +
            bd a ((stdSymmCocycleOn eAdd hd γ).1.1
              (addBasis eAdd i, (l₁.map (addBasis eAdd)).sum + (l₂.map (addBasis eAdd)).sum)) -
            (bd a ((stdSymmCocycleOn eAdd hd γ).1.1
                (addBasis eAdd i, (l₁.map (addBasis eAdd)).sum)) +
              bd a ((stdSymmCocycleOn eAdd hd γ).1.1
                (addBasis eAdd i + (l₁.map (addBasis eAdd)).sum,
                  (l₂.map (addBasis eAdd)).sum)))) := by abel
        _ = 0 := by rw [← h1, ← h2, sub_self, sub_self, sub_zero])

private lemma f1List_singleton (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1List bd eAdd hd eMul γ f11 j [i] = f11 j i := by
  dsimp only [f1List]
  rw [List.map_nil, List.sum_nil, sigma_zero_right, stdSymmCocycleOn_zero_right,
    stdSymmCocycleOn_zero_right, hAct.bd_zero_right, add_zero, add_zero, sub_zero]

private lemma f1Magma_eq_f1List_toListZ (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w : FreeAddMagma (Fin n)) :
    f1Magma bd eAdd hd eMul γ f11 j w = f1List bd eAdd hd eMul γ f11 j (toListZ w) := by
  induction w with
  | ih1 i => exact (f1List_singleton hAct eAdd hd eMul γ f11 j i).symm
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change f1Magma bd eAdd hd eMul γ f11 j (w₁ + w₂) =
      f1List bd eAdd hd eMul γ f11 j (toListZ w₁ ++ toListZ w₂)
    rw [f1Magma_add, f1List_append hAct, ih₁, ih₂, toListZ_map_sum_eq_piZ, toListZ_map_sum_eq_piZ]

private lemma f1List_perm (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) {l₁ l₂ : List (Fin n)}
    (hp : l₁.Perm l₂) :
    f1List bd eAdd hd eMul γ f11 j l₁ = f1List bd eAdd hd eMul γ f11 j l₂ := by
  induction hp with
  | nil => rfl
  | cons i hp' ih =>
    rename_i a₁ a₂
    have hsum : (a₁.map (addBasis eAdd)).sum = (a₂.map (addBasis eAdd)).sum :=
      (hp'.map (addBasis eAdd)).sum_eq
    dsimp only [f1List]; rw [ih, hsum]
  | swap x y l =>
    have hp2 : ([y, x] : List (Fin n)).Perm [x, y] := List.Perm.swap x y []
    have hsum2 : (([y, x].map (addBasis eAdd)).sum) = (([x, y].map (addBasis eAdd)).sum) :=
      (hp2.map (addBasis eAdd)).sum_eq
    have hpair : f1List bd eAdd hd eMul γ f11 j [y, x] =
        f1List bd eAdd hd eMul γ f11 j [x, y] := by
      change f1List bd eAdd hd eMul γ f11 j ([y] ++ [x]) =
        f1List bd eAdd hd eMul γ f11 j ([x] ++ [y])
      rw [f1List_append hAct, f1List_append hAct]
      simp only [List.map_singleton, List.sum_singleton]
      rw [stdSymmCocycleOn_comm eAdd hd γ (sigma _ (addBasis eAdd y)) (sigma _ (addBasis eAdd x)),
        stdSymmCocycleOn_comm eAdd hd γ (addBasis eAdd y) (addBasis eAdd x)]
      abel
    change f1List bd eAdd hd eMul γ f11 j ([y, x] ++ l) =
      f1List bd eAdd hd eMul γ f11 j ([x, y] ++ l)
    rw [f1List_append hAct, f1List_append hAct, hpair, hsum2]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Factorization of `f1Magma` through generator-multiplicity vectors (`\mathcal{AS}_Z`): two words
in `FreeAddMagma (Fin n)` with equal `wordCountZ` have the same `f1Magma` value. -/
theorem f1Magma_eq_of_wordCountZ_eq (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) {w₁ w₂ : FreeAddMagma (Fin n)}
    (hc : wordCountZ w₁ = wordCountZ w₂) :
    f1Magma bd eAdd hd eMul γ f11 j w₁ = f1Magma bd eAdd hd eMul γ f11 j w₂ := by
  rw [f1Magma_eq_f1List_toListZ hAct, f1Magma_eq_f1List_toListZ hAct]
  refine f1List_perm hAct eAdd hd eMul γ f11 j (List.perm_iff_count.mpr fun i ↦ ?_)
  rw [toListZ_count_eq_wordCountZ, toListZ_count_eq_wordCountZ, hc]

/-- `f1OnCounts` factors `f1Magma` along `wordCountZ`. -/
theorem f1OnCounts_wordCountZ (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (w : FreeAddMagma (Fin n)) :
    f1OnCounts bd eAdd hd eMul γ f11 j (wordCountZ w) = f1Magma bd eAdd hd eMul γ f11 j w := by
  rw [f1OnCounts, f1Magma_eq_f1List_toListZ hAct]
  refine f1List_perm hAct eAdd hd eMul γ f11 j (List.perm_iff_count.mpr fun i ↦ ?_)
  rw [countsToList_count, toListZ_count_eq_wordCountZ]

/-- Quasi-linearity of `f1OnCounts` on arbitrary multiplicity vectors $c_1, c_2 : \mathrm{Fin}\,n
\to \mathbb{N}$. -/
theorem f1OnCounts_add (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (c₁ c₂ : Fin n → ℕ) :
    f1OnCounts bd eAdd hd eMul γ f11 j (c₁ + c₂) =
      f1OnCounts bd eAdd hd eMul γ f11 j c₁ + f1OnCounts bd eAdd hd eMul γ f11 j c₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (∑ i : Fin n, c₁ i • addBasis eAdd i),
            sigma (mulBasis eMul j) (∑ i : Fin n, c₂ i • addBasis eAdd i)) -
        bd (mulBasis eMul j)
          ((stdSymmCocycleOn eAdd hd γ).1.1
            (∑ i : Fin n, c₁ i • addBasis eAdd i, ∑ i : Fin n, c₂ i • addBasis eAdd i)) := by
  have hp : (countsToList (c₁ + c₂)).Perm (countsToList c₁ ++ countsToList c₂) :=
    List.perm_iff_count.mpr fun i ↦ by
      rw [countsToList_count, List.count_append, countsToList_count, countsToList_count,
        Pi.add_apply]
  rw [f1OnCounts, f1List_perm hAct eAdd hd eMul γ f11 j hp, f1List_append hAct,
    countsToList_map_sum, countsToList_map_sum]; rfl

/-- Evaluation of `f1OnCounts` on a single generator `Pi.single i 1`. -/
theorem f1OnCounts_single_one (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1OnCounts bd eAdd hd eMul γ f11 j (Pi.single i 1) = f11 j i := by
  simpa only [wordCountZ_of, f1Magma_of] using
    f1OnCounts_wordCountZ hAct eAdd hd eMul γ f11 j (FreeAddMagma.of i)

private lemma counts_single_of_lt (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {h : H} {F : (Fin n → ℕ) → I} (hF0 : F 0 = 0)
    (hFadd : ∀ c₁ c₂ : Fin n → ℕ,
      F (c₁ + c₂) = F c₁ + F c₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (∑ i : Fin n, c₁ i • addBasis eAdd i),
            sigma h (∑ i : Fin n, c₂ i • addBasis eAdd i)) -
        bd h ((stdSymmCocycleOn eAdd hd γ).1.1
          (∑ i : Fin n, c₁ i • addBasis eAdd i, ∑ i : Fin n, c₂ i • addBasis eAdd i)))
    (i : Fin n) {lam : ℕ} (hlam : lam < d i) :
    F (Pi.single i lam) = lam • F (Pi.single i 1) +
      ∑ ℓ ∈ Finset.Ico 1 lam, (stdSymmCocycleOn eAdd hd γ).1.1
        (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) := by
  induction lam with
  | zero => rw [Pi.single_zero, hF0]; simp
  | succ lam ih =>
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp
    · have h1lam : 1 ≤ lam := Nat.pos_of_ne_zero hlam0
      have hα0 : (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, lam • addBasis eAdd i) = 0 := by
        have : NeZero (d i) := ⟨by have := hd i; omega⟩
        have h1val : (1 : ZMod (d i)).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
        have hlval : (lam : ZMod (d i)).val = lam := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [nsmul_addBasis_eq, addBasis_apply]
        exact stdSymmCocycleOn_apply_single_of_lt eAdd hd γ i (by rw [h1val, hlval]; omega)
      have hsp : Pi.single (M := fun _ : Fin n ↦ ℕ) i (lam + 1) =
          Pi.single i 1 + Pi.single i lam := by rw [← Pi.single_add, add_comm]
      rw [hsp, hFadd, sum_pi_single_smul_addBasis, sum_pi_single_smul_addBasis, one_smul, hα0,
        hAct.bd_zero_right, sub_zero, ih (by omega), sigma_nsmul, Finset.sum_Ico_succ_top h1lam,
        succ_nsmul']
      abel

private lemma counts_eq_sum_single (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {h : H} {F : (Fin n → ℕ) → I} (hF0 : F 0 = 0)
    (hFadd : ∀ c₁ c₂ : Fin n → ℕ,
      F (c₁ + c₂) = F c₁ + F c₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (∑ i : Fin n, c₁ i • addBasis eAdd i),
            sigma h (∑ i : Fin n, c₂ i • addBasis eAdd i)) -
        bd h ((stdSymmCocycleOn eAdd hd γ).1.1
          (∑ i : Fin n, c₁ i • addBasis eAdd i, ∑ i : Fin n, c₂ i • addBasis eAdd i)))
    (lam : Fin n → ℕ) :
    F lam = ∑ i : Fin n, F (Pi.single i (lam i)) +
      ∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
        (∑ i ∈ Finset.univ.filter (· < k), lam i • sigma h (addBasis eAdd i),
          lam k • sigma h (addBasis eAdd k)) := by
  suffices ∀ m ≤ n,
      F (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), Pi.single i (lam i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), F (Pi.single i (lam i)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m),
            (stdSymmCocycleOn eAdd hd γ).1.1
              (∑ i ∈ Finset.univ.filter (· < k), lam i • sigma h (addBasis eAdd i),
                lam k • sigma h (addBasis eAdd k)) by
    have huniv : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by ext i; simp
    have hlam_eq : (∑ i : Fin n, Pi.single i (lam i)) = lam := by ext i; simp
    simpa only [huniv, hlam_eq] using this n le_rfl
  intro m; induction m with
  | zero => intro _; simp [hF0]
  | succ m ih =>
    intro hm
    let k₀ : Fin n := ⟨m, hm⟩
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
        insert k₀ (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, k₀]; omega
    have hnotmem : k₀ ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by simp [k₀]
    have hfilt : Finset.univ.filter (· < k₀) = Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by
      ext i; simp [Fin.lt_def, k₀]
    let cL : Fin n → ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), Pi.single i (lam i)
    let cR : Fin n → ℕ := Pi.single k₀ (lam k₀)
    have hsumL : (∑ i : Fin n, cL i • addBasis eAdd i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lam i • addBasis eAdd i := by
      simp only [cL, Finset.sum_apply, finset_sum_nsmul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ sum_pi_single_smul_addBasis eAdd i (lam i)
    have hsumR : (∑ i : Fin n, cR i • addBasis eAdd i) = lam k₀ • addBasis eAdd k₀ :=
      sum_pi_single_smul_addBasis eAdd k₀ (lam k₀)
    let L : H := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lam i • addBasis eAdd i
    let R : H := lam k₀ • addBasis eAdd k₀
    have hdisj : ∀ r' : Fin n, eAdd.symm R r' = 0 ∨ eAdd.symm L r' = 0 := fun r' ↦ by
      by_cases hjk : r' < k₀
      · left; dsimp only [R]; rw [nsmul_addBasis_eq, eAdd.symm_apply_apply,
          Pi.single_eq_of_ne (ne_of_lt hjk)]
      · right; dsimp only [L]; rw [map_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ by
          have him : i < k₀ := by simpa [Fin.lt_def, k₀] using (Finset.mem_filter.mp hi).2
          rw [nsmul_addBasis_eq, eAdd.symm_apply_apply,
            Pi.single_eq_of_ne (lt_of_lt_of_le him (not_lt.mp hjk)).ne']
    have hα0 : (stdSymmCocycleOn eAdd hd γ).1.1 (R, L) = 0 :=
      stdSymmCocycleOn_apply_disjoint eAdd hd γ hdisj
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    change F (cR + cL) = _
    rw [hFadd, hsumR, hsumL, show lam k₀ • addBasis eAdd k₀ = R from rfl,
      show (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), lam i • addBasis eAdd i) = L
        from rfl,
      hα0, hAct.bd_zero_right, sub_zero, ih (by omega)]
    simp only [cR, L, R, sigma_sum, sigma_nsmul, hfilt]
    rw [stdSymmCocycleOn_comm eAdd hd γ (lam k₀ • sigma h (addBasis eAdd k₀))]; abel

/-- Identity `[2.16]`: evaluation of $f_1(a_j, \lambda e_i)$ for
$0 \le \lambda < d_i$. -/
theorem f1OnCounts_single_of_lt (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n)
    {lam : ℕ} (hlam : lam < d i) :
    f1OnCounts bd eAdd hd eMul γ f11 j (Pi.single i lam) =
      lam • f11 j i + ∑ ℓ ∈ Finset.Ico 1 lam,
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            ℓ • sigma (mulBasis eMul j) (addBasis eAdd i)) := by
  simpa only [f1OnCounts_single_one hAct] using
    counts_single_of_lt hAct eAdd hd (f1OnCounts_zero bd eAdd hd eMul γ f11 j)
      (f1OnCounts_add hAct eAdd hd eMul γ f11 j) i hlam

/-- Identity `[2.17]`: evaluation of $f_1(a_j, \sum_i \lambda_i e_i)$
in terms of single-generator terms $f_1(a_j, \lambda_i e_i)$. -/
theorem f1OnCounts_eq_sum_single (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (lam : Fin n → ℕ) :
    f1OnCounts bd eAdd hd eMul γ f11 j lam =
      ∑ i : Fin n, f1OnCounts bd eAdd hd eMul γ f11 j (Pi.single i (lam i)) +
        ∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
          (∑ i ∈ Finset.univ.filter (· < k),
              lam i • sigma (mulBasis eMul j) (addBasis eAdd i),
            lam k • sigma (mulBasis eMul j) (addBasis eAdd k)) :=
  counts_eq_sum_single hAct eAdd hd (f1OnCounts_zero bd eAdd hd eMul γ f11 j)
    (f1OnCounts_add hAct eAdd hd eMul γ f11 j) lam

/-- Identity `[2.18]`: evaluation of $f_1(a_j, d_i e_i)$ on the period
multiple $d_i$ of generator $i$. -/
theorem f1OnCounts_single_period (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (i : Fin n) :
    f1OnCounts bd eAdd hd eMul γ f11 j (Pi.single i (d i)) =
      d i • f11 j i + ∑ k ∈ Finset.Ico 1 (d i),
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
        bd (mulBasis eMul j) (γ i) := by
  have hdi : 2 ≤ d i := hd i
  have hsp : Pi.single (M := fun _ : Fin n ↦ ℕ) i (d i) =
      Pi.single i 1 + Pi.single i (d i - 1) := by
    rw [← Pi.single_add, show 1 + (d i - 1) = d i by omega]
  have hαγ : (stdSymmCocycleOn eAdd hd γ).1.1
      (addBasis eAdd i, (d i - 1) • addBasis eAdd i) = γ i := by
    rw [nsmul_addBasis_eq, addBasis_apply]; exact stdSymmCocycleOn_apply_single_pred eAdd hd γ i
  rw [hsp, f1OnCounts_add hAct, sum_pi_single_smul_addBasis, sum_pi_single_smul_addBasis,
    one_smul, hαγ, f1OnCounts_single_one hAct,
    f1OnCounts_single_of_lt hAct eAdd hd eMul γ f11 j i (by omega), sigma_nsmul]
  have hdi1 : d i = (d i - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d i)).symm
  conv_rhs => rw [hdi1, succ_nsmul', Finset.sum_Ico_succ_top (by omega : 1 ≤ d i - 1)]
  abel

private lemma f1OnCounts_eq_f1Induced_of_cond (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    {γ : Fin n → I} {f11 : Fin s → Fin n → I}
    (hcond : ∀ (j : Fin s) (i : Fin n),
      d i • f11 j i + ∑ k ∈ Finset.Ico 1 (d i),
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
        bd (mulBasis eMul j) (γ i) = 0)
    (j : Fin s) (c : Fin n → ℕ) :
    f1OnCounts bd eAdd hd eMul γ f11 j c =
      f1Induced eAdd hd eMul γ f11 j (∑ i : Fin n, c i • addBasis eAdd i) := by
  have hstep : ∀ (i : Fin n) (c' : Fin n → ℕ),
      f1OnCounts bd eAdd hd eMul γ f11 j (Pi.single i (d i) + c') =
        f1OnCounts bd eAdd hd eMul γ f11 j c' := fun i c' ↦ by
    rw [f1OnCounts_add hAct, f1OnCounts_single_period hAct, hcond j i,
      sum_pi_single_smul_addBasis, d_nsmul_addBasis, sigma_zero_right,
      stdSymmCocycleOn_zero_left, stdSymmCocycleOn_zero_left, hAct.bd_zero_right,
      zero_add, add_zero, sub_zero]
  rw [reduceCountsMod d hstep c]
  let l := ∑ i : Fin n, c i • addBasis eAdd i
  have hval : ∀ i : Fin n, (eAdd.symm l i).val = c i % d i := fun i ↦ by
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    have hl : eAdd.symm l i = (c i : ZMod (d i)) := by
      dsimp only [l]; rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [nsmul_addBasis_eq, eAdd.symm_apply_apply, Pi.single_eq_same]
      · intro k _ hki
        rw [nsmul_addBasis_eq, eAdd.symm_apply_apply, Pi.single_eq_of_ne hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hl, ZMod.val_natCast]
  have hfn : (fun i : Fin n ↦ c i % d i) = fun i ↦ (eAdd.symm l i).val :=
    funext fun i ↦ (hval i).symm
  rw [hfn, f1OnCounts_eq_sum_single hAct, show (∑ i : Fin n, c i • addBasis eAdd i) = l from rfl,
    f1Induced_apply, quasiLinearEval_apply]
  have hterm : ∀ i : Fin n,
      f1OnCounts bd eAdd hd eMul γ f11 j (Pi.single i (eAdd.symm l i).val) =
        (eAdd.symm l i).val • f11 j i + ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val,
          (stdSymmCocycleOn eAdd hd γ).1.1
            (sigma (mulBasis eMul j) (addBasis eAdd i),
              ℓ • sigma (mulBasis eMul j) (addBasis eAdd i)) := fun i ↦ by
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    exact f1OnCounts_single_of_lt hAct eAdd hd eMul γ f11 j i (ZMod.val_lt _)
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Corollary `\label{coro casi dependencia de f}` (`[2.19]`): the period equations `[2.19]` hold
for all $j, i$ if and only if `f1Magma` factors through $H$ along `piZ eAdd`. -/
theorem f1Magma_factors_iff (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) :
    (∀ (j : Fin s) (i : Fin n),
      d i • f11 j i + ∑ k ∈ Finset.Ico 1 (d i),
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
        bd (mulBasis eMul j) (γ i) = 0) ↔
    (∀ (j : Fin s) (w₁ w₂ : FreeAddMagma (Fin n)),
      piZ eAdd w₁ = piZ eAdd w₂ →
        f1Magma bd eAdd hd eMul γ f11 j w₁ = f1Magma bd eAdd hd eMul γ f11 j w₂) := by
  refine ⟨fun hcond j w₁ w₂ hw ↦ ?_, fun hfac j i ↦ ?_⟩
  · rw [← f1OnCounts_wordCountZ hAct eAdd hd eMul γ f11 j w₁,
      ← f1OnCounts_wordCountZ hAct eAdd hd eMul γ f11 j w₂,
      f1OnCounts_eq_f1Induced_of_cond hAct eAdd hd eMul hcond,
      f1OnCounts_eq_f1Induced_of_cond hAct eAdd hd eMul hcond,
      ← piZ_eq_sum_wordCountZ, ← piZ_eq_sum_wordCountZ, hw]
  · let u := repeatAddOf i (d i)
    have hcnt : wordCountZ u = Pi.single i (d i) :=
      wordCountZ_repeatAddOf i (by have := hd i; omega)
    have hpiu : piZ eAdd u = 0 := by
      rw [piZ_eq_sum_wordCountZ, hcnt, sum_pi_single_smul_addBasis, d_nsmul_addBasis]
    have hpi2 : piZ eAdd (u + u) = piZ eAdd u := by rw [map_add, hpiu, add_zero]
    have heq := hfac j (u + u) u hpi2
    rw [f1Magma_add, hpiu, sigma_zero_right, stdSymmCocycleOn_zero_left, hAct.bd_zero_right,
      add_zero, sub_zero] at heq
    have hu0 : f1Magma bd eAdd hd eMul γ f11 j u = 0 :=
      (add_right_inj (f1Magma bd eAdd hd eMul γ f11 j u)).mp (by simpa using heq)
    rw [← f1OnCounts_single_period hAct eAdd hd eMul γ f11 j i, ← hcnt,
      f1OnCounts_wordCountZ hAct]
    exact hu0


/-- Pointwise $\alpha$-quasi-linear determination at a fixed element $h \in H$: any map $g : H \to
I$ satisfying $g(l + m) = g(l) + g(m) + \alpha(h \cdot l, h \cdot m) - h \blackdiamond \alpha(l, m)$
for all $l, m \in H$ equals `quasiLinearEval` evaluated on $(\gamma, i \mapsto g(e_i))$. -/
theorem quasiLinearAt_eq_quasiLinearEval (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) {γ : Fin n → I} {h : H} {g : H → I}
    (hg : ∀ l m : H, g (l + m) = g l + g m +
      (stdSymmCocycleOn eAdd hd γ).1.1 (sigma h l, sigma h m) -
      bd h ((stdSymmCocycleOn eAdd hd γ).1.1 (l, m))) (l : H) :
    g l = quasiLinearEval eAdd hd h l (γ, fun i ↦ g (addBasis eAdd i)) := by
  have hg0 : g 0 = 0 := by
    have heq := hg 0 0
    rw [add_zero, sigma_zero_right, stdSymmCocycleOn_zero_left, hAct.bd_zero_right, add_zero,
      sub_zero] at heq
    exact (add_right_inj (g 0)).mp (by simpa [add_zero] using heq.symm)
  let F : (Fin n → ℕ) → I := fun c ↦ g (∑ i : Fin n, c i • addBasis eAdd i)
  have hF0 : F 0 = 0 := by change g (∑ i : Fin n, (0 : ℕ) • addBasis eAdd i) = 0; simp [hg0]
  have hFadd : ∀ c₁ c₂ : Fin n → ℕ,
      F (c₁ + c₂) = F c₁ + F c₂ +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (∑ i : Fin n, c₁ i • addBasis eAdd i),
            sigma h (∑ i : Fin n, c₂ i • addBasis eAdd i)) -
        bd h ((stdSymmCocycleOn eAdd hd γ).1.1
          (∑ i : Fin n, c₁ i • addBasis eAdd i, ∑ i : Fin n, c₂ i • addBasis eAdd i)) := by
    intro c₁ c₂; dsimp only [F]
    have hsum : (∑ i : Fin n, (c₁ + c₂) i • addBasis eAdd i) =
        (∑ i : Fin n, c₁ i • addBasis eAdd i) + ∑ i : Fin n, c₂ i • addBasis eAdd i := by
      simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
    rw [hsum, hg]
  have hl : F (fun i ↦ (eAdd.symm l i).val) = g l := by
    dsimp only [F]; rw [← sum_zmod_val_smul_addBasis eAdd hd l]
  rw [← hl, counts_eq_sum_single hAct eAdd hd hF0 hFadd, quasiLinearEval_apply]
  have hterm : ∀ i : Fin n, F (Pi.single i (eAdd.symm l i).val) =
      (eAdd.symm l i).val • g (addBasis eAdd i) +
        ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val, (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma h (addBasis eAdd i), ℓ • sigma h (addBasis eAdd i)) := fun i ↦ by
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    rw [counts_single_of_lt hAct eAdd hd hF0 hFadd i (ZMod.val_lt _)]
    dsimp only [F]; rw [sum_pi_single_smul_addBasis, one_smul]
  simp_rw [hterm, Finset.sum_add_distrib]


section UnderPeriodCond

variable (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
variable (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
variable {γ : Fin n → I} {f11 : Fin s → Fin n → I}
variable (hT1 : ∀ (j : Fin s) (i : Fin n),
  d i • f11 j i + ∑ k ∈ Finset.Ico 1 (d i),
    (stdSymmCocycleOn eAdd hd γ).1.1
      (sigma (mulBasis eMul j) (addBasis eAdd i),
        k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
    bd (mulBasis eMul j) (γ i) = 0)
include hT1

/-- Under `[2.19]`, `f1Induced` evaluates on `piZ eAdd w` to `f1Magma ... j w`. -/
theorem f1Induced_piZ (j : Fin s) (w : FreeAddMagma (Fin n)) :
    f1Induced eAdd hd eMul γ f11 j (piZ eAdd w) = f1Magma bd eAdd hd eMul γ f11 j w := by
  rw [← f1OnCounts_wordCountZ hAct eAdd hd eMul γ f11 j w,
    f1OnCounts_eq_f1Induced_of_cond hAct eAdd hd eMul hT1 j (wordCountZ w),
    piZ_eq_sum_wordCountZ]

/-- Remark `\label{f_1 es quasi lineal}`: under `[2.19]`, `f1Induced` is $\alpha$-quasi-linear in
its second variable at every generator $a_j = \mathrm{mulBasis}\;e_{\mathrm{mul}}\;j$. -/
theorem isAlphaQuasiLinear_f1Induced (j : Fin s) (l m : H) :
    f1Induced eAdd hd eMul γ f11 j (l + m) =
      f1Induced eAdd hd eMul γ f11 j l + f1Induced eAdd hd eMul γ f11 j m +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (mulBasis eMul j) l, sigma (mulBasis eMul j) m) -
        bd (mulBasis eMul j) ((stdSymmCocycleOn eAdd hd γ).1.1 (l, m)) := by
  let c₁ : Fin n → ℕ := fun i ↦ (eAdd.symm l i).val
  let c₂ : Fin n → ℕ := fun i ↦ (eAdd.symm m i).val
  have hl : (∑ i : Fin n, c₁ i • addBasis eAdd i) = l := (sum_zmod_val_smul_addBasis eAdd hd l).symm
  have hm : (∑ i : Fin n, c₂ i • addBasis eAdd i) = m := (sum_zmod_val_smul_addBasis eAdd hd m).symm
  have hlm : (∑ i : Fin n, (c₁ + c₂) i • addBasis eAdd i) = l + m := by
    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hl, hm]
  rw [← hlm, ← f1OnCounts_eq_f1Induced_of_cond hAct eAdd hd eMul hT1 j (c₁ + c₂),
    f1OnCounts_add hAct, f1OnCounts_eq_f1Induced_of_cond hAct eAdd hd eMul hT1 j c₁,
    f1OnCounts_eq_f1Induced_of_cond hAct eAdd hd eMul hT1 j c₂, hl, hm]


end UnderPeriodCond

end ActionTheorems

section Witnesses

/-- Positive factorization witness: on $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/2\mathbb{Z})$ and
$I = \mathbb{Z}/2\mathbb{Z}$, a nonzero datum $(γ, f_{11})$ satisfies `[2.19]` so `f1Magma` factors
through $H$. -/
theorem exists_nontrivial_f1Magma_factors :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (_ : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (Fin 1 → ZMod 2) ≃+ H) (hd : ∀ i : Fin 1, 2 ≤ (fun _ ↦ 2) i)
      (eMul : (Fin 1 → Multiplicative (ZMod 2)) ≃* H)
      (γ : Fin 1 → I) (f11 : Fin 1 → Fin 1 → I),
      Nontrivial H ∧ Nontrivial I ∧ γ ≠ 0 ∧ f11 ≠ 0 ∧
        (∀ (j : Fin 1) (w₁ w₂ : FreeAddMagma (Fin 1)),
          piZ eAdd w₁ = piZ eAdd w₂ →
            f1Magma bd eAdd hd eMul γ f11 j w₁ = f1Magma bd eAdd hd eMul γ f11 j w₂) := by
  let H := TrivialLeftBrace (ZMod 2)
  have htriv : ∀ a b : H, sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq H).mp TrivialLeftBrace.isTrivial
  have hAct : LeftBrace.IsExtensionAction H (ZMod 2) (fun _ y ↦ y) 0 :=
    isExtensionAction_zero_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  let eAdd : (Fin 1 → ZMod 2) ≃+ H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (x 0), invFun := fun h _ ↦ h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_add' := fun _ _ ↦ rfl }
  let eMul : (Fin 1 → Multiplicative (ZMod 2)) ≃* H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (Multiplicative.toAdd (x 0)),
      invFun := fun h _ ↦ Multiplicative.ofAdd h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_mul' := fun _ _ ↦ rfl }
  have hd : ∀ _ : Fin 1, 2 ≤ 2 := fun _ ↦ le_rfl
  let γ : Fin 1 → ZMod 2 := fun _ ↦ 1
  let f11 : Fin 1 → Fin 1 → ZMod 2 := fun _ _ ↦ 1
  have hfac : ∀ (j : Fin 1) (w₁ w₂ : FreeAddMagma (Fin 1)),
      piZ eAdd w₁ = piZ eAdd w₂ →
        f1Magma (fun _ y ↦ y) eAdd hd eMul γ f11 j w₁ =
          f1Magma (fun _ y ↦ y) eAdd hd eMul γ f11 j w₂ := by
    refine (f1Magma_factors_iff hAct eAdd hd eMul γ f11).mp fun j i ↦ ?_
    fin_cases j; fin_cases i
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, htriv, one_smul,
      stdSymmCocycleOn_apply]
    decide
  exact ⟨H, ZMod 2, inferInstance, inferInstance, fun _ y ↦ y, 0, hAct, eAdd, hd, eMul, γ, f11,
    TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩,
    fun h0 ↦ by have h1 := congrFun h0 0; revert h1; decide,
    fun h0 ↦ by have h1 := congrFun (congrFun h0 0) 0; revert h1; decide, hfac⟩

/-- Negative factorization witness: on $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/2\mathbb{Z})$ and
$I = \mathbb{Z}/4\mathbb{Z}$, some generator datum $(γ, f_{11})$ fails condition `[2.19]` so
`f1Magma` does not factor through $H$. -/
theorem exists_nontrivial_f1Magma_not_factors :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (_ : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (Fin 1 → ZMod 2) ≃+ H) (hd : ∀ i : Fin 1, 2 ≤ (fun _ ↦ 2) i)
      (eMul : (Fin 1 → Multiplicative (ZMod 2)) ≃* H)
      (γ : Fin 1 → I) (f11 : Fin 1 → Fin 1 → I),
      Nontrivial H ∧ Nontrivial I ∧
        ¬ (∀ (j : Fin 1) (w₁ w₂ : FreeAddMagma (Fin 1)),
            piZ eAdd w₁ = piZ eAdd w₂ →
              f1Magma bd eAdd hd eMul γ f11 j w₁ = f1Magma bd eAdd hd eMul γ f11 j w₂) := by
  let H := TrivialLeftBrace (ZMod 2)
  have hAct : LeftBrace.IsExtensionAction H (ZMod 4) (fun _ y ↦ y) 0 :=
    isExtensionAction_zero_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  let eAdd : (Fin 1 → ZMod 2) ≃+ H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (x 0), invFun := fun h _ ↦ h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_add' := fun _ _ ↦ rfl }
  let eMul : (Fin 1 → Multiplicative (ZMod 2)) ≃* H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (Multiplicative.toAdd (x 0)),
      invFun := fun h _ ↦ Multiplicative.ofAdd h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_mul' := fun _ _ ↦ rfl }
  have hd : ∀ _ : Fin 1, 2 ≤ 2 := fun _ ↦ le_rfl
  refine ⟨H, ZMod 4, inferInstance, inferInstance, fun _ y ↦ y, 0, hAct, eAdd, hd, eMul,
    0, fun _ _ ↦ 1, TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩, fun hfac ↦ ?_⟩
  have hc := ((f1Magma_factors_iff hAct eAdd hd eMul 0 (fun _ _ ↦ 1)).mpr hfac) 0 0
  simp only [Pi.zero_apply, map_zero, AddSubgroup.coe_zero, Finset.sum_const_zero, add_zero,
    sub_zero] at hc
  revert hc; decide

end Witnesses

end Papers.arxiv_2506_12341
