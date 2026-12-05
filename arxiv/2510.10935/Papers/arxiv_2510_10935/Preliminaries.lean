module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Extensions of Operator-Valued
   Kernels on $\mathbb{F}^{+}_{d}$", arXiv:2510.10935v3, https://arxiv.org/abs/2510.10935v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Preliminaries for Operator-Valued Kernels on Free Semigroups

This file sets up the foundational objects and definitions from the preliminary section of
James Tian's preprint *Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$*
(`arXiv:2510.10935v3`):

* Words in the free monoid $\mathbb{F}^{+}_{d}$ on $d$ generators (`FreeWord d`), word length
  (`wordLength`), word reversal (`wordRev`), and truncated word balls and spheres
  (`ballWords`, `interiorWords`, `doubleInteriorWords`, `sphereWords`).
* Positive-definite operator-valued kernels on a subset $E$ (`IsPosDefKernelOn`,
  `IsPosDefKernel`), polarization to Hermitian symmetry (`IsPosDefKernelOn.isHermitian`), and
  equivalence with `Matrix.PosSemidef` (`isPosDefKernelOn_iff_matrixPosSemidef`).
* The one-step shifted kernel $K_{\Sigma}$ (`shiftedKernel`) and the shift-dominance condition
  $K_{\Sigma} \le K$ (`IsShiftDominatedOn`).
* The admissible extension classes $E_{\mathrm{int}}(K)$ and $E_{\mathrm{bd}}(K)$
  (`IsInteriorExtension`, `IsBoundaryExtension`, `interiorExtensions`, `boundaryExtensions`).

## Main declarations

* `Papers.arxiv_2510_10935.FreeWord`, `wordLength`, `wordRev`
* `Papers.arxiv_2510_10935.ballWords`, `interiorWords`, `doubleInteriorWords`, `sphereWords`
* `Papers.arxiv_2510_10935.IsPosDefKernelOn`, `IsPosDefKernel`,
  `isPosDefKernelOn_iff_matrixPosSemidef`
* `Papers.arxiv_2510_10935.shiftedKernel`, `IsShiftDominatedOn`
* `Papers.arxiv_2510_10935.IsInteriorExtension`, `IsBoundaryExtension`,
  `interiorExtensions`, `boundaryExtensions`

## Source correspondence

* Section 2 of `arXiv:2510.10935v3`:
  - Free semigroup $\mathbb{F}^{+}_{d}$, length $|\alpha|$, reversal $\tilde{\alpha}$, balls
    $\Lambda_N$, $\Lambda_{N-1}$, $\Lambda_{N-2}$, and sphere $\partial \Lambda_N$.
  - Positive-definite kernels on $E$ and $\Lambda_N$.
  - Shifted kernel $K_{\Sigma}$ and dominance $K_{\Sigma} \le K$.
  - Problem (E1)–(E3) and Definition 2.1 (admissible extension classes $E_{\mathrm{int}}(K)$ and
    $E_{\mathrm{bd}}(K)$).
-/

@[expose] public section

namespace Papers.arxiv_2510_10935

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ComplexConjugate

/-! ### Free semigroup words and truncated index sets -/

/-- The free monoid $\mathbb{F}^{+}_{d}$ on $d$ generators indexed by `Fin d`. -/
abbrev FreeWord (d : ℕ) := FreeMonoid (Fin d)

/-- The length $|\alpha|$ of a word $\alpha \in \mathbb{F}^{+}_{d}$. -/
def wordLength {d : ℕ} (α : FreeWord d) : ℕ := α.toList.length

lemma wordLength_def {d : ℕ} (α : FreeWord d) : wordLength α = α.toList.length := rfl

@[simp]
theorem wordLength_one (d : ℕ) : wordLength (1 : FreeWord d) = 0 := rfl

@[simp]
theorem wordLength_of {d : ℕ} (i : Fin d) : wordLength (FreeMonoid.of i) = 1 := rfl

@[simp]
theorem wordLength_mul {d : ℕ} (α β : FreeWord d) :
    wordLength (α * β) = wordLength α + wordLength β :=
  List.length_append

theorem wordLength_mul_of {d : ℕ} (α : FreeWord d) (i : Fin d) :
    wordLength (α * FreeMonoid.of i) = wordLength α + 1 := by
  simp

theorem wordLength_of_mul {d : ℕ} (i : Fin d) (α : FreeWord d) :
    wordLength (FreeMonoid.of i * α) = 1 + wordLength α := by
  simp

@[simp]
theorem wordLength_ofList {d : ℕ} (l : List (Fin d)) :
    wordLength (FreeMonoid.ofList l) = l.length := rfl

@[simp]
theorem wordLength_eq_zero_iff {d : ℕ} {α : FreeWord d} : wordLength α = 0 ↔ α = 1 := by
  simp [wordLength_def, FreeMonoid.ext_iff]

theorem wordLength_eq_one_iff {d : ℕ} {α : FreeWord d} :
    wordLength α = 1 ↔ ∃ i : Fin d, α = FreeMonoid.of i := by
  simp only [wordLength_def, FreeMonoid.ext_iff, FreeMonoid.toList_of]
  exact List.length_eq_one_iff

/-- Word reversal $\tilde{\alpha} = i_k \cdots i_1$ for $\alpha = i_1 \cdots i_k$. -/
def wordRev {d : ℕ} (α : FreeWord d) : FreeWord d := FreeMonoid.ofList α.toList.reverse

lemma wordRev_def {d : ℕ} (α : FreeWord d) : wordRev α = FreeMonoid.ofList α.toList.reverse := rfl

@[simp]
theorem wordRev_one (d : ℕ) : wordRev (1 : FreeWord d) = 1 := rfl

@[simp]
theorem wordRev_of {d : ℕ} (i : Fin d) : wordRev (FreeMonoid.of i) = FreeMonoid.of i := rfl

@[simp]
theorem wordRev_mul {d : ℕ} (α β : FreeWord d) :
    wordRev (α * β) = wordRev β * wordRev α := by
  ext1
  simp [wordRev_def]

theorem wordRev_mul_of {d : ℕ} (α : FreeWord d) (i : Fin d) :
    wordRev (α * FreeMonoid.of i) = FreeMonoid.of i * wordRev α := by
  simp

theorem wordRev_of_mul {d : ℕ} (i : Fin d) (α : FreeWord d) :
    wordRev (FreeMonoid.of i * α) = wordRev α * FreeMonoid.of i := by
  simp

@[simp]
theorem wordRev_wordRev {d : ℕ} (α : FreeWord d) : wordRev (wordRev α) = α := by
  ext1
  simp [wordRev_def]

@[simp]
theorem wordLength_wordRev {d : ℕ} (α : FreeWord d) : wordLength (wordRev α) = wordLength α := by
  simp [wordLength_def, wordRev_def]

theorem wordRev_injective {d : ℕ} : Function.Injective (@wordRev d) :=
  Function.LeftInverse.injective wordRev_wordRev

theorem wordRev_bijective {d : ℕ} : Function.Bijective (@wordRev d) :=
  Function.Involutive.bijective wordRev_wordRev

/-- The closed word ball $\Lambda_N = \{ \alpha \in \mathbb{F}^{+}_{d} : |\alpha| \le N \}$. -/
def ballWords (d N : ℕ) : Set (FreeWord d) := { α | wordLength α ≤ N }

/-- The interior word ball $\Lambda_{N-1}$ when $N \ge 1$, and $\emptyset$ when $N = 0$. -/
def interiorWords (d N : ℕ) : Set (FreeWord d) := { α | wordLength α + 1 ≤ N }

/-- The double-interior word ball $\Lambda_{N-2}$ when $N \ge 2$, and $\emptyset$ when $N \le 1$. -/
def doubleInteriorWords (d N : ℕ) : Set (FreeWord d) := { α | wordLength α + 2 ≤ N }

/-- The word sphere $\partial\Lambda_N = \{ \alpha \in \mathbb{F}^{+}_{d} : |\alpha| = N \}$. -/
def sphereWords (d N : ℕ) : Set (FreeWord d) := { α | wordLength α = N }

lemma ballWords_def (d N : ℕ) : ballWords d N = { α | wordLength α ≤ N } := rfl

lemma interiorWords_def (d N : ℕ) : interiorWords d N = { α | wordLength α + 1 ≤ N } := rfl

lemma doubleInteriorWords_def (d N : ℕ) :
    doubleInteriorWords d N = { α | wordLength α + 2 ≤ N } := rfl

lemma sphereWords_def (d N : ℕ) : sphereWords d N = { α | wordLength α = N } := rfl

@[simp, grind =]
theorem mem_ballWords_iff {d N : ℕ} {α : FreeWord d} : α ∈ ballWords d N ↔ wordLength α ≤ N :=
  Iff.rfl

@[simp, grind =]
theorem mem_interiorWords_iff {d N : ℕ} {α : FreeWord d} :
    α ∈ interiorWords d N ↔ wordLength α + 1 ≤ N :=
  Iff.rfl

@[simp, grind =]
theorem mem_doubleInteriorWords_iff {d N : ℕ} {α : FreeWord d} :
    α ∈ doubleInteriorWords d N ↔ wordLength α + 2 ≤ N :=
  Iff.rfl

@[simp, grind =]
theorem mem_sphereWords_iff {d N : ℕ} {α : FreeWord d} :
    α ∈ sphereWords d N ↔ wordLength α = N :=
  Iff.rfl

theorem one_mem_ballWords (d N : ℕ) : (1 : FreeWord d) ∈ ballWords d N := by
  simp

theorem one_mem_interiorWords {d N : ℕ} (hN : 1 ≤ N) : (1 : FreeWord d) ∈ interiorWords d N := by
  simpa using hN

theorem one_mem_doubleInteriorWords {d N : ℕ} (hN : 2 ≤ N) :
    (1 : FreeWord d) ∈ doubleInteriorWords d N := by
  simpa using hN

@[simp]
theorem interiorWords_zero (d : ℕ) : interiorWords d 0 = ∅ := by
  ext α
  simp

@[simp]
theorem doubleInteriorWords_zero (d : ℕ) : doubleInteriorWords d 0 = ∅ := by
  ext α
  simp

@[simp]
theorem doubleInteriorWords_one (d : ℕ) : doubleInteriorWords d 1 = ∅ := by
  ext α
  simp

theorem doubleInteriorWords_subset_interiorWords (d N : ℕ) :
    doubleInteriorWords d N ⊆ interiorWords d N := fun _ h ↦ by
  simp only [mem_doubleInteriorWords_iff, mem_interiorWords_iff] at h ⊢
  omega

theorem interiorWords_subset_ballWords (d N : ℕ) :
    interiorWords d N ⊆ ballWords d N := fun _ h ↦ by
  simp only [mem_interiorWords_iff, mem_ballWords_iff] at h ⊢
  omega

theorem sphereWords_subset_ballWords (d N : ℕ) :
    sphereWords d N ⊆ ballWords d N := fun _ h ↦ by
  simp only [mem_sphereWords_iff, mem_ballWords_iff] at h ⊢
  omega

theorem ballWords_mono {d M N : ℕ} (hMN : M ≤ N) : ballWords d M ⊆ ballWords d N := fun _ h ↦
  le_trans h hMN

theorem interiorWords_eq_ballWords_sub {d N : ℕ} (hN : 1 ≤ N) :
    interiorWords d N = ballWords d (N - 1) := by
  ext α
  simp only [mem_interiorWords_iff, mem_ballWords_iff]
  omega

theorem doubleInteriorWords_eq_ballWords_sub {d N : ℕ} (hN : 2 ≤ N) :
    doubleInteriorWords d N = ballWords d (N - 2) := by
  ext α
  simp only [mem_doubleInteriorWords_iff, mem_ballWords_iff]
  omega

theorem doubleInteriorWords_eq_interiorWords_sub (d N : ℕ) :
    doubleInteriorWords d N = interiorWords d (N - 1) := by
  ext α
  simp only [mem_doubleInteriorWords_iff, mem_interiorWords_iff]
  omega

theorem mem_interiorWords_mul_of_mem_doubleInteriorWords {d N : ℕ} {α : FreeWord d}
    (hα : α ∈ doubleInteriorWords d N) (i : Fin d) :
    α * FreeMonoid.of i ∈ interiorWords d N := by
  simp only [mem_doubleInteriorWords_iff, mem_interiorWords_iff, wordLength_mul,
    wordLength_of] at hα ⊢
  omega

theorem mem_ballWords_mul_of_mem_interiorWords {d N : ℕ} {α : FreeWord d}
    (hα : α ∈ interiorWords d N) (i : Fin d) :
    α * FreeMonoid.of i ∈ ballWords d N := by
  simp only [mem_interiorWords_iff, mem_ballWords_iff, wordLength_mul, wordLength_of] at hα ⊢
  omega

theorem ballWords_eq_interiorWords_union_sphereWords (d N : ℕ) :
    ballWords d N = interiorWords d N ∪ sphereWords d N := by
  ext α
  simp only [Set.mem_union, mem_ballWords_iff, mem_interiorWords_iff, mem_sphereWords_iff]
  omega

theorem disjoint_interiorWords_sphereWords (d N : ℕ) :
    Disjoint (interiorWords d N) (sphereWords d N) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext α
  simp only [Set.mem_inter_iff, mem_interiorWords_iff, mem_sphereWords_iff,
    Set.mem_empty_iff_false, iff_false]
  omega

private theorem finite_list_length_le (d N : ℕ) :
    Finite { l : List (Fin d) // l.length ≤ N } := by
  induction N with
  | zero =>
    refine Finite.of_injective (fun _ ↦ ()) ?_
    intro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ _
    simp only [Nat.le_zero, List.length_eq_zero_iff] at h₁ h₂
    subst h₁ h₂
    rfl
  | succ N ih =>
    let f : { l : List (Fin d) // l.length ≤ N + 1 } →
        Unit ⊕ (Fin d × { l : List (Fin d) // l.length ≤ N }) := fun l ↦
      match l with
      | ⟨[], _⟩ => Sum.inl ()
      | ⟨a :: xs, h⟩ => Sum.inr ⟨a, ⟨xs, Nat.le_of_succ_le_succ h⟩⟩
    refine Finite.of_injective f ?_
    rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ h
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons b ys => simp [f] at h
    | cons a xs =>
      cases l₂ with
      | nil => simp [f] at h
      | cons b ys =>
        simp only [f, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl

theorem finite_ballWords (d N : ℕ) : (ballWords d N).Finite := by
  have : Finite { l : List (Fin d) // l.length ≤ N } := finite_list_length_le d N
  let f : ballWords d N → { l : List (Fin d) // l.length ≤ N } := fun α ↦ ⟨α.1.toList, α.2⟩
  have hf : Function.Injective f := by
    intro α β h
    apply Subtype.ext
    ext1
    exact congrArg Subtype.val h
  exact Finite.of_injective f hf

theorem finite_interiorWords (d N : ℕ) : (interiorWords d N).Finite :=
  (finite_ballWords d N).subset (interiorWords_subset_ballWords d N)

theorem finite_doubleInteriorWords (d N : ℕ) : (doubleInteriorWords d N).Finite :=
  (finite_ballWords d N).subset (doubleInteriorWords_subset_interiorWords d N |>.trans
    (interiorWords_subset_ballWords d N))

theorem finite_sphereWords (d N : ℕ) : (sphereWords d N).Finite :=
  (finite_ballWords d N).subset (sphereWords_subset_ballWords d N)

/-! ### Positive-definite operator-valued kernels -/

section PosDefKernels

section CorePosDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator-valued kernel $K : X \times X \to L(H)$ is positive definite on $E \subseteq X$
if for every finite family $\{(\alpha_j, u_j)\}_{j=1}^m \subset E \times H$,
$\sum_{j,k} \langle u_j, K(\alpha_j, \alpha_k) u_k \rangle_H \ge 0$. -/
def IsPosDefKernelOn {X : Type*} (E : Set X) (K : X → X → (H →L[ℂ] H)) : Prop :=
  ∀ (m : ℕ) (α : Fin m → X), (∀ j, α j ∈ E) → ∀ (u : Fin m → H),
    0 ≤ ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ

/-- A global operator-valued kernel $K : X \times X \to L(H)$ is positive definite if it is
positive definite on `Set.univ`. -/
def IsPosDefKernel {X : Type*} (K : X → X → (H →L[ℂ] H)) : Prop :=
  IsPosDefKernelOn Set.univ K

lemma isPosDefKernelOn_def {X : Type*} (E : Set X) (K : X → X → (H →L[ℂ] H)) :
    IsPosDefKernelOn E K ↔ ∀ (m : ℕ) (α : Fin m → X), (∀ j, α j ∈ E) → ∀ (u : Fin m → H),
      0 ≤ ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ :=
  Iff.rfl

lemma isPosDefKernel_def {X : Type*} (K : X → X → (H →L[ℂ] H)) :
    IsPosDefKernel K ↔ IsPosDefKernelOn Set.univ K :=
  Iff.rfl

lemma isPosDefKernel_iff {X : Type*} (K : X → X → (H →L[ℂ] H)) :
    IsPosDefKernel K ↔ ∀ (m : ℕ) (α : Fin m → X) (u : Fin m → H),
      0 ≤ ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ := by
  simp [isPosDefKernel_def, isPosDefKernelOn_def]

theorem IsPosDefKernelOn.mono {X : Type*} {E F : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) (hFE : F ⊆ E) : IsPosDefKernelOn F K :=
  fun m α hα u ↦ hK m α (fun j ↦ hFE (hα j)) u

theorem IsPosDefKernel.isPosDefKernelOn {X : Type*} (E : Set X) {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernel K) : IsPosDefKernelOn E K :=
  hK.mono (Set.subset_univ E)

theorem IsPosDefKernelOn.comp {X Y : Type*} {E : Set X} {F : Set Y}
    {K : X → X → (H →L[ℂ] H)} (hK : IsPosDefKernelOn E K) {f : Y → X}
    (hf : ∀ y ∈ F, f y ∈ E) : IsPosDefKernelOn F (fun y₁ y₂ ↦ K (f y₁) (f y₂)) :=
  fun m α hα u ↦ hK m (f ∘ α) (fun j ↦ hf (α j) (hα j)) u

theorem IsPosDefKernelOn.apply_nonneg {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) {m : ℕ} {α : Fin m → X} (hα : ∀ j, α j ∈ E) (u : Fin m → H) :
    0 ≤ ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ :=
  hK m α hα u

theorem IsPosDefKernelOn.inner_diag_nonneg {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) {x : X} (hx : x ∈ E) (u : H) :
    0 ≤ ⟪u, K x x u⟫_ℂ := by
  simpa using hK 1 ![x] (fun _ ↦ by simpa using hx) ![u]

theorem IsPosDefKernelOn.add {X : Type*} {E : Set X} {K₁ K₂ : X → X → (H →L[ℂ] H)}
    (h₁ : IsPosDefKernelOn E K₁) (h₂ : IsPosDefKernelOn E K₂) :
    IsPosDefKernelOn E (fun x y ↦ K₁ x y + K₂ x y) := by
  intro m α hα u
  simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
  exact add_nonneg (h₁ m α hα u) (h₂ m α hα u)

theorem IsPosDefKernelOn.smul_real {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) {r : ℝ} (hr : 0 ≤ r) :
    IsPosDefKernelOn E (fun x y ↦ (r : ℂ) • K x y) := by
  intro m α hα u
  simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) (hK m α hα u)

end CorePosDef

section CompletePosDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma complex_nonneg_im_zero {z : ℂ} (hz : 0 ≤ z) : z.im = 0 :=
  ((Complex.nonneg_iff.mp hz).2).symm

/-- Polarization identity for a positive-definite kernel on `E`: `(K x y)† = K y x`
for `x, y ∈ E`. -/
theorem IsPosDefKernelOn.isHermitian_apply {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) {x y : X} (hx : x ∈ E) (hy : y ∈ E) :
    adjoint (K x y) = K y x := by
  ext v
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [adjoint_inner_right]
  have pol (c : ℂ) : (⟪w, K y x (c • v)⟫_ℂ + ⟪c • v, K x y w⟫_ℂ).im = 0 := by
    have hα : ∀ j : Fin 2, ![y, x] j ∈ E := by
      intro j
      fin_cases j <;> assumption
    have h2 := hK 2 ![y, x] hα ![w, c • v]
    have hy_diag := complex_nonneg_im_zero (hK.inner_diag_nonneg hy w)
    have hx_diag := complex_nonneg_im_zero (hK.inner_diag_nonneg hx (c • v))
    have him := complex_nonneg_im_zero h2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at him
    change (⟪w, K y y w⟫_ℂ + ⟪w, K y x (c • v)⟫_ℂ +
      (⟪c • v, K x y w⟫_ℂ + ⟪c • v, K x x (c • v)⟫_ℂ)).im = 0 at him
    simp only [Complex.add_im] at him
    rw [Complex.add_im]
    linarith
  have h1 : (⟪w, K y x v⟫_ℂ).im + (⟪v, K x y w⟫_ℂ).im = 0 := by
    have hpol := pol 1
    simpa only [one_smul, Complex.add_im] using hpol
  have hI : (⟪w, K y x v⟫_ℂ).re - (⟪v, K x y w⟫_ℂ).re = 0 := by
    have hpol := pol Complex.I
    rw [map_smul, inner_smul_right, inner_smul_left, Complex.conj_I] at hpol
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, neg_mul, Complex.neg_im] at hpol
    linarith
  have hconj : conj ⟪v, K x y w⟫_ℂ = ⟪w, K y x v⟫_ℂ := by
    apply Complex.ext
    · simp only [Complex.conj_re]
      linarith
    · simp only [Complex.conj_im]
      linarith
  rw [← hconj, inner_conj_symm]

/-- A positive-definite kernel on `E` induces a Hermitian operator matrix on `E`. -/
theorem IsPosDefKernelOn.isHermitian {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) :
    (Matrix.of fun a b : E ↦ K a.1 b.1).IsHermitian := by
  ext a b
  exact ContinuousLinearMap.ext_iff.mp
    (by simpa [ContinuousLinearMap.star_eq_adjoint] using
      IsPosDefKernelOn.isHermitian_apply hK b.2 a.2) _

/-- Each diagonal entry `K x x` (`x ∈ E`) of a positive-definite kernel is a positive operator. -/
theorem IsPosDefKernelOn.isPositive_diag {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) {x : X} (hx : x ∈ E) : (K x x).IsPositive := by
  refine ⟨?_, fun u ↦ ?_⟩
  · intro u v
    have hxy := IsPosDefKernelOn.isHermitian_apply hK hx hx
    calc
      ⟪K x x u, v⟫_ℂ = ⟪u, adjoint (K x x) v⟫_ℂ := (adjoint_inner_right (K x x) u v).symm
      _ = ⟪u, K x x v⟫_ℂ := by rw [hxy]
  · have h := hK.inner_diag_nonneg hx u
    have hre : 0 ≤ (⟪u, K x x u⟫_ℂ).re := (Complex.nonneg_iff.mp h).1
    rw [reApplyInnerSelf_apply]
    change 0 ≤ RCLike.re ⟪K x x u, u⟫_ℂ
    rw [inner_re_symm]
    exact hre

theorem IsPosDefKernelOn.diag_nonneg {X : Type*} {E : Set X} {K : X → X → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn E K) {x : X} (hx : x ∈ E) : 0 ≤ K x x :=
  (ContinuousLinearMap.nonneg_iff_isPositive).mpr (hK.isPositive_diag hx)

/-- Positive definiteness on `E` is equivalent to `Matrix.PosSemidef` for the restricted
operator matrix `E × E → (H →L[ℂ] H)`. -/
theorem isPosDefKernelOn_iff_matrixPosSemidef {X : Type*} (E : Set X)
    (K : X → X → (H →L[ℂ] H)) :
    IsPosDefKernelOn E K ↔ (Matrix.of fun a b : E ↦ K a.1 b.1).PosSemidef := by
  classical
  let M : Matrix E E (H →L[ℂ] H) := Matrix.of fun a b : E ↦ K a.1 b.1
  change IsPosDefKernelOn E K ↔ M.PosSemidef
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  constructor
  · intro hK
    refine ⟨hK.isHermitian, fun vv ↦ ?_⟩
    let s : Finset E := vv.support
    let e : Fin s.card ≃ s := s.equivFin.symm
    let α : Fin s.card → X := fun j ↦ (e j).1.1
    let u : Fin s.card → H := fun j ↦ vv (e j).1
    have hα : ∀ j, α j ∈ E := fun j ↦ (e j).1.2
    have hquad := (Complex.nonneg_iff.mp (hK s.card α hα u)).1
    have hfull : (∑ x' ∈ s, ∑ x ∈ s, ⟪K x'.1 x.1 (vv x), vv x'⟫_ℂ) =
        ∑ j : Fin s.card, ∑ k : Fin s.card, ⟪K (α j) (α k) (u k), u j⟫_ℂ := by
      rw [← Finset.sum_coe_sort s]
      refine Fintype.sum_equiv e.symm _ _ fun a ↦ ?_
      rw [← Finset.sum_coe_sort s]
      refine Fintype.sum_equiv e.symm _ _ fun b ↦ ?_
      simp [α, u]
    have hsum : (∑ j : Fin s.card, ∑ k : Fin s.card, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).re =
        RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) := by
      simp only [Finsupp.sum, M, Matrix.of_apply, RCLike.re_to_complex]
      have hlhs :
          (∑ j : Fin s.card, ∑ k : Fin s.card, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).re =
            (∑ x' ∈ s, ∑ x ∈ s, ⟪K x'.1 x.1 (vv x), vv x'⟫_ℂ).re := by
        rw [hfull]
        simp only [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simpa [RCLike.re_to_complex] using
          inner_re_symm (𝕜 := ℂ) (u j) (K (α j) (α k) (u k))
      rw [hlhs]
      congr 1
      rw [Finset.sum_comm]
    linarith
  · rintro ⟨hHerm, hpos⟩ m α hα u
    let vv : E →₀ H := ∑ j : Fin m, Finsupp.single ⟨α j, hα j⟩ (u j)
    have hre : 0 ≤ RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) := hpos vv
    have hvv : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) =
        ∑ k : Fin m, ∑ j : Fin m, ⟪K (α k) (α j) (u j), u k⟫_ℂ := by
      have hsingle : ∀ (j : Fin m),
          ((Finsupp.single ⟨α j, hα j⟩ (u j)).sum fun x w ↦
            vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) =
          ∑ k : Fin m, ⟪K (α k) (α j) (u j), u k⟫_ℂ := by
        intro j
        rw [Finsupp.sum_single_index (by simp)]
        have hinner : ∀ (y : E) (w : H),
            (vv.sum fun x' w' ↦ ⟪M x' y w, w'⟫_ℂ) =
              ∑ k : Fin m, ⟪M ⟨α k, hα k⟩ y w, u k⟫_ℂ := by
          intro y w
          simp only [vv]
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.sum_add_index']
            · rw [Finsupp.sum_single_index (by simp), ih]
            · intro _; simp
            · intro _ _ _; simp [inner_add_right]
        simpa [M] using hinner ⟨α j, hα j⟩ (u j)
      have houter : ∀ (s : Finset (Fin m)),
          ((∑ j ∈ s, Finsupp.single ⟨α j, hα j⟩ (u j)).sum fun x w ↦
            vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) =
          ∑ j ∈ s, (Finsupp.single ⟨α j, hα j⟩ (u j)).sum fun x w ↦
            vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, Finsupp.sum_add_index', ih]
          · intro _; simp
          · intro _ _ _
            simp only [map_add, inner_add_left]
            rw [← Finsupp.sum_add]
      rw [show vv = ∑ j ∈ (Finset.univ : Finset (Fin m)), Finsupp.single ⟨α j, hα j⟩ (u j)
        from rfl, houter]
      rw [Finset.sum_congr rfl (fun j _ ↦ hsingle j), Finset.sum_comm]
    have hS_re : 0 ≤ (∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).re := by
      have hcomm : (∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).re =
          RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪M x' x w, w'⟫_ℂ) := by
        rw [hvv]
        simp only [RCLike.re_to_complex, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simpa [RCLike.re_to_complex] using
          inner_re_symm (𝕜 := ℂ) (u j) (K (α j) (α k) (u k))
      linarith
    have hS_conj :
        star (∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ) =
          ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ := by
      simp only [star_sum, Complex.star_def, inner_conj_symm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := hHerm.apply ⟨α k, hα k⟩ ⟨α j, hα j⟩
      simp only [M, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint] at hij
      rw [← adjoint_inner_right (K (α j) (α k)) (u k) (u j)]
      rw [hij]
    have hS_im : 0 = (∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).im := by
      have him := congrArg Complex.im hS_conj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    exact Complex.nonneg_iff.mpr ⟨hS_re, hS_im⟩

end CompletePosDef

end PosDefKernels

/-! ### Shifted kernel and one-step dominance -/

section ShiftedKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The one-step shifted kernel
$K_{\Sigma}(\alpha, \beta) = \sum_{i=1}^{d} K(\alpha i, \beta i)$. -/
def shiftedKernel {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H))
    (α β : FreeWord d) : H →L[ℂ] H :=
  ∑ i : Fin d, K (α * FreeMonoid.of i) (β * FreeMonoid.of i)

lemma shiftedKernel_def {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H))
    (α β : FreeWord d) :
    shiftedKernel K α β = ∑ i : Fin d, K (α * FreeMonoid.of i) (β * FreeMonoid.of i) :=
  rfl

@[simp, grind =]
theorem shiftedKernel_apply {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H))
    (α β : FreeWord d) (u : H) :
    shiftedKernel K α β u = ∑ i : Fin d, K (α * FreeMonoid.of i) (β * FreeMonoid.of i) u := by
  simp [shiftedKernel_def]

theorem inner_shiftedKernel_right {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H))
    (α β : FreeWord d) (u v : H) :
    ⟪u, shiftedKernel K α β v⟫_ℂ =
      ∑ i : Fin d, ⟪u, K (α * FreeMonoid.of i) (β * FreeMonoid.of i) v⟫_ℂ := by
  simp [inner_sum]

theorem IsPosDefKernelOn.shiftedKernel {d N : ℕ} {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn (ballWords d N) K) :
    IsPosDefKernelOn (interiorWords d N) (shiftedKernel K) := by
  intro m α hα u
  simp only [inner_shiftedKernel_right]
  have hinner : (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
      ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ) =
      ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
        ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
    calc
      (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
          ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ)
        = ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ :=
          Finset.sum_comm
  rw [hinner]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact hK m (fun j ↦ α j * FreeMonoid.of i)
    (fun j ↦ mem_ballWords_mul_of_mem_interiorWords (hα j) i) u

theorem IsPosDefKernel.shiftedKernel {d : ℕ} {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsPosDefKernel K) : IsPosDefKernel (shiftedKernel K) := by
  intro m α _ u
  simp only [inner_shiftedKernel_right]
  have hinner : (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
      ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ) =
      ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
        ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
    calc
      (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
          ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ)
        = ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ :=
          Finset.sum_comm
  rw [hinner]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact hK m (fun j ↦ α j * FreeMonoid.of i) (fun _ ↦ Set.mem_univ _) u

/-- The one-step shift-dominance condition $K_{\Sigma} \le K$ on $F \subseteq \mathbb{F}^{+}_{d}$,
meaning that $K - K_{\Sigma}$ is positive definite on $F$. -/
def IsShiftDominatedOn {d : ℕ} (F : Set (FreeWord d))
    (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) : Prop :=
  IsPosDefKernelOn F (fun α β ↦ K α β - shiftedKernel K α β)

lemma isShiftDominatedOn_def {d : ℕ} (F : Set (FreeWord d))
    (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    IsShiftDominatedOn F K ↔ IsPosDefKernelOn F (fun α β ↦ K α β - shiftedKernel K α β) :=
  Iff.rfl

theorem IsShiftDominatedOn.mono {d : ℕ} {F F' : Set (FreeWord d)}
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsShiftDominatedOn F K) (hF'F : F' ⊆ F) : IsShiftDominatedOn F' K :=
  IsPosDefKernelOn.mono hK hF'F

/-- Quadratic form inequality for shift dominance $K_{\Sigma} \le K$ on $F$. -/
theorem IsShiftDominatedOn.inner_sum_le {d : ℕ} {F : Set (FreeWord d)}
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsShiftDominatedOn F K) {m : ℕ} {α : Fin m → FreeWord d}
    (hα : ∀ j, α j ∈ F) (u : Fin m → H) :
    ∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel K (α j) (α k) (u k)⟫_ℂ ≤
      ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ := by
  have h := hK m α hα u
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib] at h
  exact sub_nonneg.mp h

theorem IsShiftDominatedOn.re_inner_sum_le {d : ℕ} {F : Set (FreeWord d)}
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsShiftDominatedOn F K) {m : ℕ} {α : Fin m → FreeWord d}
    (hα : ∀ j, α j ∈ F) (u : Fin m → H) :
    (∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel K (α j) (α k) (u k)⟫_ℂ).re ≤
      (∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).re := by
  have h := Complex.nonneg_iff.mp (sub_nonneg.mpr (hK.inner_sum_le hα u))
  simp only [Complex.sub_re] at h
  linarith

end ShiftedKernel

/-! ### Admissible extension classes -/

section Extensions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A global kernel $\widetilde{K}$ is an interior extension of $K$ at level $N$
(membership in $E_{\mathrm{int}}(K)$) if $\widetilde{K}$ is globally positive definite,
agrees with $K$ on $\Lambda_{N-1} \times \Lambda_{N-1}$, and satisfies
$\widetilde{K}_{\Sigma} \le \widetilde{K}$ globally. -/
def IsInteriorExtension {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) : Prop :=
  IsPosDefKernel Ktilde ∧
    (∀ α ∈ interiorWords d N, ∀ β ∈ interiorWords d N, Ktilde α β = K α β) ∧
    IsShiftDominatedOn Set.univ Ktilde

/-- A global kernel $\widetilde{K}$ is a boundary extension of $K$ at level $N$
(membership in $E_{\mathrm{bd}}(K)$) if it is an interior extension and also agrees with $K$
on the full truncated domain $\Lambda_N \times \Lambda_N$. -/
def IsBoundaryExtension {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) : Prop :=
  IsInteriorExtension K N Ktilde ∧
    ∀ α ∈ ballWords d N, ∀ β ∈ ballWords d N, Ktilde α β = K α β

lemma isInteriorExtension_def {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    IsInteriorExtension K N Ktilde ↔
      IsPosDefKernel Ktilde ∧
        (∀ α ∈ interiorWords d N, ∀ β ∈ interiorWords d N, Ktilde α β = K α β) ∧
        IsShiftDominatedOn Set.univ Ktilde :=
  Iff.rfl

lemma isBoundaryExtension_def {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    IsBoundaryExtension K N Ktilde ↔
      IsInteriorExtension K N Ktilde ∧
        ∀ α ∈ ballWords d N, ∀ β ∈ ballWords d N, Ktilde α β = K α β :=
  Iff.rfl

theorem isBoundaryExtension_iff {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    IsBoundaryExtension K N Ktilde ↔
      IsPosDefKernel Ktilde ∧
        (∀ α ∈ ballWords d N, ∀ β ∈ ballWords d N, Ktilde α β = K α β) ∧
        IsShiftDominatedOn Set.univ Ktilde := by
  constructor
  · rintro ⟨⟨hpd, _, hdom⟩, hball⟩
    exact ⟨hpd, hball, hdom⟩
  · rintro ⟨hpd, hball, hdom⟩
    refine ⟨⟨hpd, fun α hα β hβ ↦ ?_, hdom⟩, hball⟩
    exact hball α (interiorWords_subset_ballWords d N hα) β
      (interiorWords_subset_ballWords d N hβ)

/-- The set $E_{\mathrm{int}}(K)$ of admissible global interior extensions at level $N$. -/
def interiorExtensions {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ) :
    Set (FreeWord d → FreeWord d → (H →L[ℂ] H)) :=
  { Ktilde | IsInteriorExtension K N Ktilde }

/-- The set $E_{\mathrm{bd}}(K)$ of admissible global boundary extensions at level $N$. -/
def boundaryExtensions {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ) :
    Set (FreeWord d → FreeWord d → (H →L[ℂ] H)) :=
  { Ktilde | IsBoundaryExtension K N Ktilde }

@[simp, grind =]
theorem mem_interiorExtensions_iff {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    Ktilde ∈ interiorExtensions K N ↔ IsInteriorExtension K N Ktilde :=
  Iff.rfl

@[simp, grind =]
theorem mem_boundaryExtensions_iff {d : ℕ} (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ)
    (Ktilde : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    Ktilde ∈ boundaryExtensions K N ↔ IsBoundaryExtension K N Ktilde :=
  Iff.rfl

theorem boundaryExtensions_subset_interiorExtensions {d : ℕ}
    (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) (N : ℕ) :
    boundaryExtensions K N ⊆ interiorExtensions K N :=
  fun _ h ↦ h.1

end Extensions

end Papers.arxiv_2510_10935
