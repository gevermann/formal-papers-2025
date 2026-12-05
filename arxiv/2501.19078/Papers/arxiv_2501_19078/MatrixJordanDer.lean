module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.GenJordanDer
public import Papers.arxiv_2501_19078.QuasiJordanCent
import Mathlib.Tactic.NoncommRing

/-!
# Generalized and Quasi Jordan Derivations on Matrix Algebras

Formalization of the matrix algebra results of Dominik Benkovič and Mateja Grašič,
*Generalized Jordan derivations of unital algebras* (`arXiv:2501.19078`, Corollary 4.3
`\label{Cor2}`), proved unconditionally under standard Lean axioms:

- Generation of `M_n(A)` (`n ≥ 2`) by idempotents (`idemSubalgebra_matrix_eq_top`).
- The Jacobson–Rickart theorem `JDer(M_n(A)) = Der(M_n(A))`
  (`jordanDerSubmodule_matrix_eq_derSubmodule`).
- Corollary 4.3 (`\label{Cor2}`, `quasiJordanDer_matrix_eq_cent_sup_der`):
  `QJDer(M_n(A)) = Cent(M_n(A)) ⊔ Der(M_n(A))` for `n ≥ 2` and `char F ≠ 2`.

## Main declarations

- `Papers.arxiv_2501_19078.idemSubalgebra_matrix_eq_top`
- `Papers.arxiv_2501_19078.jordanDerSubmodule_matrix_eq_derSubmodule`
- `Papers.arxiv_2501_19078.quasiJordanDer_matrix_eq_cent_sup_der`

## Source correspondence

- `main.tex` lines 663–669.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

/-! ### 1. Basic Cancellation, Matrix Unit, and Quasi Jordan Derivation Helpers -/

section Helpers

private lemma two_smul_eq_nsmul_mat {F M : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    (x : M) : (2 : F) • x = (2 : ℕ) • x := by
  rw [← Nat.cast_ofNat, Nat.cast_smul_eq_nsmul]

private lemma smul_two_cancel_mat {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : F) • x = (2 : F) • y) : x = y := by
  have h' := congr_arg (fun z : M ↦ (2 : F)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hchar, one_smul] using h'

private lemma nsmul_two_cancel_mat {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  apply smul_two_cancel_mat hchar
  simpa only [two_smul_eq_nsmul_mat] using h

private lemma innerDer_mem_derSubmodule_mat {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (m : R) : LinearMap.mulLeft F m - LinearMap.mulRight F m ∈ derSubmodule F R := by
  rw [mem_derSubmodule]
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  noncomm_ring

private lemma jordanMul_mem_centSubmodule_of_mem_center_mat {F R : Type*} [Field F] [Ring R]
    [Algebra F R] {a : R} (ha : a ∈ Subalgebra.center F R) :
    LinearMap.mulLeft F a + LinearMap.mulRight F a ∈ centSubmodule F R := by
  rw [mem_centSubmodule_iff]
  refine ⟨(2 : F) • a, Subalgebra.smul_mem _ ha (2 : F), fun x ↦ ?_⟩
  have hcomm : x * a = a * x := Subalgebra.mem_center_iff.mp ha x
  calc (LinearMap.mulLeft F a + LinearMap.mulRight F a) x = a * x + x * a := rfl
    _ = (2 : F) • (a * x) := by rw [hcomm, ← two_smul F (a * x)]
    _ = ((2 : F) • a) * x := (smul_mul_assoc (2 : F) a x).symm

private lemma quasiJordanDer_identity_mat {F R : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring R] [Algebra F R] {f : R →ₗ[F] R} (hf : f ∈ quasiJordanDerSubmodule F R)
    (x y : R) :
    f x ∘ⱼ y + x ∘ⱼ f y = f (x ∘ⱼ y) + ((2 : F)⁻¹ • f 1) ∘ⱼ (x ∘ⱼ y) := by
  obtain ⟨h, hh⟩ := mem_quasiJordanDerSubmodule.mp hf
  have hh_eq : ∀ z : R, h z = f z + ((2 : F)⁻¹ • f 1) ∘ⱼ z := fun z ↦ by
    apply smul_two_cancel_mat hchar
    have h1 : f z ∘ⱼ 1 + z ∘ⱼ f 1 = h (z ∘ⱼ 1) := hh z 1
    simp only [jordanMul_one, ← two_smul_eq_nsmul_mat (F := F), map_smul] at h1
    exact h1.symm.trans (by
      rw [smul_add, smul_jordanMul, smul_smul, mul_inv_cancel₀ hchar, one_smul,
        jordanMul_comm (f 1) z])
  rw [hh x y, hh_eq (x ∘ⱼ y)]

private lemma matrix_ext_apply {m n α : Type*} {M N : Matrix m n α}
    (h : M = N) (i : m) (j : n) : M i j = N i j :=
  congrFun (congrFun h i) j

private lemma single_mul_single_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Type*} [NonUnitalNonAssocSemiring A] (i j k : n) (a b : A) :
    Matrix.single i j a * Matrix.single j k b = Matrix.single i k (a * b) :=
  Matrix.single_mul_single_same a i j k b

private lemma single_mul_single_ne {n : Type*} [Fintype n] [DecidableEq n]
    {A : Type*} [NonUnitalNonAssocSemiring A] (i j k l : n) (hjk : j ≠ k) (a b : A) :
    Matrix.single i j a * Matrix.single k l b = 0 :=
  Matrix.single_mul_single_of_ne a i j k hjk b

private lemma single_apply_ne {n : Type*} [DecidableEq n] {A : Type*} [Zero A]
    {i j r s : n} (h : ¬ (r = i ∧ s = j)) (a : A) :
    Matrix.single i j a r s = 0 := by
  simp only [Matrix.single_apply]
  split_ifs with h'
  · exact absurd ⟨h'.1.symm, h'.2.symm⟩ h
  · rfl

private lemma single_sub {n : Type*} [DecidableEq n] {A : Type*} [AddGroup A]
    (i j : n) (a b : A) :
    Matrix.single i j (a - b) = Matrix.single i j a - Matrix.single i j b := by
  ext r s; simp [Matrix.single_apply]; split_ifs <;> simp

private lemma matrix_eq_single_of_off_eq_zero {n : Type*} [DecidableEq n] {A : Type*} [Zero A]
    (M : Matrix n n A) (i j : n) (h : ∀ r s, ¬ (r = i ∧ s = j) → M r s = 0) :
    M = Matrix.single i j (M i j) := by
  ext r s
  by_cases hrs : r = i ∧ s = j
  · rcases hrs with ⟨rfl, rfl⟩; simp
  · rw [single_apply_ne hrs]; exact h r s hrs

private lemma matrix_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n]
    {A : Type*} [AddCommMonoid A] (M : Matrix n n A) :
    M = ∑ i : n, ∑ j : n, Matrix.single i j (M i j) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs; simp [hjs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

end Helpers

/-! ### 2. Matrix Algebras `M_n(A)` (`n ≥ 2`) and Corollary 4.3 -/

section MatrixAlgebras

private lemma single_off_diag_mem_idemSubalgebra {F A : Type*} [CommRing F] [Ring A]
    [Algebra F A] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : A) :
    Matrix.single i j a ∈ idemSubalgebra F (Matrix (Fin n) (Fin n) A) := by
  let e₁ : Matrix (Fin n) (Fin n) A := Matrix.single i i 1
  let e₂ : Matrix (Fin n) (Fin n) A := e₁ + Matrix.single i j a
  have he₁ : IsIdempotentElem e₁ := by
    rw [IsIdempotentElem, single_mul_single_eq, mul_one]
  have he₂ : IsIdempotentElem e₂ := by
    rw [IsIdempotentElem]
    calc e₂ * e₂ = e₁ * e₁ + e₁ * Matrix.single i j a +
          Matrix.single i j a * e₁ + Matrix.single i j a * Matrix.single i j a := by
          simp only [e₂]; noncomm_ring
      _ = e₂ := by
          rw [he₁, single_mul_single_eq, one_mul,
            single_mul_single_ne i j i i hij.symm a 1,
            single_mul_single_ne i j i j hij.symm a a, add_zero, add_zero]
  have hsub : Matrix.single i j a = e₂ - e₁ := by simp [e₂]
  rw [hsub]
  exact sub_mem (mem_idemSubalgebra_iff.mpr (Algebra.subset_adjoin he₂))
    (mem_idemSubalgebra_iff.mpr (Algebra.subset_adjoin he₁))

/-- Every matrix algebra `M_n(A)` (`n ≥ 2`) over a unital algebra `A` is generated by its
idempotents (`R(M_n(A)) = M_n(A)`). -/
theorem idemSubalgebra_matrix_eq_top {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) :
    idemSubalgebra F (Matrix (Fin n) (Fin n) A) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hsingle : ∀ (i j : Fin n) (a : A),
      Matrix.single i j a ∈ idemSubalgebra F (Matrix (Fin n) (Fin n) A) := by
    intro i j a
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hik⟩ : ∃ k : Fin n, i ≠ k := by
        by_cases hi : i.val = 0
        · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
          have := congrArg Fin.val h; dsimp at this; omega
        · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
          have := congrArg Fin.val h; dsimp at this; omega
      rw [show Matrix.single i i a = Matrix.single i k a * Matrix.single k i 1 by
        rw [single_mul_single_eq, mul_one]]
      exact mul_mem (single_off_diag_mem_idemSubalgebra hik a)
        (single_off_diag_mem_idemSubalgebra hik.symm 1)
    · exact single_off_diag_mem_idemSubalgebra hij a
  rw [matrix_eq_sum_single M]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ hsingle i j (M i j)

private def entrywiseDer {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A] (n : ℕ)
    (δ : A →ₗ[F] A) : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A where
  toFun M i j := δ (M i j)
  map_add' M N := by ext i j; exact map_add δ (M i j) (N i j)
  map_smul' c M := by ext i j; exact map_smul δ c (M i j)

private lemma entrywiseDer_single {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A] (n : ℕ)
    (δ : A →ₗ[F] A) (i j : Fin n) (a : A) :
    entrywiseDer n δ (Matrix.single i j a) = Matrix.single i j (δ a) := by
  ext r s
  change δ (Matrix.single i j a r s) = Matrix.single i j (δ a) r s
  simp only [Matrix.single_apply]
  split_ifs <;> simp

private lemma entrywiseDer_mem_derSubmodule {F A : Type*} [CommSemiring F] [Ring A]
    [Algebra F A] (n : ℕ) (δ : A →ₗ[F] A) (hδ : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) :
    entrywiseDer n δ ∈ derSubmodule F (Matrix (Fin n) (Fin n) A) := by
  rw [mem_derSubmodule]
  intro M N
  ext i j
  change δ ((M * N) i j) = ∑ k, δ (M i k) * N k j + ∑ k, M i k * δ (N k j)
  simp only [Matrix.mul_apply, map_sum, hδ, Finset.sum_add_distrib]

private def diagMat {A : Type*} [AddCommMonoid A] [Zero A] {n : ℕ} (c : Fin n → A) :
    Matrix (Fin n) (Fin n) A :=
  ∑ k : Fin n, Matrix.single k k (c k)

private lemma diagMat_mul_single {A : Type*} [NonUnitalNonAssocSemiring A] {n : ℕ}
    (c : Fin n → A) (i j : Fin n) (a : A) :
    diagMat c * Matrix.single i j a = Matrix.single i j (c i * a) := by
  simp only [diagMat, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · exact single_mul_single_eq i i j (c i) a
  · intro k _ hki; exact single_mul_single_ne k k i j hki (c k) a
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma single_mul_diagMat {A : Type*} [NonUnitalNonAssocSemiring A] {n : ℕ}
    (c : Fin n → A) (i j : Fin n) (a : A) :
    Matrix.single i j a * diagMat c = Matrix.single i j (a * c j) := by
  simp only [diagMat, Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · exact single_mul_single_eq i j j a (c j)
  · intro k _ hkj; exact single_mul_single_ne i j k k (Ne.symm hkj) a (c k)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma single_mul_apply_eq {A : Type*} [NonUnitalNonAssocSemiring A] {n : ℕ}
    (k l : Fin n) (a : A) (M : Matrix (Fin n) (Fin n) A) (r s : Fin n) :
    (Matrix.single k l a * M) r s = if k = r then a * M l s else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single l]
  · by_cases hkr : k = r <;> simp [hkr]
  · intro m _ hml; simp [hml.symm]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma mul_single_apply_eq {A : Type*} [NonUnitalNonAssocSemiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (k l : Fin n) (a : A) (r s : Fin n) :
    (M * Matrix.single k l a) r s = if l = s then M r k * a else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single k]
  · by_cases hls : l = s <;> simp [hls]
  · intro m _ hmk; simp [hmk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Jacobson–Rickart theorem: for `n ≥ 2` and a field `F` with `2 ≠ 0`, every Jordan derivation
of `M_n(A)` over a unital `F`-algebra `A` is an associative derivation
(`JDer(M_n(A)) = Der(M_n(A))`). -/
theorem jordanDerSubmodule_matrix_eq_derSubmodule {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] {n : ℕ} (hn : 2 ≤ n) :
    jordanDerSubmodule F (Matrix (Fin n) (Fin n) A) =
      derSubmodule F (Matrix (Fin n) (Fin n) A) := by
  refine le_antisymm ?_ derSubmodule_le_jordanDerSubmodule
  let e : Fin n → Matrix (Fin n) (Fin n) A := fun i ↦ Matrix.single i i 1
  have hee : ∀ i : Fin n, e i * e i = e i := fun i ↦ by
    dsimp [e]; rw [single_mul_single_eq, mul_one]
  have he_ne : ∀ {i j : Fin n}, i ≠ j → e i * e j = 0 := fun {i j} hij ↦
    single_mul_single_ne i i j j hij 1 1
  intro d hd
  have hd_j : ∀ x y : Matrix (Fin n) (Fin n) A, d (x ∘ⱼ y) = d x ∘ⱼ y + x ∘ⱼ d y :=
    mem_jordanDerSubmodule.mp hd
  have he_diag : ∀ i : Fin n, d (e i) = d (e i) * e i + e i * d (e i) := fun i ↦ by
    apply nsmul_two_cancel_mat hchar
    have h := hd_j (e i) (e i)
    rw [show e i ∘ⱼ e i = (2 : ℕ) • e i by rw [jordanMul_def, hee i, two_nsmul], map_nsmul] at h
    calc (2 : ℕ) • d (e i) = d (e i) ∘ⱼ e i + e i ∘ⱼ d (e i) := h
      _ = (2 : ℕ) • (d (e i) * e i + e i * d (e i)) := by
        simp only [jordanMul_def, two_nsmul]; abel
  have he_e_e : ∀ i : Fin n, e i * d (e i) * e i = 0 := fun i ↦ by
    have h := congr_arg (fun z : Matrix (Fin n) (Fin n) A ↦ e i * z * e i) (he_diag i)
    have hexp : e i * (d (e i) * e i + e i * d (e i)) * e i =
        e i * d (e i) * (e i * e i) + (e i * e i) * d (e i) * e i := by noncomm_ring
    rw [hexp, hee i, ← two_nsmul] at h
    have hadd : (e i * d (e i) * e i) + (e i * d (e i) * e i) = (e i * d (e i) * e i) + 0 := by
      rw [← two_nsmul, add_zero]; exact h.symm
    exact add_left_cancel hadd
  have he_off : ∀ {i j : Fin n}, i ≠ j → e i * d (e j) * e j = - (e i * d (e i) * e j) :=
    fun {i j} hij ↦ by
      have horth : e i ∘ⱼ e j = 0 := by rw [jordanMul_def, he_ne hij, he_ne hij.symm, add_zero]
      have h := hd_j (e i) (e j)
      rw [horth, map_zero] at h
      have hmul := congr_arg (fun z : Matrix (Fin n) (Fin n) A ↦ e i * z * e j) h
      have hexp : e i * (d (e i) ∘ⱼ e j + e i ∘ⱼ d (e j)) * e j =
          e i * d (e i) * (e j * e j) + (e i * e j) * d (e i) * e j +
          (e i * e i) * d (e j) * e j + e i * d (e j) * (e i * e j) := by
        simp only [jordanMul_def]; noncomm_ring
      simp only [hexp, hee, he_ne hij, mul_zero, zero_mul, add_zero] at hmul
      exact eq_neg_of_add_eq_zero_right hmul.symm
  let m₀ : Matrix (Fin n) (Fin n) A := ∑ k : Fin n, d (e k) * e k
  let ad₀ : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A :=
    LinearMap.mulLeft F m₀ - LinearMap.mulRight F m₀
  let d₁ : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A := d - ad₀
  have hd₁_mem : d₁ ∈ jordanDerSubmodule F (Matrix (Fin n) (Fin n) A) :=
    sub_mem hd (derSubmodule_le_jordanDerSubmodule (innerDer_mem_derSubmodule_mat m₀))
  have hd₁ : ∀ x y : Matrix (Fin n) (Fin n) A, d₁ (x ∘ⱼ y) = d₁ x ∘ⱼ y + x ∘ⱼ d₁ y :=
    mem_jordanDerSubmodule.mp hd₁_mem
  have hd₁_e : ∀ i : Fin n, d₁ (e i) = 0 := fun i ↦ by
    have hm₀_ei : m₀ * e i = d (e i) * e i := by
      simp only [m₀, Finset.sum_mul]
      rw [Finset.sum_eq_single i]
      · rw [mul_assoc, hee i]
      · intro k _ hki; rw [mul_assoc, he_ne hki, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hei_m₀ : e i * m₀ = - (e i * d (e i)) := by
      have hsum_e : (∑ k : Fin n, e k) = 1 := by
        ext r s
        simp only [e, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single r]
        · by_cases hrs : r = s <;> simp [hrs]
        · intro k _ hkr; simp [hkr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hterm : ∀ k : Fin n, e i * (d (e k) * e k) = - (e i * d (e i) * e k) := fun k ↦ by
        by_cases hki : k = i
        · subst hki; rw [← mul_assoc, he_e_e k, neg_zero]
        · rw [← mul_assoc]; exact he_off (Ne.symm hki)
      calc e i * m₀ = ∑ k : Fin n, e i * (d (e k) * e k) := by simp [m₀, Finset.mul_sum]
        _ = ∑ k : Fin n, - (e i * d (e i) * e k) := Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = - (e i * d (e i) * ∑ k : Fin n, e k) := by rw [Finset.sum_neg_distrib, Finset.mul_sum]
        _ = - (e i * d (e i)) := by rw [hsum_e, mul_one]
    simp only [d₁, ad₀, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      hm₀_ei, hei_m₀, sub_neg_eq_add]
    rw [← he_diag i, sub_self]
  have hd₁_diag_entry : ∀ (i : Fin n) (a : A),
      ∃ b : A, d₁ (Matrix.single i i a) = Matrix.single i i b := fun i a ↦ by
    refine ⟨d₁ (Matrix.single i i a) i i, matrix_eq_single_of_off_eq_zero _ i i fun r s hrs ↦ ?_⟩
    have hk_eq : ∀ k : Fin n, k ≠ i →
        e k * d₁ (Matrix.single i i a) + d₁ (Matrix.single i i a) * e k = 0 := fun k hki ↦ by
      have horth : Matrix.single i i a ∘ⱼ e k = 0 := by
        rw [jordanMul_def, single_mul_single_ne i i k k hki.symm a 1,
          single_mul_single_ne k k i i hki 1 a, add_zero]
      have h := hd₁ (Matrix.single i i a) (e k)
      rw [horth, map_zero, hd₁_e k, jordanMul_zero, add_zero] at h
      simpa only [jordanMul_def, add_comm] using h.symm
    by_cases hr : r = i
    · subst hr
      have hsi : s ≠ r := fun h ↦ hrs ⟨rfl, h⟩
      have h0 := matrix_ext_apply (hk_eq s hsi) r s
      simp only [e, Matrix.add_apply, Matrix.zero_apply, single_mul_apply_eq,
        mul_single_apply_eq, mul_one, ↓reduceIte, hsi, zero_add] at h0
      exact h0
    · by_cases hs : s = i
      · subst hs
        have h0 := matrix_ext_apply (hk_eq r hr) r s
        simp only [e, Matrix.add_apply, Matrix.zero_apply, single_mul_apply_eq,
          mul_single_apply_eq, one_mul, ↓reduceIte, hr, add_zero] at h0
        exact h0
      · by_cases hrs' : r = s
        · subst hrs'
          have h0 := matrix_ext_apply (hk_eq r hr) r r
          simp only [e, Matrix.add_apply, Matrix.zero_apply, single_mul_apply_eq,
            mul_single_apply_eq, one_mul, mul_one, ↓reduceIte, ← two_nsmul] at h0
          exact nsmul_two_cancel_mat hchar (by simpa only [nsmul_zero] using h0)
        · have h0 := matrix_ext_apply (hk_eq r hr) r s
          simp only [e, Matrix.add_apply, Matrix.zero_apply, single_mul_apply_eq,
            mul_single_apply_eq, one_mul, ↓reduceIte, hrs', add_zero] at h0
          exact h0
  have hd₁_off_support : ∀ {i j : Fin n}, i ≠ j → ∀ (a : A),
      ∃ u v : A, d₁ (Matrix.single i j a) = Matrix.single i j u + Matrix.single j i v :=
    fun {i j} hij a ↦ by
      refine ⟨d₁ (Matrix.single i j a) i j, d₁ (Matrix.single i j a) j i, ?_⟩
      have h_ei : d₁ (Matrix.single i j a) =
          e i * d₁ (Matrix.single i j a) + d₁ (Matrix.single i j a) * e i := by
        have hmul : e i ∘ⱼ Matrix.single i j a = Matrix.single i j a := by
          rw [jordanMul_def, single_mul_single_eq, one_mul,
            single_mul_single_ne i j i i hij.symm a 1, add_zero]
        have h := hd₁ (e i) (Matrix.single i j a)
        rw [hmul, hd₁_e i, zero_jordanMul, zero_add] at h
        simpa only [jordanMul_def] using h
      have h_ej : d₁ (Matrix.single i j a) =
          d₁ (Matrix.single i j a) * e j + e j * d₁ (Matrix.single i j a) := by
        have hmul : Matrix.single i j a ∘ⱼ e j = Matrix.single i j a := by
          rw [jordanMul_def, single_mul_single_eq, mul_one,
            single_mul_single_ne j j i j hij.symm 1 a, add_zero]
        have h := hd₁ (Matrix.single i j a) (e j)
        rw [hmul, hd₁_e j, jordanMul_zero, add_zero] at h
        simpa only [jordanMul_def] using h
      ext r s
      by_cases h1 : r = i ∧ s = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
      · by_cases h2 : r = j ∧ s = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij.symm]
        · rw [Matrix.add_apply, single_apply_ne h1, single_apply_ne h2, add_zero]
          by_cases hr_i : r = i
          · subst hr_i
            have hs_j : s ≠ j := fun hs ↦ h1 ⟨rfl, hs⟩
            by_cases hr_s : r = s
            · subst hr_s
              have h0 := matrix_ext_apply h_ei r r
              simp only [e, Matrix.add_apply, single_mul_apply_eq, mul_single_apply_eq,
                one_mul, mul_one, ↓reduceIte, ← two_nsmul] at h0
              have hadd : d₁ (Matrix.single r j a) r r + d₁ (Matrix.single r j a) r r =
                  d₁ (Matrix.single r j a) r r + 0 := by
                rw [← two_nsmul, add_zero]; exact h0.symm
              exact add_left_cancel hadd
            · have h0 := matrix_ext_apply h_ej r s
              simp only [e, Matrix.add_apply, single_mul_apply_eq, mul_single_apply_eq,
                hs_j.symm, hij.symm, ↓reduceIte, zero_add] at h0
              exact h0
          · by_cases hs_i : s = i
            · subst hs_i
              have hr_j : r ≠ j := fun hr ↦ h2 ⟨hr, rfl⟩
              have h0 := matrix_ext_apply h_ej r s
              simp only [e, Matrix.add_apply, single_mul_apply_eq, mul_single_apply_eq,
                hr_j.symm, hij.symm, ↓reduceIte, add_zero] at h0
              exact h0
            · have h0 := matrix_ext_apply h_ei r s
              simp only [e, Matrix.add_apply, single_mul_apply_eq, mul_single_apply_eq,
                Ne.symm hr_i, Ne.symm hs_i, ↓reduceIte, zero_add] at h0
              exact h0
  have hd₁_off : ∀ {i j : Fin n}, i ≠ j → ∀ (a : A),
      ∃ u : A, d₁ (Matrix.single i j a) = Matrix.single i j u := fun {i j} hij a ↦ by
    obtain ⟨u₁, v₁, hv₁⟩ := hd₁_off_support hij (1 : A)
    have hv₁_zero : v₁ = 0 := by
      have hsq : Matrix.single i j (1 : A) ∘ⱼ Matrix.single i j (1 : A) = 0 := by
        rw [jordanMul_def, single_mul_single_ne i j i j hij.symm 1 1, add_zero]
      have h := hd₁ (Matrix.single i j (1 : A)) (Matrix.single i j (1 : A))
      rw [hsq, map_zero, hv₁] at h
      have h0 := matrix_ext_apply h i i
      simp only [jordanMul_def, Matrix.add_apply, Matrix.zero_apply, single_mul_apply_eq,
        mul_single_apply_eq, Matrix.single_apply, hij, hij.symm, and_self,
        ↓reduceIte, add_zero, zero_add, ← two_nsmul] at h0
      exact nsmul_two_cancel_mat hchar (by simpa only [nsmul_zero, one_mul] using h0.symm)
    obtain ⟨u, v, hv⟩ := hd₁_off_support hij a
    obtain ⟨b, hb⟩ := hd₁_diag_entry i a
    have hprod : Matrix.single i i a ∘ⱼ Matrix.single i j (1 : A) = Matrix.single i j a := by
      rw [jordanMul_def, single_mul_single_eq, mul_one,
        single_mul_single_ne i j i i hij.symm 1 a, add_zero]
    have h := hd₁ (Matrix.single i i a) (Matrix.single i j (1 : A))
    rw [hprod, hb, hv₁, hv₁_zero, Matrix.single_zero, add_zero, hv] at h
    have hji := matrix_ext_apply h j i
    simp only [jordanMul_def, Matrix.add_apply, mul_single_apply_eq,
      Matrix.single_apply, hij, hij.symm, and_self, ↓reduceIte,
      zero_mul, add_zero, zero_add] at hji
    exact ⟨u, by rw [hv, hji, Matrix.single_zero, add_zero]⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let δ₀ : A →ₗ[F] A :=
    { toFun := fun a ↦ d₁ (Matrix.single i₀ i₀ a) i₀ i₀
      map_add' := fun a b ↦ by rw [Matrix.single_add, map_add, Matrix.add_apply]
      map_smul' := fun c a ↦ by
        rw [← Matrix.smul_single, map_smul, Matrix.smul_apply, RingHom.id_apply] }
  have hd₁_i₀ : ∀ a : A, d₁ (Matrix.single i₀ i₀ a) = Matrix.single i₀ i₀ (δ₀ a) := fun a ↦ by
    obtain ⟨b, hb⟩ := hd₁_diag_entry i₀ a
    have hb_eq : b = δ₀ a := by
      have h := matrix_ext_apply hb i₀ i₀; simpa [δ₀] using h.symm
    rwa [hb_eq] at hb
  have hδ₀_der : ∀ a b : A, δ₀ (a * b) = δ₀ a * b + a * δ₀ b := by
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by
      intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    let α : A → A := fun a ↦ d₁ (Matrix.single i₀ i₁ a) i₀ i₁
    have hd₁_01 : ∀ a : A, d₁ (Matrix.single i₀ i₁ a) = Matrix.single i₀ i₁ (α a) := fun a ↦ by
      obtain ⟨u, hu⟩ := hd₁_off hi₀₁ a
      have hu_eq : u = α a := by
        have h := matrix_ext_apply hu i₀ i₁; simpa [α] using h.symm
      rwa [hu_eq] at hu
    let δ₁ : A → A := fun a ↦ d₁ (Matrix.single i₁ i₁ a) i₁ i₁
    have hd₁_11 : ∀ a : A, d₁ (Matrix.single i₁ i₁ a) = Matrix.single i₁ i₁ (δ₁ a) := fun a ↦ by
      obtain ⟨b, hb⟩ := hd₁_diag_entry i₁ a
      have hb_eq : b = δ₁ a := by
        have h := matrix_ext_apply hb i₁ i₁; simpa [δ₁] using h.symm
      rwa [hb_eq] at hb
    have h_left : ∀ a : A, α a = δ₀ a + a * α 1 := fun a ↦ by
      have hprod : Matrix.single i₀ i₀ a ∘ⱼ Matrix.single i₀ i₁ (1 : A) =
          Matrix.single i₀ i₁ a := by
        rw [jordanMul_def, single_mul_single_eq, mul_one,
          single_mul_single_ne i₀ i₁ i₀ i₀ hi₀₁.symm 1 a, add_zero]
      have h := hd₁ (Matrix.single i₀ i₀ a) (Matrix.single i₀ i₁ (1 : A))
      rw [hprod, hd₁_i₀ a, hd₁_01 1, hd₁_01 a] at h
      have h01 := matrix_ext_apply h i₀ i₁
      simpa only [jordanMul_def, Matrix.add_apply, single_mul_apply_eq, mul_single_apply_eq,
        Matrix.single_apply, hi₀₁, hi₀₁.symm, and_false, and_self, ↓reduceIte,
        mul_one, zero_mul, mul_zero, add_zero, zero_add] using h01
    have h_right : ∀ a b : A, α (a * b) = α a * b + a * δ₁ b := fun a b ↦ by
      have hprod : Matrix.single i₀ i₁ a ∘ⱼ Matrix.single i₁ i₁ b =
          Matrix.single i₀ i₁ (a * b) := by
        rw [jordanMul_def, single_mul_single_eq,
          single_mul_single_ne i₁ i₁ i₀ i₁ hi₀₁.symm b a, add_zero]
      have h := hd₁ (Matrix.single i₀ i₁ a) (Matrix.single i₁ i₁ b)
      rw [hprod, hd₁_01 a, hd₁_11 b, hd₁_01 (a * b)] at h
      have h01 := matrix_ext_apply h i₀ i₁
      simpa only [jordanMul_def, Matrix.add_apply, single_mul_apply_eq, mul_single_apply_eq,
        Matrix.single_apply, hi₀₁, hi₀₁.symm, and_false, and_self, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add] using h01
    have h_rel : ∀ b : A, δ₀ b + b * α 1 = α 1 * b + δ₁ b := fun b ↦ by
      have h2 := h_right 1 b; rw [one_mul, one_mul] at h2
      exact (h_left b).symm.trans h2
    intro a b
    calc δ₀ (a * b) = α (a * b) - a * b * α 1 := eq_sub_of_add_eq (h_left (a * b)).symm
      _ = (δ₀ a + a * α 1) * b + a * δ₁ b - a * b * α 1 := by rw [h_right a b, h_left a]
      _ = δ₀ a * b + a * (α 1 * b + δ₁ b) - a * b * α 1 := by noncomm_ring
      _ = δ₀ a * b + a * (δ₀ b + b * α 1) - a * b * α 1 := by rw [← h_rel b]
      _ = δ₀ a * b + a * δ₀ b := by noncomm_ring
  let d_ent : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A := entrywiseDer n δ₀
  let d₂ : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A := d₁ - d_ent
  have hd₂_mem : d₂ ∈ jordanDerSubmodule F (Matrix (Fin n) (Fin n) A) :=
    sub_mem hd₁_mem
      (derSubmodule_le_jordanDerSubmodule (entrywiseDer_mem_derSubmodule n δ₀ hδ₀_der))
  have hd₂ : ∀ x y : Matrix (Fin n) (Fin n) A, d₂ (x ∘ⱼ y) = d₂ x ∘ⱼ y + x ∘ⱼ d₂ y :=
    mem_jordanDerSubmodule.mp hd₂_mem
  have hd₂_00 : ∀ a : A, d₂ (Matrix.single i₀ i₀ a) = 0 := fun a ↦ by
    simp only [d₂, d_ent, LinearMap.sub_apply]
    rw [hd₁_i₀ a, entrywiseDer_single, sub_self]
  have hd₂_0j : ∀ {j : Fin n}, i₀ ≠ j → ∀ (a : A),
      d₂ (Matrix.single i₀ j a) =
        Matrix.single i₀ j (a * d₂ (Matrix.single i₀ j 1) i₀ j) :=
    fun {j} hij a ↦ by
      have hd₂_off : ∀ c : A, ∃ w : A, d₂ (Matrix.single i₀ j c) = Matrix.single i₀ j w :=
        fun c ↦ by
        obtain ⟨u, hu⟩ := hd₁_off hij c
        refine ⟨u - δ₀ c, ?_⟩
        simp only [d₂, d_ent, LinearMap.sub_apply]
        rw [hu, entrywiseDer_single, single_sub]
      obtain ⟨w, hw⟩ := hd₂_off a
      obtain ⟨w₁, hw₁⟩ := hd₂_off 1
      have hprod : Matrix.single i₀ i₀ a ∘ⱼ Matrix.single i₀ j (1 : A) =
          Matrix.single i₀ j a := by
        rw [jordanMul_def, single_mul_single_eq, mul_one,
          single_mul_single_ne i₀ j i₀ i₀ hij.symm 1 a, add_zero]
      have h := hd₂ (Matrix.single i₀ i₀ a) (Matrix.single i₀ j (1 : A))
      rw [hprod, hd₂_00 a, zero_jordanMul, zero_add, hw₁, hw, jordanMul_def,
        single_mul_single_eq, single_mul_single_ne i₀ j i₀ i₀ hij.symm w₁ a, add_zero] at h
      have h0j := matrix_ext_apply h i₀ j
      simp only [Matrix.single_apply, and_self, ↓reduceIte] at h0j
      have hw₁_eq : w₁ = d₂ (Matrix.single i₀ j 1) i₀ j := by
        have := matrix_ext_apply hw₁ i₀ j; simpa using this.symm
      rw [hw, h0j, hw₁_eq]
  let cDiag : Fin n → A := fun j ↦ if i₀ ≠ j then d₂ (Matrix.single i₀ j 1) i₀ j else 0
  let m₁ : Matrix (Fin n) (Fin n) A := diagMat cDiag
  let ad₁ : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A :=
    LinearMap.mulLeft F m₁ - LinearMap.mulRight F m₁
  let d₃ : Matrix (Fin n) (Fin n) A →ₗ[F] Matrix (Fin n) (Fin n) A := d₂ + ad₁
  have hd₃_mem : d₃ ∈ jordanDerSubmodule F (Matrix (Fin n) (Fin n) A) :=
    add_mem hd₂_mem (derSubmodule_le_jordanDerSubmodule (innerDer_mem_derSubmodule_mat m₁))
  have hd₃ : ∀ x y : Matrix (Fin n) (Fin n) A, d₃ (x ∘ⱼ y) = d₃ x ∘ⱼ y + x ∘ⱼ d₃ y :=
    mem_jordanDerSubmodule.mp hd₃_mem
  have hcDiag_0 : cDiag i₀ = 0 := by simp [cDiag]
  have hcDiag_j : ∀ {j : Fin n}, i₀ ≠ j → cDiag j = d₂ (Matrix.single i₀ j 1) i₀ j :=
    fun hij ↦ ite_eq_left_iff.mpr fun h ↦ absurd hij h
  have hd₃_00 : ∀ a : A, d₃ (Matrix.single i₀ i₀ a) = 0 := fun a ↦ by
    simp only [d₃, ad₁, m₁, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [hd₂_00 a, diagMat_mul_single, single_mul_diagMat, hcDiag_0, zero_mul, mul_zero,
      sub_self, add_zero]
  have hd₃_0j : ∀ {j : Fin n}, i₀ ≠ j → ∀ (a : A), d₃ (Matrix.single i₀ j a) = 0 :=
    fun {j} hij a ↦ by
      simp only [d₃, ad₁, m₁, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [hd₂_0j hij a, diagMat_mul_single, single_mul_diagMat, hcDiag_0, zero_mul,
        Matrix.single_zero, zero_sub, hcDiag_j hij, add_neg_cancel]
  have hd₃_j0_and_jj : ∀ {j : Fin n}, i₀ ≠ j → ∀ (a : A),
      d₃ (Matrix.single j i₀ a) = 0 ∧ d₃ (Matrix.single j j a) = 0 := fun {j} hij a ↦ by
    obtain ⟨u₁, hu₁⟩ := hd₁_off hij.symm a
    have hu : d₃ (Matrix.single j i₀ a) = Matrix.single j i₀ (u₁ - δ₀ a + cDiag j * a) := by
      simp only [d₃, d₂, ad₁, d_ent, m₁, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [hu₁, entrywiseDer_single, diagMat_mul_single, single_mul_diagMat, hcDiag_0, mul_zero,
        Matrix.single_zero, sub_zero, ← single_sub, ← Matrix.single_add]
    obtain ⟨b, hb⟩ := hd₁_diag_entry j a
    have hv : d₃ (Matrix.single j j a) =
        Matrix.single j j (b - δ₀ a + (cDiag j * a - a * cDiag j)) := by
      simp only [d₃, d₂, ad₁, d_ent, m₁, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [hb, entrywiseDer_single, diagMat_mul_single, single_mul_diagMat, ← single_sub,
        ← single_sub, ← Matrix.single_add]
    have hprod : Matrix.single i₀ j (1 : A) ∘ⱼ Matrix.single j i₀ a =
        Matrix.single i₀ i₀ a + Matrix.single j j a := by
      rw [jordanMul_def, single_mul_single_eq, one_mul, single_mul_single_eq, mul_one]
    have h := hd₃ (Matrix.single i₀ j (1 : A)) (Matrix.single j i₀ a)
    rw [hprod, map_add, hd₃_0j hij 1, zero_jordanMul, zero_add, hd₃_00 a, zero_add, hu, hv,
      jordanMul_def, single_mul_single_eq, one_mul, single_mul_single_eq, mul_one] at h
    have h00 := matrix_ext_apply h i₀ i₀
    have hjj := matrix_ext_apply h j j
    simp only [Matrix.add_apply, Matrix.single_apply, and_self, ↓reduceIte,
      hij, hij.symm, add_zero, zero_add] at h00 hjj
    exact ⟨by rw [hu, h00.symm, Matrix.single_zero], by rw [hv, hjj, h00.symm, Matrix.single_zero]⟩
  have hd₃_single : ∀ (i j : Fin n) (a : A), d₃ (Matrix.single i j a) = 0 := by
    intro i j a
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : i₀ = j
      · subst hj; exact hd₃_00 a
      · exact hd₃_0j hj a
    · by_cases hj : j = i₀
      · subst hj; exact (hd₃_j0_and_jj (Ne.symm hi) a).1
      · by_cases hij : i = j
        · subst hij; exact (hd₃_j0_and_jj (Ne.symm hi) a).2
        · have hprod : Matrix.single i i₀ a ∘ⱼ Matrix.single i₀ j (1 : A) =
              Matrix.single i j a := by
            rw [jordanMul_def, single_mul_single_eq, mul_one,
              single_mul_single_ne i₀ j i i₀ (Ne.symm hij) 1 a, add_zero]
          have h := hd₃ (Matrix.single i i₀ a) (Matrix.single i₀ j (1 : A))
          rw [hprod, (hd₃_j0_and_jj (Ne.symm hi) a).1, hd₃_0j (Ne.symm hj) 1,
            zero_jordanMul, jordanMul_zero, add_zero] at h
          exact h
  have hd₃_eq_zero : d₃ = 0 := by
    ext M r s
    rw [matrix_eq_sum_single M, map_sum]
    simp [map_sum, hd₃_single]
  have hd_eq : d = ad₀ + d_ent - ad₁ := by
    calc d = d₃ + (ad₀ + d_ent - ad₁) := by simp only [d₃, d₂, d₁]; abel
      _ = ad₀ + d_ent - ad₁ := by rw [hd₃_eq_zero, zero_add]
  rw [hd_eq]
  exact sub_mem (add_mem (innerDer_mem_derSubmodule_mat m₀)
    (entrywiseDer_mem_derSubmodule n δ₀ hδ₀_der)) (innerDer_mem_derSubmodule_mat m₁)

/-- For `n ≥ 2` and a field `F` with `2 ≠ 0`, every quasi Jordan derivation of the matrix algebra
`M_n(A)` over a unital `F`-algebra `A` is the sum of a centralizer and a derivation:
`QJDer(M_n(A)) = Cent(M_n(A)) ⊔ Der(M_n(A))`. -/
theorem quasiJordanDer_matrix_eq_cent_sup_der {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] {n : ℕ} (hn : 2 ≤ n) :
    quasiJordanDerSubmodule F (Matrix (Fin n) (Fin n) A) =
      centSubmodule F (Matrix (Fin n) (Fin n) A) ⊔
        derSubmodule F (Matrix (Fin n) (Fin n) A) := by
  let R := Matrix (Fin n) (Fin n) A
  refine le_antisymm ?_ (sup_le
    ((centSubmodule_le_jordanCentSubmodule.trans le_sup_left).trans
      sup_jordanCent_jordanDer_le_quasiJordanDer)
    ((derSubmodule_le_jordanDerSubmodule.trans le_sup_right).trans
      sup_jordanCent_jordanDer_le_quasiJordanDer))
  intro f hf
  let α : R := (2 : F)⁻¹ • f 1
  have hfeq := quasiJordanDer_identity_mat hchar hf
  have hα_comm_idem : ∀ e : R, IsIdempotentElem e → Commute α e := fun e he ↦ by
    have hee : e * e = e := he
    have h1 := hfeq e e
    rw [show e ∘ⱼ e = (2 : ℕ) • e by rw [jordanMul_def, hee, two_nsmul],
      map_nsmul, jordanMul_smul] at h1
    change f e ∘ⱼ e + e ∘ⱼ f e = (2 : ℕ) • f e + (2 : ℕ) • (α ∘ⱼ e) at h1
    have h2 : f e ∘ⱼ e = f e + α ∘ⱼ e := by
      apply nsmul_two_cancel_mat hchar
      calc (2 : ℕ) • (f e ∘ⱼ e) = f e ∘ⱼ e + e ∘ⱼ f e := by
            rw [jordanMul_comm e (f e), two_nsmul]
        _ = (2 : ℕ) • (f e + α ∘ⱼ e) := by rw [h1, nsmul_add]
    have h3 : f e * e + e * f e = f e + α * e + e * α := by
      simpa only [jordanMul_def, ← add_assoc] using h2
    have hleft : e * α * (1 - e) = 0 := by
      have hm := congr_arg (fun z : R ↦ e * z * (1 - e)) h3
      have hexp1 : e * (f e * e + e * f e) * (1 - e) = e * f e * (1 - e) := by
        calc e * (f e * e + e * f e) * (1 - e)
            = e * f e * (e - e * e) + (e * e) * f e * (1 - e) := by noncomm_ring
          _ = e * f e * (1 - e) := by rw [hee]; noncomm_ring
      have hexp2 : e * (f e + α * e + e * α) * (1 - e) =
          e * f e * (1 - e) + e * α * (1 - e) := by
        calc e * (f e + α * e + e * α) * (1 - e)
            = e * f e * (1 - e) + e * α * (e - e * e) + (e * e) * α * (1 - e) := by noncomm_ring
          _ = e * f e * (1 - e) + e * α * (1 - e) := by rw [hee]; noncomm_ring
      rw [hexp1, hexp2] at hm
      exact add_left_cancel (by simpa only [add_zero] using hm.symm)
    have hright : (1 - e) * α * e = 0 := by
      have hm := congr_arg (fun z : R ↦ (1 - e) * z * e) h3
      have hexp1 : (1 - e) * (f e * e + e * f e) * e = (1 - e) * f e * e := by
        calc (1 - e) * (f e * e + e * f e) * e
            = (1 - e) * f e * (e * e) + (e - e * e) * f e * e := by noncomm_ring
          _ = (1 - e) * f e * e := by rw [hee]; noncomm_ring
      have hexp2 : (1 - e) * (f e + α * e + e * α) * e =
          (1 - e) * f e * e + (1 - e) * α * e := by
        calc (1 - e) * (f e + α * e + e * α) * e
            = (1 - e) * f e * e + (1 - e) * α * (e * e) + (e - e * e) * α * e := by noncomm_ring
          _ = (1 - e) * f e * e + (1 - e) * α * e := by rw [hee]; noncomm_ring
      rw [hexp1, hexp2] at hm
      exact add_left_cancel (by simpa only [add_zero] using hm.symm)
    rw [Commute, SemiconjBy]
    calc α * e = e * α * e + (1 - e) * α * e := by noncomm_ring
      _ = e * α * e := by rw [hright, add_zero]
      _ = e * α * e + e * α * (1 - e) := by rw [hleft, add_zero]
      _ = e * α := by noncomm_ring
  let commAlg : Subalgebra F R :=
    { carrier := {x : R | α * x = x * α}
      mul_mem' := fun {x y} hx hy ↦ by
        calc α * (x * y) = (α * x) * y := (mul_assoc _ _ _).symm
          _ = x * (α * y) := by rw [hx, mul_assoc]
          _ = (x * y) * α := by rw [hy, mul_assoc]
      one_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change α * (x + y) = (x + y) * α
        have hx' : α * x = x * α := hx
        have hy' : α * y = y * α := hy
        calc α * (x + y) = α * x + α * y := mul_add _ _ _
          _ = x * α + y * α := by rw [hx', hy']
          _ = (x + y) * α := (add_mul _ _ _).symm
      zero_mem' := by simp
      algebraMap_mem' := fun c ↦ by simp [Algebra.commutes] }
  have hα_center : α ∈ Subalgebra.center F R := by
    rw [Subalgebra.mem_center_iff]
    intro x
    have hle : Algebra.adjoin F {e : R | IsIdempotentElem e} ≤ commAlg :=
      Algebra.adjoin_le (S := commAlg) fun e he ↦ (hα_comm_idem e he).eq
    have hmem : x ∈ idemSubalgebra F R := by rw [idemSubalgebra_matrix_eq_top hn]; trivial
    exact (hle (mem_idemSubalgebra_iff.mp hmem)).symm
  let cMap : R →ₗ[F] R := LinearMap.mulLeft F α + LinearMap.mulRight F α
  let d : R →ₗ[F] R := f - cMap
  have hcMap : cMap ∈ centSubmodule F R :=
    jordanMul_mem_centSubmodule_of_mem_center_mat hα_center
  have hd_jder : d ∈ jordanDerSubmodule F R := by
    rw [mem_jordanDerSubmodule]
    intro x y
    have hα_comm : ∀ z : R, z * α = α * z := Subalgebra.mem_center_iff.mp hα_center
    have hxy := hfeq x y
    change f x ∘ⱼ y + x ∘ⱼ f y = f (x ∘ⱼ y) + cMap (x ∘ⱼ y) at hxy
    simp only [d, cMap, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, jordanMul_def] at hxy ⊢
    have hxy' : f (x * y + y * x) = f x * y + y * f x + (x * f y + f y * x) -
        (α * (x * y + y * x) + (x * y + y * x) * α) := eq_sub_of_add_eq hxy.symm
    rw [hxy']
    simp only [mul_add, add_mul, sub_mul, mul_sub, ← mul_assoc, hα_comm]
    abel
  have hd_der : d ∈ derSubmodule F R := by
    rw [← jordanDerSubmodule_matrix_eq_derSubmodule hchar hn]
    exact hd_jder
  rw [show f = cMap + d by simp [d]]
  exact Submodule.add_mem_sup hcMap hd_der

end MatrixAlgebras

end Papers.arxiv_2501_19078
