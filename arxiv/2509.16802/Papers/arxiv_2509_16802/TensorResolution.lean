module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.CyclicResolution

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tensor Product and Equivariant Transport of Free `R[G]`-Resolutions

Constructs the graded tensor product `tensorRes A B` of two `FreeGComplex`es with its
Koszul-signed differential and diagonal `Δ_{A ⊗ B}`, together with `transportRes e C`
transporting a `FreeGComplex` across an additive group equivalence `e : G₁ ≃+ G₂`.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 4. Tensor Product `tensorRes A B` and Transport `transportRes e C` -/

/-- Basis element `⟨p, q, hpq, a, b⟩` of degree `n = p + q` in `A ⊗ B`. -/
@[ext]
structure TensorBasis (BA BB : ℕ → Type) (n : ℕ) where
  /-- Degree in the left factor `A`. -/
  p : ℕ
  /-- Degree in the right factor `B`. -/
  q : ℕ
  /-- Total degree constraint `p + q = n`. -/
  hpq : p + q = n
  /-- Basis element of `A` in degree `p`. -/
  a : BA p
  /-- Basis element of `B` in degree `q`. -/
  b : BB q

/-- Bilinear tensor product of chains in `A` and `B` into `A ⊗ B`. -/
noncomputable def tensorChain {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (c₁ : (G₁ × BA p) →₀ R) (c₂ : (G₂ × BB q) →₀ R) :
    ((G₁ × G₂) × TensorBasis BA BB n) →₀ R :=
  c₁.sum fun x r₁ ↦ c₂.sum fun y r₂ ↦
    Finsupp.single ((x.1, y.1), ⟨p, q, hpq, x.2, y.2⟩) (r₁ * r₂)

/-- Koszul-signed tensor product of two `FreePairElem` chains into `A ⊗ B`. -/
noncomputable def tensorPairChain {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (z₁ : FreePairElem G₁ BA p →₀ R) (z₂ : FreePairElem G₂ BB q →₀ R) :
    FreePairElem (G₁ × G₂) (TensorBasis BA BB) n →₀ R :=
  z₁.sum fun x r₁ ↦ z₂.sum fun y r₂ ↦
    Finsupp.single
      ⟨x.p + y.p, x.q + y.q, by have := x.hpq; have := y.hpq; omega,
        (x.g₁, y.g₁), ⟨x.p, y.p, rfl, x.b₁, y.b₁⟩,
        (x.g₂, y.g₂), ⟨x.q, y.q, rfl, x.b₂, y.b₂⟩⟩
      ((-1 : R) ^ (x.q * y.p) * r₁ * r₂)

/-- Boundary generator of `A ⊗ B`. -/
@[expose] noncomputable def tensorBdryGen {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (A : FreeGComplex G₁ R) (B : FreeGComplex G₂ R) {n : ℕ}
    (t : TensorBasis A.Basis B.Basis (n + 1)) :
    ((G₁ × G₂) × TensorBasis A.Basis B.Basis n) →₀ R :=
  (match t.p, t.hpq, t.a with
   | 0, _, _ => 0
   | p' + 1, hpq, a =>
     tensorChain (by omega : p' + t.q = n) (A.bdryGen a) (Finsupp.single (0, t.b) 1)) +
  (match t.q, t.hpq, t.b with
   | 0, _, _ => 0
   | q' + 1, hpq, b =>
     (-1 : R) ^ t.p •
       tensorChain (by omega : t.p + q' = n) (Finsupp.single (0, t.a) 1) (B.bdryGen b))

/-- Diagonal generator of `A ⊗ B`. -/
@[expose] noncomputable def tensorDiagGen {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (A : FreeGComplex G₁ R) (B : FreeGComplex G₂ R) {n : ℕ}
    (t : TensorBasis A.Basis B.Basis n) :
    FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n →₀ R :=
  tensorPairChain t.hpq (A.diagGen t.a) (B.diagGen t.b)

/-- `tensorChain` is zero when its left argument is zero. -/
theorem tensorChain_zero_left {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (c₂ : (G₂ × BB q) →₀ R) : tensorChain (G₁ := G₁) (BA := BA) hpq 0 c₂ = 0 :=
  Finsupp.sum_zero_index

/-- `tensorChain` is zero when its right argument is zero. -/
theorem tensorChain_zero_right {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (c₁ : (G₁ × BA p) →₀ R) : tensorChain (G₂ := G₂) (BB := BB) hpq c₁ 0 = 0 := by
  unfold tensorChain; simp

/-- `tensorChain` is additive in its left argument. -/
theorem tensorChain_add_left {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (c₁ c₁' : (G₁ × BA p) →₀ R) (c₂ : (G₂ × BB q) →₀ R) :
    tensorChain hpq (c₁ + c₁') c₂ = tensorChain hpq c₁ c₂ + tensorChain hpq c₁' c₂ := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun x a b ↦ ?_)
  refine Finsupp.induction_linear c₂ ?_ ?_ ?_
  · simp
  · intro d₁ d₂ h₁ h₂
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]), h₁, h₂]
    abel
  · intro y r; simp [add_mul, Finsupp.single_add]

/-- `tensorChain` is additive in its right argument. -/
theorem tensorChain_add_right {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (c₁ : (G₁ × BA p) →₀ R) (c₂ c₂' : (G₂ × BB q) →₀ R) :
    tensorChain hpq c₁ (c₂ + c₂') = tensorChain hpq c₁ c₂ + tensorChain hpq c₁ c₂' := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp [tensorChain_zero_left]
  · intro x y hx hy
    rw [tensorChain_add_left, tensorChain_add_left, tensorChain_add_left, hx, hy]; abel
  · intro x r
    unfold tensorChain
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])

/-- `tensorChain` on singletons. -/
theorem tensorChain_single {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (g₁ : G₁) (a : BA p) (r₁ : R) (g₂ : G₂) (b : BB q) (r₂ : R) :
    tensorChain hpq (Finsupp.single (g₁, a) r₁) (Finsupp.single (g₂, b) r₂) =
      Finsupp.single ((g₁, g₂), ⟨p, q, hpq, a, b⟩) (r₁ * r₂) := by
  unfold tensorChain
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private theorem tensorChain_smul_left {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (s : R) (c₁ : (G₁ × BA p) →₀ R) (c₂ : (G₂ × BB q) →₀ R) :
    tensorChain hpq (s • c₁) c₂ = s • tensorChain hpq c₁ c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp [tensorChain_zero_left]
  · intro x y hx hy
    rw [smul_add, tensorChain_add_left, tensorChain_add_left, smul_add, hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp [tensorChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorChain_add_right, tensorChain_add_right, smul_add, hy₁, hy₂]
    · intro y r₂
      rw [Finsupp.smul_single, smul_eq_mul, tensorChain_single, tensorChain_single,
        Finsupp.smul_single, smul_eq_mul, mul_assoc]

private theorem tensorChain_smul_right {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (s : R) (c₁ : (G₁ × BA p) →₀ R) (c₂ : (G₂ × BB q) →₀ R) :
    tensorChain hpq c₁ (s • c₂) = s • tensorChain hpq c₁ c₂ := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp [tensorChain_zero_left]
  · intro x y hx hy
    rw [tensorChain_add_left, tensorChain_add_left, smul_add, hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp [tensorChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [smul_add, tensorChain_add_right, tensorChain_add_right, smul_add, hy₁, hy₂]
    · intro y r₂
      rw [Finsupp.smul_single, smul_eq_mul, tensorChain_single, tensorChain_single,
        Finsupp.smul_single, smul_eq_mul]
      congr 1; ring

private theorem freeAct_tensorChain {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (g₁ : G₁) (g₂ : G₂) (c₁ : (G₁ × BA p) →₀ R) (c₂ : (G₂ × BB q) →₀ R) :
    freeAct (g₁, g₂) (tensorChain hpq c₁ c₂) =
      tensorChain hpq (freeAct g₁ c₁) (freeAct g₂ c₂) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp [tensorChain_zero_left]
  · intro x y hx hy
    rw [tensorChain_add_left, freeAct_add, freeAct_add, tensorChain_add_left, hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp [tensorChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorChain_add_right, freeAct_add, freeAct_add, tensorChain_add_right, hy₁, hy₂]
    · intro y r₂
      rw [tensorChain_single, freeAct_single, freeAct_single, freeAct_single, tensorChain_single]
      rfl

/-- `tensorPairChain` is zero when its left argument is zero. -/
theorem tensorPairChain_zero_left {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (z₂ : FreePairElem G₂ BB q →₀ R) :
    tensorPairChain (G₁ := G₁) (BA := BA) hpq 0 z₂ = 0 :=
  Finsupp.sum_zero_index

/-- `tensorPairChain` is zero when its right argument is zero. -/
theorem tensorPairChain_zero_right {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (z₁ : FreePairElem G₁ BA p →₀ R) :
    tensorPairChain (G₂ := G₂) (BB := BB) hpq z₁ 0 = 0 := by
  unfold tensorPairChain; simp

/-- `tensorPairChain` is additive in its left argument. -/
theorem tensorPairChain_add_left {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (z₁ z₁' : FreePairElem G₁ BA p →₀ R) (z₂ : FreePairElem G₂ BB q →₀ R) :
    tensorPairChain hpq (z₁ + z₁') z₂ =
      tensorPairChain hpq z₁ z₂ + tensorPairChain hpq z₁' z₂ := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun x a b ↦ ?_)
  refine Finsupp.induction_linear z₂ ?_ ?_ ?_
  · simp
  · intro d₁ d₂ h₁ h₂
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]), h₁, h₂]
    abel
  · intro y r
    have hmul : (-1 : R) ^ (x.q * y.p) * (a + b) * r =
        (-1 : R) ^ (x.q * y.p) * a * r + (-1 : R) ^ (x.q * y.p) * b * r := by ring
    simp [hmul, Finsupp.single_add]

/-- `tensorPairChain` is additive in its right argument. -/
theorem tensorPairChain_add_right {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (z₁ : FreePairElem G₁ BA p →₀ R) (z₂ z₂' : FreePairElem G₂ BB q →₀ R) :
    tensorPairChain hpq z₁ (z₂ + z₂') =
      tensorPairChain hpq z₁ z₂ + tensorPairChain hpq z₁ z₂' := by
  refine Finsupp.induction_linear z₁ ?_ ?_ ?_
  · simp [tensorPairChain_zero_left]
  · intro x y hx hy
    rw [tensorPairChain_add_left, tensorPairChain_add_left, tensorPairChain_add_left, hx, hy]; abel
  · intro x r
    unfold tensorPairChain
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])

/-- `tensorPairChain` on singletons. -/
theorem tensorPairChain_single {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (x : FreePairElem G₁ BA p) (r₁ : R) (y : FreePairElem G₂ BB q) (r₂ : R) :
    tensorPairChain hpq (Finsupp.single x r₁) (Finsupp.single y r₂) =
      Finsupp.single
        ⟨x.p + y.p, x.q + y.q, by have := x.hpq; have := y.hpq; omega,
          (x.g₁, y.g₁), ⟨x.p, y.p, rfl, x.b₁, y.b₁⟩,
          (x.g₂, y.g₂), ⟨x.q, y.q, rfl, x.b₂, y.b₂⟩⟩
        ((-1 : R) ^ (x.q * y.p) * r₁ * r₂) := by
  unfold tensorPairChain
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private theorem tensorPairChain_smul_left {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (s : R) (z₁ : FreePairElem G₁ BA p →₀ R) (z₂ : FreePairElem G₂ BB q →₀ R) :
    tensorPairChain hpq (s • z₁) z₂ = s • tensorPairChain hpq z₁ z₂ := by
  refine Finsupp.induction_linear z₁ ?_ ?_ ?_
  · simp [tensorPairChain_zero_left]
  · intro x y hx hy
    rw [smul_add, tensorPairChain_add_left, tensorPairChain_add_left, smul_add, hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear z₂ ?_ ?_ ?_
    · simp [tensorPairChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorPairChain_add_right, tensorPairChain_add_right, smul_add, hy₁, hy₂]
    · intro y r₂
      rw [Finsupp.smul_single, smul_eq_mul, tensorPairChain_single, tensorPairChain_single,
        Finsupp.smul_single, smul_eq_mul]
      congr 1; ring

private theorem tensorPairChain_smul_right {G₁ G₂ : Type}
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (s : R) (z₁ : FreePairElem G₁ BA p →₀ R) (z₂ : FreePairElem G₂ BB q →₀ R) :
    tensorPairChain hpq z₁ (s • z₂) = s • tensorPairChain hpq z₁ z₂ := by
  refine Finsupp.induction_linear z₁ ?_ ?_ ?_
  · simp [tensorPairChain_zero_left]
  · intro x y hx hy
    rw [tensorPairChain_add_left, tensorPairChain_add_left, smul_add, hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear z₂ ?_ ?_ ?_
    · simp [tensorPairChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [smul_add, tensorPairChain_add_right, tensorPairChain_add_right, smul_add, hy₁, hy₂]
    · intro y r₂
      rw [Finsupp.smul_single, smul_eq_mul, tensorPairChain_single, tensorPairChain_single,
        Finsupp.smul_single, smul_eq_mul]
      congr 1; ring

private theorem freePairAct_tensorPairChain {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {BA BB : ℕ → Type} {R : Type} [CommRing R] {p q n : ℕ} (hpq : p + q = n)
    (g₁ : G₁) (g₂ : G₂) (z₁ : FreePairElem G₁ BA p →₀ R) (z₂ : FreePairElem G₂ BB q →₀ R) :
    freePairAct (g₁, g₂) (tensorPairChain hpq z₁ z₂) =
      tensorPairChain hpq (freePairAct g₁ z₁) (freePairAct g₂ z₂) := by
  refine Finsupp.induction_linear z₁ ?_ ?_ ?_
  · simp [tensorPairChain_zero_left]
  · intro x y hx hy
    rw [tensorPairChain_add_left, freePairAct_add, freePairAct_add, tensorPairChain_add_left,
      hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear z₂ ?_ ?_ ?_
    · simp [tensorPairChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorPairChain_add_right, freePairAct_add, freePairAct_add, tensorPairChain_add_right,
        hy₁, hy₂]
    · intro y r₂
      rw [tensorPairChain_single, freePairAct_single, freePairAct_single, freePairAct_single,
        tensorPairChain_single]
      rfl

private theorem tensorBdry_tensorChain {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (A : FreeGComplex G₁ R) (B : FreeGComplex G₂ R)
    {p q n : ℕ} (hpq : p + q = n + 1)
    (c₁ : (G₁ × A.Basis p) →₀ R) (c₂ : (G₂ × B.Basis q) →₀ R) :
    freeExtend (tensorBdryGen A B) (tensorChain hpq c₁ c₂) =
      (match p, hpq, c₁ with
       | 0, _, _ => 0
       | p' + 1, hpq, c₁ =>
         tensorChain (by omega : p' + q = n) (freeExtend A.bdryGen c₁) c₂) +
      (match q, hpq, c₂ with
       | 0, _, _ => 0
       | q' + 1, hpq, c₂ =>
         (-1 : R) ^ p •
           tensorChain (by omega : p + q' = n) c₁ (freeExtend B.bdryGen c₂)) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · cases p <;> cases q <;> simp [tensorChain_zero_left]
  · intro x y hx hy
    rw [tensorChain_add_left, freeExtend_add, hx, hy]
    cases p <;> cases q <;>
      simp only [freeExtend_add, tensorChain_add_left, smul_add, add_zero, zero_add]
    abel
  · intro x r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · cases p <;> cases q <;> simp [tensorChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorChain_add_right, freeExtend_add, hy₁, hy₂]
      cases p <;> cases q <;>
        simp only [freeExtend_add, tensorChain_add_right, smul_add, add_zero, zero_add]
      abel
    · intro y r₂
      rw [tensorChain_single, freeExtend_single]
      unfold tensorBdryGen
      rw [freeAct_add, smul_add]
      congr 1
      · cases p with
        | zero => simp
        | succ p' =>
          dsimp only
          have hy : Finsupp.single y r₂ = r₂ • Finsupp.single (y.1, y.2) (1 : R) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [freeAct_tensorChain, freeAct_single, add_zero, freeExtend_single, hy,
            tensorChain_smul_left, tensorChain_smul_right, smul_smul]
      · cases q with
        | zero => simp
        | succ q' =>
          dsimp only
          have hx : Finsupp.single x r₁ = r₁ • Finsupp.single (x.1, x.2) (1 : R) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [freeAct_smul, freeAct_tensorChain, freeAct_single, add_zero, freeExtend_single, hx,
            tensorChain_smul_left, tensorChain_smul_right, smul_smul, smul_smul, smul_smul]
          congr 1; ring

private theorem freeDiagExtend_tensorChain {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (A : FreeGComplex G₁ R) (B : FreeGComplex G₂ R)
    {p q n : ℕ} (hpq : p + q = n)
    (c₁ : (G₁ × A.Basis p) →₀ R) (c₂ : (G₂ × B.Basis q) →₀ R) :
    freeDiagExtend (tensorDiagGen A B) (tensorChain hpq c₁ c₂) =
      tensorPairChain hpq (freeDiagExtend A.diagGen c₁) (freeDiagExtend B.diagGen c₂) := by
  refine Finsupp.induction_linear c₁ ?_ ?_ ?_
  · simp [tensorChain_zero_left, tensorPairChain_zero_left]
  · intro x y hx hy
    rw [tensorChain_add_left, freeDiagExtend_add, freeDiagExtend_add, tensorPairChain_add_left,
      hx, hy]
  · intro x r₁
    refine Finsupp.induction_linear c₂ ?_ ?_ ?_
    · simp [tensorChain_zero_right, tensorPairChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorChain_add_right, freeDiagExtend_add, freeDiagExtend_add, tensorPairChain_add_right,
        hy₁, hy₂]
    · intro y r₂
      rw [tensorChain_single, freeDiagExtend_single, freeDiagExtend_single, freeDiagExtend_single,
        tensorPairChain_smul_left, tensorPairChain_smul_right, smul_smul]
      unfold tensorDiagGen
      rw [freePairAct_tensorPairChain]

private theorem freePairBdryCell_decomp {G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R)
    {n p q : ℕ} (hpq : p + q = n + 1) (g₁ : G) (b₁ : Basis p) (g₂ : G) (b₂ : Basis q) :
    freePairBdryCell bdryGen ⟨p, q, hpq, g₁, b₁, g₂, b₂⟩ =
      (match p, hpq, b₁ with
       | 0, _, _ => 0
       | p' + 1, _, b₁ =>
         (bdryGen b₁).sum fun y r ↦
           Finsupp.single ⟨p', q, by omega, g₁ + y.1, y.2, g₂, b₂⟩ r) +
      (match q, hpq, b₂ with
       | 0, _, _ => 0
       | q' + 1, _, b₂ =>
         (bdryGen b₂).sum fun y r ↦
           Finsupp.single ⟨p, q', by omega, g₁, b₁, g₂ + y.1, y.2⟩ ((-1 : R) ^ p * r)) := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' => rw [freePairBdryCell_zero_succ, zero_add]
  | succ p' =>
    cases q with
    | zero => rw [freePairBdryCell_succ_zero, add_zero]
    | succ q' => exact freePairBdryCell_succ_succ bdryGen hpq g₁ b₁ g₂ b₂

private theorem freePairBdryCell_smul_eq_add {G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R)
    {n p q : ℕ} (hpq : p + q = n + 1) (c : R) (g₁ : G) (b₁ : Basis p) (g₂ : G) (b₂ : Basis q)
    (L R' : FreePairElem G Basis n →₀ R)
    (hL0 : p = 0 → L = 0)
    (hLs : ∀ m (h : p = m + 1),
      c • (bdryGen (h ▸ b₁)).sum (fun y r ↦
        Finsupp.single ⟨m, q, by omega, g₁ + y.1, y.2, g₂, b₂⟩ r) = L)
    (hR0 : q = 0 → R' = 0)
    (hRs : ∀ m (h : q = m + 1),
      c • (bdryGen (h ▸ b₂)).sum (fun y r ↦
        Finsupp.single ⟨p, m, by omega, g₁, b₁, g₂ + y.1, y.2⟩ ((-1 : R) ^ p * r)) = R') :
    c • freePairBdryCell bdryGen ⟨p, q, hpq, g₁, b₁, g₂, b₂⟩ = L + R' := by
  rw [freePairBdryCell_decomp, smul_add]
  congr 1
  · cases p with
    | zero => rw [smul_zero, hL0 rfl]
    | succ m => exact hLs m rfl
  · cases q with
    | zero => rw [smul_zero, hR0 rfl]
    | succ m => exact hRs m rfl

private theorem freePairBdry_tensorPairChain {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (A : FreeGComplex G₁ R) (B : FreeGComplex G₂ R)
    {p q n : ℕ} (hpq : p + q = n + 1)
    (z₁ : FreePairElem G₁ A.Basis p →₀ R) (z₂ : FreePairElem G₂ B.Basis q →₀ R) :
    freePairBdry (tensorBdryGen A B) (tensorPairChain hpq z₁ z₂) =
      (match p, hpq, z₁ with
       | 0, _, _ => 0
       | p' + 1, hpq, z₁ =>
         tensorPairChain (by omega : p' + q = n) (freePairBdry A.bdryGen z₁) z₂) +
      (match q, hpq, z₂ with
       | 0, _, _ => 0
       | q' + 1, hpq, z₂ =>
         (-1 : R) ^ p •
           tensorPairChain (by omega : p + q' = n) z₁ (freePairBdry B.bdryGen z₂)) := by
  refine Finsupp.induction_linear z₁ ?_ ?_ ?_
  · cases p <;> cases q <;> simp [tensorPairChain_zero_left]
  · intro x y hx hy
    rw [tensorPairChain_add_left, freePairBdry_add, hx, hy]
    cases p <;> cases q <;>
      simp only [freePairBdry_add, tensorPairChain_add_left, smul_add, add_zero, zero_add]
    abel
  · intro x r₁
    refine Finsupp.induction_linear z₂ ?_ ?_ ?_
    · cases p <;> cases q <;> simp [tensorPairChain_zero_right]
    · intro y₁ y₂ hy₁ hy₂
      rw [tensorPairChain_add_right, freePairBdry_add, hy₁, hy₂]
      cases p <;> cases q <;>
        simp only [freePairBdry_add, tensorPairChain_add_right, smul_add, add_zero, zero_add]
      abel
    · intro y r₂
      rcases x with ⟨px, qx, hpx, gx1, bx1, gx2, bx2⟩
      rcases y with ⟨py, qy, hpy, gy1, by1, gy2, by2⟩
      rw [tensorPairChain_single, freePairBdry_single]
      -- Compute all 4 possible boundary pieces via explicit sum equality.
      have hL1 : ∀ {m : ℕ} (hpm : px + py = m + 1)
          (c : ((G₁ × G₂) × TensorBasis A.Basis B.Basis m) →₀ R),
          c.sum (fun w s ↦
            Finsupp.single (⟨m, qx + qy, by omega,
              (gx1, gy1) + w.1, w.2, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
              FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s) =
          c.sum (fun w s ↦
            Finsupp.single (⟨m, qx + qy, by omega,
              (gx1 + w.1.1, gy1 + w.1.2), w.2, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
              FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s) := by
        intro _ _ _; rfl
      -- Compute LHS = 4-term decomposition by casing on `px, qx, py, qy`.
      have hSign1 : ∀ (a b c : ℕ), (-1 : R) ^ a * (-1 : R) ^ b = (-1 : R) ^ (a + b) :=
        fun a b _ ↦ (pow_add (-1 : R) a b).symm
      -- Helper to push `tensorChain` into the left slot of `FreePairElem`.
      have hPushL : ∀ {u v m : ℕ} (huv : u + v = m) (hmn : m + (qx + qy) = n)
          (c₁ : (G₁ × A.Basis u) →₀ R) (c₂ : (G₂ × B.Basis v) →₀ R),
          (tensorChain huv c₁ c₂).sum (fun w s ↦
            Finsupp.single (⟨m, qx + qy, hmn, (gx1, gy1) + w.1, w.2,
              (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
              FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s) =
          c₁.sum fun w₁ s₁ ↦ c₂.sum fun w₂ s₂ ↦
            Finsupp.single (⟨u + v, qx + qy, by omega, (gx1 + w₁.1, gy1 + w₂.1),
              ⟨u, v, rfl, w₁.2, w₂.2⟩, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
              FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) (s₁ * s₂) := by
        intro u v m huv hmn c₁ c₂
        subst huv
        refine Finsupp.induction_linear c₁ ?_ ?_ ?_
        · simp [tensorChain_zero_left]
        · intro a₁ a₂ ha₁ ha₂
          rw [tensorChain_add_left,
            Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
              refine Finsupp.induction_linear c₂ (by simp) (fun d₁ d₂ hd₁ hd₂ ↦ ?_) (fun z r ↦ ?_)
              · rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
                    (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                  Finsupp.sum_add_index' (fun _ ↦ by simp)
                    (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                  Finsupp.sum_add_index' (fun _ ↦ by simp)
                    (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]), hd₁, hd₂]
                abel
              · simp [add_mul, Finsupp.single_add]),
            ha₁, ha₂]
        · intro w₁ s₁
          refine Finsupp.induction_linear c₂ ?_ ?_ ?_
          · simp [tensorChain_zero_right]
          · intro d₁ d₂ hd₁ hd₂
            rw [tensorChain_add_right,
              Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
              Finsupp.sum_single_index (by simp),
              Finsupp.sum_add_index' (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])]
            rw [Finsupp.sum_single_index (by simp)] at hd₁ hd₂
            rw [hd₁, hd₂]
          · intro w₂ s₂
            rw [tensorChain_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            rfl
      have hPushR : ∀ {u v m : ℕ} (huv : u + v = m) (hmn : (px + py) + m = n) (sgn : R)
          (c₁ : (G₁ × A.Basis u) →₀ R) (c₂ : (G₂ × B.Basis v) →₀ R),
          (tensorChain huv c₁ c₂).sum (fun w s ↦
            Finsupp.single (⟨px + py, m, hmn, (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
              (gx2, gy2) + w.1, w.2⟩ :
              FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) (sgn * s)) =
          c₁.sum fun w₁ s₁ ↦ c₂.sum fun w₂ s₂ ↦
            Finsupp.single (⟨px + py, u + v, by omega, (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
              (gx2 + w₁.1, gy2 + w₂.1), ⟨u, v, rfl, w₁.2, w₂.2⟩⟩ :
              FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) (sgn * (s₁ * s₂)) := by
        intro u v m huv hmn sgn c₁ c₂
        subst huv
        refine Finsupp.induction_linear c₁ ?_ ?_ ?_
        · simp [tensorChain_zero_left]
        · intro a₁ a₂ ha₁ ha₂
          rw [tensorChain_add_left,
            Finsupp.sum_add_index' (fun _ ↦ by simp)
              (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
            Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ a b ↦ by
              refine Finsupp.induction_linear c₂ (by simp) (fun d₁ d₂ hd₁ hd₂ ↦ ?_) (fun z r ↦ ?_)
              · rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
                    (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                  Finsupp.sum_add_index' (fun _ ↦ by simp)
                    (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                  Finsupp.sum_add_index' (fun _ ↦ by simp)
                    (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]), hd₁, hd₂]
                abel
              · have hm : sgn * ((a + b) * r) = sgn * (a * r) + sgn * (b * r) := by ring
                simp [hm, Finsupp.single_add]),
            ha₁, ha₂]
        · intro w₁ s₁
          refine Finsupp.induction_linear c₂ ?_ ?_ ?_
          · simp [tensorChain_zero_right]
          · intro d₁ d₂ hd₁ hd₂
            rw [tensorChain_add_right,
              Finsupp.sum_add_index' (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
              Finsupp.sum_single_index (by simp),
              Finsupp.sum_add_index' (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])]
            rw [Finsupp.sum_single_index (by simp)] at hd₁ hd₂
            rw [hd₁, hd₂]
          · intro w₂ s₂
            rw [tensorChain_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
            rfl
      -- Now define the 4 canonical terms T1 (∂bx1), T2 (∂by1), T3 (∂bx2), T4 (∂by2).
      let T1 : FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n →₀ R :=
        match px, hpx, bx1 with
        | 0, _, _ => 0
        | px' + 1, _, bx1 =>
          (A.bdryGen bx1).sum fun w s ↦
            Finsupp.single ⟨px' + py, qx + qy, by omega,
              (gx1 + w.1, gy1), ⟨px', py, rfl, w.2, by1⟩,
              (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩
              ((-1 : R) ^ (qx * py) * (r₁ * r₂) * s)
      let T2 : FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n →₀ R :=
        match py, hpy, by1 with
        | 0, _, _ => 0
        | py' + 1, _, by1 =>
          (B.bdryGen by1).sum fun w s ↦
            Finsupp.single ⟨px + py', qx + qy, by omega,
              (gx1, gy1 + w.1), ⟨px, py', rfl, bx1, w.2⟩,
              (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩
              ((-1 : R) ^ (qx * (py' + 1) + px) * (r₁ * r₂) * s)
      let T3 : FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n →₀ R :=
        match qx, hpx, bx2 with
        | 0, _, _ => 0
        | qx' + 1, _, bx2 =>
          (A.bdryGen bx2).sum fun w s ↦
            Finsupp.single ⟨px + py, qx' + qy, by omega,
              (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
              (gx2 + w.1, gy2), ⟨qx', qy, rfl, w.2, by2⟩⟩
              ((-1 : R) ^ ((qx' + 1) * py + px + py) * (r₁ * r₂) * s)
      let T4 : FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n →₀ R :=
        match qy, hpy, by2 with
        | 0, _, _ => 0
        | qy' + 1, _, by2 =>
          (B.bdryGen by2).sum fun w s ↦
            Finsupp.single ⟨px + py, qx + qy', by omega,
              (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
              (gx2, gy2 + w.1), ⟨qx, qy', rfl, bx2, w.2⟩⟩
              ((-1 : R) ^ (qx * py + px + py + qx) * (r₁ * r₂) * s)
      have hSumSmul : ∀ {α β : Type} (c : α →₀ R) (a : R) (f : α → R → β →₀ R),
          (∀ x r, f x (a * r) = a • f x r) →
          (∀ x, f x 0 = 0) → (∀ x r₁ r₂, f x (r₁ + r₂) = f x r₁ + f x r₂) →
          a • c.sum f = c.sum (fun x r ↦ f x (a * r)) := by
        intro α β c a f hsm hz ha
        refine Finsupp.induction_linear c ?_ ?_ ?_
        · simp
        · intro u v hu hv
          rw [Finsupp.sum_add_index' hz ha, Finsupp.sum_add_index' (fun _ ↦ by simp [hz])
            (fun x r₁ r₂ ↦ by rw [mul_add, ha]), smul_add, hu, hv]
        · intro x r
          rw [Finsupp.sum_single_index (hz x), Finsupp.sum_single_index (by simp [hz]), hsm]
      -- Step A: show LHS = (T1 + T2) + (T3 + T4).
      have hLHS : ((-1 : R) ^ (qx * py) * r₁ * r₂) •
          freePairBdryCell (tensorBdryGen A B)
            ⟨px + py, qx + qy, by omega, (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
              (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ = (T1 + T2) + (T3 + T4) := by
        have hcastL : ∀ {k m : ℕ} (hk : k = m + 1) (h : px + py = k),
            hk ▸ (⟨px, py, h, bx1, by1⟩ : TensorBasis A.Basis B.Basis k) =
              ⟨px, py, h.trans hk, bx1, by1⟩ := by
          intro k m hk; subst hk; intro _; rfl
        have hcastR : ∀ {k m : ℕ} (hk : k = m + 1) (h : qx + qy = k),
            hk ▸ (⟨qx, qy, h, bx2, by2⟩ : TensorBasis A.Basis B.Basis k) =
              ⟨qx, qy, h.trans hk, bx2, by2⟩ := by
          intro k m hk; subst hk; intro _; rfl
        refine freePairBdryCell_smul_eq_add (tensorBdryGen A B) _ _ _ _ _ _ (T1 + T2) (T3 + T4)
          ?_ ?_ ?_ ?_
        · intro hpxy
          have hpx0 : px = 0 := by omega
          have hpy0 : py = 0 := by omega
          subst hpx0; subst hpy0
          simp [T1, T2]
        · intro m hpm
          rw [hcastL hpm rfl]
          unfold tensorBdryGen
          rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
            (fun _ _ _ ↦ by simp [Finsupp.single_add]), smul_add]
          congr 1
          · cases px with
            | zero => simp [T1]
            | succ px' =>
              dsimp only [T1]
              rw [hPushL (by omega : px' + py = m) (by omega) (A.bdryGen bx1)
                (Finsupp.single (0, by1) 1)]
              have hsimp : (A.bdryGen bx1).sum (fun w₁ s₁ ↦
                  (Finsupp.single ((0 : G₂), by1) (1 : R)).sum fun w₂ s₂ ↦
                    Finsupp.single (⟨px' + py, qx + qy, by omega, (gx1 + w₁.1, gy1 + w₂.1),
                      ⟨px', py, rfl, w₁.2, w₂.2⟩, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
                      FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) (s₁ * s₂)) =
                  (A.bdryGen bx1).sum fun w₁ s₁ ↦
                    Finsupp.single (⟨px' + py, qx + qy, by omega, (gx1 + w₁.1, gy1),
                      ⟨px', py, rfl, w₁.2, by1⟩, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
                      FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s₁ := by
                refine Finsupp.sum_congr fun w₁ _ ↦ ?_
                rw [Finsupp.sum_single_index (by simp), add_zero, mul_one]
              rw [hsimp, hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1; ring
          · cases py with
            | zero => simp [T2]
            | succ py' =>
              dsimp only [T2]
              rw [← tensorChain_smul_right, hPushL (by omega : px + py' = m) (by omega)
                (Finsupp.single (0, bx1) 1) ((-1 : R) ^ px • B.bdryGen by1)]
              rw [Finsupp.sum_single_index (by simp)]
              have hsimp : ((-1 : R) ^ px • B.bdryGen by1).sum (fun w₂ s₂ ↦
                  Finsupp.single (⟨px + py', qx + qy, by omega, (gx1 + 0, gy1 + w₂.1),
                    ⟨px, py', rfl, bx1, w₂.2⟩, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
                    FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) (1 * s₂)) =
                  (-1 : R) ^ px • (B.bdryGen by1).sum fun w₂ s₂ ↦
                    Finsupp.single (⟨px + py', qx + qy, by omega, (gx1, gy1 + w₂.1),
                      ⟨px, py', rfl, bx1, w₂.2⟩, (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩ :
                      FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s₂ := by
                rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
                rw [hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                  (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [Finsupp.single_add])]
                refine Finsupp.sum_congr fun w₂ _ ↦ ?_
                simp only [add_zero, one_mul, smul_eq_mul]
              rw [hsimp, smul_smul, hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1; rw [pow_add]; ring
        · intro hqxy
          have hqx0 : qx = 0 := by omega
          have hqy0 : qy = 0 := by omega
          subst hqx0; subst hqy0
          simp [T3, T4]
        · intro m hqm
          rw [hcastR hqm rfl]
          unfold tensorBdryGen
          rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
            (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]), smul_add]
          congr 1
          · cases qx with
            | zero => simp [T3]
            | succ qx' =>
              dsimp only [T3]
              rw [hPushR (by omega : qx' + qy = m) (by omega) ((-1 : R) ^ (px + py))
                (A.bdryGen bx2) (Finsupp.single (0, by2) 1)]
              have hsimp : (A.bdryGen bx2).sum (fun w₁ s₁ ↦
                  (Finsupp.single ((0 : G₂), by2) (1 : R)).sum fun w₂ s₂ ↦
                    Finsupp.single (⟨px + py, qx' + qy, by omega, (gx1, gy1),
                      ⟨px, py, rfl, bx1, by1⟩, (gx2 + w₁.1, gy2 + w₂.1),
                      ⟨qx', qy, rfl, w₁.2, w₂.2⟩⟩ :
                      FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n)
                      ((-1 : R) ^ (px + py) * (s₁ * s₂))) =
                  (-1 : R) ^ (px + py) • (A.bdryGen bx2).sum fun w₁ s₁ ↦
                    Finsupp.single (⟨px + py, qx' + qy, by omega, (gx1, gy1),
                      ⟨px, py, rfl, bx1, by1⟩, (gx2 + w₁.1, gy2),
                      ⟨qx', qy, rfl, w₁.2, by2⟩⟩ :
                      FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s₁ := by
                rw [hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                  (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [Finsupp.single_add])]
                refine Finsupp.sum_congr fun w₁ _ ↦ ?_
                rw [Finsupp.sum_single_index (by simp), add_zero, mul_one]
              rw [hsimp, smul_smul, hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1; rw [pow_add, pow_add, pow_add]; ring
          · cases qy with
            | zero => simp [T4]
            | succ qy' =>
              dsimp only [T4]
              rw [← tensorChain_smul_right,
                hPushR (by omega : qx + qy' = m) (by omega) ((-1 : R) ^ (px + py))
                  (Finsupp.single (0, bx2) 1) ((-1 : R) ^ qx • B.bdryGen by2)]
              rw [Finsupp.sum_single_index (by simp)]
              have hsimp : ((-1 : R) ^ qx • B.bdryGen by2).sum (fun w₂ s₂ ↦
                  Finsupp.single (⟨px + py, qx + qy', by omega, (gx1, gy1),
                    ⟨px, py, rfl, bx1, by1⟩, (gx2 + 0, gy2 + w₂.1),
                    ⟨qx, qy', rfl, bx2, w₂.2⟩⟩ :
                    FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n)
                    ((-1 : R) ^ (px + py) * (1 * s₂))) =
                  ((-1 : R) ^ (px + py) * (-1 : R) ^ qx) • (B.bdryGen by2).sum fun w₂ s₂ ↦
                    Finsupp.single (⟨px + py, qx + qy', by omega, (gx1, gy1),
                      ⟨px, py, rfl, bx1, by1⟩, (gx2, gy2 + w₂.1),
                      ⟨qx, qy', rfl, bx2, w₂.2⟩⟩ :
                      FreePairElem (G₁ × G₂) (TensorBasis A.Basis B.Basis) n) s₂ := by
                rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
                rw [hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                  (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [Finsupp.single_add])]
                refine Finsupp.sum_congr fun w₂ _ ↦ ?_
                simp only [add_zero, one_mul, smul_eq_mul]
                congr 1; ring
              rw [hsimp, smul_smul, hSumSmul _ _ (fun w s ↦ Finsupp.single _ s)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]) (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1; rw [pow_add, pow_add, pow_add, pow_add]; ring
      -- Step B: show RHS = (T1 + T3) + (T2 + T4).
      have hRHS1 : (match p, hpq, Finsupp.single (⟨px, qx, hpx, gx1, bx1, gx2, bx2⟩ :
            FreePairElem G₁ A.Basis p) r₁ with
          | 0, _, _ => 0
          | p' + 1, hpq, z₁ =>
            tensorPairChain (by omega : p' + q = n) (freePairBdry A.bdryGen z₁)
              (Finsupp.single ⟨py, qy, hpy, gy1, by1, gy2, by2⟩ r₂)) = T1 + T3 := by
        cases p with
        | zero =>
          have hpx0 : px = 0 := by omega
          have hqx0 : qx = 0 := by omega
          subst hpx0; subst hqx0
          simp [T1, T3]
        | succ p' =>
          dsimp only
          rw [freePairBdry_single, tensorPairChain_smul_left, freePairBdryCell_decomp,
            tensorPairChain_add_left, smul_add]
          congr 1
          · cases px with
            | zero => simp [T1, tensorPairChain_zero_left]
            | succ px' =>
              dsimp only [T1]
              have hdist : ∀ (c : (G₁ × A.Basis px') →₀ R),
                  tensorPairChain (by omega : p' + q = n)
                    (c.sum fun w s ↦ Finsupp.single (⟨px', qx, by omega, gx1 + w.1, w.2,
                      gx2, bx2⟩ : FreePairElem G₁ A.Basis p') s)
                    (Finsupp.single ⟨py, qy, hpy, gy1, by1, gy2, by2⟩ r₂) =
                  c.sum fun w s ↦
                    Finsupp.single ⟨px' + py, qx + qy, by omega,
                      (gx1 + w.1, gy1), ⟨px', py, rfl, w.2, by1⟩,
                      (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩
                      ((-1 : R) ^ (qx * py) * s * r₂) := by
                intro c
                refine Finsupp.induction_linear c ?_ ?_ ?_
                · simp [tensorPairChain_zero_left]
                · intro a₁ a₂ ha₁ ha₂
                  rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
                      (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                    Finsupp.sum_add_index' (fun _ ↦ by simp)
                      (fun _ _ _ ↦ by simp [mul_add, add_mul, Finsupp.single_add]),
                    tensorPairChain_add_left, ha₁, ha₂]
                · intro w s
                  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                    tensorPairChain_single]
              rw [hdist, hSumSmul _ _ (fun w s ↦ Finsupp.single _ _)
                (fun _ _ ↦ by
                  rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)
                (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [mul_add, add_mul, Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1; ring
          · cases qx with
            | zero => simp [T3, tensorPairChain_zero_left]
            | succ qx' =>
              dsimp only [T3]
              have hdist : ∀ (c : (G₁ × A.Basis qx') →₀ R),
                  tensorPairChain (by omega : p' + q = n)
                    (c.sum fun w s ↦ Finsupp.single (⟨px, qx', by omega, gx1, bx1,
                      gx2 + w.1, w.2⟩ : FreePairElem G₁ A.Basis p') ((-1 : R) ^ px * s))
                    (Finsupp.single ⟨py, qy, hpy, gy1, by1, gy2, by2⟩ r₂) =
                  c.sum fun w s ↦
                    Finsupp.single ⟨px + py, qx' + qy, by omega,
                      (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
                      (gx2 + w.1, gy2), ⟨qx', qy, rfl, w.2, by2⟩⟩
                      ((-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * s) * r₂) := by
                intro c
                refine Finsupp.induction_linear c ?_ ?_ ?_
                · simp [tensorPairChain_zero_left]
                · intro a₁ a₂ ha₁ ha₂
                  rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
                      (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ a b ↦ by
                      have hm : (-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * (a + b)) * r₂ =
                          (-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * a) * r₂ +
                          (-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * b) * r₂ := by ring
                      simp [hm, Finsupp.single_add]),
                    tensorPairChain_add_left, ha₁, ha₂]
                · intro w s
                  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                    tensorPairChain_single]
              rw [hdist, hSumSmul _ _ (fun w s ↦ Finsupp.single _ _)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)
                (fun _ ↦ by simp)
                (fun _ a b ↦ by
                  have hm : (-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * (a + b)) * r₂ =
                      (-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * a) * r₂ +
                      (-1 : R) ^ (qx' * py) * ((-1 : R) ^ px * b) * r₂ := by ring
                  simp [hm, Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1
              have hsgn : (-1 : R) ^ ((qx' + 1) * py + px + py) =
                  (-1 : R) ^ (qx' * py) * (-1 : R) ^ px := by
                have h2 : (-1 : R) ^ (2 * py) = 1 := by rw [pow_mul]; simp
                have hexp : (qx' + 1) * py + px + py = (qx' * py + px) + 2 * py := by ring
                rw [hexp, pow_add, h2, mul_one, pow_add]
              rw [hsgn]; ring
      have hRHS2 : (match q, hpq, Finsupp.single (⟨py, qy, hpy, gy1, by1, gy2, by2⟩ :
            FreePairElem G₂ B.Basis q) r₂ with
          | 0, _, _ => 0
          | q' + 1, hpq, z₂ =>
            (-1 : R) ^ p • tensorPairChain (by omega : p + q' = n)
              (Finsupp.single ⟨px, qx, hpx, gx1, bx1, gx2, bx2⟩ r₁)
              (freePairBdry B.bdryGen z₂)) = T2 + T4 := by
        cases q with
        | zero =>
          have hpy0 : py = 0 := by omega
          have hqy0 : qy = 0 := by omega
          subst hpy0; subst hqy0
          simp [T2, T4]
        | succ q' =>
          dsimp only
          rw [freePairBdry_single, tensorPairChain_smul_right, smul_smul, freePairBdryCell_decomp,
            tensorPairChain_add_right, smul_add]
          congr 1
          · cases py with
            | zero => simp [T2, tensorPairChain_zero_right]
            | succ py' =>
              dsimp only [T2]
              have hdist : ∀ (c : (G₂ × B.Basis py') →₀ R),
                  tensorPairChain (by omega : p + q' = n)
                    (Finsupp.single ⟨px, qx, hpx, gx1, bx1, gx2, bx2⟩ r₁)
                    (c.sum fun w s ↦ Finsupp.single (⟨py', qy, by omega, gy1 + w.1, w.2,
                      gy2, by2⟩ : FreePairElem G₂ B.Basis q') s) =
                  c.sum fun w s ↦
                    Finsupp.single ⟨px + py', qx + qy, by omega,
                      (gx1, gy1 + w.1), ⟨px, py', rfl, bx1, w.2⟩,
                      (gx2, gy2), ⟨qx, qy, rfl, bx2, by2⟩⟩
                      ((-1 : R) ^ (qx * py') * r₁ * s) := by
                intro c
                refine Finsupp.induction_linear c ?_ ?_ ?_
                · simp [tensorPairChain_zero_right]
                · intro a₁ a₂ ha₁ ha₂
                  rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
                      (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                    Finsupp.sum_add_index' (fun _ ↦ by simp)
                      (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                    tensorPairChain_add_right, ha₁, ha₂]
                · intro w s
                  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                    tensorPairChain_single]
              rw [hdist, hSumSmul _ _ (fun w s ↦ Finsupp.single _ _)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)
                (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1
              have hsgn : (-1 : R) ^ p * (-1 : R) ^ (qx * py') =
                  (-1 : R) ^ (qx * (py' + 1) + px) := by
                rw [← hpx, ← pow_add]
                have hexp : qx * (py' + 1) + px = px + qx + qx * py' := by ring
                rw [hexp]
              rw [← hsgn]; ring
          · cases qy with
            | zero => simp [T4, tensorPairChain_zero_right]
            | succ qy' =>
              dsimp only [T4]
              have hdist : ∀ (c : (G₂ × B.Basis qy') →₀ R),
                  tensorPairChain (by omega : p + q' = n)
                    (Finsupp.single ⟨px, qx, hpx, gx1, bx1, gx2, bx2⟩ r₁)
                    (c.sum fun w s ↦ Finsupp.single (⟨py, qy', by omega, gy1, by1,
                      gy2 + w.1, w.2⟩ : FreePairElem G₂ B.Basis q') ((-1 : R) ^ py * s)) =
                  c.sum fun w s ↦
                    Finsupp.single ⟨px + py, qx + qy', by omega,
                      (gx1, gy1), ⟨px, py, rfl, bx1, by1⟩,
                      (gx2, gy2 + w.1), ⟨qx, qy', rfl, bx2, w.2⟩⟩
                      ((-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * s)) := by
                intro c
                refine Finsupp.induction_linear c ?_ ?_ ?_
                · simp [tensorPairChain_zero_right]
                · intro a₁ a₂ ha₁ ha₂
                  rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
                      (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ a b ↦ by
                      have hm : (-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * (a + b)) =
                          (-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * a) +
                          (-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * b) := by ring
                      simp [hm, Finsupp.single_add]),
                    tensorPairChain_add_right, ha₁, ha₂]
                · intro w s
                  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
                    tensorPairChain_single]
              rw [hdist, hSumSmul _ _ (fun w s ↦ Finsupp.single _ _)
                (fun _ _ ↦ by rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring)
                (fun _ ↦ by simp)
                (fun _ a b ↦ by
                  have hm : (-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * (a + b)) =
                      (-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * a) +
                      (-1 : R) ^ (qx * py) * r₁ * ((-1 : R) ^ py * b) := by ring
                  simp [hm, Finsupp.single_add])]
              refine Finsupp.sum_congr fun w _ ↦ ?_
              congr 1
              have hsgn : (-1 : R) ^ p * (-1 : R) ^ (qx * py) * (-1 : R) ^ py =
                  (-1 : R) ^ (qx * py + px + py + qx) := by
                rw [← hpx, ← pow_add, ← pow_add]
                congr 1; ring
              rw [← hsgn]; ring
      rw [hLHS, hRHS1, hRHS2]
      abel

/-- The graded tensor product `A ⊗ B` of two free `G`-complexes with chain diagonals. -/
@[expose] noncomputable def tensorRes {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (A : FreeGComplex G₁ R) (B : FreeGComplex G₂ R) :
    FreeGComplex (G₁ × G₂) R where
  Basis := TensorBasis A.Basis B.Basis
  b0 := ⟨0, 0, rfl, A.b0, B.b0⟩
  bdryGen := tensorBdryGen A B
  bdry_bdry {n} t := by
    rcases t with ⟨p, q, hpq, a, b⟩
    conv_lhs => arg 2; unfold tensorBdryGen
    dsimp only
    rw [freeExtend_add]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero => omega
        | succ q'' =>
          dsimp only
          rw [freeExtend_zero, zero_add, freeExtend_smul, tensorBdry_tensorChain]
          dsimp only
          rw [B.bdry_bdry, tensorChain_zero_right, smul_zero, zero_add, smul_zero]
    | succ p' =>
      cases q with
      | zero =>
        cases p' with
        | zero => omega
        | succ p'' =>
          dsimp only
          rw [freeExtend_zero, add_zero, tensorBdry_tensorChain]
          dsimp only
          rw [A.bdry_bdry, tensorChain_zero_left, add_zero]
      | succ q' =>
        dsimp only
        rw [tensorBdry_tensorChain, freeExtend_smul, tensorBdry_tensorChain]
        dsimp only
        have hstep : ∀ (x y : ((G₁ × G₂) × TensorBasis A.Basis B.Basis n) →₀ R),
            x = 0 → y = 0 →
            (x + (-1 : R) ^ p' • tensorChain (by omega : p' + q' = n) (A.bdryGen a)
                (freeExtend B.bdryGen (Finsupp.single ((0 : G₂), b) (1 : R)))) +
              (-1 : R) ^ (p' + 1) • (tensorChain (by omega : p' + q' = n)
                (freeExtend A.bdryGen (Finsupp.single ((0 : G₁), a) (1 : R))) (B.bdryGen b) + y) =
            0 := by
          intro x y hx hy
          rw [hx, hy, zero_add, add_zero, freeExtend_single, freeExtend_single,
            one_smul, one_smul, freeAct_zero_group, freeAct_zero_group, ← add_smul]
          have hsgn : (-1 : R) ^ p' + (-1 : R) ^ (p' + 1) = 0 := by rw [pow_succ]; ring
          rw [hsgn, zero_smul]
        refine hstep _ _ ?_ ?_
        · cases p' with
          | zero => rfl
          | succ p'' => dsimp only; rw [A.bdry_bdry, tensorChain_zero_left]
        · cases q' with
          | zero => rfl
          | succ q'' => dsimp only; rw [B.bdry_bdry, tensorChain_zero_right, smul_zero]
  bdry_inAugIdeal {n} t η := by
    rcases t with ⟨p, q, hpq, a, b⟩
    unfold tensorBdryGen
    dsimp only
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    calc _ = (0 : R) + 0 := congrArg₂ (· + ·) ?_ ?_
      _ = 0 := add_zero 0
    · cases p with
      | zero => simp
      | succ p' =>
        dsimp only
        have hsum : ∀ (c : (G₁ × A.Basis p') →₀ R),
            (tensorChain (by omega : p' + q = n) c (Finsupp.single ((0 : G₂), b) (1 : R))).sum
              (fun x r ↦ r * η x.2) =
            c.sum (fun x r ↦ r * η ⟨p', q, by omega, x.2, b⟩) := by
          intro c
          refine Finsupp.induction_linear c ?_ ?_ ?_
          · simp [tensorChain_zero_left]
          · intro c₁ c₂ h₁ h₂
            rw [tensorChain_add_left,
              Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
              Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), h₁, h₂]
          · intro x r
            rw [tensorChain_single, mul_one, Finsupp.sum_single_index (zero_mul _),
              Finsupp.sum_single_index (zero_mul _)]
        rw [hsum]
        exact A.bdry_inAugIdeal a (fun a' ↦ η ⟨p', q, by omega, a', b⟩)
    · cases q with
      | zero => simp
      | succ q' =>
        dsimp only
        have hsum : ∀ (c : (G₂ × B.Basis q') →₀ R),
            ((-1 : R) ^ p • tensorChain (by omega : p + q' = n)
              (Finsupp.single ((0 : G₁), a) (1 : R)) c).sum
              (fun x r ↦ r * η x.2) =
            (-1 : R) ^ p * c.sum (fun y r ↦ r * η ⟨p, q', by omega, a, y.2⟩) := by
          intro c
          refine Finsupp.induction_linear c ?_ ?_ ?_
          · simp [tensorChain_zero_right]
          · intro c₁ c₂ h₁ h₂
            rw [tensorChain_add_right, smul_add,
              Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
              Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
              h₁, h₂, mul_add]
          · intro y r
            rw [tensorChain_single, one_mul, Finsupp.smul_single, smul_eq_mul,
              Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
              mul_assoc]
        rw [hsum, B.bdry_inAugIdeal b (fun b' ↦ η ⟨p, q', by omega, a, b'⟩), mul_zero]
  diagGen := tensorDiagGen A B
  diag_aug t := by
    rcases t with ⟨p, q, hpq, a, b⟩
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    unfold tensorDiagGen
    have hsum : ∀ (z₁ : FreePairElem G₁ A.Basis 0 →₀ R) (z₂ : FreePairElem G₂ B.Basis 0 →₀ R),
        (tensorPairChain rfl z₁ z₂).sum (fun _ r ↦ r) =
          z₁.sum (fun _ r ↦ r) * z₂.sum (fun _ r ↦ r) := by
      intro z₁ z₂
      refine Finsupp.induction_linear z₁ ?_ ?_ ?_
      · simp [tensorPairChain_zero_left]
      · intro u v hu hv
        rw [tensorPairChain_add_left,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hu, hv, add_mul]
      · intro x r₁
        refine Finsupp.induction_linear z₂ ?_ ?_ ?_
        · simp [tensorPairChain_zero_right]
        · intro u v hu hv
          rw [tensorPairChain_add_right,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hu, hv, mul_add]
        · intro y r₂
          rw [tensorPairChain_single, Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
          have hxq : x.q = 0 := by have := x.hpq; omega
          simp [hxq]
    rw [hsum, A.diag_aug, B.diag_aug, mul_one]
  diag_bdry {n} t := by
    rcases t with ⟨p, q, hpq, a, b⟩
    conv_lhs => arg 2; unfold tensorDiagGen
    conv_rhs => arg 2; unfold tensorBdryGen
    dsimp only
    rw [freePairBdry_tensorPairChain, freeDiagExtend_add]
    congr 1
    · cases p with
      | zero => simp
      | succ p' =>
        dsimp only
        rw [A.diag_bdry, freeDiagExtend_tensorChain, freeDiagExtend_single, one_smul]
        have hz : freePairAct (0 : G₂) (B.diagGen b) = B.diagGen b := by
          refine Finsupp.induction_linear (B.diagGen b) ?_ ?_ ?_
          · simp
          · intro u v hu hv; rw [freePairAct_add, hu, hv]
          · intro x r; rw [freePairAct_single]; simp only [zero_add]
        rw [hz]
    · cases q with
      | zero => simp
      | succ q' =>
        dsimp only
        rw [B.diag_bdry, freeDiagExtend_smul, freeDiagExtend_tensorChain, freeDiagExtend_single,
          one_smul]
        have hz : freePairAct (0 : G₁) (A.diagGen a) = A.diagGen a := by
          refine Finsupp.induction_linear (A.diagGen a) ?_ ?_ ?_
          · simp
          · intro u v hu hv; rw [freePairAct_add, hu, hv]
          · intro x r; rw [freePairAct_single]; simp only [zero_add]
        rw [hz]

/-- Transport of a `FreeGComplex` along an additive group equivalence `e : G₁ ≃+ G₂`. -/
@[expose] noncomputable def transportRes {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂]
    {R : Type} [CommRing R] (e : G₁ ≃+ G₂) (C : FreeGComplex G₁ R) : FreeGComplex G₂ R where
  Basis := C.Basis
  b0 := C.b0
  bdryGen b := (C.bdryGen b).mapDomain (fun x ↦ (e x.1, x.2))
  bdry_bdry {n} b := by
    have hmap : ∀ (c : (G₁ × C.Basis (n + 1)) →₀ R),
        freeExtend (fun b' ↦ (C.bdryGen b').mapDomain (fun x ↦ (e x.1, x.2)))
          (c.mapDomain (fun x ↦ (e x.1, x.2))) =
        (freeExtend C.bdryGen c).mapDomain (fun x ↦ (e x.1, x.2)) := by
      intro c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp
      · intro c₁ c₂ h₁ h₂
        rw [Finsupp.mapDomain_add, freeExtend_add, freeExtend_add, Finsupp.mapDomain_add, h₁, h₂]
      · intro x r
        rw [Finsupp.mapDomain_single, freeExtend_single, freeExtend_single, Finsupp.mapDomain_smul]
        congr 1
        refine Finsupp.induction_linear (C.bdryGen x.2) ?_ ?_ ?_
        · simp
        · intro u v hu hv
          rw [Finsupp.mapDomain_add, freeAct_add, freeAct_add, Finsupp.mapDomain_add, hu, hv]
        · intro y s
          rw [Finsupp.mapDomain_single, freeAct_single, freeAct_single, Finsupp.mapDomain_single,
            map_add]
    rw [hmap, C.bdry_bdry, Finsupp.mapDomain_zero]
  bdry_inAugIdeal {n} b η := by
    have hsum : ∀ (c : (G₁ × C.Basis n) →₀ R),
        (c.mapDomain (fun x ↦ (e x.1, x.2))).sum (fun x r ↦ r * η x.2) =
          c.sum (fun x r ↦ r * η x.2) := by
      intro c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp
      · intro c₁ c₂ h₁ h₂
        rw [Finsupp.mapDomain_add,
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), h₁, h₂]
      · intro x r
        rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (zero_mul _),
          Finsupp.sum_single_index (zero_mul _)]
    rw [hsum]
    exact C.bdry_inAugIdeal b η
  diagGen b := (C.diagGen b).mapDomain fun x ↦ ⟨x.p, x.q, x.hpq, e x.g₁, x.b₁, e x.g₂, x.b₂⟩
  diag_aug b := by
    let mp0 : FreePairElem G₁ C.Basis 0 → FreePairElem G₂ C.Basis 0 :=
      fun x ↦ ⟨x.p, x.q, x.hpq, e x.g₁, x.b₁, e x.g₂, x.b₂⟩
    have hsum : ∀ (z : FreePairElem G₁ C.Basis 0 →₀ R),
        (z.mapDomain mp0).sum (fun _ r ↦ r) = z.sum (fun _ r ↦ r) := by
      intro z
      refine Finsupp.induction_linear z ?_ ?_ ?_
      · simp
      · intro z₁ z₂ h₁ h₂
        rw [Finsupp.mapDomain_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h₁, h₂]
      · intro x r
        rw [Finsupp.mapDomain_single, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    exact (hsum (C.diagGen b)).trans (C.diag_aug b)
  diag_bdry {n} b := by
    let mp : ∀ {m : ℕ}, FreePairElem G₁ C.Basis m → FreePairElem G₂ C.Basis m :=
      fun x ↦ ⟨x.p, x.q, x.hpq, e x.g₁, x.b₁, e x.g₂, x.b₂⟩
    have hL : ∀ (z : FreePairElem G₁ C.Basis (n + 1) →₀ R),
        freePairBdry (fun b' ↦ (C.bdryGen b').mapDomain (fun x ↦ (e x.1, x.2))) (z.mapDomain mp) =
          (freePairBdry C.bdryGen z).mapDomain mp := by
      intro z
      refine Finsupp.induction_linear z ?_ ?_ ?_
      · simp
      · intro z₁ z₂ h₁ h₂
        rw [Finsupp.mapDomain_add, freePairBdry_add, freePairBdry_add, Finsupp.mapDomain_add,
          h₁, h₂]
      · intro x r
        rw [Finsupp.mapDomain_single, freePairBdry_single, freePairBdry_single,
          Finsupp.mapDomain_smul]
        congr 1
        rcases x with ⟨px, qx, hpx, g1x, b1x, g2x, b2x⟩
        rw [freePairBdryCell_decomp, freePairBdryCell_decomp, Finsupp.mapDomain_add]
        congr 1
        · cases px with
          | zero => dsimp only [mp]; simp
          | succ p' =>
            dsimp only [mp]
            refine Finsupp.induction_linear (C.bdryGen b1x) ?_ ?_ ?_
            · simp
            · intro c₁ c₂ h₁ h₂
              rw [Finsupp.mapDomain_add,
                Finsupp.sum_add_index' (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                Finsupp.mapDomain_add, h₁, h₂]
            · intro y s
              rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.mapDomain_single]
              simp only [map_add]
        · cases qx with
          | zero => dsimp only [mp]; simp
          | succ q' =>
            dsimp only [mp]
            refine Finsupp.induction_linear (C.bdryGen b2x) ?_ ?_ ?_
            · simp
            · intro c₁ c₂ h₁ h₂
              rw [Finsupp.mapDomain_add,
                Finsupp.sum_add_index' (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                Finsupp.sum_add_index' (fun _ ↦ by simp)
                  (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                Finsupp.mapDomain_add, h₁, h₂]
            · intro y s
              rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.mapDomain_single]
              simp only [map_add]
    have hR : ∀ (c : (G₁ × C.Basis n) →₀ R),
        freeDiagExtend (fun b' ↦ (C.diagGen b').mapDomain mp)
          (c.mapDomain (fun x ↦ (e x.1, x.2))) =
          (freeDiagExtend C.diagGen c).mapDomain mp := by
      intro c
      refine Finsupp.induction_linear c ?_ ?_ ?_
      · simp
      · intro c₁ c₂ h₁ h₂
        rw [Finsupp.mapDomain_add, freeDiagExtend_add, freeDiagExtend_add, Finsupp.mapDomain_add,
          h₁, h₂]
      · intro x r
        rw [Finsupp.mapDomain_single, freeDiagExtend_single, freeDiagExtend_single,
          Finsupp.mapDomain_smul]
        congr 1
        refine Finsupp.induction_linear (C.diagGen x.2) ?_ ?_ ?_
        · simp
        · intro u v hu hv
          rw [Finsupp.mapDomain_add, freePairAct_add, freePairAct_add, Finsupp.mapDomain_add,
            hu, hv]
        · intro y s
          rw [Finsupp.mapDomain_single, freePairAct_single, freePairAct_single,
            Finsupp.mapDomain_single]
          simp only [mp, map_add]
    rw [hL, hR, C.diag_bdry]


end Papers.arxiv_2509_16802
