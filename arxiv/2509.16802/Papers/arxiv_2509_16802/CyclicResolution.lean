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

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Free `𝔽_p[G]`-Resolutions with Chain Diagonals for Elementary Abelian `p`-Groups

Constructs an explicit free `ZMod p [G]`-resolution with a chain diagonal `Δ` for every
elementary abelian `p`-group `G = Fin ν → ZMod p`:

- `FreeGComplex G R`: abstract free `R[G]`-chain complex whose differentials land in the
  augmentation ideal (`bdry_inAugIdeal`), equipped with a `G`-equivariant chain diagonal `diagGen`.
- `trivRes p`: the trivial 0-variable resolution.
- `cyclicRes p`: the 2-periodic resolution `P_*(C_p)` with the exact universal chain diagonal
  `Δ_1` valid for every prime `p`.
- `tensorRes A B`: the graded tensor product `A ⊗ B` over `G₁ × G₂` with Koszul-signed boundary
  and diagonal `Δ_{A ⊗ B}`.
- `transportRes e C`: transport of a `FreeGComplex` across an `AddEquiv e : G₁ ≃+ G₂`.
- `elemAbRes p ν`: the `ν`-fold tensor resolution for `Fin ν → ZMod p`, with multi-index basis
  `elemAbBasis p ν d`, degree-1/2 boundary formulas, and `G`-invariant diagonal formulas
  (`elemAb_diag_eval_two`, `elemAb_diag_eval_even`).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Abstract Free `R[G]`-Complexes with Diagonal -/

/-- Basis element of `(C ⊗ C)_n` for a graded basis `Basis : ℕ → Type` over `G`, carrying
explicit degrees `p + q = n` to avoid `Nat` subtraction casts. -/
@[ext]
structure FreePairElem (G : Type) (Basis : ℕ → Type) (n : ℕ) where
  /-- Left degree. -/
  p : ℕ
  /-- Right degree. -/
  q : ℕ
  /-- Total degree constraint `p + q = n`. -/
  hpq : p + q = n
  /-- Group translation on the left factor. -/
  g₁ : G
  /-- Basis element on the left factor. -/
  b₁ : Basis p
  /-- Group translation on the right factor. -/
  g₂ : G
  /-- Basis element on the right factor. -/
  b₂ : Basis q

/-- Left `G`-translation on `(G × Basis n) →₀ R`. -/
noncomputable def freeAct {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) (c : (G × Basis n) →₀ R) : (G × Basis n) →₀ R :=
  c.sum fun x r ↦ Finsupp.single (g + x.1, x.2) r

/-- Diagonal `G`-translation on `FreePairElem G Basis n →₀ R`. -/
noncomputable def freePairAct {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] {n : ℕ} (g : G) (z : FreePairElem G Basis n →₀ R) :
    FreePairElem G Basis n →₀ R :=
  z.sum fun x r ↦ Finsupp.single ⟨x.p, x.q, x.hpq, g + x.g₁, x.b₁, g + x.g₂, x.b₂⟩ r

/-- Linear extension of a generator map `Basis n → (G × Basis m) →₀ R` to a `G`-equivariant map. -/
noncomputable def freeExtend {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n m : ℕ} (f : Basis n → (G × Basis m) →₀ R) (c : (G × Basis n) →₀ R) :
    (G × Basis m) →₀ R :=
  c.sum fun x r ↦ r • freeAct x.1 (f x.2)

/-- Linear extension of a diagonal map `Basis n → FreePairElem G Basis n →₀ R` to a
`G`-equivariant map. -/
noncomputable def freeDiagExtend {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] {n : ℕ} (f : Basis n → FreePairElem G Basis n →₀ R) (c : (G × Basis n) →₀ R) :
    FreePairElem G Basis n →₀ R :=
  c.sum fun x r ↦ r • freePairAct x.1 (f x.2)

/-- Tensor boundary on a single `FreePairElem` generator induced by `bdryGen`. -/
@[expose] noncomputable def freePairBdryCell {G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ}
    (x : FreePairElem G Basis (n + 1)) : FreePairElem G Basis n →₀ R :=
  (match x.p, x.hpq, x.b₁ with
   | 0, _, _ => 0
   | p' + 1, hpq, b₁ =>
     (bdryGen b₁).sum fun y r ↦
       Finsupp.single ⟨p', x.q, by omega, x.g₁ + y.1, y.2, x.g₂, x.b₂⟩ r) +
  (match x.q, x.hpq, x.b₂ with
   | 0, _, _ => 0
   | q' + 1, hpq, b₂ =>
     (bdryGen b₂).sum fun y r ↦
       Finsupp.single ⟨x.p, q', by omega, x.g₁, x.b₁, x.g₂ + y.1, y.2⟩
         ((-1 : R) ^ x.p * r))

/-- Tensor boundary on `FreePairElem G Basis (n + 1) →₀ R`. -/
noncomputable def freePairBdry {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ}
    (z : FreePairElem G Basis (n + 1) →₀ R) : FreePairElem G Basis n →₀ R :=
  z.sum fun x r ↦ r • freePairBdryCell bdryGen x

/-- A free `R[G]`-chain complex whose differentials land in the augmentation ideal, equipped with
a `G`-equivariant chain diagonal `diagGen`. -/
structure FreeGComplex (G : Type) [AddCommGroup G] (R : Type) [CommRing R] where
  /-- Free `R[G]`-basis in each homological degree `n : ℕ`. -/
  Basis : ℕ → Type
  /-- Distinguished degree-0 generator. -/
  b0 : Basis 0
  /-- Boundary on basis generators `(0, b)`. -/
  bdryGen : ∀ {n : ℕ}, Basis (n + 1) → (G × Basis n) →₀ R
  /-- `∂ ∘ ∂ = 0` on basis generators. -/
  bdry_bdry : ∀ {n : ℕ} (b : Basis (n + 2)), freeExtend bdryGen (bdryGen b) = 0
  /-- Every boundary lies in the augmentation ideal (killed by all `G`-invariant functionals). -/
  bdry_inAugIdeal : ∀ {n : ℕ} (b : Basis (n + 1)) (η : Basis n → R),
    (bdryGen b).sum (fun x r ↦ r * η x.2) = 0
  /-- Chain diagonal on basis generators `(0, b)`. -/
  diagGen : ∀ {n : ℕ}, Basis n → FreePairElem G Basis n →₀ R
  /-- Augmentation of `diagGen` on every degree-0 generator is `1`. -/
  diag_aug : ∀ (b : Basis 0), (diagGen b).sum (fun _ r ↦ r) = 1
  /-- `Δ` commutes with the boundary operator on generators. -/
  diag_bdry : ∀ {n : ℕ} (b : Basis (n + 1)),
    freePairBdry bdryGen (diagGen b) = freeDiagExtend diagGen (bdryGen b)

/-! ### 2. Basic Linearity Helpers -/

private theorem finset_sum_finsupp_apply' {ι α R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → α →₀ R) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem finset_smul_sum' {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (s : Finset ι) (f : ι → M) :
    r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, smul_add, ih, Finset.sum_insert ha]

/-- Zero preservation of `freeAct`. -/
@[simp]
theorem freeAct_zero {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) :
    freeAct (Basis := Basis) (R := R) (n := n) g 0 = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `freeAct`. -/
theorem freeAct_add {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) (c₁ c₂ : (G × Basis n) →₀ R) :
    freeAct g (c₁ + c₂) = freeAct g c₁ + freeAct g c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _) (fun _ _ _ ↦ Finsupp.single_add _ _ _)

/-- Evaluation of `freeAct` on a single generator. -/
theorem freeAct_single {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g h : G) (b : Basis n) (r : R) :
    freeAct g (Finsupp.single (h, b) r) = Finsupp.single (g + h, b) r :=
  Finsupp.sum_single_index (Finsupp.single_zero _)

/-- Scalar linearity of `freeAct`. -/
theorem freeAct_smul {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) (a : R) (c : (G × Basis n) →₀ R) :
    freeAct g (a • c) = a • freeAct g c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, freeAct_add, freeAct_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, freeAct_single, freeAct_single,
      Finsupp.smul_single, smul_eq_mul]

/-- Zero group element acts trivially via `freeAct`. -/
theorem freeAct_zero_group {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (c : (G × Basis n) →₀ R) :
    freeAct (0 : G) c = c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [freeAct_add, h₁, h₂]
  · intro x r; rw [freeAct_single, zero_add]

/-- Associativity of `freeAct`. -/
theorem freeAct_freeAct {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g h : G) (c : (G × Basis n) →₀ R) :
    freeAct g (freeAct h c) = freeAct (g + h) c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [freeAct_add, freeAct_add, freeAct_add, h₁, h₂]
  · intro x r; rw [freeAct_single, freeAct_single, freeAct_single, add_assoc]

/-- Zero preservation of `freePairAct`. -/
@[simp]
theorem freePairAct_zero {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) :
    freePairAct (Basis := Basis) (R := R) (n := n) g 0 = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `freePairAct`. -/
theorem freePairAct_add {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) (z₁ z₂ : FreePairElem G Basis n →₀ R) :
    freePairAct g (z₁ + z₂) = freePairAct g z₁ + freePairAct g z₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _) (fun _ _ _ ↦ Finsupp.single_add _ _ _)

/-- Evaluation of `freePairAct` on a single generator. -/
theorem freePairAct_single {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) (x : FreePairElem G Basis n) (r : R) :
    freePairAct g (Finsupp.single x r) =
      Finsupp.single ⟨x.p, x.q, x.hpq, g + x.g₁, x.b₁, g + x.g₂, x.b₂⟩ r :=
  Finsupp.sum_single_index (Finsupp.single_zero _)

/-- Scalar linearity of `freePairAct`. -/
theorem freePairAct_smul {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (g : G) (a : R) (z : FreePairElem G Basis n →₀ R) :
    freePairAct g (a • z) = a • freePairAct g z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, freePairAct_add, freePairAct_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, freePairAct_single, freePairAct_single,
      Finsupp.smul_single, smul_eq_mul]

/-- Zero preservation of `freeExtend`. -/
@[simp]
theorem freeExtend_zero {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n m : ℕ} (f : Basis n → (G × Basis m) →₀ R) :
    freeExtend f 0 = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `freeExtend`. -/
theorem freeExtend_add {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n m : ℕ} (f : Basis n → (G × Basis m) →₀ R) (c₁ c₂ : (G × Basis n) →₀ R) :
    freeExtend f (c₁ + c₂) = freeExtend f c₁ + freeExtend f c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Evaluation of `freeExtend` on a single generator. -/
theorem freeExtend_single {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n m : ℕ} (f : Basis n → (G × Basis m) →₀ R) (g : G) (b : Basis n) (r : R) :
    freeExtend f (Finsupp.single (g, b) r) = r • freeAct g (f b) :=
  Finsupp.sum_single_index (zero_smul R _)

/-- Scalar linearity of `freeExtend`. -/
theorem freeExtend_smul {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n m : ℕ} (f : Basis n → (G × Basis m) →₀ R) (a : R) (c : (G × Basis n) →₀ R) :
    freeExtend f (a • c) = a • freeExtend f c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, freeExtend_add, freeExtend_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, freeExtend_single, freeExtend_single, mul_smul]

/-- Equivariance of `freeExtend`. -/
theorem freeExtend_freeAct {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n m : ℕ} (f : Basis n → (G × Basis m) →₀ R) (g : G) (c : (G × Basis n) →₀ R) :
    freeExtend f (freeAct g c) = freeAct g (freeExtend f c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [freeAct_add, freeExtend_add, freeExtend_add, freeAct_add, h₁, h₂]
  · intro x r
    rw [freeAct_single, freeExtend_single, freeExtend_single, freeAct_smul, freeAct_freeAct]

/-- Zero preservation of `freeDiagExtend`. -/
@[simp]
theorem freeDiagExtend_zero {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (f : Basis n → FreePairElem G Basis n →₀ R) :
    freeDiagExtend f 0 = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `freeDiagExtend`. -/
theorem freeDiagExtend_add {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (f : Basis n → FreePairElem G Basis n →₀ R) (c₁ c₂ : (G × Basis n) →₀ R) :
    freeDiagExtend f (c₁ + c₂) = freeDiagExtend f c₁ + freeDiagExtend f c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Evaluation of `freeDiagExtend` on a single generator. -/
theorem freeDiagExtend_single {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] {n : ℕ} (f : Basis n → FreePairElem G Basis n →₀ R)
    (g : G) (b : Basis n) (r : R) :
    freeDiagExtend f (Finsupp.single (g, b) r) = r • freePairAct g (f b) :=
  Finsupp.sum_single_index (zero_smul R _)

/-- Scalar linearity of `freeDiagExtend`. -/
theorem freeDiagExtend_smul {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    {n : ℕ} (f : Basis n → FreePairElem G Basis n →₀ R) (a : R) (c : (G × Basis n) →₀ R) :
    freeDiagExtend f (a • c) = a • freeDiagExtend f c := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, freeDiagExtend_add, freeDiagExtend_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, freeDiagExtend_single, freeDiagExtend_single, mul_smul]

/-- Zero preservation of `freePairBdry`. -/
@[simp]
theorem freePairBdry_zero {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ} :
    freePairBdry bdryGen (0 : FreePairElem G Basis (n + 1) →₀ R) = 0 :=
  Finsupp.sum_zero_index

/-- Additivity of `freePairBdry`. -/
theorem freePairBdry_add {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ}
    (z₁ z₂ : FreePairElem G Basis (n + 1) →₀ R) :
    freePairBdry bdryGen (z₁ + z₂) = freePairBdry bdryGen z₁ + freePairBdry bdryGen z₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Evaluation of `freePairBdryCell` on a generator with left degree `0`. -/
theorem freePairBdryCell_zero_succ {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {q' n : ℕ}
    (hpq : 0 + (q' + 1) = n + 1) (g₁ : G) (b₁ : Basis 0) (g₂ : G) (b₂ : Basis (q' + 1)) :
    freePairBdryCell bdryGen ⟨0, q' + 1, hpq, g₁, b₁, g₂, b₂⟩ =
      (bdryGen b₂).sum fun y r ↦
        Finsupp.single ⟨0, q', by omega, g₁, b₁, g₂ + y.1, y.2⟩ ((-1 : R) ^ 0 * r) := by
  unfold freePairBdryCell
  exact zero_add _

/-- Evaluation of `freePairBdryCell` on a generator with right degree `0`. -/
theorem freePairBdryCell_succ_zero {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {p' n : ℕ}
    (hpq : (p' + 1) + 0 = n + 1) (g₁ : G) (b₁ : Basis (p' + 1)) (g₂ : G) (b₂ : Basis 0) :
    freePairBdryCell bdryGen ⟨p' + 1, 0, hpq, g₁, b₁, g₂, b₂⟩ =
      (bdryGen b₁).sum fun y r ↦
        Finsupp.single ⟨p', 0, by omega, g₁ + y.1, y.2, g₂, b₂⟩ r := by
  unfold freePairBdryCell
  exact add_zero _

/-- Evaluation of `freePairBdryCell` on a generator with positive left and right degrees. -/
theorem freePairBdryCell_succ_succ {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type}
    [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {p' q' n : ℕ}
    (hpq : (p' + 1) + (q' + 1) = n + 1) (g₁ : G) (b₁ : Basis (p' + 1)) (g₂ : G)
    (b₂ : Basis (q' + 1)) :
    freePairBdryCell bdryGen ⟨p' + 1, q' + 1, hpq, g₁, b₁, g₂, b₂⟩ =
      ((bdryGen b₁).sum fun y r ↦
        Finsupp.single ⟨p', q' + 1, by omega, g₁ + y.1, y.2, g₂, b₂⟩ r) +
      ((bdryGen b₂).sum fun y r ↦
        Finsupp.single ⟨p' + 1, q', by omega, g₁, b₁, g₂ + y.1, y.2⟩
          ((-1 : R) ^ (p' + 1) * r)) :=
  rfl

/-- Evaluation of `freePairBdry` on a single generator. -/
theorem freePairBdry_single {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ}
    (x : FreePairElem G Basis (n + 1)) (r : R) :
    freePairBdry bdryGen (Finsupp.single x r) = r • freePairBdryCell bdryGen x :=
  Finsupp.sum_single_index (zero_smul R _)

/-- Scalar linearity of `freePairBdry`. -/
theorem freePairBdry_smul {G : Type} [AddCommGroup G] {Basis : ℕ → Type} {R : Type} [CommRing R]
    (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ}
    (a : R) (z : FreePairElem G Basis (n + 1) →₀ R) :
    freePairBdry bdryGen (a • z) = a • freePairBdry bdryGen z := by
  refine Finsupp.induction_linear z ?_ ?_ ?_
  · simp
  · intro c₁ c₂ h₁ h₂; rw [smul_add, freePairBdry_add, freePairBdry_add, smul_add, h₁, h₂]
  · intro x r
    rw [Finsupp.smul_single, smul_eq_mul, freePairBdry_single, freePairBdry_single, mul_smul]

/-- `freePairBdry` distributes over finite sums. -/
private theorem freePairBdry_finset_sum {ι G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] (bdryGen : ∀ {m : ℕ}, Basis (m + 1) → (G × Basis m) →₀ R) {n : ℕ}
    (s : Finset ι) (f : ι → FreePairElem G Basis (n + 1) →₀ R) :
    freePairBdry bdryGen (∑ i ∈ s, f i) = ∑ i ∈ s, freePairBdry bdryGen (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, freePairBdry_add, ih, Finset.sum_insert ha]

/-- `freeDiagExtend` distributes over finite sums. -/
private theorem freeDiagExtend_finset_sum {ι G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] {n : ℕ} (d : Basis n → FreePairElem G Basis n →₀ R)
    (s : Finset ι) (f : ι → (G × Basis n) →₀ R) :
    freeDiagExtend d (∑ i ∈ s, f i) = ∑ i ∈ s, freeDiagExtend d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, freeDiagExtend_add, ih, Finset.sum_insert ha]

/-- `freePairAct` distributes over finite sums. -/
private theorem freePairAct_finset_sum {ι G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] {n : ℕ} (g : G)
    (s : Finset ι) (f : ι → FreePairElem G Basis n →₀ R) :
    freePairAct g (∑ i ∈ s, f i) = ∑ i ∈ s, freePairAct g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, freePairAct_add, ih, Finset.sum_insert ha]

/-- `freeExtend` distributes over finite sums. -/
private theorem freeExtend_finset_sum {ι G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] {n m : ℕ} (d : Basis n → (G × Basis m) →₀ R)
    (s : Finset ι) (f : ι → (G × Basis n) →₀ R) :
    freeExtend d (∑ i ∈ s, f i) = ∑ i ∈ s, freeExtend d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, freeExtend_add, ih, Finset.sum_insert ha]

/-- `freeAct` distributes over finite sums. -/
private theorem freeAct_finset_sum {ι G : Type} [AddCommGroup G] {Basis : ℕ → Type}
    {R : Type} [CommRing R] {n : ℕ} (g : G)
    (s : Finset ι) (f : ι → (G × Basis n) →₀ R) :
    freeAct g (∑ i ∈ s, f i) = ∑ i ∈ s, freeAct g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, freeAct_add, ih, Finset.sum_insert ha]

/-! ### 3. Trivial Resolution `trivRes` and Periodic Cyclic Resolution `cyclicRes` -/

/-- The trivial resolution over `Fin 0 → ZMod p` concentrated in degree `0`. -/
@[expose] noncomputable def trivRes (p : ℕ) : FreeGComplex (Fin 0 → ZMod p) (ZMod p) where
  Basis
    | 0 => Unit
    | _ + 1 => PEmpty
  b0 := ()
  bdryGen {n} b := PEmpty.elim b
  bdry_bdry {n} b := PEmpty.elim b
  bdry_inAugIdeal {n} b := PEmpty.elim b
  diagGen {n} b :=
    match n, b with
    | 0, _ => Finsupp.single ⟨0, 0, rfl, 0, (), 0, ()⟩ 1
    | _ + 1, b => PEmpty.elim b
  diag_aug _ := by simp
  diag_bdry {n} b := PEmpty.elim b

/-- Boundary generator of the 2-periodic resolution `P_*(C_p)` from degree `n + 1` to `n`. -/
noncomputable def cyclicBdryGen (p : ℕ) [Fact p.Prime] (n : ℕ) (_ : Unit) :
    (ZMod p × Unit) →₀ ZMod p :=
  if n % 2 = 0 then
    Finsupp.single ((1 : ZMod p), ()) 1 - Finsupp.single ((0 : ZMod p), ()) 1
  else
    ∑ a : ZMod p, Finsupp.single (a, ()) 1

/-- Universal chain diagonal generator `Δ_1` on `P_n(C_p)`, exact for every prime `p`. -/
noncomputable def cyclicDiagGen (p : ℕ) [Fact p.Prime] (n : ℕ) (_ : Unit) :
    FreePairElem (ZMod p) (fun _ ↦ Unit) n →₀ ZMod p :=
  if h : n % 2 = 0 then
    (∑ i : Fin (n / 2 + 1),
      Finsupp.single ⟨2 * i.val, 2 * (n / 2 - i.val), by omega, 0, (), 0, ()⟩ 1) +
    (∑ i : Fin (n / 2), ∑ a : ZMod p, ∑ b : ZMod p,
      if a.val < b.val then
        Finsupp.single ⟨2 * i.val + 1, 2 * (n / 2 - 1 - i.val) + 1, by omega, a, (), b, ()⟩ 1
      else 0)
  else
    ∑ i : Fin (n / 2 + 1),
      (Finsupp.single ⟨2 * i.val, 2 * (n / 2 - i.val) + 1, by omega, 0, (), 0, ()⟩ 1 +
       Finsupp.single ⟨2 * i.val + 1, 2 * (n / 2 - i.val), by omega, 0, (), 1, ()⟩ 1)

/-- Even-degree formula for `cyclicBdryGen`. -/
theorem cyclicBdryGen_even (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n % 2 = 0) :
    cyclicBdryGen p n () =
      Finsupp.single ((1 : ZMod p), ()) 1 - Finsupp.single ((0 : ZMod p), ()) 1 := by
  unfold cyclicBdryGen; exact ite_eq_left hn

/-- Odd-degree formula for `cyclicBdryGen`. -/
theorem cyclicBdryGen_odd (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n % 2 ≠ 0) :
    cyclicBdryGen p n () = ∑ a : ZMod p, Finsupp.single (a, ()) 1 := by
  unfold cyclicBdryGen; exact ite_eq_right hn

/-- Even-degree formula for `cyclicDiagGen`. -/
theorem cyclicDiagGen_even (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n % 2 = 0) :
    cyclicDiagGen p n () =
      (∑ i : Fin (n / 2 + 1),
        Finsupp.single ⟨2 * i.val, 2 * (n / 2 - i.val), by omega, 0, (), 0, ()⟩ 1) +
      (∑ i : Fin (n / 2), ∑ a : ZMod p, ∑ b : ZMod p,
        if a.val < b.val then
          Finsupp.single ⟨2 * i.val + 1, 2 * (n / 2 - 1 - i.val) + 1, by omega, a, (), b, ()⟩ 1
        else 0) := by
  unfold cyclicDiagGen; exact dite_eq_left hn

/-- Odd-degree formula for `cyclicDiagGen`. -/
theorem cyclicDiagGen_odd (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n % 2 ≠ 0) :
    cyclicDiagGen p n () =
      ∑ i : Fin (n / 2 + 1),
        (Finsupp.single ⟨2 * i.val, 2 * (n / 2 - i.val) + 1, by omega, 0, (), 0, ()⟩ 1 +
         Finsupp.single ⟨2 * i.val + 1, 2 * (n / 2 - i.val), by omega, 0, (), 1, ()⟩ 1) := by
  unfold cyclicDiagGen; exact dite_eq_right hn

private theorem cyclic_freePairElem_eq {p n : ℕ}
    (x y : FreePairElem (ZMod p) (fun _ ↦ Unit) n) :
    x = y ↔ x.p = y.p ∧ x.g₁ = y.g₁ ∧ x.g₂ = y.g₂ := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hp, hg1, hg2⟩
    rcases x with ⟨px, qx, hx, g1x, ⟨⟩, g2x, ⟨⟩⟩
    rcases y with ⟨py, qy, hy, g1y, ⟨⟩, g2y, ⟨⟩⟩
    dsimp only at hp hg1 hg2
    subst hp; subst hg1; subst hg2
    have hq : qx = qy := by omega
    subst hq
    rfl

private theorem cyclicBdryCell_apply {p n : ℕ} [Fact p.Prime]
    (x : FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1))
    (z : FreePairElem (ZMod p) (fun _ ↦ Unit) n) :
    freePairBdryCell (fun {m} ↦ cyclicBdryGen p m) x z =
      (if x.p = z.p + 1 ∧ x.g₂ = z.g₂ then
        if z.p % 2 = 0 then
          (if x.g₁ + 1 = z.g₁ then (1 : ZMod p) else 0) - (if x.g₁ = z.g₁ then 1 else 0)
        else 1
      else 0) +
      (if x.p = z.p ∧ x.g₁ = z.g₁ then
        (-1 : ZMod p) ^ x.p *
          (if z.q % 2 = 0 then
            (if x.g₂ + 1 = z.g₂ then (1 : ZMod p) else 0) - (if x.g₂ = z.g₂ then 1 else 0)
          else 1)
      else 0) := by
  classical
  rcases x with ⟨px, qx, hpx, g1x, ⟨⟩, g2x, ⟨⟩⟩
  rcases z with ⟨pz, qz, hpz, g1z, ⟨⟩, g2z, ⟨⟩⟩
  unfold freePairBdryCell
  rw [Finsupp.add_apply]
  congr 1
  · cases px with
    | zero => simp
    | succ px' =>
      dsimp only
      unfold cyclicBdryGen
      by_cases hp_ev : px' % 2 = 0
      · rw [ite_eq_left hp_ev, sub_eq_add_neg, Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp [Finsupp.single_add])]
        have hneg : Finsupp.sum (-(Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)))
            (fun y r ↦ Finsupp.single (⟨px', qx, by omega, g1x + y.1, y.2, g2x, ()⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) r) =
            -Finsupp.single (⟨px', qx, by omega, g1x + 0, (), g2x, ()⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) 1 := by
          rw [← Finsupp.single_neg, Finsupp.sum_single_index (by simp), Finsupp.single_neg]
        rw [Finsupp.sum_single_index (by simp), hneg, Finsupp.add_apply, Finsupp.neg_apply,
          Finsupp.single_apply, Finsupp.single_apply, cyclic_freePairElem_eq,
          cyclic_freePairElem_eq]
        dsimp only
        rw [add_zero]
        by_cases h1 : px' = pz ∧ g2x = g2z
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [hp_ev, ite_true, true_and, and_true, sub_eq_add_neg]
        · have hne1 : ¬ (px' = pz ∧ g1x + 1 = g1z ∧ g2x = g2z) := fun ⟨a, _, c⟩ ↦ h1 ⟨a, c⟩
          have hne2 : ¬ (px' = pz ∧ g1x = g1z ∧ g2x = g2z) := fun ⟨a, _, c⟩ ↦ h1 ⟨a, c⟩
          simp [h1, hne1, hne2]
      · rw [ite_eq_right hp_ev]
        have hsum : (∑ a : ZMod p, Finsupp.single (a, ()) (1 : ZMod p)).sum
            (fun y r ↦ Finsupp.single (⟨px', qx, by omega, g1x + y.1, y.2, g2x, ()⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) r) =
            ∑ a : ZMod p, Finsupp.single (⟨px', qx, by omega, g1x + a, (), g2x, ()⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) 1 := by
          have hs : ∀ (s : Finset (ZMod p)),
              (∑ a ∈ s, Finsupp.single (a, ()) (1 : ZMod p)).sum
                (fun y r ↦ Finsupp.single (⟨px', qx, by omega, g1x + y.1, y.2, g2x, ()⟩ :
                  FreePairElem (ZMod p) (fun _ ↦ Unit) n) r) =
              ∑ a ∈ s, Finsupp.single (⟨px', qx, by omega, g1x + a, (), g2x, ()⟩ :
                FreePairElem (ZMod p) (fun _ ↦ Unit) n) 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [Finsupp.single_add]), Finsupp.sum_single_index (by simp),
                ih, Finset.sum_insert ha]
          exact hs Finset.univ
        rw [hsum, finset_sum_finsupp_apply']
        by_cases h1 : px' = pz ∧ g2x = g2z
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [hp_ev, ite_false, and_true]
          rw [Finset.sum_eq_single (g1z - g1x)]
          · rw [Finsupp.single_apply, cyclic_freePairElem_eq]
            simp
          · intro a _ hne
            rw [Finsupp.single_apply, cyclic_freePairElem_eq]
            have hne' : g1x + a ≠ g1z := fun h ↦ hne (eq_sub_of_add_eq' h)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hnot : ¬ (px' + 1 = pz + 1 ∧ g2x = g2z) := fun ⟨h, h2⟩ ↦ h1 ⟨by omega, h2⟩
          rw [ite_eq_right hnot]
          apply Finset.sum_eq_zero
          intro a _
          rw [Finsupp.single_apply, cyclic_freePairElem_eq]
          have hne : ¬ (px' = pz ∧ g1x + a = g1z ∧ g2x = g2z) := fun ⟨h, _, h2⟩ ↦ h1 ⟨h, h2⟩
          simp [hne]
  · cases qx with
    | zero =>
      have hne : ¬ (px = pz ∧ g1x = g1z) := fun ⟨h, _⟩ ↦ by omega
      simp [hne]
    | succ qx' =>
      dsimp only
      unfold cyclicBdryGen
      by_cases hq_ev : qx' % 2 = 0
      · rw [ite_eq_left hq_ev, sub_eq_add_neg, Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])]
        have hneg : Finsupp.sum (-(Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)))
            (fun y r ↦ Finsupp.single (⟨px, qx', by omega, g1x, (), g2x + y.1, y.2⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) ((-1 : ZMod p) ^ px * r)) =
            -Finsupp.single (⟨px, qx', by omega, g1x, (), g2x + 0, ()⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) ((-1 : ZMod p) ^ px * 1) := by
          rw [← Finsupp.single_neg, Finsupp.sum_single_index (by simp), mul_neg, Finsupp.single_neg]
        rw [Finsupp.sum_single_index (by simp), hneg, Finsupp.add_apply, Finsupp.neg_apply,
          Finsupp.single_apply, Finsupp.single_apply, cyclic_freePairElem_eq,
          cyclic_freePairElem_eq]
        dsimp only
        rw [add_zero, mul_one]
        by_cases h1 : px = pz ∧ g1x = g1z
        · rcases h1 with ⟨rfl, rfl⟩
          have hqz : qx' = qz := by omega
          subst hqz
          simp only [hq_ev, ite_true, true_and, and_true]
          split_ifs <;> ring
        · have hne1 : ¬ (px = pz ∧ g1x = g1z ∧ g2x + 1 = g2z) := fun ⟨a, b, _⟩ ↦ h1 ⟨a, b⟩
          have hne2 : ¬ (px = pz ∧ g1x = g1z ∧ g2x = g2z) := fun ⟨a, b, _⟩ ↦ h1 ⟨a, b⟩
          simp [h1, hne1, hne2]
      · rw [ite_eq_right hq_ev]
        have hsum : (∑ a : ZMod p, Finsupp.single (a, ()) (1 : ZMod p)).sum
            (fun y r ↦ Finsupp.single (⟨px, qx', by omega, g1x, (), g2x + y.1, y.2⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) ((-1 : ZMod p) ^ px * r)) =
            ∑ a : ZMod p, Finsupp.single (⟨px, qx', by omega, g1x, (), g2x + a, ()⟩ :
              FreePairElem (ZMod p) (fun _ ↦ Unit) n) ((-1 : ZMod p) ^ px) := by
          have hs : ∀ (s : Finset (ZMod p)),
              (∑ a ∈ s, Finsupp.single (a, ()) (1 : ZMod p)).sum
                (fun y r ↦ Finsupp.single (⟨px, qx', by omega, g1x, (), g2x + y.1, y.2⟩ :
                  FreePairElem (ZMod p) (fun _ ↦ Unit) n) ((-1 : ZMod p) ^ px * r)) =
              ∑ a ∈ s, Finsupp.single (⟨px, qx', by omega, g1x, (), g2x + a, ()⟩ :
                FreePairElem (ZMod p) (fun _ ↦ Unit) n) ((-1 : ZMod p) ^ px) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ by simp)
                (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add]),
                Finsupp.sum_single_index (by simp), mul_one, ih, Finset.sum_insert ha]
          exact hs Finset.univ
        rw [hsum, finset_sum_finsupp_apply']
        by_cases h1 : px = pz ∧ g1x = g1z
        · rcases h1 with ⟨rfl, rfl⟩
          have hqz : qx' = qz := by omega
          subst hqz
          simp only [hq_ev, ite_false, and_true, mul_one]
          rw [Finset.sum_eq_single (g2z - g2x)]
          · rw [Finsupp.single_apply, cyclic_freePairElem_eq]
            simp
          · intro a _ hne
            rw [Finsupp.single_apply, cyclic_freePairElem_eq]
            have hne' : g2x + a ≠ g2z := fun h ↦ hne (eq_sub_of_add_eq' h)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [ite_eq_right h1]
          apply Finset.sum_eq_zero
          intro a _
          rw [Finsupp.single_apply, cyclic_freePairElem_eq]
          have hne : ¬ (px = pz ∧ g1x = g1z ∧ g2x + a = g2z) := fun ⟨h, h2, _⟩ ↦ h1 ⟨h, h2⟩
          simp [hne]

/-- Value of `(x - 1).val` in `ZMod p` for prime `p`. -/
private theorem zmod_val_sub_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    (x - 1).val = if x = 0 then p - 1 else x.val - 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hxlt : x.val < p := x.val_lt
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl, zero_sub]
    have hneg1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      have h : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
          show (p - 1) + 1 = p by omega, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left h).symm
    rw [hneg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hx]
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
    have heq : x - 1 = ((x.val - 1 : ℕ) : ZMod p) := by
      refine (eq_sub_of_add_eq ?_).symm
      rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
        show (x.val - 1) + 1 = x.val by omega, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Helper identity on `ZMod p` for `cyclicRes.diag_bdry` (odd degree `2m + 1`). -/
private theorem zmod_lt_shift_diff {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    (∑ a : ZMod p, ∑ b : ZMod p,
      if a.val < b.val then
        (if a + 1 = u ∧ b + 1 = v then (1 : ZMod p) else 0) -
          (if a = u ∧ b = v then 1 else 0)
      else 0) =
    (if v = 0 then (1 : ZMod p) else 0) - (if u = 0 then 1 else 0) := by
  classical
  have h1 : (∑ a : ZMod p, ∑ b : ZMod p,
      if a.val < b.val then
        (if a + 1 = u ∧ b + 1 = v then (1 : ZMod p) else 0)
      else 0) = if (u - 1).val < (v - 1).val then (1 : ZMod p) else 0 := by
    rw [Finset.sum_eq_single (u - 1)]
    · rw [Finset.sum_eq_single (v - 1)]
      · simp
      · intro b _ hne
        split_ifs with hlt hcond
        · exact absurd (eq_sub_of_add_eq hcond.2) hne
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hne
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with hlt hcond
      · exact absurd (eq_sub_of_add_eq hcond.1) hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ a : ZMod p, ∑ b : ZMod p,
      if a.val < b.val then (if a = u ∧ b = v then (1 : ZMod p) else 0) else 0) =
      if u.val < v.val then (1 : ZMod p) else 0 := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hne
      apply Finset.sum_eq_zero
      intro b _
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : (∑ a : ZMod p, ∑ b : ZMod p,
      if a.val < b.val then
        (if a + 1 = u ∧ b + 1 = v then (1 : ZMod p) else 0) -
          (if a = u ∧ b = v then 1 else 0)
      else 0) =
      (∑ a : ZMod p, ∑ b : ZMod p,
        if a.val < b.val then (if a + 1 = u ∧ b + 1 = v then (1 : ZMod p) else 0) else 0) -
      (∑ a : ZMod p, ∑ b : ZMod p,
        if a.val < b.val then (if a = u ∧ b = v then (1 : ZMod p) else 0) else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit, h1, h2, zmod_val_sub_one u, zmod_val_sub_one v]
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst hu; subst hv; simp
  · subst hu
    have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv ((ZMod.val_eq_zero v).mp h0)
    have hvlt : v.val < p := v.val_lt
    have h1' : ¬ (p - 1 < v.val - 1) := by omega
    simp [hv, h1', hvpos]
  · subst hv
    have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu ((ZMod.val_eq_zero u).mp h0)
    have hult : u.val < p := u.val_lt
    have h1' : u.val - 1 < p - 1 := by omega
    simp [hu, h1']
  · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu ((ZMod.val_eq_zero u).mp h0)
    have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv ((ZMod.val_eq_zero v).mp h0)
    have hiff : (u.val - 1 < v.val - 1) ↔ (u.val < v.val) := by omega
    simp [hu, hv, hiff]

/-- Telescoping helper on `ZMod p` for `cyclicRes.diag_bdry` (even degree `2m + 2`, left). -/
private theorem zmod_lt_telescope_left {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    (if u = 0 then (1 : ZMod p) else 0) +
      (∑ a : ZMod p, if a.val < v.val then
        (if a + 1 = u then (1 : ZMod p) else 0) - (if a = u then 1 else 0)
      else 0) =
    if u = v then 1 else 0 := by
  classical
  have h1 : (∑ a : ZMod p, if a.val < v.val then
      (if a + 1 = u then (1 : ZMod p) else 0) else 0) =
      if (u - 1).val < v.val then (1 : ZMod p) else 0 := by
    rw [Finset.sum_eq_single (u - 1)]
    · simp
    · intro a _ hne
      split_ifs with hlt hcond
      · exact absurd (eq_sub_of_add_eq hcond) hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ a : ZMod p, if a.val < v.val then (if a = u then (1 : ZMod p) else 0) else 0) =
      if u.val < v.val then (1 : ZMod p) else 0 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro a _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : (∑ a : ZMod p, if a.val < v.val then
      (if a + 1 = u then (1 : ZMod p) else 0) - (if a = u then 1 else 0) else 0) =
      (∑ a : ZMod p, if a.val < v.val then (if a + 1 = u then (1 : ZMod p) else 0) else 0) -
      (∑ a : ZMod p, if a.val < v.val then (if a = u then (1 : ZMod p) else 0) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit, h1, h2, zmod_val_sub_one u]
  have hvlt : v.val < p := v.val_lt
  by_cases hu : u = 0
  · subst hu
    have hnot : ¬ (p - 1 < v.val) := by omega
    by_cases hv : v = 0
    · subst hv; simp
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv ((ZMod.val_eq_zero v).mp h0)
      have h0ne : (0 : ZMod p) ≠ v := fun h ↦ hv h.symm
      simp [hnot, hvpos, h0ne]
  · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu ((ZMod.val_eq_zero u).mp h0)
    rw [ite_eq_right hu, ite_eq_right hu, zero_add]
    by_cases huv : u = v
    · subst huv
      have hlt : u.val - 1 < u.val := by omega
      simp [hlt]
    · have hne : u.val ≠ v.val := fun h ↦ huv (ZMod.val_injective p h)
      have hiff : (u.val - 1 < v.val) ↔ (u.val < v.val) := by omega
      simp [huv, hiff]

/-- Telescoping helper on `ZMod p` for `cyclicRes.diag_bdry` (even degree `2m + 2`, right). -/
private theorem zmod_lt_telescope_right {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    (if v = 0 then (1 : ZMod p) else 0) -
      (∑ b : ZMod p, if u.val < b.val then
        (if b + 1 = v then (1 : ZMod p) else 0) - (if b = v then 1 else 0)
      else 0) =
    if u + 1 = v then 1 else 0 := by
  classical
  have h1 : (∑ b : ZMod p, if u.val < b.val then
      (if b + 1 = v then (1 : ZMod p) else 0) else 0) =
      if u.val < (v - 1).val then (1 : ZMod p) else 0 := by
    rw [Finset.sum_eq_single (v - 1)]
    · simp
    · intro b _ hne
      split_ifs with hlt hcond
      · exact absurd (eq_sub_of_add_eq hcond) hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ b : ZMod p, if u.val < b.val then (if b = v then (1 : ZMod p) else 0) else 0) =
      if u.val < v.val then (1 : ZMod p) else 0 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : (∑ b : ZMod p, if u.val < b.val then
      (if b + 1 = v then (1 : ZMod p) else 0) - (if b = v then 1 else 0) else 0) =
      (∑ b : ZMod p, if u.val < b.val then (if b + 1 = v then (1 : ZMod p) else 0) else 0) -
      (∑ b : ZMod p, if u.val < b.val then (if b = v then (1 : ZMod p) else 0) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit, h1, h2, zmod_val_sub_one v]
  have hult : u.val < p := u.val_lt
  by_cases hv : v = 0
  · subst hv
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    by_cases hu : u + 1 = 0
    · have huval : u.val = p - 1 := by
        have hneg1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
          have h : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
            rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
              show (p - 1) + 1 = p by omega, ZMod.natCast_self]
          exact (eq_neg_of_add_eq_zero_left h).symm
        have hu' : u = -1 := eq_neg_of_add_eq_zero_left hu
        rw [hu', hneg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      simp [hu, huval]
    · have hult' : u.val < p - 1 := by
        refine lt_of_le_of_ne (by omega) fun heq ↦ hu ?_
        have h : u = ((p - 1 : ℕ) : ZMod p) := by rw [← ZMod.natCast_zmod_val u, heq]
        rw [h, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
          show (p - 1) + 1 = p by omega, ZMod.natCast_self]
      simp [hu, hult']
  · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hv ((ZMod.val_eq_zero v).mp h0)
    rw [ite_eq_right hv, ite_eq_right hv, zero_sub]
    by_cases huv : u + 1 = v
    · have huv' : u = v - 1 := eq_sub_of_add_eq huv
      have huval : u.val = v.val - 1 := by
        rw [huv', zmod_val_sub_one v, ite_eq_right hv]
      simp [huv, huval, hvpos]
    · have hne : u.val ≠ v.val - 1 := fun h ↦ huv (by
        have hval : (v - 1).val = v.val - 1 := by rw [zmod_val_sub_one v, ite_eq_right hv]
        have h1 : u = v - 1 := ZMod.val_injective p (by rw [h, hval])
        rw [h1, sub_add_cancel])
      have hiff : (u.val < v.val - 1) ↔ (u.val < v.val) := by omega
      simp [huv, hiff]

/-- The 2-periodic free resolution `P_*(C_p)` with its exact universal chain diagonal `Δ_1`. -/
@[expose] noncomputable def cyclicRes (p : ℕ) [Fact p.Prime] : FreeGComplex (ZMod p) (ZMod p) where
  Basis _ := Unit
  b0 := ()
  bdryGen {n} := cyclicBdryGen p n
  bdry_bdry {n} _ := by
    classical
    by_cases hn : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      change freeExtend (Basis := fun _ ↦ Unit) (cyclicBdryGen p n) (cyclicBdryGen p (n + 1) ()) = 0
      rw [show cyclicBdryGen p (n + 1) () = ∑ a : ZMod p, Finsupp.single (a, ()) 1 by
        unfold cyclicBdryGen; rw [ite_eq_right h1]]
      rw [freeExtend_finset_sum]
      ext ⟨g, ⟨⟩⟩
      rw [finset_sum_finsupp_apply', Finsupp.zero_apply]
      have hterm : ∀ a : ZMod p,
          freeExtend (Basis := fun _ ↦ Unit) (n := n + 1) (m := n) (cyclicBdryGen p n)
            (Finsupp.single (a, ()) (1 : ZMod p)) (g, ()) =
            (if a + 1 = g then (1 : ZMod p) else 0) - (if a = g then 1 else 0) := by
        intro a
        rw [freeExtend_single, one_smul]
        unfold cyclicBdryGen
        rw [ite_eq_left hn, sub_eq_add_neg, freeAct_add]
        have hneg : freeAct (Basis := fun _ ↦ Unit) (n := n) a
            (-Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)) =
            -Finsupp.single (a + 0, ()) 1 := by
          rw [← Finsupp.single_neg, freeAct_single, Finsupp.single_neg]
        rw [freeAct_single, hneg, add_zero, Finsupp.add_apply, Finsupp.neg_apply,
          Finsupp.single_apply, Finsupp.single_apply, sub_eq_add_neg]
        simp
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hs1 : (∑ a : ZMod p, if a + 1 = g then (1 : ZMod p) else 0) = 1 := by
        rw [Finset.sum_eq_single (g - 1)]
        · simp
        · intro a _ hne; exact ite_eq_right fun h ↦ hne (eq_sub_of_add_eq h)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ a : ZMod p, if a = g then (1 : ZMod p) else 0) = 1 := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro a _ hne; exact ite_eq_right hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2, sub_self]
    · have h1 : (n + 1) % 2 = 0 := by omega
      change freeExtend (Basis := fun _ ↦ Unit) (cyclicBdryGen p n) (cyclicBdryGen p (n + 1) ()) = 0
      rw [show cyclicBdryGen p (n + 1) () =
          Finsupp.single ((1 : ZMod p), ()) 1 - Finsupp.single ((0 : ZMod p), ()) 1 by
        unfold cyclicBdryGen; rw [ite_eq_left h1]]
      rw [sub_eq_add_neg, freeExtend_add]
      have hneg : freeExtend (Basis := fun _ ↦ Unit) (n := n + 1) (m := n) (cyclicBdryGen p n)
          (-Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)) =
          -freeAct (Basis := fun _ ↦ Unit) (n := n) (0 : ZMod p) (cyclicBdryGen p n ()) := by
        rw [← Finsupp.single_neg, freeExtend_single, neg_one_smul]
      rw [freeExtend_single, one_smul, hneg, freeAct_zero_group]
      unfold cyclicBdryGen
      rw [ite_eq_right hn, freeAct_finset_sum]
      ext ⟨g, ⟨⟩⟩
      rw [Finsupp.add_apply, Finsupp.neg_apply, finset_sum_finsupp_apply',
        finset_sum_finsupp_apply', Finsupp.zero_apply]
      have hs1 : (∑ a : ZMod p, freeAct (Basis := fun _ ↦ Unit) (n := n) (1 : ZMod p)
          (Finsupp.single (a, ()) (1 : ZMod p)) (g, ())) = 1 := by
        simp_rw [freeAct_single]
        rw [Finset.sum_eq_single (g - 1)]
        · simp
        · intro a _ hne
          rw [Finsupp.single_apply]
          exact ite_eq_right fun h ↦ hne (eq_sub_of_add_eq' (congrArg Prod.fst h))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ a : ZMod p, Finsupp.single (a, ()) (1 : ZMod p) (g, ())) = 1 := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro a _ hne
          rw [Finsupp.single_apply]
          exact ite_eq_right fun h ↦ hne (congrArg Prod.fst h)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2, add_neg_cancel]
  bdry_inAugIdeal {n} _ η := by
    classical
    unfold cyclicBdryGen
    split_ifs
    · rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        ← Finsupp.single_neg, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _)]
      ring
    · have hs : ∀ (s : Finset (ZMod p)),
          (∑ a ∈ s, Finsupp.single (a, ()) (1 : ZMod p)).sum (fun x r ↦ r * η x.2) =
            (s.card : ZMod p) * η () := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
            Finsupp.sum_single_index (zero_mul _), ih, Finset.card_insert_of_notMem ha]
          push_cast; ring
      rw [hs Finset.univ, Finset.card_univ, ZMod.card, ZMod.natCast_self, zero_mul]
  diagGen {n} := cyclicDiagGen p n
  diag_aug _ := by
    unfold cyclicDiagGen
    rw [dite_eq_left rfl]
    have h0 : (0 : ℕ) / 2 = 0 := rfl
    have he : (Finset.univ : Finset (Fin (0 / 2))) = ∅ := rfl
    rw [he, Finset.sum_empty, add_zero, Fin.sum_univ_one]
    exact Finsupp.sum_single_index rfl
  diag_bdry {n} _ := by
    classical
    ext z
    rcases z with ⟨pz, qz, hpz, g1z, ⟨⟩, g2z, ⟨⟩⟩
    change freePairBdry (fun {m} ↦ cyclicBdryGen p m) (cyclicDiagGen p (n + 1) ())
        ⟨pz, qz, hpz, g1z, (), g2z, ()⟩ =
      freeDiagExtend (Basis := fun _ ↦ Unit) (cyclicDiagGen p n) (cyclicBdryGen p n ())
        ⟨pz, qz, hpz, g1z, (), g2z, ()⟩
    by_cases hn : n % 2 = 0
    · -- `n = 2m`, so `n + 1 = 2m + 1` is odd.
      have hsucc : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [show cyclicDiagGen p (n + 1) () = ∑ i : Fin ((n + 1) / 2 + 1),
            (Finsupp.single ⟨2 * i.val, 2 * ((n + 1) / 2 - i.val) + 1, by omega, 0, (), 0, ()⟩ 1 +
             Finsupp.single ⟨2 * i.val + 1, 2 * ((n + 1) / 2 - i.val), by omega, 0, (), 1, ()⟩ 1) by
          unfold cyclicDiagGen; rw [dite_eq_right hsucc],
        show cyclicBdryGen p n () =
            Finsupp.single ((1 : ZMod p), ()) 1 - Finsupp.single ((0 : ZMod p), ()) 1 by
          unfold cyclicBdryGen; rw [ite_eq_left hn]]
      -- Simplify LHS `freePairBdry` on the odd diagonal.
      rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
      have hLHS_term : ∀ i : Fin ((n + 1) / 2 + 1),
          freePairBdry (fun {m} ↦ cyclicBdryGen p m)
            (Finsupp.single (⟨2 * i.val, 2 * ((n + 1) / 2 - i.val) + 1, by omega, 0, (), 0, ()⟩ :
                FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1)) (1 : ZMod p) +
             Finsupp.single (⟨2 * i.val + 1, 2 * ((n + 1) / 2 - i.val), by omega, 0, (), 1, ()⟩ :
                FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1)) (1 : ZMod p))
            ⟨pz, qz, hpz, g1z, (), g2z, ()⟩ =
          (if 2 * i.val = pz + 1 ∧ (0 : ZMod p) = g2z then
              if pz % 2 = 0 then
                (if (1 : ZMod p) = g1z then 1 else 0) - (if (0 : ZMod p) = g1z then 1 else 0)
              else 1 else 0) +
          (if 2 * i.val = pz ∧ (0 : ZMod p) = g1z then
              if qz % 2 = 0 then
                (if (1 : ZMod p) = g2z then 1 else 0) - (if (0 : ZMod p) = g2z then 1 else 0)
              else 1 else 0) +
          ((if 2 * i.val + 1 = pz + 1 ∧ (1 : ZMod p) = g2z then
              if pz % 2 = 0 then
                (if (1 : ZMod p) = g1z then 1 else 0) - (if (0 : ZMod p) = g1z then 1 else 0)
              else 1 else 0) -
          (if 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z then
              if qz % 2 = 0 then
                (if (2 : ZMod p) = g2z then 1 else 0) - (if (1 : ZMod p) = g2z then 1 else 0)
              else 1 else 0)) := by
        intro i
        rw [freePairBdry_add, freePairBdry_single, freePairBdry_single, one_smul, one_smul,
          Finsupp.add_apply, cyclicBdryCell_apply, cyclicBdryCell_apply]
        have hpe : (-1 : ZMod p) ^ (2 * i.val) = 1 := by rw [pow_mul]; simp
        have hpo : (-1 : ZMod p) ^ (2 * i.val + 1) = -1 := by
          rw [pow_succ, pow_mul]; simp
        have h11 : (1 : ZMod p) + 1 = 2 := one_add_one_eq_two
        simp only [zero_add, hpe, hpo, one_mul, neg_one_mul, h11, sub_eq_add_neg]
        congr 1; congr 1
        by_cases hc : 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z <;> simp [hc]
      simp_rw [hLHS_term]
      -- Simplify RHS `freeDiagExtend` on `single (1, ()) 1 - single (0, ()) 1`.
      conv_rhs => rw [sub_eq_add_neg, freeDiagExtend_add]
      have hnegR : freeDiagExtend (Basis := fun _ ↦ Unit) (cyclicDiagGen p n)
          (-Finsupp.single ((0 : ZMod p), ()) (1 : ZMod p)) =
          -freePairAct (0 : ZMod p) (cyclicDiagGen p n ()) := by
        rw [← Finsupp.single_neg, freeDiagExtend_single, neg_one_smul]
      rw [freeDiagExtend_single, one_smul, hnegR]
      unfold cyclicDiagGen
      rw [dite_eq_left hn]
      rw [freePairAct_add, freePairAct_add, freePairAct_finset_sum, freePairAct_finset_sum,
        freePairAct_finset_sum, freePairAct_finset_sum]
      simp_rw [freePairAct_finset_sum, freePairAct_single]
      -- Split on parity of `pz` (since `pz + qz = n` is even, `pz` and `qz` have the same parity).
      by_cases hpz_ev : pz % 2 = 0
      · have hqz_ev : qz % 2 = 0 := by omega
        -- LHS: only `i.val = pz / 2` contributes!
        have hLHS_ev : (∑ i : Fin ((n + 1) / 2 + 1),
            ((if 2 * i.val = pz + 1 ∧ (0 : ZMod p) = g2z then
                if pz % 2 = 0 then
                  (if (1 : ZMod p) = g1z then (1 : ZMod p) else 0) -
                    (if (0 : ZMod p) = g1z then 1 else 0)
                else 1 else 0) +
            (if 2 * i.val = pz ∧ (0 : ZMod p) = g1z then
                if qz % 2 = 0 then
                  (if (1 : ZMod p) = g2z then 1 else 0) - (if (0 : ZMod p) = g2z then 1 else 0)
                else 1 else 0) +
            ((if 2 * i.val + 1 = pz + 1 ∧ (1 : ZMod p) = g2z then
                if pz % 2 = 0 then
                  (if (1 : ZMod p) = g1z then 1 else 0) - (if (0 : ZMod p) = g1z then 1 else 0)
                else 1 else 0) -
            (if 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z then
                if qz % 2 = 0 then
                  (if (2 : ZMod p) = g2z then 1 else 0) - (if (1 : ZMod p) = g2z then 1 else 0)
                else 1 else 0)))) =
            (if (1 : ZMod p) = g1z ∧ (1 : ZMod p) = g2z then 1 else 0) -
              (if (0 : ZMod p) = g1z ∧ (0 : ZMod p) = g2z then 1 else 0) := by
          rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin ((n + 1) / 2 + 1))]
          · have h2p : 2 * (pz / 2) = pz := by omega
            have hne1 : ¬ (pz = pz + 1) := by omega
            have hne2 : ¬ (pz + 1 = pz) := by omega
            simp only [h2p, hne1, hne2, false_and, ite_false, zero_add, sub_zero, hpz_ev, hqz_ev,
              ite_true, true_and]
            by_cases h1 : g1z = 0
            · subst h1
              by_cases h3 : g2z = 0
              · subst h3; simp
              · by_cases h4 : g2z = 1
                · subst h4; simp
                · simp [Ne.symm h3, Ne.symm h4]
            · by_cases h2 : g1z = 1
              · subst h2
                by_cases h3 : g2z = 0
                · subst h3; simp
                · by_cases h4 : g2z = 1
                  · subst h4; simp
                  · simp [Ne.symm h3, Ne.symm h4]
              · simp [Ne.symm h1, Ne.symm h2]
          · intro i _ hne
            have hi : 2 * i.val ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
            have h1 : ¬ (2 * i.val = pz + 1) := by omega
            have h3 : ¬ (2 * i.val + 1 = pz) := by omega
            simp [hi, h1, h3]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS_ev]
        -- RHS: odd sum vanishes since `pz` is even; even sum hits `i = pz / 2`.
        rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.add_apply,
          finset_sum_finsupp_apply', finset_sum_finsupp_apply',
          finset_sum_finsupp_apply', finset_sum_finsupp_apply']
        have hodd_zero : ∀ g : ZMod p,
            (∑ i : Fin (n / 2), (∑ a : ZMod p, ∑ b : ZMod p,
              freePairAct g (if a.val < b.val then
                Finsupp.single (⟨2 * i.val + 1, 2 * (n / 2 - 1 - i.val) + 1, by omega,
                  a, (), b, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) n) (1 : ZMod p)
              else 0)) ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) = 0 := by
          intro g
          apply Finset.sum_eq_zero
          intro i _
          rw [finset_sum_finsupp_apply']
          apply Finset.sum_eq_zero; intro a _
          rw [finset_sum_finsupp_apply']
          apply Finset.sum_eq_zero; intro b _
          split_ifs
          · rw [freePairAct_single, Finsupp.single_apply, cyclic_freePairElem_eq]
            have hne : ¬ (2 * i.val + 1 = pz) := by omega
            simp [hne]
          · simp
        rw [hodd_zero 1, hodd_zero 0, add_zero, add_zero]
        have heven : ∀ g : ZMod p,
            (∑ i : Fin (n / 2 + 1),
              Finsupp.single (⟨2 * i.val, 2 * (n / 2 - i.val), by omega,
                g, (), g, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) n) (1 : ZMod p)
              ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) =
            if g = g1z ∧ g = g2z then 1 else 0 := by
          intro g
          rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin (n / 2 + 1))]
          · rw [Finsupp.single_apply, cyclic_freePairElem_eq]
            simp only [show 2 * (pz / 2) = pz by omega, true_and]
          · intro i _ hne
            rw [Finsupp.single_apply, cyclic_freePairElem_eq]
            have hi : 2 * i.val ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
            simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [add_zero]
        rw [heven 1, heven 0, sub_eq_add_neg]
      · -- `pz` is odd, so `qz` is odd (`pz + qz = n` even).
        have hqz_odd : qz % 2 ≠ 0 := by omega
        have hLHS_odd : (∑ i : Fin ((n + 1) / 2 + 1),
            ((if 2 * i.val = pz + 1 ∧ (0 : ZMod p) = g2z then
                if pz % 2 = 0 then
                  (if (1 : ZMod p) = g1z then (1 : ZMod p) else 0) -
                    (if (0 : ZMod p) = g1z then 1 else 0)
                else 1 else 0) +
            (if 2 * i.val = pz ∧ (0 : ZMod p) = g1z then
                if qz % 2 = 0 then
                  (if (1 : ZMod p) = g2z then 1 else 0) - (if (0 : ZMod p) = g2z then 1 else 0)
                else 1 else 0) +
            ((if 2 * i.val + 1 = pz + 1 ∧ (1 : ZMod p) = g2z then
                if pz % 2 = 0 then
                  (if (1 : ZMod p) = g1z then 1 else 0) - (if (0 : ZMod p) = g1z then 1 else 0)
                else 1 else 0) -
            (if 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z then
                if qz % 2 = 0 then
                  (if (2 : ZMod p) = g2z then 1 else 0) - (if (1 : ZMod p) = g2z then 1 else 0)
                else 1 else 0)))) =
            (if g2z = 0 then (1 : ZMod p) else 0) - (if g1z = 0 then 1 else 0) := by
          have hA : (∑ i : Fin ((n + 1) / 2 + 1),
              if 2 * i.val = pz + 1 ∧ (0 : ZMod p) = g2z then (1 : ZMod p) else 0) =
              if g2z = 0 then 1 else 0 := by
            rw [Finset.sum_eq_single (⟨(pz + 1) / 2, by omega⟩ : Fin ((n + 1) / 2 + 1))]
            · have h2p : 2 * ((pz + 1) / 2) = pz + 1 := by omega
              simp [h2p, eq_comm]
            · intro i _ hne
              have hi : 2 * i.val ≠ pz + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
              simp [hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : (∑ i : Fin ((n + 1) / 2 + 1),
              if 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z then (1 : ZMod p) else 0) =
              if g1z = 0 then 1 else 0 := by
            rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin ((n + 1) / 2 + 1))]
            · have h2p : 2 * (pz / 2) + 1 = pz := by omega
              simp [h2p, eq_comm]
            · intro i _ hne
              have hi : 2 * i.val + 1 ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
              simp [hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsimp : (∑ i : Fin ((n + 1) / 2 + 1),
              ((if 2 * i.val = pz + 1 ∧ (0 : ZMod p) = g2z then
                  if pz % 2 = 0 then
                    (if (1 : ZMod p) = g1z then (1 : ZMod p) else 0) -
                      (if (0 : ZMod p) = g1z then 1 else 0)
                  else 1 else 0) +
              (if 2 * i.val = pz ∧ (0 : ZMod p) = g1z then
                  if qz % 2 = 0 then
                    (if (1 : ZMod p) = g2z then 1 else 0) - (if (0 : ZMod p) = g2z then 1 else 0)
                  else 1 else 0) +
              ((if 2 * i.val + 1 = pz + 1 ∧ (1 : ZMod p) = g2z then
                  if pz % 2 = 0 then
                    (if (1 : ZMod p) = g1z then 1 else 0) - (if (0 : ZMod p) = g1z then 1 else 0)
                  else 1 else 0) -
              (if 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z then
                  if qz % 2 = 0 then
                    (if (2 : ZMod p) = g2z then 1 else 0) - (if (1 : ZMod p) = g2z then 1 else 0)
                  else 1 else 0)))) =
              (∑ i : Fin ((n + 1) / 2 + 1),
                if 2 * i.val = pz + 1 ∧ (0 : ZMod p) = g2z then (1 : ZMod p) else 0) -
              (∑ i : Fin ((n + 1) / 2 + 1),
                if 2 * i.val + 1 = pz ∧ (0 : ZMod p) = g1z then (1 : ZMod p) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hne1 : ¬ (2 * i.val = pz) := by omega
            simp [hpz_ev, hqz_odd, hne1, sub_eq_add_neg]
          rw [hsimp, hA, hB]
        rw [hLHS_odd]
        -- RHS: even sum vanishes; odd sum reduces to `zmod_lt_shift_diff g1z g2z`.
        rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.add_apply,
          finset_sum_finsupp_apply', finset_sum_finsupp_apply',
          finset_sum_finsupp_apply', finset_sum_finsupp_apply']
        have heven_zero : ∀ g : ZMod p,
            (∑ i : Fin (n / 2 + 1),
              Finsupp.single (⟨2 * i.val, 2 * (n / 2 - i.val), by omega,
                g + 0, (), g + 0, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) n) (1 : ZMod p)
              ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) = 0 := by
          intro g
          apply Finset.sum_eq_zero; intro i _
          rw [Finsupp.single_apply, cyclic_freePairElem_eq]
          have hne : ¬ (2 * i.val = pz) := by omega
          simp [hne]
        rw [heven_zero 1, heven_zero 0, zero_add, zero_add]
        have hodd_eval : ∀ g : ZMod p,
            (∑ i : Fin (n / 2), (∑ a : ZMod p, ∑ b : ZMod p,
              freePairAct g (if a.val < b.val then
                Finsupp.single (⟨2 * i.val + 1, 2 * (n / 2 - 1 - i.val) + 1, by omega,
                  a, (), b, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) n) (1 : ZMod p)
              else 0)) ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) =
            ∑ a : ZMod p, ∑ b : ZMod p,
              if a.val < b.val then (if g + a = g1z ∧ g + b = g2z then 1 else 0) else 0 := by
          intro g
          rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin (n / 2))]
          · rw [finset_sum_finsupp_apply']
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [finset_sum_finsupp_apply']
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hlt : a.val < b.val
            · rw [ite_eq_left hlt, ite_eq_left hlt, freePairAct_single, Finsupp.single_apply,
                cyclic_freePairElem_eq]
              simp [show 2 * (pz / 2) + 1 = pz by omega]
            · rw [ite_eq_right hlt, ite_eq_right hlt, freePairAct_zero, Finsupp.zero_apply]
          · intro i _ hne
            rw [finset_sum_finsupp_apply']
            apply Finset.sum_eq_zero; intro a _
            rw [finset_sum_finsupp_apply']
            apply Finset.sum_eq_zero; intro b _
            split_ifs
            · rw [freePairAct_single, Finsupp.single_apply, cyclic_freePairElem_eq]
              have hi : 2 * i.val + 1 ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
              simp [hi]
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hodd_eval 1, hodd_eval 0, ← sub_eq_add_neg]
        have hsub : (∑ a : ZMod p, ∑ b : ZMod p,
              if a.val < b.val then (if 1 + a = g1z ∧ 1 + b = g2z then (1 : ZMod p) else 0)
              else 0) -
            (∑ a : ZMod p, ∑ b : ZMod p,
              if a.val < b.val then (if 0 + a = g1z ∧ 0 + b = g2z then (1 : ZMod p) else 0)
              else 0) =
            ∑ a : ZMod p, ∑ b : ZMod p,
              if a.val < b.val then
                (if a + 1 = g1z ∧ b + 1 = g2z then (1 : ZMod p) else 0) -
                  (if a = g1z ∧ b = g2z then 1 else 0)
              else 0 := by
          simp only [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hlt : a.val < b.val
          · simp [hlt, add_comm (1 : ZMod p)]
          · simp [hlt]
        rw [hsub, zmod_lt_shift_diff]
    · -- `n = 2m + 1` odd, so `n + 1 = 2m + 2` is even.
      have hsucc : (n + 1) % 2 = 0 := by omega
      rw [show cyclicDiagGen p (n + 1) () =
            (∑ i : Fin ((n + 1) / 2 + 1),
              Finsupp.single ⟨2 * i.val, 2 * ((n + 1) / 2 - i.val), by omega, 0, (), 0, ()⟩ 1) +
            (∑ i : Fin ((n + 1) / 2), ∑ a : ZMod p, ∑ b : ZMod p,
              if a.val < b.val then
                Finsupp.single ⟨2 * i.val + 1, 2 * ((n + 1) / 2 - 1 - i.val) + 1, by omega,
                  a, (), b, ()⟩ 1
              else 0) by
          unfold cyclicDiagGen; rw [dite_eq_left hsucc],
        show cyclicBdryGen p n () = ∑ a : ZMod p, Finsupp.single (a, ()) 1 by
          unfold cyclicBdryGen; rw [ite_eq_right hn]]
      rw [freePairBdry_add, freePairBdry_finset_sum, freePairBdry_finset_sum, Finsupp.add_apply,
        finset_sum_finsupp_apply', finset_sum_finsupp_apply']
      rw [freeDiagExtend_finset_sum, finset_sum_finsupp_apply']
      -- Simplify RHS first.
      have hRHS_eq : (∑ a : ZMod p, freeDiagExtend (Basis := fun _ ↦ Unit) (cyclicDiagGen p n)
          (Finsupp.single (a, ()) (1 : ZMod p)) ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) =
          if pz % 2 = 0 then (if g1z = g2z then (1 : ZMod p) else 0)
          else (if g1z + 1 = g2z then 1 else 0) := by
        have hterm : ∀ a : ZMod p,
            freeDiagExtend (Basis := fun _ ↦ Unit) (cyclicDiagGen p n)
              (Finsupp.single (a, ()) (1 : ZMod p)) ⟨pz, qz, hpz, g1z, (), g2z, ()⟩ =
            if pz % 2 = 0 then (if a = g1z ∧ a = g2z then (1 : ZMod p) else 0)
            else (if a = g1z ∧ a + 1 = g2z then 1 else 0) := by
          intro a
          rw [freeDiagExtend_single, one_smul]
          unfold cyclicDiagGen
          rw [dite_eq_right hn, freePairAct_finset_sum, finset_sum_finsupp_apply']
          by_cases hpz_ev : pz % 2 = 0
          · rw [ite_eq_left hpz_ev, Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin (n / 2 + 1))]
            · rw [freePairAct_add, freePairAct_single, freePairAct_single, Finsupp.add_apply,
                Finsupp.single_apply, Finsupp.single_apply, cyclic_freePairElem_eq,
                cyclic_freePairElem_eq]
              have h2p : 2 * (pz / 2) = pz := by omega
              simp [h2p]
            · intro i _ hne
              rw [freePairAct_add, freePairAct_single, freePairAct_single, Finsupp.add_apply,
                Finsupp.single_apply, Finsupp.single_apply, cyclic_freePairElem_eq,
                cyclic_freePairElem_eq]
              have h1 : 2 * i.val ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
              have h2 : 2 * i.val + 1 ≠ pz := by omega
              simp [h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hpz_ev, Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin (n / 2 + 1))]
            · rw [freePairAct_add, freePairAct_single, freePairAct_single, Finsupp.add_apply,
                Finsupp.single_apply, Finsupp.single_apply, cyclic_freePairElem_eq,
                cyclic_freePairElem_eq]
              have h2p : 2 * (pz / 2) + 1 = pz := by omega
              have hne : ¬ (2 * (pz / 2) = pz) := by omega
              simp [h2p, hne]
            · intro i _ hne
              rw [freePairAct_add, freePairAct_single, freePairAct_single, Finsupp.add_apply,
                Finsupp.single_apply, Finsupp.single_apply, cyclic_freePairElem_eq,
                cyclic_freePairElem_eq]
              have h1 : 2 * i.val ≠ pz := by omega
              have h2 : 2 * i.val + 1 ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
              simp [h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm]
        by_cases hpz_ev : pz % 2 = 0
        · simp only [hpz_ev, ite_true]
          rw [Finset.sum_eq_single g1z]
          · simp
          · intro a _ hne; exact ite_eq_right fun h ↦ hne h.1
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hpz_ev, ite_false]
          rw [Finset.sum_eq_single g1z]
          · simp
          · intro a _ hne; exact ite_eq_right fun h ↦ hne h.1
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hRHS_eq]
      by_cases hpz_ev : pz % 2 = 0
      · have hqz_odd : qz % 2 ≠ 0 := by omega
        rw [ite_eq_left hpz_ev]
        -- Even part of LHS hits `i = pz / 2`, giving `if g1z = 0 then 1 else 0`.
        have hE : (∑ i : Fin ((n + 1) / 2 + 1),
            freePairBdry (fun {m} ↦ cyclicBdryGen p m)
              (Finsupp.single (⟨2 * i.val, 2 * ((n + 1) / 2 - i.val), by omega, 0, (), 0, ()⟩ :
                FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1)) (1 : ZMod p))
              ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) = if g1z = 0 then 1 else 0 := by
          rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin ((n + 1) / 2 + 1))]
          · rw [freePairBdry_single, one_smul, cyclicBdryCell_apply]
            have h2p : 2 * (pz / 2) = pz := by omega
            have hpe : (-1 : ZMod p) ^ pz = 1 := by rw [← h2p, pow_mul]; simp
            simp [h2p, hqz_odd, hpe, eq_comm]
          · intro i _ hne
            rw [freePairBdry_single, one_smul, cyclicBdryCell_apply]
            have h1 : 2 * i.val ≠ pz + 1 := by omega
            have h2 : 2 * i.val ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        -- Odd part of LHS hits `i = pz / 2`, giving telescoping sum over `a.val < g2z.val`.
        have hO : (∑ i : Fin ((n + 1) / 2),
            freePairBdry (fun {m} ↦ cyclicBdryGen p m)
              (∑ a : ZMod p, ∑ b : ZMod p, if a.val < b.val then
                Finsupp.single (⟨2 * i.val + 1, 2 * ((n + 1) / 2 - 1 - i.val) + 1, by omega,
                  a, (), b, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1)) (1 : ZMod p)
              else 0)
              ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) =
            ∑ a : ZMod p, if a.val < g2z.val then
              (if a + 1 = g1z then (1 : ZMod p) else 0) - (if a = g1z then 1 else 0)
            else 0 := by
          rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin ((n + 1) / 2))]
          · rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [freePairBdry_finset_sum, finset_sum_finsupp_apply', Finset.sum_eq_single g2z]
            · by_cases hlt : a.val < g2z.val
              · rw [ite_eq_left hlt, ite_eq_left hlt, freePairBdry_single, one_smul,
                  cyclicBdryCell_apply]
                have h2p : 2 * (pz / 2) + 1 = pz + 1 := by omega
                simp [h2p, hpz_ev]
              · rw [ite_eq_right hlt, ite_eq_right hlt, freePairBdry_zero, Finsupp.zero_apply]
            · intro b _ hne
              by_cases hlt : a.val < b.val
              · rw [ite_eq_left hlt, freePairBdry_single, one_smul, cyclicBdryCell_apply]
                have hne2 : ¬ (2 * (pz / 2) + 1 = pz) := by omega
                simp [hne, hne2]
              · rw [ite_eq_right hlt, freePairBdry_zero, Finsupp.zero_apply]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hne
            rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
            apply Finset.sum_eq_zero; intro a _
            rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
            apply Finset.sum_eq_zero; intro b _
            by_cases hlt : a.val < b.val
            · rw [ite_eq_left hlt, freePairBdry_single, one_smul, cyclicBdryCell_apply]
              have h1 : 2 * i.val ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
              have h2 : 2 * i.val + 1 ≠ pz := by omega
              simp [h1, h2]
            · rw [ite_eq_right hlt, freePairBdry_zero, Finsupp.zero_apply]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hE, hO, zmod_lt_telescope_left]
      · -- `pz` is odd, `qz` is even.
        have hqz_ev : qz % 2 = 0 := by omega
        rw [ite_eq_right hpz_ev]
        have hE : (∑ i : Fin ((n + 1) / 2 + 1),
            freePairBdry (fun {m} ↦ cyclicBdryGen p m)
              (Finsupp.single (⟨2 * i.val, 2 * ((n + 1) / 2 - i.val), by omega, 0, (), 0, ()⟩ :
                FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1)) (1 : ZMod p))
              ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) = if g2z = 0 then 1 else 0 := by
          rw [Finset.sum_eq_single (⟨(pz + 1) / 2, by omega⟩ : Fin ((n + 1) / 2 + 1))]
          · rw [freePairBdry_single, one_smul, cyclicBdryCell_apply]
            have h2p : 2 * ((pz + 1) / 2) = pz + 1 := by omega
            simp [h2p, hpz_ev, eq_comm]
          · intro i _ hne
            rw [freePairBdry_single, one_smul, cyclicBdryCell_apply]
            have h1 : 2 * i.val ≠ pz + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
            have h2 : 2 * i.val ≠ pz := by omega
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hO : (∑ i : Fin ((n + 1) / 2),
            freePairBdry (fun {m} ↦ cyclicBdryGen p m)
              (∑ a : ZMod p, ∑ b : ZMod p, if a.val < b.val then
                Finsupp.single (⟨2 * i.val + 1, 2 * ((n + 1) / 2 - 1 - i.val) + 1, by omega,
                  a, (), b, ()⟩ : FreePairElem (ZMod p) (fun _ ↦ Unit) (n + 1)) (1 : ZMod p)
              else 0)
              ⟨pz, qz, hpz, g1z, (), g2z, ()⟩) =
            -(∑ b : ZMod p, if g1z.val < b.val then
              (if b + 1 = g2z then (1 : ZMod p) else 0) - (if b = g2z then 1 else 0)
            else 0) := by
          rw [Finset.sum_eq_single (⟨pz / 2, by omega⟩ : Fin ((n + 1) / 2))]
          · rw [freePairBdry_finset_sum, finset_sum_finsupp_apply', Finset.sum_eq_single g1z]
            · rw [freePairBdry_finset_sum, finset_sum_finsupp_apply', ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases hlt : g1z.val < b.val
              · rw [ite_eq_left hlt, ite_eq_left hlt, freePairBdry_single, one_smul,
                  cyclicBdryCell_apply]
                have h2p : 2 * (pz / 2) + 1 = pz := by omega
                have hpo : (-1 : ZMod p) ^ pz = -1 := by
                  rw [← h2p, pow_succ, pow_mul]; simp
                simp [h2p, hqz_ev, hpo]
              · rw [ite_eq_right hlt, ite_eq_right hlt, freePairBdry_zero, Finsupp.zero_apply,
                  neg_zero]
            · intro a _ hne
              rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
              apply Finset.sum_eq_zero; intro b _
              by_cases hlt : a.val < b.val
              · rw [ite_eq_left hlt, freePairBdry_single, one_smul, cyclicBdryCell_apply]
                have hne1 : 2 * (pz / 2) ≠ pz := by omega
                simp [hne, hne1]
              · rw [ite_eq_right hlt, freePairBdry_zero, Finsupp.zero_apply]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hne
            rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
            apply Finset.sum_eq_zero; intro a _
            rw [freePairBdry_finset_sum, finset_sum_finsupp_apply']
            apply Finset.sum_eq_zero; intro b _
            by_cases hlt : a.val < b.val
            · rw [ite_eq_left hlt, freePairBdry_single, one_smul, cyclicBdryCell_apply]
              have h1 : 2 * i.val ≠ pz := by omega
              have h2 : 2 * i.val + 1 ≠ pz := fun h ↦ hne (Fin.ext (by dsimp; omega))
              simp [h1, h2]
            · rw [ite_eq_right hlt, freePairBdry_zero, Finsupp.zero_apply]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hE, hO, ← sub_eq_add_neg, zmod_lt_telescope_right]


end Papers.arxiv_2509_16802
