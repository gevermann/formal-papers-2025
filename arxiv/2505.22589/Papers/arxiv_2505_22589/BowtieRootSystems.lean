module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.RootSystem.AffineCartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fermionic Bowtie Root Systems and Affine Dynkin Diagrams

Formalizes the fermionic screening root systems (bowtie graphs) for $\mathrm{O}(2N)$ and
$\mathrm{O}(2N+1)$ Toda field theories, dressed bosonic graviton exponents
$\boldsymbol{\beta}_{ij}$, the Toda duality $b^2 \leftrightarrow -1 - b^2$ (self-duality of
$\mathrm{O}(2N+1)$ versus non-self-duality of $\mathrm{O}(2N)$), explicit orthonormal-basis
realizations for $\mathrm{O}(4)$, and the recovery of the affine Cartan matrices
$\hat{D}_N^{(2)}$, $\hat{D}_N^{(1)}$, and $\hat{B}_N$ under standard Lean axioms.
-/

namespace Papers.arxiv_2505_22589

open Matrix LinearMap
open scoped Matrix

public section

/-! ### 1. Fermionic Screening Roots and Dressed Bosonic Exponents -/

section FermionicRoots

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A vector `α : V` is a *fermionic root* with respect to a complex bilinear form `B` if
`B α α = -1` (real length $\sqrt{-1}$). -/
def IsFermionicRoot (B : LinearMap.BilinForm ℂ V) (α : V) : Prop := B α α = -1

theorem isFermionicRoot_def (B : LinearMap.BilinForm ℂ V) (α : V) :
    IsFermionicRoot B α = (B α α = -1) := (rfl)

@[simp]
theorem isFermionicRoot_iff (B : LinearMap.BilinForm ℂ V) (α : V) :
    IsFermionicRoot B α ↔ B α α = -1 := Iff.rfl

/-- The dressed bosonic graviton exponent associated to two fermionic screening roots `α, β : V`:
$\boldsymbol{\beta}_{\alpha\beta} =
\frac{2(\boldsymbol{\alpha}+\boldsymbol{\beta})}{(\boldsymbol{\alpha}+\boldsymbol{\beta})^2}$. -/
noncomputable def dressedExponent (B : LinearMap.BilinForm ℂ V) (α β : V) : V :=
  (2 / B (α + β) (α + β)) • (α + β)

theorem dressedExponent_def (B : LinearMap.BilinForm ℂ V) (α β : V) :
    dressedExponent B α β = (2 / B (α + β) (α + β)) • (α + β) := (rfl)

@[simp]
theorem dressedExponent_apply (B : LinearMap.BilinForm ℂ V) (α β : V) :
    dressedExponent B α β = (2 / B (α + β) (α + β)) • (α + β) := (rfl)

theorem dressedExponent_comm (B : LinearMap.BilinForm ℂ V) (α β : V) :
    dressedExponent B α β = dressedExponent B β α := by simp [dressedExponent, add_comm]

theorem bilin_sum_of_isFermionicRoot {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α β : V} (hα : IsFermionicRoot B α) (hβ : IsFermionicRoot B β) :
    B (α + β) (α + β) = 2 * (B α β - 1) := by
  rw [isFermionicRoot_iff] at hα hβ
  rw [BilinForm.add_left, BilinForm.add_right, BilinForm.add_right, hα, hβ, hB.eq β α]; ring

theorem dressedExponent_eq_inv_sub_one_smul {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α β : V} (hα : IsFermionicRoot B α) (hβ : IsFermionicRoot B β) :
    dressedExponent B α β = (B α β - 1)⁻¹ • (α + β) := by
  rw [dressedExponent_apply, bilin_sum_of_isFermionicRoot hB hα hβ]
  congr 1; rw [div_eq_mul_inv, mul_inv]; ring

/-- Squared length of a dressed bosonic exponent: if `B α α = B β β = -1` and `B α β = x ≠ 1`,
then $B(\boldsymbol{\beta}_{\alpha\beta}, \boldsymbol{\beta}_{\alpha\beta}) = \frac{2}{x - 1}$. -/
theorem dressedExponent_norm_sq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α β : V} (hα : IsFermionicRoot B α) (hβ : IsFermionicRoot B β)
    {x : ℂ} (hx : B α β = x) (hx1 : x ≠ 1) :
    B (dressedExponent B α β) (dressedExponent B α β) = 2 / (x - 1) := by
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  rw [dressedExponent_apply, BilinForm.smul_left, BilinForm.smul_right,
    bilin_sum_of_isFermionicRoot hB hα hβ, hx]; field_simp [hne]

/-- Inner product of two dressed bosonic exponents built from fermionic roots. -/
theorem dressedExponent_inner {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α₁ β₁ α₂ β₂ : V} (hα₁ : IsFermionicRoot B α₁) (hβ₁ : IsFermionicRoot B β₁)
    (hα₂ : IsFermionicRoot B α₂) (hβ₂ : IsFermionicRoot B β₂) :
    B (dressedExponent B α₁ β₁) (dressedExponent B α₂ β₂) =
      (B α₁ α₂ + B α₁ β₂ + B β₁ α₂ + B β₁ β₂) / ((B α₁ β₁ - 1) * (B α₂ β₂ - 1)) := by
  rw [dressedExponent_eq_inv_sub_one_smul hB hα₁ hβ₁,
    dressedExponent_eq_inv_sub_one_smul hB hα₂ hβ₂, BilinForm.smul_left, BilinForm.smul_right,
    BilinForm.add_left, BilinForm.add_right, BilinForm.add_right, div_eq_mul_inv, mul_inv]; ring

theorem dressedExponent_norm_sq_one_add_bSq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α β : V} (hα : IsFermionicRoot B α) (hβ : IsFermionicRoot B β)
    {bSq : ℂ} (hb : bSq ≠ 0) (hx : B α β = 1 + bSq) :
    B (dressedExponent B α β) (dressedExponent B α β) = 2 / bSq := by
  rw [dressedExponent_norm_sq hB hα hβ hx (fun h ↦ hb (by linear_combination h))]; ring

theorem dressedExponent_norm_sq_one_add_two_bSq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α β : V} (hα : IsFermionicRoot B α) (hβ : IsFermionicRoot B β)
    {bSq : ℂ} (hb : bSq ≠ 0) (hx : B α β = 1 + 2 * bSq) :
    B (dressedExponent B α β) (dressedExponent B α β) = 1 / bSq := by
  have hx1 : (1 + 2 * bSq : ℂ) ≠ 1 := fun h ↦
    hb ((mul_eq_zero.mp (by linear_combination h : 2 * bSq = 0)).resolve_left two_ne_zero)
  rw [dressedExponent_norm_sq hB hα hβ hx hx1, show (1 + 2 * bSq - 1 : ℂ) = 2 * bSq by ring]
  field_simp [hb]

theorem dressedExponent_norm_sq_neg_bSq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {α β : V} (hα : IsFermionicRoot B α) (hβ : IsFermionicRoot B β)
    {bSq : ℂ} (hb : 1 + bSq ≠ 0) (hx : B α β = -bSq) :
    B (dressedExponent B α β) (dressedExponent B α β) = -2 / (1 + bSq) := by
  rw [dressedExponent_norm_sq hB hα hβ hx (fun h ↦ hb (by linear_combination -h)),
    show (-bSq - 1 : ℂ) = -(1 + bSq) by ring, div_neg, neg_div]

end FermionicRoots

/-! ### 2. Bowtie Gram Matrices for $\mathrm{O}(2N)$ and $\mathrm{O}(2N+1)$ -/

section BowtieGram

/-- Off-diagonal entry rule for the $\mathrm{O}(2N)$ bowtie graph on ordered indices `a < c`. -/
def bowtieGramEvenEntry (N : ℕ) (bSq : ℂ) (a c : ℕ) : ℂ :=
  if (a = 0 ∧ c = 1) ∨ (a + 2 = 2 * N ∧ c + 1 = 2 * N) then 1 + 2 * bSq
  else if (N = 2 ∧ a ≤ 1 ∧ 2 ≤ c) ∨
      (3 ≤ N ∧ ((a ≤ 1 ∧ c = 2) ∨ (a + 3 = 2 * N ∧ 2 * N ≤ c + 2))) then -bSq
  else if 2 ≤ a ∧ a + 1 = c ∧ c + 2 < 2 * N then
    if a % 2 = 0 then 1 + bSq else -bSq
  else 0

theorem bowtieGramEvenEntry_def (N : ℕ) (bSq : ℂ) (a c : ℕ) :
    bowtieGramEvenEntry N bSq a c =
      if (a = 0 ∧ c = 1) ∨ (a + 2 = 2 * N ∧ c + 1 = 2 * N) then 1 + 2 * bSq
      else if (N = 2 ∧ a ≤ 1 ∧ 2 ≤ c) ∨
          (3 ≤ N ∧ ((a ≤ 1 ∧ c = 2) ∨ (a + 3 = 2 * N ∧ 2 * N ≤ c + 2))) then -bSq
      else if 2 ≤ a ∧ a + 1 = c ∧ c + 2 < 2 * N then
        if a % 2 = 0 then 1 + bSq else -bSq
      else 0 := (rfl)

/-- The fermionic bowtie Gram matrix $\Gamma_{ij} = (\boldsymbol{\alpha}_i, \boldsymbol{\alpha}_j)$
for the $\mathrm{O}(2N)$ model (`N ≥ 2`, size `2N × 2N`). For `N = 2` this is the $4 \times 4$
tetrahedron; for `N ≥ 3`, left leaves `(0, 1)` have pairing `1 + 2*bSq` and join spine node `2`
with `-bSq`, the spine `2 — 3 — ... — (2N-3)` alternates `1 + bSq` (even left endpoint) and
`-bSq` (odd left endpoint), and right leaves `(2N-2, 2N-1)` have pairing `1 + 2*bSq` and join
`2N-3` with `-bSq`. -/
def bowtieGramEven (N : ℕ) (bSq : ℂ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then -1 else bowtieGramEvenEntry N bSq (min i.val j.val) (max i.val j.val)

theorem bowtieGramEven_def (N : ℕ) (bSq : ℂ) :
    bowtieGramEven N bSq = Matrix.of fun i j ↦
      if i = j then -1 else bowtieGramEvenEntry N bSq (min i.val j.val) (max i.val j.val) := (rfl)

@[simp]
theorem bowtieGramEven_apply (N : ℕ) (bSq : ℂ) (i j : Fin (2 * N)) :
    bowtieGramEven N bSq i j =
      if i = j then -1 else bowtieGramEvenEntry N bSq (min i.val j.val) (max i.val j.val) := (rfl)

theorem bowtieGramEven_diag (N : ℕ) (bSq : ℂ) (i : Fin (2 * N)) :
    bowtieGramEven N bSq i i = -1 := by simp

theorem bowtieGramEven_isSymm (N : ℕ) (bSq : ℂ) : (bowtieGramEven N bSq).IsSymm := by
  ext i j; simp only [transpose_apply, bowtieGramEven_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, Nat.min_comm, Nat.max_comm]

/-- The dual $\mathrm{O}(2N)$ bowtie Gram matrix obtained by the Toda involution
$b^2 \mapsto -1 - b^2$. -/
def bowtieGramEvenDual (N : ℕ) (bSq : ℂ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  bowtieGramEven N (-1 - bSq)

theorem bowtieGramEvenDual_def (N : ℕ) (bSq : ℂ) :
    bowtieGramEvenDual N bSq = bowtieGramEven N (-1 - bSq) := (rfl)

@[simp]
theorem bowtieGramEvenDual_apply (N : ℕ) (bSq : ℂ) (i j : Fin (2 * N)) :
    bowtieGramEvenDual N bSq i j = bowtieGramEven N (-1 - bSq) i j := (rfl)

theorem bowtieGramEvenDual_involutive (N : ℕ) (bSq : ℂ) :
    bowtieGramEvenDual N (-1 - bSq) = bowtieGramEven N bSq := by
  rw [bowtieGramEvenDual_def, show -1 - (-1 - bSq) = bSq by ring]

/-- Off-diagonal entry rule for the $\mathrm{O}(2N+1)$ bowtie graph on ordered indices `a < c`. -/
def bowtieGramOddEntry (N : ℕ) (bSq : ℂ) (a c : ℕ) : ℂ :=
  if a = 0 ∧ c = 1 then 1 + 2 * bSq
  else if a + 1 = 2 * N ∧ c = 2 * N then -1 - 2 * bSq
  else if 2 ≤ N ∧ a ≤ 1 ∧ c = 2 then -bSq
  else if 2 ≤ N ∧ a + 2 = 2 * N ∧ 2 * N - 1 ≤ c then 1 + bSq
  else if 2 ≤ a ∧ a + 1 = c ∧ c + 1 < 2 * N then
    if a % 2 = 0 then 1 + bSq else -bSq
  else 0

theorem bowtieGramOddEntry_def (N : ℕ) (bSq : ℂ) (a c : ℕ) :
    bowtieGramOddEntry N bSq a c =
      if a = 0 ∧ c = 1 then 1 + 2 * bSq
      else if a + 1 = 2 * N ∧ c = 2 * N then -1 - 2 * bSq
      else if 2 ≤ N ∧ a ≤ 1 ∧ c = 2 then -bSq
      else if 2 ≤ N ∧ a + 2 = 2 * N ∧ 2 * N - 1 ≤ c then 1 + bSq
      else if 2 ≤ a ∧ a + 1 = c ∧ c + 1 < 2 * N then
        if a % 2 = 0 then 1 + bSq else -bSq
      else 0 := (rfl)

/-- The fermionic bowtie Gram matrix for the $\mathrm{O}(2N+1)$ model (`N ≥ 2`, size
`(2N+1) × (2N+1)`): left pair `(0, 1)` has `1 + 2*bSq` and connects to `2` with `-bSq`, spine
`2 — 3 — ... — (2N-2)` alternates `1 + bSq` and `-bSq`, and right pair `(2N-1, 2N)` has
`-1 - 2*bSq` and connects to `2N-2` with `1 + bSq`. -/
def bowtieGramOdd (N : ℕ) (bSq : ℂ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = j then -1 else bowtieGramOddEntry N bSq (min i.val j.val) (max i.val j.val)

theorem bowtieGramOdd_def (N : ℕ) (bSq : ℂ) :
    bowtieGramOdd N bSq = Matrix.of fun i j ↦
      if i = j then -1 else bowtieGramOddEntry N bSq (min i.val j.val) (max i.val j.val) := (rfl)

@[simp]
theorem bowtieGramOdd_apply (N : ℕ) (bSq : ℂ) (i j : Fin (2 * N + 1)) :
    bowtieGramOdd N bSq i j =
      if i = j then -1 else bowtieGramOddEntry N bSq (min i.val j.val) (max i.val j.val) := (rfl)

theorem bowtieGramOdd_diag (N : ℕ) (bSq : ℂ) (i : Fin (2 * N + 1)) :
    bowtieGramOdd N bSq i i = -1 := by simp

theorem bowtieGramOdd_isSymm (N : ℕ) (bSq : ℂ) : (bowtieGramOdd N bSq).IsSymm := by
  ext i j; simp only [transpose_apply, bowtieGramOdd_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, Nat.min_comm, Nat.max_comm]

theorem bowtieGramEven_two_eq (bSq : ℂ) :
    bowtieGramEven 2 bSq =
      !![-1, 1 + 2 * bSq, -bSq, -bSq; 1 + 2 * bSq, -1, -bSq, -bSq;
        -bSq, -bSq, -1, 1 + 2 * bSq; -bSq, -bSq, 1 + 2 * bSq, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bowtieGramEvenEntry]

theorem bowtieGramEvenDual_two_eq (bSq : ℂ) :
    bowtieGramEvenDual 2 bSq =
      !![-1, -1 - 2 * bSq, 1 + bSq, 1 + bSq; -1 - 2 * bSq, -1, 1 + bSq, 1 + bSq;
        1 + bSq, 1 + bSq, -1, -1 - 2 * bSq; 1 + bSq, 1 + bSq, -1 - 2 * bSq, -1] := by
  have h1 : 1 + 2 * (-1 - bSq) = -1 - 2 * bSq := by ring
  have h2 : -(-1 - bSq) = 1 + bSq := by ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [bowtieGramEvenEntry, h1, h2]

end BowtieGram

/-! ### 3. Toda Duality $b^2 \leftrightarrow -1 - b^2$: Self-Duality vs Non-Self-Duality -/

section TodaDuality

private lemma bowtieGramOddEntry_duality (N : ℕ) (bSq : ℂ) {a c : ℕ} (hac : a < c)
    (hc : c ≤ 2 * N) :
    bowtieGramOddEntry N (-1 - bSq) a c =
      bowtieGramOddEntry N bSq (2 * N - c) (2 * N - a) := by
  unfold bowtieGramOddEntry; split_ifs <;> first | omega | ring

/-- Under the Toda involution $b^2 \leftrightarrow -1 - b^2$, the $\mathrm{O}(2N+1)$ bowtie Gram
matrix is isomorphic to itself via the left-right reflection `Fin.revPerm` (`i ↦ 2N - i`). -/
theorem bowtieGramOdd_duality_perm (N : ℕ) (bSq : ℂ) :
    bowtieGramOdd N (-1 - bSq) =
      (bowtieGramOdd N bSq).submatrix Fin.revPerm Fin.revPerm := by
  ext i j; simp only [submatrix_apply, Fin.revPerm_apply, bowtieGramOdd_apply, Fin.rev_inj]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    have hi := i.isLt; have hj := j.isLt; have hne := Fin.val_ne_of_ne hij
    have hrev_i : i.rev.val = 2 * N - i.val := by simp [Fin.val_rev]
    have hrev_j : j.rev.val = 2 * N - j.val := by simp [Fin.val_rev]
    rw [show min i.rev.val j.rev.val = 2 * N - max i.val j.val by omega,
      show max i.rev.val j.rev.val = 2 * N - min i.val j.val by omega]
    exact bowtieGramOddEntry_duality N bSq (by omega) (by omega)

private theorem bowtieGramEven_entry_mem {N : ℕ} (bSq : ℂ) {i j : Fin (2 * N)} (hij : i ≠ j) :
    bowtieGramEven N bSq i j ∈ ({1 + 2 * bSq, 1 + bSq, -bSq, 0} : Set ℂ) := by
  simp only [bowtieGramEven_apply, hij, ↓reduceIte, bowtieGramEvenEntry,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> simp

private lemma bowtieGramEven_zero_one {N : ℕ} (hN : 2 ≤ N) (bSq : ℂ) :
    bowtieGramEven N bSq ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 + 2 * bSq := by
  have h01 : (⟨0, by omega⟩ : Fin (2 * N)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp [bowtieGramEven_apply, h01, bowtieGramEvenEntry]

/-- For `N ≥ 2` and `bSq ≠ -1/2`, the $\mathrm{O}(2N)$ bowtie Gram matrix is **not** self-dual
under $b^2 \leftrightarrow -1 - b^2$: there is no permutation $\sigma \in S_{2N}$ sending
`bowtieGramEven N (-1 - bSq)` to `bowtieGramEven N bSq`. (At the self-dual point $b^2 = -1/2$,
$-1 - b^2 = b^2$ so the identity permutation witnesses equality.) -/
theorem bowtieGramEven_not_selfDual {N : ℕ} (hN : 2 ≤ N) {bSq : ℂ} (hb : bSq ≠ -1 / 2) :
    ¬ ∃ σ : Equiv.Perm (Fin (2 * N)),
      bowtieGramEven N (-1 - bSq) = (bowtieGramEven N bSq).submatrix σ σ := by
  rintro ⟨σ, hσ⟩
  let i₀ : Fin (2 * N) := ⟨0, by omega⟩
  let i₁ : Fin (2 * N) := ⟨1, by omega⟩
  have h01_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h_rhs_eq : bowtieGramEven N bSq (σ i₀) (σ i₁) = -1 - 2 * bSq := by
    have h1 := congr_fun (congr_fun hσ i₀) i₁
    simp only [submatrix_apply] at h1
    rw [← h1, bowtieGramEven_zero_one hN (-1 - bSq)]; ring
  have h_symm_eq : bowtieGramEven N (-1 - bSq) (σ.symm i₀) (σ.symm i₁) = 1 + 2 * bSq := by
    have h1 := congr_fun (congr_fun hσ (σ.symm i₀)) (σ.symm i₁)
    simp only [submatrix_apply, Equiv.apply_symm_apply] at h1
    rw [h1, bowtieGramEven_zero_one hN bSq]
  have hmem := bowtieGramEven_entry_mem bSq (σ.injective.ne h01_ne)
  have hmem2 := bowtieGramEven_entry_mem (-1 - bSq) (σ.symm.injective.ne h01_ne)
  rw [h_rhs_eq] at hmem; rw [h_symm_eq] at hmem2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2 | h3 | h4
  · exact hb (by linear_combination -h1 / 4)
  · rw [show bSq = -2 / 3 by linear_combination -h2 / 3] at hmem2; norm_num at hmem2
  · rw [show bSq = -1 by linear_combination -h3] at hmem2; norm_num at hmem2
  · exact hb (by linear_combination -h4 / 2)

theorem bowtieGramEven_selfDual_iff {N : ℕ} (hN : 2 ≤ N) (bSq : ℂ) :
    (∃ σ : Equiv.Perm (Fin (2 * N)),
      bowtieGramEven N (-1 - bSq) = (bowtieGramEven N bSq).submatrix σ σ) ↔ bSq = -1 / 2 := by
  refine ⟨fun h ↦ by_contra fun hb ↦ bowtieGramEven_not_selfDual hN hb h, ?_⟩
  rintro rfl; refine ⟨Equiv.refl _, ?_⟩
  rw [show (-1 - (-1 / 2 : ℂ)) = -1 / 2 by ring]; ext i j; simp

end TodaDuality

/-! ### 4. Explicit Orthonormal-Basis Realizations for $\mathrm{O}(4)$ -/

section O4Realization

/-- The standard complex-bilinear inner product `(u, v) = ∑ i, u i * v i` on `Fin n → ℂ`
associated to an orthonormal basis $\{e_1, \dots, e_n\}$ with $(e_i, e_j) = \delta_{ij}$. -/
noncomputable def stdDotBilin (n : ℕ) : LinearMap.BilinForm ℂ (Fin n → ℂ) :=
  (1 : Matrix (Fin n) (Fin n) ℂ).toBilin'

theorem stdDotBilin_def (n : ℕ) : stdDotBilin n = (1 : Matrix (Fin n) (Fin n) ℂ).toBilin' := (rfl)

@[simp]
theorem stdDotBilin_apply (n : ℕ) (u v : Fin n → ℂ) :
    stdDotBilin n u v = ∑ i : Fin n, u i * v i := by
  simp [stdDotBilin, Matrix.toBilin'_apply, Matrix.one_apply]

theorem stdDotBilin_isSymm (n : ℕ) : (stdDotBilin n).IsSymm :=
  (stdDotBilin_def n).symm ▸ Matrix.isSymm_toBilin'_iff_isSymm.mpr Matrix.isSymm_one

/-- Explicit fermionic screening roots
$\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_4 \in \mathbb{C}^3$ for the $\mathrm{O}(4)$
Yang-Baxter regime in the orthonormal basis $\{E_1, e_1, e_2\}$ ($\beta^2 = 1 + b^2$). -/
def o4YBRoot (b β : ℂ) : Fin 4 → (Fin 3 → ℂ)
  | 0 => ![b, Complex.I * β, 0]
  | 1 => ![b, -(Complex.I * β), 0]
  | 2 => ![-b, 0, Complex.I * β]
  | 3 => ![-b, 0, -(Complex.I * β)]

theorem o4YBRoot_def (b β : ℂ) :
    o4YBRoot b β = fun
      | 0 => ![b, Complex.I * β, 0]
      | 1 => ![b, -(Complex.I * β), 0]
      | 2 => ![-b, 0, Complex.I * β]
      | 3 => ![-b, 0, -(Complex.I * β)] := (rfl)

@[simp] theorem o4YBRoot_apply_zero (b β : ℂ) : o4YBRoot b β 0 = ![b, Complex.I * β, 0] := (rfl)
@[simp] theorem o4YBRoot_apply_one (b β : ℂ) : o4YBRoot b β 1 = ![b, -(Complex.I * β), 0] := (rfl)
@[simp] theorem o4YBRoot_apply_two (b β : ℂ) : o4YBRoot b β 2 = ![-b, 0, Complex.I * β] := (rfl)
@[simp]
theorem o4YBRoot_apply_three (b β : ℂ) : o4YBRoot b β 3 = ![-b, 0, -(Complex.I * β)] := (rfl)

theorem o4YBRoot_gram_eq (b β : ℂ) (hβ : β ^ 2 = 1 + b ^ 2) :
    Matrix.of (fun i j : Fin 4 ↦ stdDotBilin 3 (o4YBRoot b β i) (o4YBRoot b β j)) =
      bowtieGramEven 2 (b ^ 2) := by
  ext i j; have hI : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, stdDotBilin_apply, Fin.sum_univ_three] <;>
    dsimp [o4YBRoot, bowtieGramEven, bowtieGramEvenEntry] <;>
    first | (solve | ring) | linear_combination β ^ 2 * hI - hβ |
      linear_combination -(β ^ 2) * hI + hβ

theorem o4YBRoot_isFermionicRoot (b β : ℂ) (hβ : β ^ 2 = 1 + b ^ 2) (i : Fin 4) :
    IsFermionicRoot (stdDotBilin 3) (o4YBRoot b β i) := by
  rw [isFermionicRoot_iff]
  simpa using congr_fun (congr_fun (o4YBRoot_gram_eq b β hβ) i) i

theorem o4YB_dressedExponent_zero_one {b β : ℂ} (hb : b ≠ 0) (hβ : β ^ 2 = 1 + b ^ 2) :
    dressedExponent (stdDotBilin 3) (o4YBRoot b β 0) (o4YBRoot b β 1) = ![b⁻¹, 0, 0] := by
  have hpair : stdDotBilin 3 (o4YBRoot b β 0) (o4YBRoot b β 1) = 1 + 2 * b ^ 2 := by
    simpa [bowtieGramEven_two_eq, bowtieGramEvenEntry] using
      congr_fun (congr_fun (o4YBRoot_gram_eq b β hβ) 0) 1
  rw [dressedExponent_eq_inv_sub_one_smul (stdDotBilin_isSymm 3)
    (o4YBRoot_isFermionicRoot b β hβ 0) (o4YBRoot_isFermionicRoot b β hβ 1), hpair]
  ext k; fin_cases k <;> dsimp [o4YBRoot] <;> field_simp [hb] <;> ring

theorem o4YB_dressedExponent_two_three {b β : ℂ} (hb : b ≠ 0) (hβ : β ^ 2 = 1 + b ^ 2) :
    dressedExponent (stdDotBilin 3) (o4YBRoot b β 2) (o4YBRoot b β 3) = ![-b⁻¹, 0, 0] := by
  have hpair : stdDotBilin 3 (o4YBRoot b β 2) (o4YBRoot b β 3) = 1 + 2 * b ^ 2 := by
    simpa [bowtieGramEven_two_eq, bowtieGramEvenEntry] using
      congr_fun (congr_fun (o4YBRoot_gram_eq b β hβ) 2) 3
  rw [dressedExponent_eq_inv_sub_one_smul (stdDotBilin_isSymm 3)
    (o4YBRoot_isFermionicRoot b β hβ 2) (o4YBRoot_isFermionicRoot b β hβ 3), hpair]
  ext k; fin_cases k <;> dsimp [o4YBRoot] <;> field_simp [hb] <;> ring

/-- Explicit fermionic screening roots
$\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_4 \in \mathbb{C}^3$ for the $\mathrm{O}(4)$
dual regime in the orthonormal basis $\{e_1, E_1, E_2\}$. -/
def o4DualRoot (b β : ℂ) : Fin 4 → (Fin 3 → ℂ)
  | 0 => ![Complex.I * β, b, 0]
  | 1 => ![Complex.I * β, -b, 0]
  | 2 => ![-(Complex.I * β), 0, -b]
  | 3 => ![-(Complex.I * β), 0, b]

theorem o4DualRoot_def (b β : ℂ) :
    o4DualRoot b β = fun
      | 0 => ![Complex.I * β, b, 0]
      | 1 => ![Complex.I * β, -b, 0]
      | 2 => ![-(Complex.I * β), 0, -b]
      | 3 => ![-(Complex.I * β), 0, b] := (rfl)

@[simp]
theorem o4DualRoot_apply_zero (b β : ℂ) : o4DualRoot b β 0 = ![Complex.I * β, b, 0] := (rfl)
@[simp]
theorem o4DualRoot_apply_one (b β : ℂ) : o4DualRoot b β 1 = ![Complex.I * β, -b, 0] := (rfl)
@[simp]
theorem o4DualRoot_apply_two (b β : ℂ) : o4DualRoot b β 2 = ![-(Complex.I * β), 0, -b] := (rfl)
@[simp]
theorem o4DualRoot_apply_three (b β : ℂ) : o4DualRoot b β 3 = ![-(Complex.I * β), 0, b] := (rfl)

theorem o4DualRoot_gram_eq (b β : ℂ) (hβ : β ^ 2 = 1 + b ^ 2) :
    Matrix.of (fun i j : Fin 4 ↦ stdDotBilin 3 (o4DualRoot b β i) (o4DualRoot b β j)) =
      bowtieGramEvenDual 2 (b ^ 2) := by
  ext i j; have hI : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, stdDotBilin_apply, Fin.sum_univ_three] <;>
    dsimp [o4DualRoot, bowtieGramEvenDual, bowtieGramEven, bowtieGramEvenEntry] <;>
    first | (solve | ring) | linear_combination β ^ 2 * hI - hβ |
      linear_combination -(β ^ 2) * hI + hβ

theorem o4DualRoot_isFermionicRoot (b β : ℂ) (hβ : β ^ 2 = 1 + b ^ 2) (i : Fin 4) :
    IsFermionicRoot (stdDotBilin 3) (o4DualRoot b β i) := by
  rw [isFermionicRoot_iff]
  simpa using congr_fun (congr_fun (o4DualRoot_gram_eq b β hβ) i) i

theorem o4Dual_dressedExponent_zero_two {b β : ℂ} (hb : b ≠ 0) (hβ : β ^ 2 = 1 + b ^ 2) :
    dressedExponent (stdDotBilin 3) (o4DualRoot b β 0) (o4DualRoot b β 2) = ![0, b⁻¹, -b⁻¹] := by
  have hpair : stdDotBilin 3 (o4DualRoot b β 0) (o4DualRoot b β 2) = 1 + b ^ 2 := by
    have h := congr_fun (congr_fun (o4DualRoot_gram_eq b β hβ) 0) 2
    rw [bowtieGramEvenDual_two_eq] at h; exact h
  rw [dressedExponent_eq_inv_sub_one_smul (stdDotBilin_isSymm 3)
    (o4DualRoot_isFermionicRoot b β hβ 0) (o4DualRoot_isFermionicRoot b β hβ 2), hpair]
  ext k; fin_cases k <;> dsimp [o4DualRoot] <;> field_simp [hb] <;> ring

theorem o4Dual_dressedExponent_zero_three {b β : ℂ} (hb : b ≠ 0) (hβ : β ^ 2 = 1 + b ^ 2) :
    dressedExponent (stdDotBilin 3) (o4DualRoot b β 0) (o4DualRoot b β 3) = ![0, b⁻¹, b⁻¹] := by
  have hpair : stdDotBilin 3 (o4DualRoot b β 0) (o4DualRoot b β 3) = 1 + b ^ 2 := by
    have h := congr_fun (congr_fun (o4DualRoot_gram_eq b β hβ) 0) 3
    rw [bowtieGramEvenDual_two_eq] at h; exact h
  rw [dressedExponent_eq_inv_sub_one_smul (stdDotBilin_isSymm 3)
    (o4DualRoot_isFermionicRoot b β hβ 0) (o4DualRoot_isFermionicRoot b β hβ 3), hpair]
  ext k; fin_cases k <;> dsimp [o4DualRoot] <;> field_simp [hb] <;> ring

theorem o4Dual_dressedExponent_one_two {b β : ℂ} (hb : b ≠ 0) (hβ : β ^ 2 = 1 + b ^ 2) :
    dressedExponent (stdDotBilin 3) (o4DualRoot b β 1) (o4DualRoot b β 2) = ![0, -b⁻¹, -b⁻¹] := by
  have hpair : stdDotBilin 3 (o4DualRoot b β 1) (o4DualRoot b β 2) = 1 + b ^ 2 := by
    have h := congr_fun (congr_fun (o4DualRoot_gram_eq b β hβ) 1) 2
    rw [bowtieGramEvenDual_two_eq] at h; exact h
  rw [dressedExponent_eq_inv_sub_one_smul (stdDotBilin_isSymm 3)
    (o4DualRoot_isFermionicRoot b β hβ 1) (o4DualRoot_isFermionicRoot b β hβ 2), hpair]
  ext k; fin_cases k <;> dsimp [o4DualRoot] <;> field_simp [hb] <;> ring

theorem o4Dual_dressedExponent_one_three {b β : ℂ} (hb : b ≠ 0) (hβ : β ^ 2 = 1 + b ^ 2) :
    dressedExponent (stdDotBilin 3) (o4DualRoot b β 1) (o4DualRoot b β 3) = ![0, -b⁻¹, b⁻¹] := by
  have hpair : stdDotBilin 3 (o4DualRoot b β 1) (o4DualRoot b β 3) = 1 + b ^ 2 := by
    have h := congr_fun (congr_fun (o4DualRoot_gram_eq b β hβ) 1) 3
    rw [bowtieGramEvenDual_two_eq] at h; exact h
  rw [dressedExponent_eq_inv_sub_one_smul (stdDotBilin_isSymm 3)
    (o4DualRoot_isFermionicRoot b β hβ 1) (o4DualRoot_isFermionicRoot b β hβ 3), hpair]
  ext k; fin_cases k <;> dsimp [o4DualRoot] <;> field_simp [hb] <;> ring

end O4Realization

/-! ### 5. Affine Cartan Matrices $\hat{D}_N^{(2)}$, $\hat{D}_N^{(1)}$, and $\hat{B}_N$ -/

section AffineCartan

/-- Generalized Cartan matrix
$C_{pq} = 2(\boldsymbol{\beta}_p, \boldsymbol{\beta}_q) /
(\boldsymbol{\beta}_q, \boldsymbol{\beta}_q)$
of a family of bosonic exponent vectors `βs : Fin r → V`. -/
noncomputable def dressedCartanMatrix {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun p q ↦ 2 * B (βs p) (βs q) / B (βs q) (βs q)

theorem dressedCartanMatrix_def {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V) :
    dressedCartanMatrix B βs = Matrix.of fun p q ↦ 2 * B (βs p) (βs q) / B (βs q) (βs q) := (rfl)

@[simp]
theorem dressedCartanMatrix_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V) (p q : Fin r) :
    dressedCartanMatrix B βs p q = 2 * B (βs p) (βs q) / B (βs q) (βs q) := (rfl)

/-- Normalized Gram matrix $\frac{b^2}{2}(\boldsymbol{\beta}_p, \boldsymbol{\beta}_q)$. -/
noncomputable def normalizedDressedGram {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (bSq : ℂ) (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun p q ↦ (bSq / 2) * B (βs p) (βs q)

theorem normalizedDressedGram_def {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (bSq : ℂ) (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V) :
    normalizedDressedGram bSq B βs = Matrix.of fun p q ↦ (bSq / 2) * B (βs p) (βs q) := (rfl)

@[simp]
theorem normalizedDressedGram_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (bSq : ℂ) (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V) (p q : Fin r) :
    normalizedDressedGram bSq B βs p q = (bSq / 2) * B (βs p) (βs q) := (rfl)

theorem two_smul_normalizedDressedGram_eq_cartan_mul_diagonal {V : Type*} [AddCommGroup V]
    [Module ℂ V] {r : ℕ} (bSq : ℂ) (B : LinearMap.BilinForm ℂ V) (βs : Fin r → V)
    (hdiag : ∀ q : Fin r, B (βs q) (βs q) ≠ 0) :
    (2 : ℂ) • normalizedDressedGram bSq B βs =
      dressedCartanMatrix B βs *
        Matrix.diagonal (fun q : Fin r ↦ (bSq / 2) * B (βs q) (βs q)) := by
  ext p q; have hq := hdiag q
  simp only [Matrix.smul_apply, smul_eq_mul, normalizedDressedGram_apply, dressedCartanMatrix_apply,
    mul_diagonal]; field_simp [hq]

/-- Twisted affine Cartan matrix of type $\hat{D}_{M+1}^{(2)}$ (`M + 1` nodes, with short outer
roots at `0` and `M` and long interior roots at `1, ..., M - 1`). For `M = N - 1`, this is
$\hat{D}_N^{(2)}$ on `N` nodes (top-left of Figure `dynkin1.eps`). -/
def affineCartanDTwisted (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if M = 1 then -2
    else if (i.val = 1 ∧ j.val = 0) ∨ (i.val + 1 = M ∧ j.val = M) then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

theorem affineCartanDTwisted_def (M : ℕ) :
    affineCartanDTwisted M = Matrix.of fun i j ↦
      if i = j then 2 else if M = 1 then -2
      else if (i.val = 1 ∧ j.val = 0) ∨ (i.val + 1 = M ∧ j.val = M) then -2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := (rfl)

@[simp]
theorem affineCartanDTwisted_apply (M : ℕ) (i j : Fin (M + 1)) :
    affineCartanDTwisted M i j =
      if i = j then 2 else if M = 1 then -2
      else if (i.val = 1 ∧ j.val = 0) ∨ (i.val + 1 = M ∧ j.val = M) then -2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := (rfl)

theorem affineCartanDTwisted_one_eq_A_one :
    affineCartanDTwisted 1 = (TauCeti.AffineDynkinType.A 1).cartanMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem submatrix_affineCartanDTwisted_succ {M : ℕ} (hM : 1 ≤ M) :
    (affineCartanDTwisted M).submatrix Fin.succ Fin.succ = CartanMatrix.B M := by
  rcases M with _ | m
  · omega
  · ext i j
    simp only [submatrix_apply, affineCartanDTwisted_apply, CartanMatrix.B, Matrix.of_apply,
      Fin.succ_inj, Fin.val_succ, Nat.succ_sub_one]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hi : i.val < m + 1 := i.isLt
      have hj : j.val < m + 1 := j.isLt
      simp only [hij, ↓reduceIte]
      by_cases hm : m = 0
      · omega
      · have hm1 : ¬ m + 1 = 1 := by omega
        simp only [hm1, ↓reduceIte]
        split_ifs at * <;> simp only [and_false, false_or] at * <;> omega

/-- Untwisted affine Cartan matrix of type $\hat{B}_N = B_N^{(1)}$ (`N + 1` nodes, with short root
at `0` and long roots at `1, ..., N` forming a `D`-fork at `N - 2, N - 1, N`; bottom of Figure
`dynkin1.eps`). -/
def affineCartanB (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if N = 2 then
      if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 0) then -2
      else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) then -1
      else 0
    else if i.val = 1 ∧ j.val = 0 then -2
    else if (i.val = 0 ∧ j.val = 1) ∨
        (1 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val + 1 ≤ N) ∨
        (1 ≤ j.val ∧ j.val + 1 = i.val ∧ i.val + 1 ≤ N) ∨
        (i.val + 2 = N ∧ j.val = N) ∨ (i.val = N ∧ j.val + 2 = N) then -1
    else 0

theorem affineCartanB_def (N : ℕ) :
    affineCartanB N = Matrix.of fun i j ↦
      if i = j then 2
      else if N = 2 then
        if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 0) then -2
        else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) then -1
        else 0
      else if i.val = 1 ∧ j.val = 0 then -2
      else if (i.val = 0 ∧ j.val = 1) ∨
          (1 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val + 1 ≤ N) ∨
          (1 ≤ j.val ∧ j.val + 1 = i.val ∧ i.val + 1 ≤ N) ∨
          (i.val + 2 = N ∧ j.val = N) ∨ (i.val = N ∧ j.val + 2 = N) then -1
      else 0 :=
  (rfl)

@[simp]
theorem affineCartanB_apply (N : ℕ) (i j : Fin (N + 1)) :
    affineCartanB N i j =
      if i = j then 2
      else if N = 2 then
        if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 0) then -2
        else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) then -1
        else 0
      else if i.val = 1 ∧ j.val = 0 then -2
      else if (i.val = 0 ∧ j.val = 1) ∨
          (1 ≤ i.val ∧ i.val + 1 = j.val ∧ j.val + 1 ≤ N) ∨
          (1 ≤ j.val ∧ j.val + 1 = i.val ∧ i.val + 1 ≤ N) ∨
          (i.val + 2 = N ∧ j.val = N) ∨ (i.val = N ∧ j.val + 2 = N) then -1
      else 0 :=
  (rfl)

theorem submatrix_affineCartanB_rev {N : ℕ} (hN : 2 ≤ N) :
    (affineCartanB N).submatrix (Fin.castSucc ∘ Fin.rev) (Fin.castSucc ∘ Fin.rev) =
      CartanMatrix.B N := by
  ext i j
  simp only [submatrix_apply, Function.comp_apply, affineCartanB_apply, CartanMatrix.B,
    Matrix.of_apply, Fin.castSucc_inj, Fin.rev_inj, Fin.val_castSucc, Fin.val_rev]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hi : i.val < N := i.isLt
    have hj : j.val < N := j.isLt
    simp only [hij, ↓reduceIte]
    by_cases hN2 : N = 2
    · subst hN2; fin_cases i <;> fin_cases j <;> decide
    · simp only [hN2, ↓reduceIte]
      split_ifs <;> omega

/-- Deleting node `N - 1` from `(TauCeti.AffineDynkinType.D N).cartanMatrix` (`N ≥ 4`) recovers
the finite `D_N` Cartan matrix, matching `RootPairing.Base.submatrix_affineCartanMatrix_some`. -/
theorem submatrix_affineDynkinD_succAbove {N : ℕ} (hN : 4 ≤ N) :
    let f : Fin N → Fin (TauCeti.AffineDynkinType.D N).nodes :=
      fun i ↦ ((⟨N - 1, by omega⟩ : Fin (N + 1)).succAbove i : Fin (N + 1))
    (TauCeti.AffineDynkinType.D N).cartanMatrix.submatrix f f = CartanMatrix.D N := by
  intro f; ext i j
  simp only [Matrix.submatrix_apply,
    TauCeti.AffineDynkinType.cartanMatrix_apply (TauCeti.AffineDynkinType.isGraphical_D N),
    CartanMatrix.D, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
  · have hne := Fin.val_ne_of_ne hij; have hi := i.isLt; have hj := j.isLt
    have hN2 : ¬ N ≤ 2 := by omega
    have hinj : f i ≠ f j := fun h ↦
      hij (Fin.succAbove_right_injective (Fin.ext (congr_arg Fin.val h)))
    have hadj : (TauCeti.AffineDynkinType.D N).graph.Adj (f i) (f j) ↔
        (f i).val + 1 = (f j).val ∧ (f j).val ≤ N - 2 ∨
          (f j).val + 1 = (f i).val ∧ (f i).val ≤ N - 2 ∨
          (f i).val = 1 ∧ (f j).val = N - 1 ∨ (f j).val = 1 ∧ (f i).val = N - 1 ∨
          (f i).val = N - 3 ∧ (f j).val = N ∨ (f j).val = N - 3 ∧ (f i).val = N :=
      TauCeti.AffineDynkinType.graph_D_adj hN
    simp only [hij, hinj, hN2, hadj, ↓reduceIte]
    have hs (k : Fin N) : (f k).val = if k.val < N - 1 then k.val else N := by
      have hk := k.isLt; dsimp only [f, Fin.succAbove]
      split_ifs with hlt <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢ <;>
        omega
    rw [hs i, hs j]; split_ifs <;> omega

private lemma dressedExponent_single_inner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsSymm)
    (hdiag : ∀ k : Fin n, M k k = -1) (a b c d : Fin n) :
    M.toBilin'
        (dressedExponent M.toBilin' (Pi.single a 1) (Pi.single b 1))
        (dressedExponent M.toBilin' (Pi.single c 1) (Pi.single d 1)) =
      (M a c + M a d + M b c + M b d) / ((M a b - 1) * (M c d - 1)) := by
  have hsym : M.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hM
  have hf (k : Fin n) : IsFermionicRoot M.toBilin' (Pi.single k 1) := by
    simp [isFermionicRoot_iff, Matrix.toBilin'_single, hdiag k]
  rw [dressedExponent_inner hsym (hf a) (hf b) (hf c) (hf d)]
  simp [Matrix.toBilin'_single]

/-- The `M + 1` regime-$\mathbb{I}$ dressed exponents
$\boldsymbol{\beta}_{12}, \boldsymbol{\beta}_{34}, \dots, \boldsymbol{\beta}_{2M+1,2M+2}$
for $\mathrm{O}(2(M+1))$ (`M ≥ 1`). -/
noncomputable def evenRegimeIExp (M : ℕ) (bSq : ℂ) (p : Fin (M + 1)) :
    Fin (2 * (M + 1)) → ℂ :=
  dressedExponent (bowtieGramEven (M + 1) bSq).toBilin'
    (Pi.single ⟨2 * p.val, by omega⟩ 1) (Pi.single ⟨2 * p.val + 1, by omega⟩ 1)

theorem evenRegimeIExp_def (M : ℕ) (bSq : ℂ) (p : Fin (M + 1)) :
    evenRegimeIExp M bSq p =
      dressedExponent (bowtieGramEven (M + 1) bSq).toBilin'
        (Pi.single ⟨2 * p.val, by omega⟩ 1) (Pi.single ⟨2 * p.val + 1, by omega⟩ 1) := (rfl)

private lemma bowtieGramEvenEntry_pair (M r : ℕ) (hM : 1 ≤ M) (hr : r ≤ M) (bSq : ℂ) :
    bowtieGramEvenEntry (M + 1) bSq (2 * r) (2 * r + 1) =
      if r = 0 ∨ r = M then 1 + 2 * bSq else 1 + bSq := by
  unfold bowtieGramEvenEntry; split_ifs <;> first | omega | rfl

private lemma bowtieGramEvenEntry_adj_step {M p : ℕ} (hM : 1 ≤ M) (hp : p + 1 ≤ M)
    {bSq : ℂ} (hb : bSq ≠ 0) :
    bowtieGramEvenEntry (M + 1) bSq (2 * p) (2 * p + 2) +
      bowtieGramEvenEntry (M + 1) bSq (2 * p) (2 * p + 3) +
      bowtieGramEvenEntry (M + 1) bSq (2 * p + 1) (2 * p + 2) +
      bowtieGramEvenEntry (M + 1) bSq (2 * p + 1) (2 * p + 3) =
    -(if p = 0 ∨ p = M then 2 * bSq else bSq) *
      (if p + 1 = 0 ∨ p + 1 = M then 2 * bSq else bSq) / bSq := by
  have hmod2 : (2 * p) % 2 = 0 := Nat.mul_mod_right 2 p
  have hmod3 : (2 * p + 1) % 2 = 1 := by omega
  have e1 : bowtieGramEvenEntry (M + 1) bSq (2 * p) (2 * p + 2) = if p = 0 then -bSq else 0 := by
    unfold bowtieGramEvenEntry; split_ifs <;> first | omega | rfl
  have e2 : bowtieGramEvenEntry (M + 1) bSq (2 * p) (2 * p + 3) =
      if p = 0 ∧ M = 1 then -bSq else 0 := by
    unfold bowtieGramEvenEntry; split_ifs <;> first | omega | rfl
  have e3 : bowtieGramEvenEntry (M + 1) bSq (2 * p + 1) (2 * p + 2) = -bSq := by
    unfold bowtieGramEvenEntry; split_ifs <;> first | omega | rfl
  have e4 : bowtieGramEvenEntry (M + 1) bSq (2 * p + 1) (2 * p + 3) =
      if p + 1 = M then -bSq else 0 := by
    unfold bowtieGramEvenEntry; split_ifs <;> first | omega | rfl
  rw [e1, e2, e3, e4]
  split_ifs <;> simp only [false_or] at * <;> first | omega | (field_simp [hb]; ring)

private lemma bowtieGramEvenEntry_nonadj_zero {M a c : ℕ} (hac : a + 2 ≤ c)
    (hc : c < 2 * (M + 1)) (hnot0 : ¬ (a ≤ 1 ∧ c ≤ 3 ∧ M = 1)) (hnotL : ¬ (a ≤ 1 ∧ c = 2))
    (hnotR : ¬ (a + 3 = 2 * (M + 1) ∧ 2 * (M + 1) ≤ c + 2)) (bSq : ℂ) :
    bowtieGramEvenEntry (M + 1) bSq a c = 0 := by
  unfold bowtieGramEvenEntry; split_ifs <;> first | omega | rfl

private lemma bowtieGramEvenEntry_cross_lt {M p q : ℕ} (hM : 1 ≤ M) (hq : q ≤ M) (hlt : p < q)
    {bSq : ℂ} (hb : bSq ≠ 0) :
    bowtieGramEvenEntry (M + 1) bSq (2 * p) (2 * q) +
      bowtieGramEvenEntry (M + 1) bSq (2 * p) (2 * q + 1) +
      bowtieGramEvenEntry (M + 1) bSq (2 * p + 1) (2 * q) +
      bowtieGramEvenEntry (M + 1) bSq (2 * p + 1) (2 * q + 1) =
    if p + 1 = q then
      -(if p = 0 ∨ p = M then 2 * bSq else bSq) *
        (if q = 0 ∨ q = M then 2 * bSq else bSq) / bSq
    else 0 := by
  by_cases hadj : p + 1 = q
  · subst hadj; simp only [↓reduceIte]; exact bowtieGramEvenEntry_adj_step hM hq hb
  · simp only [hadj, ↓reduceIte]
    repeat rw [bowtieGramEvenEntry_nonadj_zero (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    ring

/-- In regime $\mathbb{I}$ of $\mathrm{O}(2N)$ (`N = M + 1 ≥ 2`, `bSq ≠ 0`), the generalized
Cartan matrix of the dressed exponents
$\boldsymbol{\beta}_{12}, \dots, \boldsymbol{\beta}_{2N-1,2N}$
is the twisted affine Cartan matrix $\hat{D}_N^{(2)}$ (`affineCartanDTwisted M`). -/
theorem evenRegimeI_cartan_eq_affineCartanDTwisted {M : ℕ} (hM : 1 ≤ M)
    {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramEven (M + 1) bSq).toBilin' (evenRegimeIExp M bSq) =
      (affineCartanDTwisted M).map (Int.castRingHom ℂ) := by
  ext p q
  have hp : p.val ≤ M := Nat.lt_succ_iff.mp p.isLt
  have hq : q.val ≤ M := Nat.lt_succ_iff.mp q.isLt
  have hsym := bowtieGramEven_isSymm (M + 1) bSq
  have hdiag := bowtieGramEven_diag (M + 1) bSq
  let e0 (r : Fin (M + 1)) : Fin (2 * (M + 1)) := ⟨2 * r.val, by omega⟩
  let e1 (r : Fin (M + 1)) : Fin (2 * (M + 1)) := ⟨2 * r.val + 1, by omega⟩
  have hpair_eq (r : Fin (M + 1)) :
      bowtieGramEven (M + 1) bSq (e0 r) (e1 r) =
        if r.val = 0 ∨ r.val = M then 1 + 2 * bSq else 1 + bSq := by
    have hr : r.val ≤ M := Nat.lt_succ_iff.mp r.isLt
    have hne : e0 r ≠ e1 r := fun h ↦
      Nat.ne_of_lt (Nat.lt_succ_self (2 * r.val)) (congr_arg Fin.val h)
    simp only [bowtieGramEven_apply, hne, ↓reduceIte, e0, e1,
      Nat.min_eq_left (Nat.le_succ (2 * r.val)), Nat.max_eq_right (Nat.le_succ (2 * r.val))]
    exact bowtieGramEvenEntry_pair M r.val hM hr bSq
  have hnorm (r : Fin (M + 1)) :
      (bowtieGramEven (M + 1) bSq).toBilin' (evenRegimeIExp M bSq r) (evenRegimeIExp M bSq r) =
        if r.val = 0 ∨ r.val = M then 1 / bSq else 2 / bSq := by
    dsimp only [evenRegimeIExp]
    rw [dressedExponent_single_inner _ hsym hdiag]
    have hrev : bowtieGramEven (M + 1) bSq (e1 r) (e0 r) =
        bowtieGramEven (M + 1) bSq (e0 r) (e1 r) :=
      congr_fun (congr_fun hsym (e0 r)) (e1 r)
    rw [hrev, hpair_eq, hdiag, hdiag]; split_ifs <;> field_simp [hb] <;> ring
  simp only [dressedCartanMatrix_apply, Matrix.map_apply, eq_intCast, affineCartanDTwisted_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, Int.cast_ofNat]; rw [hnorm]; split_ifs <;> field_simp [hb]
  · have hne_pq : p.val ≠ q.val := Fin.val_ne_of_ne hpq
    simp only [hpq, ↓reduceIte]
    have hinner :
        (bowtieGramEven (M + 1) bSq).toBilin' (evenRegimeIExp M bSq p) (evenRegimeIExp M bSq q) =
          if p.val + 1 = q.val ∨ q.val + 1 = p.val then -1 / bSq else 0 := by
      dsimp only [evenRegimeIExp]
      rw [dressedExponent_single_inner _ hsym hdiag, hpair_eq p, hpair_eq q]
      have h1 : e0 p ≠ e0 q := fun h ↦
        hne_pq (by have := congr_arg Fin.val h; dsimp [e0] at this; omega)
      have h2 : e0 p ≠ e1 q := fun h ↦
        hne_pq (by have := congr_arg Fin.val h; dsimp [e0, e1] at this; omega)
      have h3 : e1 p ≠ e0 q := fun h ↦
        hne_pq (by have := congr_arg Fin.val h; dsimp [e0, e1] at this; omega)
      have h4 : e1 p ≠ e1 q := fun h ↦
        hne_pq (by have := congr_arg Fin.val h; dsimp [e1] at this; omega)
      simp only [bowtieGramEven_apply, h1, h2, h3, h4, ↓reduceIte, e0, e1]
      rcases Nat.lt_or_gt_of_ne hne_pq with hlt | hgt
      · simp only [Nat.min_eq_left (by omega : 2 * p.val ≤ 2 * q.val),
          Nat.max_eq_right (by omega : 2 * p.val ≤ 2 * q.val),
          Nat.min_eq_left (by omega : 2 * p.val ≤ 2 * q.val + 1),
          Nat.max_eq_right (by omega : 2 * p.val ≤ 2 * q.val + 1),
          Nat.min_eq_left (by omega : 2 * p.val + 1 ≤ 2 * q.val),
          Nat.max_eq_right (by omega : 2 * p.val + 1 ≤ 2 * q.val),
          Nat.min_eq_left (by omega : 2 * p.val + 1 ≤ 2 * q.val + 1),
          Nat.max_eq_right (by omega : 2 * p.val + 1 ≤ 2 * q.val + 1),
          bowtieGramEvenEntry_cross_lt hM hq hlt hb, show ¬(q.val + 1 = p.val) by omega, or_false]
        split_ifs <;> field_simp [hb] <;> ring
      · simp only [Nat.min_eq_right (by omega : 2 * q.val ≤ 2 * p.val),
          Nat.max_eq_left (by omega : 2 * q.val ≤ 2 * p.val),
          Nat.min_eq_right (by omega : 2 * q.val + 1 ≤ 2 * p.val),
          Nat.max_eq_left (by omega : 2 * q.val + 1 ≤ 2 * p.val),
          Nat.min_eq_right (by omega : 2 * q.val ≤ 2 * p.val + 1),
          Nat.max_eq_left (by omega : 2 * q.val ≤ 2 * p.val + 1),
          Nat.min_eq_right (by omega : 2 * q.val + 1 ≤ 2 * p.val + 1),
          Nat.max_eq_left (by omega : 2 * q.val + 1 ≤ 2 * p.val + 1),
          show ¬(p.val + 1 = q.val) by omega, false_or]
        have hcomm : ∀ x y z w : ℂ, x + y + z + w = x + z + y + w := by intros; ring
        rw [hcomm, bowtieGramEvenEntry_cross_lt hM hp hgt hb]
        split_ifs <;> field_simp [hb] <;> ring
    rw [hinner, hnorm]
    by_cases hadj : p.val + 1 = q.val ∨ q.val + 1 = p.val
    · simp only [hadj, ↓reduceIte]
      by_cases hM1 : M = 1
      · subst hM1; simp only [show q.val = 0 ∨ q.val = 1 by omega, ↓reduceIte]; push_cast
        field_simp [hb]
      · simp only [hM1, ↓reduceIte]
        by_cases hq_end : q.val = 0 ∨ q.val = M
        · simp only [hq_end, show (p.val = 1 ∧ q.val = 0) ∨ (p.val + 1 = M ∧ q.val = M) by omega,
            ↓reduceIte]; push_cast; field_simp [hb]
        · simp only [hq_end, show ¬((p.val = 1 ∧ q.val = 0) ∨ (p.val + 1 = M ∧ q.val = M)) by omega,
            ↓reduceIte]; push_cast; field_simp [hb]
    · simp only [hadj, show M ≠ 1 by omega, ↓reduceIte]; split_ifs <;> first | omega | simp

/-- Specialization to $\mathrm{O}(4)$ (`M = 1`): the Cartan matrix of
$\boldsymbol{\beta}_{12}, \boldsymbol{\beta}_{34}$ is
$\hat{D}_2^{(2)} \cong \hat{A}_1^{(1)}$ (`!![2, -2; -2, 2]`). -/
theorem o4RegimeI_cartan_eq_affineDynkinA1 {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramEven 2 bSq).toBilin' (evenRegimeIExp 1 bSq) =
      (TauCeti.AffineDynkinType.A 1).cartanMatrix.map (Int.castRingHom ℂ) := by
  rw [evenRegimeI_cartan_eq_affineCartanDTwisted (by omega) hb,
    affineCartanDTwisted_one_eq_A_one]
  rfl

/-- Specialization to $\mathrm{O}(6)$ (`M = 2`): the Cartan matrix of
$\boldsymbol{\beta}_{12}, \boldsymbol{\beta}_{34}, \boldsymbol{\beta}_{56}$ is
$\hat{D}_3^{(2)}$ (`!![2, -1, 0; -2, 2, -2; 0, -1, 2]`). -/
theorem o6RegimeI_cartan_eq_affineCartanDTwisted2 {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramEven 3 bSq).toBilin' (evenRegimeIExp 2 bSq) =
      (affineCartanDTwisted 2).map (Int.castRingHom ℂ) :=
  evenRegimeI_cartan_eq_affineCartanDTwisted (by omega) hb

/-- The `N + 1` dual-regime ($\mathbb{II}$) fermionic index pairs for $\mathrm{O}(2N)$ (`N ≥ 3`):
left fork `(0, 2)` and `(1, 2)` at nodes `0` and `N - 1`, spine pairs `(2k+1, 2k+2)` at `k`,
and right fork `(2N-3, 2N-2)` and `(2N-3, 2N-1)` at `N - 2` and `N`. -/
def evenDualPair (N : ℕ) (hN : 3 ≤ N) (k : Fin (N + 1)) : Fin (2 * N) × Fin (2 * N) :=
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
  (⟨if k.val = 0 then 0
    else if k.val = N - 1 then 1
    else if k.val = N then 2 * N - 3
    else 2 * k.val + 1, by split_ifs <;> omega⟩,
   ⟨if k.val = 0 then 2
    else if k.val = N - 1 then 2
    else if k.val = N then 2 * N - 1
    else 2 * k.val + 2, by split_ifs <;> omega⟩)

/-- The `N + 1` dual-regime ($\mathbb{II}$) dressed exponents for $\mathrm{O}(2N)$ (`N ≥ 3`). -/
noncomputable def evenDualExp (N : ℕ) (hN : 3 ≤ N) (bSq : ℂ) (k : Fin (N + 1)) :
    Fin (2 * N) → ℂ :=
  dressedExponent (bowtieGramEvenDual N bSq).toBilin'
    (Pi.single (evenDualPair N hN k).1 1) (Pi.single (evenDualPair N hN k).2 1)

theorem evenDualExp_def (N : ℕ) (hN : 3 ≤ N) (bSq : ℂ) (k : Fin (N + 1)) :
    evenDualExp N hN bSq k =
      dressedExponent (bowtieGramEvenDual N bSq).toBilin'
        (Pi.single (evenDualPair N hN k).1 1) (Pi.single (evenDualPair N hN k).2 1) :=
  (rfl)

/-- In the dual regime $\mathbb{II}$ of $\mathrm{O}(6)$ (`N = 3`), the four dressed exponents
$\boldsymbol{\beta}_{13}, \boldsymbol{\beta}_{45}, \boldsymbol{\beta}_{23}, \boldsymbol{\beta}_{46}$
have rescaled Gram matrix $b^2(\boldsymbol{\beta}_p, \boldsymbol{\beta}_q)$ equal to
the untwisted affine $\hat{D}_3^{(1)} = \hat{A}_3^{(1)}$ Cartan matrix! -/
theorem o6Dual_normalizedGram_eq_affineDynkinA3 {bSq : ℂ} (hb : bSq ≠ 0) :
    (2 : ℂ) • normalizedDressedGram bSq
        (bowtieGramEvenDual 3 bSq).toBilin' (evenDualExp 3 (by omega) bSq) =
      (TauCeti.AffineDynkinType.A 3).cartanMatrix.map (Int.castRingHom ℂ) := by
  ext p q
  let p' : Fin (TauCeti.AffineDynkinType.A 3).nodes := p
  let q' : Fin (TauCeti.AffineDynkinType.A 3).nodes := q
  change (2 : ℂ) * ((bSq / 2) * (bowtieGramEvenDual 3 bSq).toBilin'
      (evenDualExp 3 (by omega) bSq p) (evenDualExp 3 (by omega) bSq q)) =
    ((TauCeti.AffineDynkinType.A 3).cartanMatrix p' q' : ℂ)
  simp only [TauCeti.AffineDynkinType.cartanMatrix_apply
      ((TauCeti.AffineDynkinType.isGraphical_A).mpr (by omega)) p' q',
    TauCeti.AffineDynkinType.graph_A_adj (by omega : 1 ≤ 3)]
  have hpq_eq : p' = q' ↔ p.val = q.val := Fin.ext_iff
  have hp_val : p'.val = p.val := rfl
  have hq_val : q'.val = q.val := rfl
  simp only [hpq_eq, hp_val, hq_val]
  dsimp only [evenDualExp, bowtieGramEvenDual]
  rw [dressedExponent_single_inner _ (bowtieGramEven_isSymm 3 (-1 - bSq))
    (bowtieGramEven_diag 3 (-1 - bSq))]
  fin_cases p <;> fin_cases q <;>
    dsimp [evenDualPair, bowtieGramEven, bowtieGramEvenEntry] <;>
    push_cast <;> field_simp [hb] <;> ring

private lemma bowtieGramEvenDual_lt {N : ℕ} (bSq : ℂ) {u v : Fin (2 * N)} (huv : u.val < v.val) :
    bowtieGramEven N (-1 - bSq) u v = bowtieGramEvenEntry N (-1 - bSq) u.val v.val := by
  have hne : u ≠ v := fun h ↦ Nat.ne_of_lt huv (congr_arg Fin.val h)
  simp only [bowtieGramEven_apply, hne, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt huv),
    Nat.max_eq_right (Nat.le_of_lt huv)]

private lemma bowtieGramEvenDual_entry_eval {N a c : ℕ} (hN : 4 ≤ N) (bSq : ℂ) :
    bowtieGramEvenEntry N (-1 - bSq) a c =
      if (a = 0 ∧ c = 1) ∨ (a + 2 = 2 * N ∧ c + 1 = 2 * N) then -1 - 2 * bSq
      else if (a ≤ 1 ∧ c = 2) ∨ (a + 3 = 2 * N ∧ 2 * N ≤ c + 2) then 1 + bSq
      else if 2 ≤ a ∧ a + 1 = c ∧ c + 2 < 2 * N then
        if a % 2 = 0 then -bSq else 1 + bSq
      else 0 := by
  unfold bowtieGramEvenEntry
  simp only [show N ≠ 2 by omega, show 3 ≤ N by omega, false_and, true_and, false_or]
  split_ifs <;> ring

private lemma evenDualEntry_zero {N a c : ℕ} (hN : 4 ≤ N)
    (h1 : ¬ ((a = 0 ∧ c = 1) ∨ (a + 2 = 2 * N ∧ c + 1 = 2 * N)))
    (h2 : ¬ ((a ≤ 1 ∧ c = 2) ∨ (a + 3 = 2 * N ∧ 2 * N ≤ c + 2)))
    (h3 : ¬ (2 ≤ a ∧ a + 1 = c ∧ c + 2 < 2 * N)) (bSq : ℂ) :
    bowtieGramEvenEntry N (-1 - bSq) a c = 0 := by
  rw [bowtieGramEvenDual_entry_eval hN]; simp only [h1, h2, h3, ↓reduceIte]

private lemma evenDualEntry_fork {N a c : ℕ} (hN : 4 ≤ N)
    (hf : (a ≤ 1 ∧ c = 2) ∨ (a + 3 = 2 * N ∧ 2 * N ≤ c + 2 ∧ c < 2 * N)) (bSq : ℂ) :
    bowtieGramEvenEntry N (-1 - bSq) a c = 1 + bSq := by
  rw [bowtieGramEvenDual_entry_eval hN]; split_ifs <;> first | omega | rfl

private lemma evenDualEntry_leaf {N a c : ℕ} (hN : 4 ≤ N)
    (hl : (a = 0 ∧ c = 1) ∨ (a + 2 = 2 * N ∧ c + 1 = 2 * N)) (bSq : ℂ) :
    bowtieGramEvenEntry N (-1 - bSq) a c = -1 - 2 * bSq := by
  rw [bowtieGramEvenDual_entry_eval hN]; simp only [hl, ↓reduceIte]

private lemma evenDualEntry_spine {N a : ℕ} (hN : 4 ≤ N) (ha : 2 ≤ a) (ha2 : a + 3 < 2 * N)
    (bSq : ℂ) :
    bowtieGramEvenEntry N (-1 - bSq) a (a + 1) = if a % 2 = 0 then -bSq else 1 + bSq := by
  rw [bowtieGramEvenDual_entry_eval hN]; split_ifs <;> first | omega | rfl

private lemma evenDualPair_cross_lt {N : ℕ} (hN : 4 ≤ N) (bSq : ℂ) {p q : Fin (N + 1)}
    (hpq : p.val < q.val) :
    let hN3 : 3 ≤ N := by omega
    bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 p).1 (evenDualPair N hN3 q).1 +
      bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 p).1 (evenDualPair N hN3 q).2 +
      bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 p).2 (evenDualPair N hN3 q).1 +
      bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 p).2 (evenDualPair N hN3 q).2 =
    if (p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
        (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)
    then -bSq else 0 := by
  intro hN3
  have hq : q.val ≤ N := Nat.lt_succ_iff.mp q.isLt
  have sym (x y : Fin (2 * N)) :
      bowtieGramEven N (-1 - bSq) x y = bowtieGramEven N (-1 - bSq) y x :=
    congr_fun (congr_fun (bowtieGramEven_isSymm N (-1 - bSq)) y) x
  have pair_eq (r : Fin (N + 1)) :
      (evenDualPair N hN3 r).1 =
        ⟨if r.val = 0 then 0 else if r.val = N - 1 then 1 else if r.val = N then 2 * N - 3
          else 2 * r.val + 1, by split_ifs <;> omega⟩ ∧
      (evenDualPair N hN3 r).2 =
        ⟨if r.val = 0 then 2 else if r.val = N - 1 then 2 else if r.val = N then 2 * N - 1
          else 2 * r.val + 2, by split_ifs <;> omega⟩ := ⟨rfl, rfl⟩
  by_cases hp0 : p.val = 0
  · have hp1 : (evenDualPair N hN3 p).1 = ⟨0, by omega⟩ :=
      Fin.ext (by rw [(pair_eq p).1]; simp only [hp0, ↓reduceIte])
    have hp2 : (evenDualPair N hN3 p).2 = ⟨2, by omega⟩ :=
      Fin.ext (by rw [(pair_eq p).2]; simp only [hp0, ↓reduceIte])
    by_cases hq1_eq : q.val = 1
    · have hq1 : (evenDualPair N hN3 q).1 = ⟨3, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
      have hq2 : (evenDualPair N hN3 q).2 = ⟨4, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
      rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
      dsimp only
      rw [evenDualEntry_zero hN (by omega) (by omega) (by omega),
        evenDualEntry_zero hN (by omega) (by omega) (by omega),
        evenDualEntry_spine hN (by omega) (by omega),
        evenDualEntry_zero hN (by omega) (by omega) (by omega)]
      simp only [show (p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
        (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N) by omega, ↓reduceIte]; ring
    · simp only [show ¬ ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
        (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) by omega, ↓reduceIte]
      by_cases hqN1 : q.val = N - 1
      · have hq1 : (evenDualPair N hN3 q).1 = ⟨1, by omega⟩ :=
          Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
        have hq2 : (evenDualPair N hN3 q).2 = ⟨2, by omega⟩ :=
          Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
        rw [hp1, hp2, hq1, hq2, sym ⟨2, _⟩ ⟨1, _⟩, bowtieGramEven_diag]
        repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
        dsimp only; rw [evenDualEntry_leaf hN (by omega), evenDualEntry_fork hN (by omega),
          evenDualEntry_fork hN (by omega)]; ring
      · by_cases hqN : q.val = N
        · have hq1 : (evenDualPair N hN3 q).1 = ⟨2 * N - 3, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
          have hq2 : (evenDualPair N hN3 q).2 = ⟨2 * N - 1, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
          rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
          dsimp only; repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
          ring
        · have hq1 : (evenDualPair N hN3 q).1 = ⟨2 * q.val + 1, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
          have hq2 : (evenDualPair N hN3 q).2 = ⟨2 * q.val + 2, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
          rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
          dsimp only; repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
          ring
  · by_cases hpN1 : p.val = N - 1
    · have hqN : q.val = N := by omega
      simp only [show ¬ ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
        (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) by omega, ↓reduceIte]
      have hp1 : (evenDualPair N hN3 p).1 = ⟨1, by omega⟩ :=
        Fin.ext (by rw [(pair_eq p).1]; simp only [hpN1, show N - 1 ≠ 0 by omega, ↓reduceIte])
      have hp2 : (evenDualPair N hN3 p).2 = ⟨2, by omega⟩ :=
        Fin.ext (by rw [(pair_eq p).2]; simp only [hpN1, ite_self, ↓reduceIte])
      have hq1 : (evenDualPair N hN3 q).1 = ⟨2 * N - 3, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
      have hq2 : (evenDualPair N hN3 q).2 = ⟨2 * N - 1, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
      rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
      dsimp only; repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
      ring
    · have hpN_ne : p.val ≠ N := by omega
      have hp1 : (evenDualPair N hN3 p).1 = ⟨2 * p.val + 1, by omega⟩ :=
        Fin.ext (by rw [(pair_eq p).1]; simp only [hp0, hpN1, hpN_ne, ↓reduceIte])
      have hp2 : (evenDualPair N hN3 p).2 = ⟨2 * p.val + 2, by omega⟩ :=
        Fin.ext (by rw [(pair_eq p).2]; simp only [hp0, hpN1, hpN_ne, ↓reduceIte])
      have hmod2 : (2 * p.val + 2) % 2 = 0 := by omega
      by_cases hqN1 : q.val = N - 1
      · have hq1 : (evenDualPair N hN3 q).1 = ⟨1, by omega⟩ :=
          Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
        have hq2 : (evenDualPair N hN3 q).2 = ⟨2, by omega⟩ :=
          Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
        rw [hp1, hp2, hq1, hq2, sym ⟨2 * p.val + 1, _⟩ ⟨1, _⟩, sym ⟨2 * p.val + 1, _⟩ ⟨2, _⟩,
          sym ⟨2 * p.val + 2, _⟩ ⟨1, _⟩, sym ⟨2 * p.val + 2, _⟩ ⟨2, _⟩]
        repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
        dsimp only
        by_cases hp1_eq : p.val = 1
        · have hcond : (p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
              (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N) := by omega
          simp only [hcond, ↓reduceIte]; simp only [hp1_eq]
          rw [evenDualEntry_zero hN (by omega) (by omega) (by omega),
            evenDualEntry_spine hN (by omega) (by omega),
            evenDualEntry_zero hN (by omega) (by omega) (by omega),
            evenDualEntry_zero hN (by omega) (by omega) (by omega)]
          simp only [Nat.mod_self, ↓reduceIte]; ring
        · simp only [show ¬ ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
            (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) by omega, ↓reduceIte]
          repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
          ring
      · by_cases hqN : q.val = N
        · have hq1 : (evenDualPair N hN3 q).1 = ⟨2 * N - 3, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
          have hq2 : (evenDualPair N hN3 q).2 = ⟨2 * N - 1, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
          by_cases hpN2 : p.val = N - 2
          · simp only [show ¬ ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
              (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) by omega, ↓reduceIte]
            rw [hp1, hp2, hq1, hq2,
              show (⟨2 * p.val + 1, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 3, by omega⟩ from
                Fin.ext (by dsimp; omega),
              show (⟨2 * p.val + 2, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 2, by omega⟩ from
                Fin.ext (by dsimp; omega),
              bowtieGramEven_diag, sym ⟨2 * N - 2, _⟩ ⟨2 * N - 3, _⟩]
            repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
            dsimp only; rw [evenDualEntry_fork hN (by omega), evenDualEntry_fork hN (by omega),
              evenDualEntry_leaf hN (by omega)]; ring
          · rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
            dsimp only
            by_cases hpN3 : p.val = N - 3
            · simp only [show (p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
                (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N) by omega, ↓reduceIte]
              have h3 : bowtieGramEvenEntry N (-1 - bSq) (2 * p.val + 2) (2 * N - 3) = -bSq := by
                rw [show 2 * N - 3 = (2 * p.val + 2) + 1 by omega,
                  evenDualEntry_spine hN (by omega) (by omega), hmod2]; rfl
              rw [h3]; repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
              ring
            · simp only [show ¬ ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
                (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) by omega, ↓reduceIte]
              repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
              ring
        · have hq1 : (evenDualPair N hN3 q).1 = ⟨2 * q.val + 1, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).1]; dsimp; split_ifs <;> omega)
          have hq2 : (evenDualPair N hN3 q).2 = ⟨2 * q.val + 2, by omega⟩ :=
            Fin.ext (by rw [(pair_eq q).2]; dsimp; split_ifs <;> omega)
          rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramEvenDual_lt bSq (by dsimp; omega)]
          dsimp only
          by_cases hadj : p.val + 1 = q.val
          · simp only [show (p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
              (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N) by omega, ↓reduceIte]
            have h3 : bowtieGramEvenEntry N (-1 - bSq) (2 * p.val + 2) (2 * q.val + 1) = -bSq := by
              rw [show 2 * q.val + 1 = (2 * p.val + 2) + 1 by omega,
                evenDualEntry_spine hN (by omega) (by omega), hmod2]; rfl
            rw [h3]; repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
            ring
          · simp only [show ¬ ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
              (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) by omega, ↓reduceIte]
            repeat rw [evenDualEntry_zero hN (by omega) (by omega) (by omega)]
            ring

/-- For all `N ≥ 4`, in the dual regime $\mathbb{II}$ of $\mathrm{O}(2N)$, the `N + 1` dressed
exponents `evenDualExp N hN bSq` have rescaled Gram matrix
$b^2(\boldsymbol{\beta}_p, \boldsymbol{\beta}_q)$ equal to
`(TauCeti.AffineDynkinType.D N).cartanMatrix` ($\hat{D}_N^{(1)}$)! -/
theorem evenDual_normalizedGram_eq_affineDynkinD {N : ℕ} (hN : 4 ≤ N) {bSq : ℂ} (hb : bSq ≠ 0) :
    (2 : ℂ) • normalizedDressedGram bSq
        (bowtieGramEvenDual N bSq).toBilin' (evenDualExp N (by omega) bSq) =
      (TauCeti.AffineDynkinType.D N).cartanMatrix.map (Int.castRingHom ℂ) := by
  have hN3 : 3 ≤ N := by omega
  have hsym := bowtieGramEven_isSymm N (-1 - bSq)
  have hdiag := bowtieGramEven_diag N (-1 - bSq)
  have hpair (r : Fin (N + 1)) :
      bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 r).1 (evenDualPair N hN3 r).2 = 1 + bSq := by
    have hr : r.val ≤ N := Nat.lt_succ_iff.mp r.isLt
    have hlt : (evenDualPair N hN3 r).1.val < (evenDualPair N hN3 r).2.val := by
      dsimp only [evenDualPair]; split_ifs <;> omega
    rw [bowtieGramEvenDual_lt bSq hlt]
    dsimp only [evenDualPair]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte]; exact evenDualEntry_fork hN (by omega) bSq
    · by_cases h1 : r.val = N - 1
      · simp only [h1, show N - 1 ≠ 0 by omega, ↓reduceIte]
        exact evenDualEntry_fork hN (by omega) bSq
      · by_cases h2 : r.val = N
        · simp only [h2, show N ≠ 0 by omega, show N ≠ N - 1 by omega, ↓reduceIte]
          exact evenDualEntry_fork hN (by omega) bSq
        · simp only [h0, h1, h2, ↓reduceIte]
          by_cases h3 : r.val = N - 2
          · exact evenDualEntry_fork hN (by omega) bSq
          · rw [evenDualEntry_spine hN (by omega) (by omega)]
            simp only [show (2 * r.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  ext p q
  let p' : Fin (TauCeti.AffineDynkinType.D N).nodes := p
  let q' : Fin (TauCeti.AffineDynkinType.D N).nodes := q
  change (2 : ℂ) * ((bSq / 2) * (bowtieGramEvenDual N bSq).toBilin'
      (evenDualExp N hN3 bSq p) (evenDualExp N hN3 bSq q)) =
    ((TauCeti.AffineDynkinType.D N).cartanMatrix p' q' : ℂ)
  simp only [TauCeti.AffineDynkinType.cartanMatrix_apply
      (TauCeti.AffineDynkinType.isGraphical_D N) p' q']
  have hadj : (TauCeti.AffineDynkinType.D N).graph.Adj p' q' ↔
      p'.val + 1 = q'.val ∧ q'.val ≤ N - 2 ∨
        q'.val + 1 = p'.val ∧ p'.val ≤ N - 2 ∨
        p'.val = 1 ∧ q'.val = N - 1 ∨ q'.val = 1 ∧ p'.val = N - 1 ∨
        p'.val = N - 3 ∧ q'.val = N ∨ q'.val = N - 3 ∧ p'.val = N :=
    TauCeti.AffineDynkinType.graph_D_adj hN
  have hpq_eq : p' = q' ↔ p.val = q.val := Fin.ext_iff
  have hp_val : p'.val = p.val := rfl
  have hq_val : q'.val = q.val := rfl
  simp only [hadj, hpq_eq, hp_val, hq_val]
  dsimp only [evenDualExp, bowtieGramEvenDual]
  rw [dressedExponent_single_inner _ hsym hdiag, hpair p, hpair q]
  by_cases heq : p.val = q.val
  · have hpq_fin : p = q := Fin.ext heq; subst hpq_fin
    have hrev : bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 p).2 (evenDualPair N hN3 p).1 =
        bowtieGramEven N (-1 - bSq) (evenDualPair N hN3 p).1 (evenDualPair N hN3 p).2 :=
      congr_fun (congr_fun hsym (evenDualPair N hN3 p).1) (evenDualPair N hN3 p).2
    rw [hrev, hpair p, hdiag, hdiag]; simp only [↓reduceIte, Int.cast_ofNat]; field_simp [hb]; ring
  · simp only [heq, ↓reduceIte]
    have sym (x y : Fin (2 * N)) :
        bowtieGramEven N (-1 - bSq) x y = bowtieGramEven N (-1 - bSq) y x :=
      congr_fun (congr_fun hsym y) x
    rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · have hstep := evenDualPair_cross_lt hN bSq hlt; dsimp only at hstep; rw [hstep]
      have hiff : (p.val + 1 = q.val ∧ q.val ≤ N - 2 ∨ q.val + 1 = p.val ∧ p.val ≤ N - 2 ∨
          p.val = 1 ∧ q.val = N - 1 ∨ q.val = 1 ∧ p.val = N - 1 ∨
          p.val = N - 3 ∧ q.val = N ∨ q.val = N - 3 ∧ p.val = N) ↔
        ((p.val + 1 = q.val ∧ q.val ≤ N - 2) ∨
          (p.val = 1 ∧ q.val = N - 1) ∨ (p.val = N - 3 ∧ q.val = N)) := by omega
      simp only [hiff]; split_ifs <;> push_cast <;> field_simp [hb] <;> ring
    · rw [sym (evenDualPair N hN3 p).1 _, sym (evenDualPair N hN3 p).1 _,
        sym (evenDualPair N hN3 p).2 _, sym (evenDualPair N hN3 p).2 _]
      have hcomm : ∀ x y z w : ℂ, x + y + z + w = x + z + y + w := by intros; ring
      have hstep := evenDualPair_cross_lt hN bSq hgt; dsimp only at hstep; rw [hcomm, hstep]
      have hiff : (p.val + 1 = q.val ∧ q.val ≤ N - 2 ∨ q.val + 1 = p.val ∧ p.val ≤ N - 2 ∨
          p.val = 1 ∧ q.val = N - 1 ∨ q.val = 1 ∧ p.val = N - 1 ∨
          p.val = N - 3 ∧ q.val = N ∨ q.val = N - 3 ∧ p.val = N) ↔
        ((q.val + 1 = p.val ∧ p.val ≤ N - 2) ∨
          (q.val = 1 ∧ p.val = N - 1) ∨ (q.val = N - 3 ∧ p.val = N)) := by omega
      simp only [hiff]; split_ifs <;> push_cast <;> field_simp [hb] <;> ring

/-- In the dual regime $\mathbb{II}$ of $\mathrm{O}(8)$ (`N = 4`), the five dressed exponents
have rescaled Gram matrix $b^2(\boldsymbol{\beta}_p, \boldsymbol{\beta}_q)$ equal to
`(TauCeti.AffineDynkinType.D 4).cartanMatrix` ($\hat{D}_4^{(1)}$). -/
theorem o8Dual_normalizedGram_eq_affineDynkinD4 {bSq : ℂ} (hb : bSq ≠ 0) :
    (2 : ℂ) • normalizedDressedGram bSq
        (bowtieGramEvenDual 4 bSq).toBilin' (evenDualExp 4 (by omega) bSq) =
      (TauCeti.AffineDynkinType.D 4).cartanMatrix.map (Int.castRingHom ℂ) :=
  evenDual_normalizedGram_eq_affineDynkinD (by omega) hb

/-- The `N + 1` regime-$\mathbb{I}$ fermionic index pairs for $\mathrm{O}(2N+1)$ (`N ≥ 2`):
short root `(0, 1)` at node `0`, spine long roots `(2k, 2k+1)` for `1 ≤ k ≤ N - 2`, and right
fork long roots `(2N-2, 2N-1)` and `(2N-2, 2N)` at nodes `N - 1` and `N`. -/
def oddRegimeIPair (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1)) : Fin (2 * N + 1) × Fin (2 * N + 1) :=
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
  (⟨if k.val = N then 2 * N - 2 else 2 * k.val, by split_ifs <;> omega⟩,
   ⟨if k.val = N then 2 * N else 2 * k.val + 1, by split_ifs <;> omega⟩)

/-- The `N + 1` regime-$\mathbb{I}$ dressed exponents for $\mathrm{O}(2N+1)$ (`N ≥ 2`). -/
noncomputable def oddRegimeIExp (N : ℕ) (hN : 2 ≤ N) (bSq : ℂ) (k : Fin (N + 1)) :
    Fin (2 * N + 1) → ℂ :=
  dressedExponent (bowtieGramOdd N bSq).toBilin'
    (Pi.single (oddRegimeIPair N hN k).1 1) (Pi.single (oddRegimeIPair N hN k).2 1)

theorem oddRegimeIExp_def (N : ℕ) (hN : 2 ≤ N) (bSq : ℂ) (k : Fin (N + 1)) :
    oddRegimeIExp N hN bSq k =
      dressedExponent (bowtieGramOdd N bSq).toBilin'
        (Pi.single (oddRegimeIPair N hN k).1 1) (Pi.single (oddRegimeIPair N hN k).2 1) := (rfl)

private lemma bowtieGramOdd_lt {N : ℕ} (bSq : ℂ) {u v : Fin (2 * N + 1)} (huv : u.val < v.val) :
    bowtieGramOdd N bSq u v = bowtieGramOddEntry N bSq u.val v.val := by
  have hne : u ≠ v := fun h ↦ Nat.ne_of_lt huv (congr_arg Fin.val h)
  simp only [bowtieGramOdd_apply, hne, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt huv),
    Nat.max_eq_right (Nat.le_of_lt huv)]

private lemma oddEntry_zero {N a c : ℕ}
    (h1 : ¬ (a = 0 ∧ c = 1)) (h2 : ¬ (a + 1 = 2 * N ∧ c = 2 * N))
    (h3 : ¬ (a ≤ 1 ∧ c = 2)) (h4 : ¬ (a + 2 = 2 * N ∧ 2 * N - 1 ≤ c))
    (h5 : ¬ (2 ≤ a ∧ a + 1 = c ∧ c + 1 < 2 * N)) (bSq : ℂ) :
    bowtieGramOddEntry N bSq a c = 0 := by
  rw [bowtieGramOddEntry_def]; simp only [h1, h2, h3, h4, h5, and_false, ↓reduceIte]

private lemma oddEntry_leafL (N : ℕ) (bSq : ℂ) :
    bowtieGramOddEntry N bSq 0 1 = 1 + 2 * bSq := by
  rw [bowtieGramOddEntry_def]; simp

private lemma oddEntry_leafR {N : ℕ} (hN : 2 ≤ N) (bSq : ℂ) :
    bowtieGramOddEntry N bSq (2 * N - 1) (2 * N) = -1 - 2 * bSq := by
  rw [bowtieGramOddEntry_def]; split_ifs <;> first | omega | rfl

private lemma oddEntry_forkL {N a : ℕ} (hN : 2 ≤ N) (ha : a ≤ 1) (bSq : ℂ) :
    bowtieGramOddEntry N bSq a 2 = -bSq := by
  rw [bowtieGramOddEntry_def]; split_ifs <;> first | omega | rfl

private lemma oddEntry_forkR {N c : ℕ} (hN : 2 ≤ N) (hc : 2 * N - 1 ≤ c) (bSq : ℂ) :
    bowtieGramOddEntry N bSq (2 * N - 2) c = 1 + bSq := by
  rw [bowtieGramOddEntry_def]; split_ifs <;> first | omega | rfl

private lemma oddEntry_spine {N a : ℕ} (ha : 2 ≤ a) (ha2 : a + 2 < 2 * N) (bSq : ℂ) :
    bowtieGramOddEntry N bSq a (a + 1) = if a % 2 = 0 then 1 + bSq else -bSq := by
  rw [bowtieGramOddEntry_def]; split_ifs <;> first | omega | rfl

private lemma oddRegimeIPair_cross_lt {N : ℕ} (hN : 2 ≤ N) (bSq : ℂ) {p q : Fin (N + 1)}
    (hpq : p.val < q.val) :
    bowtieGramOdd N bSq (oddRegimeIPair N hN p).1 (oddRegimeIPair N hN q).1 +
      bowtieGramOdd N bSq (oddRegimeIPair N hN p).1 (oddRegimeIPair N hN q).2 +
      bowtieGramOdd N bSq (oddRegimeIPair N hN p).2 (oddRegimeIPair N hN q).1 +
      bowtieGramOdd N bSq (oddRegimeIPair N hN p).2 (oddRegimeIPair N hN q).2 =
    if N = 2 then
      if p.val = 0 ∧ (q.val = 1 ∨ q.val = 2) then -2 * bSq else 0
    else if p.val = 0 ∧ q.val = 1 then -2 * bSq
    else if (1 ≤ p.val ∧ p.val + 1 = q.val ∧ q.val + 1 ≤ N) ∨ (p.val + 2 = N ∧ q.val = N)
    then -bSq else 0 := by
  by_cases hN2 : N = 2
  · subst hN2
    fin_cases p <;> fin_cases q <;>
      dsimp [oddRegimeIPair, bowtieGramOdd, bowtieGramOddEntry] at hpq ⊢ <;>
      first | omega | ring
  · simp only [hN2, ↓reduceIte]
    have hq : q.val ≤ N := Nat.lt_succ_iff.mp q.isLt
    have sym (x y : Fin (2 * N + 1)) :
        bowtieGramOdd N bSq x y = bowtieGramOdd N bSq y x :=
      congr_fun (congr_fun (bowtieGramOdd_isSymm N bSq) y) x
    have pair_eq (r : Fin (N + 1)) :
        (oddRegimeIPair N hN r).1 =
          ⟨if r.val = N then 2 * N - 2 else 2 * r.val, by split_ifs <;> omega⟩ ∧
        (oddRegimeIPair N hN r).2 =
          ⟨if r.val = N then 2 * N else 2 * r.val + 1, by split_ifs <;> omega⟩ := ⟨rfl, rfl⟩
    have hpN_ne : p.val ≠ N := by omega
    have hp1 : (oddRegimeIPair N hN p).1 = ⟨2 * p.val, by omega⟩ :=
      Fin.ext (by rw [(pair_eq p).1]; simp only [hpN_ne, ↓reduceIte])
    have hp2 : (oddRegimeIPair N hN p).2 = ⟨2 * p.val + 1, by omega⟩ :=
      Fin.ext (by rw [(pair_eq p).2]; simp only [hpN_ne, ↓reduceIte])
    have hmod1 : (2 * p.val + 1) % 2 ≠ 0 := by omega
    by_cases hqN : q.val = N
    · simp only [show ¬ (p.val = 0 ∧ q.val = 1) by omega, ↓reduceIte]
      have hq1 : (oddRegimeIPair N hN q).1 = ⟨2 * N - 2, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).1]; simp only [hqN, ↓reduceIte])
      have hq2 : (oddRegimeIPair N hN q).2 = ⟨2 * N, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).2]; simp only [hqN, ↓reduceIte])
      by_cases hpN1 : p.val = N - 1
      · simp only [show ¬ ((1 ≤ p.val ∧ p.val + 1 = q.val ∧ q.val + 1 ≤ N) ∨
          (p.val + 2 = N ∧ q.val = N)) by omega, ↓reduceIte]
        rw [hp1, hp2, hq1, hq2,
          show (⟨2 * p.val, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N - 2, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨2 * p.val + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N - 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          bowtieGramOdd_diag, sym ⟨2 * N - 1, _⟩ ⟨2 * N - 2, _⟩]
        repeat rw [bowtieGramOdd_lt bSq (by dsimp; omega)]
        dsimp only
        rw [oddEntry_forkR hN (by omega), oddEntry_forkR hN (by omega),
          oddEntry_leafR hN]; ring
      · rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramOdd_lt bSq (by dsimp; omega)]
        dsimp only
        by_cases hpN2 : p.val + 2 = N
        · simp only [show (1 ≤ p.val ∧ p.val + 1 = q.val ∧ q.val + 1 ≤ N) ∨
            (p.val + 2 = N ∧ q.val = N) by omega, ↓reduceIte]
          have h3 : bowtieGramOddEntry N bSq (2 * p.val + 1) (2 * N - 2) = -bSq := by
            rw [show 2 * N - 2 = (2 * p.val + 1) + 1 by omega,
              oddEntry_spine (by omega) (by omega)]
            simp only [hmod1, ↓reduceIte]
          rw [h3]; repeat rw [oddEntry_zero (by omega) (by omega) (by omega) (by omega)
            (by omega)]
          ring
        · simp only [show ¬ ((1 ≤ p.val ∧ p.val + 1 = q.val ∧ q.val + 1 ≤ N) ∨
            (p.val + 2 = N ∧ q.val = N)) by omega, ↓reduceIte]
          repeat rw [oddEntry_zero (by omega) (by omega) (by omega) (by omega) (by omega)]
          ring
    · have hq1 : (oddRegimeIPair N hN q).1 = ⟨2 * q.val, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).1]; simp only [hqN, ↓reduceIte])
      have hq2 : (oddRegimeIPair N hN q).2 = ⟨2 * q.val + 1, by omega⟩ :=
        Fin.ext (by rw [(pair_eq q).2]; simp only [hqN, ↓reduceIte])
      rw [hp1, hp2, hq1, hq2]; repeat rw [bowtieGramOdd_lt bSq (by dsimp; omega)]
      dsimp only
      by_cases h01 : p.val = 0 ∧ q.val = 1
      · rcases h01 with ⟨hp0, hq1_val⟩
        simp only [hp0, hq1_val, and_self, ↓reduceIte, mul_zero, mul_one, zero_add]
        rw [oddEntry_forkL hN (by omega), oddEntry_forkL hN (by omega)]
        repeat rw [oddEntry_zero (by omega) (by omega) (by omega) (by omega) (by omega)]
        ring
      · simp only [h01, ↓reduceIte]
        by_cases hadj : 1 ≤ p.val ∧ p.val + 1 = q.val
        · simp only [show (1 ≤ p.val ∧ p.val + 1 = q.val ∧ q.val + 1 ≤ N) ∨
            (p.val + 2 = N ∧ q.val = N) by omega, ↓reduceIte]
          have h3 : bowtieGramOddEntry N bSq (2 * p.val + 1) (2 * q.val) = -bSq := by
            rw [show 2 * q.val = (2 * p.val + 1) + 1 by omega,
              oddEntry_spine (by omega) (by omega)]
            simp only [hmod1, ↓reduceIte]
          rw [h3]; repeat rw [oddEntry_zero (by omega) (by omega) (by omega) (by omega)
            (by omega)]
          ring
        · simp only [show ¬ ((1 ≤ p.val ∧ p.val + 1 = q.val ∧ q.val + 1 ≤ N) ∨
            (p.val + 2 = N ∧ q.val = N)) by omega, ↓reduceIte]
          repeat rw [oddEntry_zero (by omega) (by omega) (by omega) (by omega) (by omega)]
          ring

/-- For all `N ≥ 2`, the generalized Cartan matrix of the `N + 1` regime-$\mathbb{I}$ dressed
exponents of $\mathrm{O}(2N+1)$ recovers $\hat{B}_N$ (`affineCartanB N`)! -/
theorem oddRegimeI_cartan_eq_affineCartanB {N : ℕ} (hN : 2 ≤ N) {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramOdd N bSq).toBilin' (oddRegimeIExp N hN bSq) =
      (affineCartanB N).map (Int.castRingHom ℂ) := by
  have hsym := bowtieGramOdd_isSymm N bSq
  have hdiag := bowtieGramOdd_diag N bSq
  have hpair (r : Fin (N + 1)) :
      bowtieGramOdd N bSq (oddRegimeIPair N hN r).1 (oddRegimeIPair N hN r).2 =
        if r.val = 0 then 1 + 2 * bSq else 1 + bSq := by
    have hr : r.val ≤ N := Nat.lt_succ_iff.mp r.isLt
    have hlt : (oddRegimeIPair N hN r).1.val < (oddRegimeIPair N hN r).2.val := by
      dsimp only [oddRegimeIPair]; split_ifs <;> omega
    rw [bowtieGramOdd_lt bSq hlt]
    dsimp only [oddRegimeIPair]
    by_cases hrN : r.val = N
    · simp only [hrN, show N ≠ 0 by omega, ↓reduceIte]
      exact oddEntry_forkR hN (by omega) bSq
    · by_cases hr0 : r.val = 0
      · simp only [hr0, show 0 ≠ N by omega, mul_zero, zero_add, ↓reduceIte]
        exact oddEntry_leafL N bSq
      · simp only [hrN, hr0, ↓reduceIte]
        by_cases hrN1 : r.val = N - 1
        · rw [show 2 * r.val = 2 * N - 2 by omega]
          exact oddEntry_forkR hN (by omega) bSq
        · rw [oddEntry_spine (by omega) (by omega)]
          simp only [show (2 * r.val) % 2 = 0 by omega, ↓reduceIte]
  have hnorm (r : Fin (N + 1)) :
      (bowtieGramOdd N bSq).toBilin' (oddRegimeIExp N hN bSq r) (oddRegimeIExp N hN bSq r) =
        if r.val = 0 then 1 / bSq else 2 / bSq := by
    dsimp only [oddRegimeIExp]
    rw [dressedExponent_single_inner _ hsym hdiag, hpair r]
    have hrev : bowtieGramOdd N bSq (oddRegimeIPair N hN r).2 (oddRegimeIPair N hN r).1 =
        bowtieGramOdd N bSq (oddRegimeIPair N hN r).1 (oddRegimeIPair N hN r).2 :=
      congr_fun (congr_fun hsym (oddRegimeIPair N hN r).1) (oddRegimeIPair N hN r).2
    rw [hrev, hpair r, hdiag, hdiag]; split_ifs <;> field_simp [hb] <;> ring
  ext p q
  rw [dressedCartanMatrix_apply, Matrix.map_apply, eq_intCast, hnorm q]
  by_cases hpq : p = q
  · subst hpq; rw [hnorm p, affineCartanB_apply]; simp only [↓reduceIte, Int.cast_ofNat]
    split_ifs <;> field_simp [hb]
  · have hne_pq : p.val ≠ q.val := Fin.val_ne_of_ne hpq
    have hp : p.val ≤ N := Nat.lt_succ_iff.mp p.isLt
    have hq : q.val ≤ N := Nat.lt_succ_iff.mp q.isLt
    dsimp only [oddRegimeIExp]
    rw [dressedExponent_single_inner _ hsym hdiag, hpair p, hpair q,
      affineCartanB_apply]
    simp only [hpq, ↓reduceIte]
    have sym (x y : Fin (2 * N + 1)) :
        bowtieGramOdd N bSq x y = bowtieGramOdd N bSq y x :=
      congr_fun (congr_fun hsym y) x
    rcases Nat.lt_or_gt_of_ne hne_pq with hlt | hgt
    · rw [oddRegimeIPair_cross_lt hN bSq hlt]
      by_cases hN2 : N = 2
      · subst hN2
        fin_cases p <;> fin_cases q <;> dsimp at hlt ⊢ <;>
          first | omega | (push_cast; field_simp [hb]; ring)
      · simp only [hN2, ↓reduceIte]
        split_ifs <;> first | omega | (push_cast; field_simp [hb]; ring)
    · rw [sym (oddRegimeIPair N hN p).1 _, sym (oddRegimeIPair N hN p).1 _,
        sym (oddRegimeIPair N hN p).2 _, sym (oddRegimeIPair N hN p).2 _]
      have hcomm : ∀ x y z w : ℂ, x + y + z + w = x + z + y + w := by intros; ring
      rw [hcomm, oddRegimeIPair_cross_lt hN bSq hgt]
      by_cases hN2 : N = 2
      · subst hN2
        fin_cases p <;> fin_cases q <;> dsimp at hgt ⊢ <;>
          first | omega | (push_cast; field_simp [hb]; ring)
      · simp only [hN2, ↓reduceIte]
        split_ifs <;> first | omega | (push_cast; field_simp [hb]; ring)

/-- For $\mathrm{O}(5)$ (`N = 2`), the Cartan matrix of the three regime-$\mathbb{I}$ dressed
exponents recovers $\hat{B}_2$ (`affineCartanB 2`). -/
theorem o5RegimeI_cartan_eq_affineCartanB2 {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramOdd 2 bSq).toBilin' (oddRegimeIExp 2 (by omega) bSq) =
      (affineCartanB 2).map (Int.castRingHom ℂ) :=
  oddRegimeI_cartan_eq_affineCartanB (by omega) hb

/-- For $\mathrm{O}(7)$ (`N = 3`), the Cartan matrix of the four regime-$\mathbb{I}$ dressed
exponents recovers $\hat{B}_3$ (`affineCartanB 3`). -/
theorem o7RegimeI_cartan_eq_affineCartanB3 {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramOdd 3 bSq).toBilin' (oddRegimeIExp 3 (by omega) bSq) =
      (affineCartanB 3).map (Int.castRingHom ℂ) :=
  oddRegimeI_cartan_eq_affineCartanB (by omega) hb

theorem bowtieGramOdd_toBilin'_revPerm (N : ℕ) (bSq : ℂ) (v w : Fin (2 * N + 1) → ℂ) :
    (bowtieGramOdd N (-1 - bSq)).toBilin' (v ∘ Fin.revPerm) (w ∘ Fin.revPerm) =
      (bowtieGramOdd N bSq).toBilin' v w := by
  simp only [Matrix.toBilin'_apply, Function.comp_apply, bowtieGramOdd_duality_perm N bSq,
    submatrix_apply]
  have hinner (i : Fin (2 * N + 1)) := Equiv.sum_comp Fin.revPerm
    fun j ↦ v (Fin.revPerm i) * bowtieGramOdd N bSq (Fin.revPerm i) j * w j
  simp_rw [hinner]
  exact Equiv.sum_comp Fin.revPerm fun i ↦ ∑ j, v i * bowtieGramOdd N bSq i j * w j

/-- Self-duality of $\hat{B}_N$ under Toda duality $b^2 \leftrightarrow -1 - b^2$ for all `N ≥ 2`:
reflecting the fermionic roots of $\mathrm{O}(2N+1)$ via `Fin.revPerm` yields the exact same
generalized Cartan matrix $\hat{B}_N$ in the dual Gram matrix `bowtieGramOdd N (-1 - bSq)`! -/
theorem oddDual_cartan_eq_affineCartanB {N : ℕ} (hN : 2 ≤ N) {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramOdd N (-1 - bSq)).toBilin'
        (fun k ↦ oddRegimeIExp N hN bSq k ∘ Fin.revPerm) =
      (affineCartanB N).map (Int.castRingHom ℂ) := by
  rw [← oddRegimeI_cartan_eq_affineCartanB hN hb]; ext p q
  simp only [dressedCartanMatrix_apply, bowtieGramOdd_toBilin'_revPerm]

theorem o5Dual_cartan_eq_affineCartanB2 {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramOdd 2 (-1 - bSq)).toBilin'
        (fun k ↦ oddRegimeIExp 2 (by omega) bSq k ∘ Fin.revPerm) =
      (affineCartanB 2).map (Int.castRingHom ℂ) :=
  oddDual_cartan_eq_affineCartanB (by omega) hb

theorem o7Dual_cartan_eq_affineCartanB3 {bSq : ℂ} (hb : bSq ≠ 0) :
    dressedCartanMatrix (bowtieGramOdd 3 (-1 - bSq)).toBilin'
        (fun k ↦ oddRegimeIExp 3 (by omega) bSq k ∘ Fin.revPerm) =
      (affineCartanB 3).map (Int.castRingHom ℂ) :=
  oddDual_cartan_eq_affineCartanB (by omega) hb

end AffineCartan

end

end Papers.arxiv_2505_22589
