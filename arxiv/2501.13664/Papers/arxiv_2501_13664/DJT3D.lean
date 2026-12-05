module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José G. Marichal-Hernández, Óscar Gómez-Cárdenes, Fernando Rosa, Do Hyung Kim, and José M.
   Rodríguez-Ramos, "Three-dimensional multiscale discrete Radon and John transforms",
   arXiv:2501.13664, https://arxiv.org/abs/2501.13664 (Optical Engineering 59(9), 093104, 2020;
   DOI: 10.1117/1.OE.59.9.093104). Original paper copyright (c) 2022 Society of Photo-Optical
   Instrumentation Engineers (SPIE) / the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2501_13664.AxisTransform
public import Papers.arxiv_2501_13664.DRT2D

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# 3D Multiscale Discrete John Transform of Lines and 12-Dodecant Family

This module formalizes Section 4 of the paper:

1. **Single-dodecant 3D DJT of lines**:
   - `Papers.arxiv_2501_13664.djt3D`: discrete line summation
     $\tilde f(s_1 \mid s_2 \mid d_1 \mid d_2) = \sum_{u < 2^n} f(u, l^n_{s_1}(u) + d_1,
     l^n_{s_2}(u) + d_2)$, together with bit-vector form `djt3D_bitVec` and 2D-DRT slice
     reductions (`djt3D_zero_s2_eq_drt2D`, `djt3D_zero_s1_eq_drt2D`).
   - `Papers.arxiv_2501_13664.extend3DYZ` and `Papers.arxiv_2501_13664.djt3DGrid`:
   specialization to `N × N × N`
     volumes (`N = 2 ^ n`) with exact support `-(s₁ : ℤ) ≤ d₁ < N` and `-(s₂ : ℤ) ≤ d₂ < N`,
     plus exact algebraic injectivity over `[AddCommGroup G]` (`djt3DGrid_injective`).
2. **Multiscale partial stages & Algorithm 3**:
   - `Papers.arxiv_2501_13664.djt3DPartial`: stage-`m` partial transform (`0 ≤ m ≤ n`), with base
   identity
     `djt3DPartial_zero`, final identity `djt3DPartial_self`, and 2-term recurrence
     `djt3DPartial_succ`.
   - `Papers.arxiv_2501_13664.djtPackEquiv` and `Papers.arxiv_2501_13664.djtWriteEquiv`: exact
   index bijections for
     the bit-packed `(2n)`-bit first buffer dimension storing `(v, s₁, s₂)` in `2^(n+m)` slots.
   - `Papers.arxiv_2501_13664.basicDJT3D`: bit-packed `N^2 × 2N × 2N` stage computation followed
   by
     `separateS1S2` (`s₁ + N * s₂`), proved identically equal to `djt3DGrid` at
     `d₁ = (d₁_buf : ℤ) - N`, `d₂ = (d₂_buf : ℤ) - N` (`basicDJT3D_eq_djt3DGrid`), with exact
     addition count `8 * N ^ 3 * (N - 1)` (`basicDJT3DOpCount_eq`).
3. **12-dodecant 3D DJT family (`main.tex:558–560`)**:
   - `Papers.arxiv_2501_13664.globalDJT3D` using `repairedDJTInOrder` to cover all 12
   line-direction
     dodecants without merging into a single 4D array.

## Main declarations

* `Papers.arxiv_2501_13664.extend3DYZ`, `Papers.arxiv_2501_13664.djt3D`,
  `Papers.arxiv_2501_13664.djt3DGrid`,
  `Papers.arxiv_2501_13664.djt3DGrid_injective`
* `Papers.arxiv_2501_13664.djt3DPartial`, `Papers.arxiv_2501_13664.djt3DPartial_zero`,
  `Papers.arxiv_2501_13664.djt3DPartial_succ`, `Papers.arxiv_2501_13664.djt3DPartial_self`
* `Papers.arxiv_2501_13664.djtPackEquiv`, `Papers.arxiv_2501_13664.djtWriteEquiv`,
  `Papers.arxiv_2501_13664.basicDJT3DStage`,
  `Papers.arxiv_2501_13664.basicDJT3D`, `Papers.arxiv_2501_13664.basicDJT3D_eq_djt3DGrid`,
  `Papers.arxiv_2501_13664.basicDJT3DOpCount`, `Papers.arxiv_2501_13664.globalDJT3D`

## Source correspondence

* Section 4.1, `\label{eq:3DfDJT}` (`main.tex:518–524`): `djt3D`, `djt3D_bitVec`, `djt3DGrid`.
* Section 4.1, `\label{eq:map3DJ}` (`main.tex:526–556`): `djt3DPartial`,
  `djt3DPartial_zero`, `djt3DPartial_succ`, `djt3DPartial_self`.
* Section 4.1, Algorithm 3 (`\label{alg:3DDJT}`, `main.tex:564–607`): `basicDJT3DStage`,
  `basicDJT3D`, `basicDJT3D_eq_djt3DGrid`, `basicDJT3DOpCount`.
* Section 4.1, 12-dodecant 3D DJT (`main.tex:558–560`): `globalDJT3D`.

## Formalization Notes

See `README.md#formalization-notes` for Section 4's direct reference to Algorithm 2's
`InOrder` array (`main.tex:558`) without cyclic axis rotation.
-/

@[expose] public section

namespace Papers.arxiv_2501_13664

/-! ### 3D Grid Extension along $(y, z)$ and Single-Dodecant Forward DJT -/

section ForwardDJT3D

variable {G : Type*} [AddCommMonoid G]

/-- Zero-padding a finite `N × N × N` volume `f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G`
onto `Fin (2 ^ n) × ℤ × ℤ`. -/
def extend3DYZ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) (d₁ d₂ : ℤ) : G :=
  if h : 0 ≤ d₁ ∧ d₁ < (2 ^ n : ℤ) ∧ 0 ≤ d₂ ∧ d₂ < (2 ^ n : ℤ) then
    f x
      ⟨d₁.toNat, by
        have : 0 ≤ d₁ := h.1
        have : d₁ < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2.1
        omega⟩
      ⟨d₂.toNat, by
        have : 0 ≤ d₂ := h.2.2.1
        have : d₂ < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2.2.2
        omega⟩
  else 0

/-- Definitional formula for `Papers.arxiv_2501_13664.extend3DYZ`. -/
theorem extend3DYZ_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    extend3DYZ n f x d₁ d₂ =
      if h : 0 ≤ d₁ ∧ d₁ < (2 ^ n : ℤ) ∧ 0 ≤ d₂ ∧ d₂ < (2 ^ n : ℤ) then
        f x
          ⟨d₁.toNat, by
            have : 0 ≤ d₁ := h.1
            have : d₁ < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2.1
            omega⟩
          ⟨d₂.toNat, by
            have : 0 ≤ d₂ := h.2.2.1
            have : d₂ < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2.2.2
            omega⟩
      else 0 :=
  rfl

@[grind =]
theorem extend3DYZ_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    extend3DYZ n f x d₁ d₂ =
      if h : 0 ≤ d₁ ∧ d₁ < (2 ^ n : ℤ) ∧ 0 ≤ d₂ ∧ d₂ < (2 ^ n : ℤ) then
        f x
          ⟨d₁.toNat, by
            have : 0 ≤ d₁ := h.1
            have : d₁ < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2.1
            omega⟩
          ⟨d₂.toNat, by
            have : 0 ≤ d₂ := h.2.2.1
            have : d₂ < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2.2.2
            omega⟩
      else 0 :=
  rfl

@[simp]
theorem extend3DYZ_natCast (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y z : Fin (2 ^ n)) :
    extend3DYZ n f x (y.1 : ℤ) (z.1 : ℤ) = f x y z := by
  have hy : 0 ≤ (y.1 : ℤ) ∧ (y.1 : ℤ) < (2 ^ n : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast y.isLt⟩
  have hz : 0 ≤ (z.1 : ℤ) ∧ (z.1 : ℤ) < (2 ^ n : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast z.isLt⟩
  simp [extend3DYZ_apply, hy.1, hy.2, hz.1, hz.2]

theorem extend3DYZ_eq_zero_of_lt₁ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) {d₁ : ℤ} (d₂ : ℤ) (hd₁ : d₁ < 0) :
    extend3DYZ n f x d₁ d₂ = 0 := by
  simp [extend3DYZ_apply, not_le.mpr hd₁]

theorem extend3DYZ_eq_zero_of_ge₁ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) {d₁ : ℤ} (d₂ : ℤ) (hd₁ : (2 ^ n : ℤ) ≤ d₁) :
    extend3DYZ n f x d₁ d₂ = 0 := by
  simp [extend3DYZ_apply, not_lt.mpr hd₁]

theorem extend3DYZ_eq_zero_of_lt₂ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) (d₁ : ℤ) {d₂ : ℤ} (hd₂ : d₂ < 0) :
    extend3DYZ n f x d₁ d₂ = 0 := by
  simp [extend3DYZ_apply, not_le.mpr hd₂]

theorem extend3DYZ_eq_zero_of_ge₂ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) (d₁ : ℤ) {d₂ : ℤ} (hd₂ : (2 ^ n : ℤ) ≤ d₂) :
    extend3DYZ n f x d₁ d₂ = 0 := by
  simp [extend3DYZ_apply, not_lt.mpr hd₂]

/-- Restricting `extend3DYZ` to a fixed integer $z$-slice `z : Fin (2 ^ n)` recovers the 2D grid
extension `extend2D`. -/
theorem extend3DYZ_eq_extend2D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x : Fin (2 ^ n)) (d₁ : ℤ) (z : Fin (2 ^ n)) :
    extend3DYZ n f x d₁ (z.1 : ℤ) = extend2D n (fun x' y' ↦ f x' y' z) x d₁ := by
  have hz : 0 ≤ (z.1 : ℤ) ∧ (z.1 : ℤ) < (2 ^ n : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast z.isLt⟩
  rw [extend3DYZ_apply, extend2D_apply]
  by_cases h1 : 0 ≤ d₁ ∧ d₁ < (2 ^ n : ℤ)
  · simp only [h1.1, h1.2, hz.1, hz.2, and_self, ↓reduceDIte]
    congr 1
  · have hnot : ¬ (0 ≤ d₁ ∧ d₁ < (2 ^ n : ℤ) ∧ 0 ≤ (z.1 : ℤ) ∧ (z.1 : ℤ) < (2 ^ n : ℤ)) :=
      fun h ↦ h1 ⟨h.1, h.2.1⟩
    simp only [hnot, h1, ↓reduceDIte]

/-- Single-dodecant 3D discrete John transform:
$\tilde f(s_1 \mid s_2 \mid d_1 \mid d_2) =
\sum_{u < 2^n} f(u, l^n_{s_1}(u) + d_1, l^n_{s_2}(u) + d_2)$. -/
def djt3D (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) : G :=
  ∑ u : Fin (2 ^ n), f u ((discreteLine n s₁.1 u.1 : ℕ) + d₁) ((discreteLine n s₂.1 u.1 : ℕ) + d₂)

/-- Definitional formula for `Papers.arxiv_2501_13664.djt3D`. -/
theorem djt3D_def (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n f s₁ s₂ d₁ d₂ =
      ∑ u : Fin (2 ^ n),
        f u ((discreteLine n s₁.1 u.1 : ℕ) + d₁) ((discreteLine n s₂.1 u.1 : ℕ) + d₂) :=
  rfl

@[grind =]
theorem djt3D_apply (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n f s₁ s₂ d₁ d₂ =
      ∑ u : Fin (2 ^ n),
        f u ((discreteLine n s₁.1 u.1 : ℕ) + d₁) ((discreteLine n s₂.1 u.1 : ℕ) + d₂) :=
  rfl

/-- Bit-vector form of `djt3D` matching
$\sum_{\mathbf{u} \in \mathbb{Z}_2^n} f(\lambda(\mathbf{u}), l^n_{s_1}(\mathbf{u}) + d_1,
l^n_{s_2}(\mathbf{u}) + d_2)$. -/
theorem djt3D_bitVec (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n f s₁ s₂ d₁ d₂ =
      ∑ u : Fin n → Fin 2,
        f (binDecodeEquiv n u) ((discreteLine n s₁.1 (binDecode n u) : ℕ) + d₁)
          ((discreteLine n s₂.1 (binDecode n u) : ℕ) + d₂) := by
  rw [djt3D_apply]
  symm
  exact Fintype.sum_equiv (binDecodeEquiv n) _ _ fun u ↦ by simp

@[simp]
theorem djt3D_zero (n : ℕ) (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n (fun _ _ _ ↦ (0 : G)) s₁ s₂ d₁ d₂ = 0 := by
  simp [djt3D_apply]

theorem djt3D_add (n : ℕ) (f g : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n (fun x y z ↦ f x y z + g x y z) s₁ s₂ d₁ d₂ =
      djt3D n f s₁ s₂ d₁ d₂ + djt3D n g s₁ s₂ d₁ d₂ := by
  simp [djt3D_apply, Finset.sum_add_distrib]

/-- Setting `s₂ = 0` reduces `djt3D` to a 2D DRT along the `(x, y)` slice at fixed `d₂`. -/
theorem djt3D_zero_s2_eq_drt2D (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n f s₁ 0 d₁ d₂ = drt2D n (fun x y ↦ f x y d₂) s₁ d₁ := by
  rw [djt3D_apply, drt2D_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

/-- Setting `s₁ = 0` reduces `djt3D` to a 2D DRT along the `(x, z)` slice at fixed `d₁`. -/
theorem djt3D_zero_s1_eq_drt2D (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3D n f 0 s₂ d₁ d₂ = drt2D n (fun x z ↦ f x d₁ z) s₂ d₂ := by
  rw [djt3D_apply, drt2D_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

/-- Finite-grid single-dodecant 3D DJT on `f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G`
zero-padded outside `[0, 2^n)^3`. -/
def djt3DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) : G :=
  djt3D n (extend3DYZ n f) s₁ s₂ d₁ d₂

/-- Definitional formula for `Papers.arxiv_2501_13664.djt3DGrid`. -/
theorem djt3DGrid_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3DGrid n f s₁ s₂ d₁ d₂ = djt3D n (extend3DYZ n f) s₁ s₂ d₁ d₂ :=
  rfl

@[grind =]
theorem djt3DGrid_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3DGrid n f s₁ s₂ d₁ d₂ = djt3D n (extend3DYZ n f) s₁ s₂ d₁ d₂ :=
  rfl

theorem djt3DGrid_eq_zero_of_lt₁ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) {d₁ : ℤ} (d₂ : ℤ) (hd₁ : d₁ < -(s₁.1 : ℤ)) :
    djt3DGrid n f s₁ s₂ d₁ d₂ = 0 := by
  rw [djt3DGrid_apply, djt3D_apply]
  refine Finset.sum_eq_zero fun u _ ↦ extend3DYZ_eq_zero_of_lt₁ n f u _ ?_
  have h1 : (discreteLine n s₁.1 u.1 : ℤ) ≤ s₁.1 := by
    exact_mod_cast discreteLine_le s₁.isLt u.1
  omega

theorem djt3DGrid_eq_zero_of_ge₁ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) {d₁ : ℤ} (d₂ : ℤ) (hd₁ : (2 ^ n : ℤ) ≤ d₁) :
    djt3DGrid n f s₁ s₂ d₁ d₂ = 0 := by
  rw [djt3DGrid_apply, djt3D_apply]
  refine Finset.sum_eq_zero fun u _ ↦ extend3DYZ_eq_zero_of_ge₁ n f u _ ?_
  omega

theorem djt3DGrid_eq_zero_of_lt₂ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ : ℤ) {d₂ : ℤ} (hd₂ : d₂ < -(s₂.1 : ℤ)) :
    djt3DGrid n f s₁ s₂ d₁ d₂ = 0 := by
  rw [djt3DGrid_apply, djt3D_apply]
  refine Finset.sum_eq_zero fun u _ ↦ extend3DYZ_eq_zero_of_lt₂ n f u _ ?_
  have h2 : (discreteLine n s₂.1 u.1 : ℤ) ≤ s₂.1 := by
    exact_mod_cast discreteLine_le s₂.isLt u.1
  omega

theorem djt3DGrid_eq_zero_of_ge₂ (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ : ℤ) {d₂ : ℤ} (hd₂ : (2 ^ n : ℤ) ≤ d₂) :
    djt3DGrid n f s₁ s₂ d₁ d₂ = 0 := by
  rw [djt3DGrid_apply, djt3D_apply]
  refine Finset.sum_eq_zero fun u _ ↦ extend3DYZ_eq_zero_of_ge₂ n f u _ ?_
  omega

/-- Slice reduction of `djt3DGrid` at `s₂ = 0` and integer `z : Fin (2 ^ n)` to `drt2DGrid`. -/
theorem djt3DGrid_zero_s2_eq_drt2DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ : Fin (2 ^ n)) (d₁ : ℤ) (z : Fin (2 ^ n)) :
    djt3DGrid n f s₁ 0 d₁ (z.1 : ℤ) = drt2DGrid n (fun x y ↦ f x y z) s₁ d₁ := by
  rw [djt3DGrid_apply, djt3D_zero_s2_eq_drt2D, drt2DGrid_apply, drt2D_apply, drt2D_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact extend3DYZ_eq_extend2D n f u _ z

/-- Exact algebraic injectivity of single-dodecant `djt3DGrid` over `[AddCommGroup G]`,
even using only horizontal rays (`s₂ = 0`, `0 ≤ d₂ < N`) and `-(s₁ : ℤ) ≤ d₁ < N`. -/
theorem djt3DGrid_injective {G : Type*} [AddCommGroup G] (n : ℕ)
    {f g : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G}
    (hdjt : ∀ (s₁ : Fin (2 ^ n)) (d₁ : ℤ) (z : Fin (2 ^ n)),
      -(s₁.1 : ℤ) ≤ d₁ → d₁ < (2 ^ n : ℤ) →
        djt3DGrid n f s₁ 0 d₁ (z.1 : ℤ) = djt3DGrid n g s₁ 0 d₁ (z.1 : ℤ)) :
    f = g := by
  ext x y z
  have hslice : (fun x' y' ↦ f x' y' z) = (fun x' y' ↦ g x' y' z) := by
    refine drt2DGrid_injective n fun s₁ d₁ hs₁ hd₁ ↦ ?_
    rw [← djt3DGrid_zero_s2_eq_drt2DGrid, ← djt3DGrid_zero_s2_eq_drt2DGrid]
    by_cases hge : -(s₁.1 : ℤ) ≤ d₁
    · exact hdjt s₁ d₁ z hge hd₁
    · have hlt : d₁ < -(s₁.1 : ℤ) := Int.lt_of_not_ge hge
      rw [djt3DGrid_eq_zero_of_lt₁ n f s₁ 0 (z.1 : ℤ) hlt,
        djt3DGrid_eq_zero_of_lt₁ n g s₁ 0 (z.1 : ℤ) hlt]
  exact congrFun (congrFun hslice x) y

end ForwardDJT3D

/-! ### Multiscale Partial Stages and Algorithm 3 (`basicDJT3D`) -/

section MultiscaleDJT3D

variable {G : Type*} [AddCommMonoid G]

/-- Stage-`m` partial 3D DJT for `m ≤ n`:
$\tilde f^m(\mathbf{v} \mid \mathbf{s}_1 \mid \mathbf{s}_2 \mid d_1 \mid d_2) =
\sum_{\mathbf{u} \in \mathbb{Z}_2^m}
f(\lambda(\mathbf{u}, \mathbf{v}), l^m_{\lambda(\mathbf{s}_1)}(\mathbf{u}) + d_1,
l^m_{\lambda(\mathbf{s}_2)}(\mathbf{u}) + d_2)$. -/
def djt3DPartial (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d₁ d₂ : ℤ) : G :=
  ∑ u : Fin (2 ^ m),
    let x : Fin (2 ^ n) :=
      ⟨u.1 + 2 ^ m * v.1, by
        have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
        have hlt := ((dyadicSplitEquiv m (n - m)).symm (u, v)).isLt
        simpa [hsum] using hlt⟩
    f x ((discreteLine m s₁.1 u.1 : ℕ) + d₁) ((discreteLine m s₂.1 u.1 : ℕ) + d₂)

/-- Definitional formula for `Papers.arxiv_2501_13664.djt3DPartial`. -/
theorem djt3DPartial_def (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d₁ d₂ : ℤ) :
    djt3DPartial n m hm f s₁ s₂ v d₁ d₂ =
      ∑ u : Fin (2 ^ m),
        let x : Fin (2 ^ n) :=
          ⟨u.1 + 2 ^ m * v.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u, v)).isLt
            simpa [hsum] using hlt⟩
        f x ((discreteLine m s₁.1 u.1 : ℕ) + d₁) ((discreteLine m s₂.1 u.1 : ℕ) + d₂) :=
  rfl

@[grind =]
theorem djt3DPartial_apply (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d₁ d₂ : ℤ) :
    djt3DPartial n m hm f s₁ s₂ v d₁ d₂ =
      ∑ u : Fin (2 ^ m),
        let x : Fin (2 ^ n) :=
          ⟨u.1 + 2 ^ m * v.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u, v)).isLt
            simpa [hsum] using hlt⟩
        f x ((discreteLine m s₁.1 u.1 : ℕ) + d₁) ((discreteLine m s₂.1 u.1 : ℕ) + d₂) :=
  rfl

/-- At stage `m = 0`, `djt3DPartial` equals the input function `f`. -/
@[simp]
theorem djt3DPartial_zero (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (v : Fin (2 ^ (n - 0))) (d₁ d₂ : ℤ) :
    djt3DPartial n 0 (Nat.zero_le n) f 0 0 v d₁ d₂ = f ⟨v.1, v.isLt⟩ d₁ d₂ := by
  simp [djt3DPartial_apply]

/-- At stage `m = n`, `djt3DPartial` agrees with the full single-dodecant `djt3D`. -/
theorem djt3DPartial_self (n : ℕ) (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (v : Fin (2 ^ (n - n))) (d₁ d₂ : ℤ) :
    djt3DPartial n n le_rfl f s₁ s₂ v d₁ d₂ = djt3D n f s₁ s₂ d₁ d₂ := by
  have hv : v.1 = 0 := by
    have hlt := v.isLt
    have hpow : 2 ^ (n - n) = 1 := by simp
    omega
  simp only [djt3DPartial_apply, djt3D_apply, hv, mul_zero, add_zero]

private def dyadicSuccDJTEquiv (m : ℕ) : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m) × Fin 2 where
  toFun x :=
    (⟨x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
     ⟨x.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact x.isLt)⟩)
  invFun p := ⟨p.1.1 + 2 ^ m * p.2.1, by
    have h1 := p.1.isLt
    have h2 : p.2.1 = 0 ∨ p.2.1 = 1 := by omega
    rw [pow_succ']
    rcases h2 with h | h <;> simp [h] <;> omega⟩
  left_inv x := by
    ext
    simp only
    rw [add_comm, Nat.div_add_mod]
  right_inv p := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have h1 := p.1.isLt
    ext <;> simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1]

private theorem dyadicDJT_idx_lt {n m : ℕ} (hm : m + 1 ≤ n)
    (u : Fin (2 ^ m)) (c : Fin 2) (v : Fin (2 ^ (n - (m + 1)))) :
    (u.1 + 2 ^ m * c.1) + 2 ^ (m + 1) * v.1 < 2 ^ n := by
  have hu := u.isLt
  have hc : c.1 < 2 := c.isLt
  have hv := v.isLt
  have h1 : u.1 + 2 ^ m * c.1 < 2 ^ (m + 1) := by rw [pow_succ']; nlinarith
  have hpow : 2 ^ n = 2 ^ (m + 1) * 2 ^ (n - (m + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc
    (u.1 + 2 ^ m * c.1) + 2 ^ (m + 1) * v.1
        < 2 ^ (m + 1) + 2 ^ (m + 1) * v.1 := Nat.add_lt_add_right h1 _
    _ = 2 ^ (m + 1) * (v.1 + 1) := by ring
    _ ≤ 2 ^ (m + 1) * 2 ^ (n - (m + 1)) := Nat.mul_le_mul_left _ hv
    _ = 2 ^ n := hpow.symm

private lemma djt3DPartial_split_step (n m : ℕ) (hm : m + 1 ≤ n)
    (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (b₁ b₂ : Fin 2) (σ₁ σ₂ : Fin (2 ^ m)) (v : Fin (2 ^ (n - (m + 1)))) (d₁ d₂ : ℤ)
    (c : Fin 2) :
    let s₁' : Fin (2 ^ (m + 1)) := ⟨b₁.1 + 2 * σ₁.1, by
      have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩
    let s₂' : Fin (2 ^ (m + 1)) := ⟨b₂.1 + 2 * σ₂.1, by
      have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩
    let vc : Fin (2 ^ (n - m)) := ⟨c.1 + 2 * v.1, by
      have hc := c.isLt; have hv := v.isLt
      have hpow : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
        rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']
      omega⟩
    (∑ u : Fin (2 ^ m),
      f ⟨(u.1 + 2 ^ m * c.1) + 2 ^ (m + 1) * v.1, dyadicDJT_idx_lt hm u c v⟩
        ((discreteLine (m + 1) s₁'.1 (u.1 + 2 ^ m * c.1) : ℕ) + d₁)
        ((discreteLine (m + 1) s₂'.1 (u.1 + 2 ^ m * c.1) : ℕ) + d₂)) =
      djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ vc
        (d₁ + c.1 * (b₁.1 + σ₁.1)) (d₂ + c.1 * (b₂.1 + σ₂.1)) := by
  intro s₁' s₂' vc
  rw [djt3DPartial_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hl1 : discreteLine (m + 1) (b₁.1 + 2 * σ₁.1) (u.1 + 2 ^ m * c.1) =
      discreteLine m σ₁.1 u.1 + c.1 * (b₁.1 + σ₁.1) :=
    discreteLine_step_bit m b₁.1 σ₁.1 u.1 c.1 b₁.isLt c.isLt u.isLt
  have hl2 : discreteLine (m + 1) (b₂.1 + 2 * σ₂.1) (u.1 + 2 ^ m * c.1) =
      discreteLine m σ₂.1 u.1 + c.1 * (b₂.1 + σ₂.1) :=
    discreteLine_step_bit m b₂.1 σ₂.1 u.1 c.1 b₂.isLt c.isLt u.isLt
  have hx : (u.1 + 2 ^ m * c.1) + 2 ^ (m + 1) * v.1 = u.1 + 2 ^ m * vc.1 := by
    simp only [vc, pow_succ']; ring
  have hd1 : ((discreteLine (m + 1) s₁'.1 (u.1 + 2 ^ m * c.1) : ℕ) : ℤ) + d₁ =
      ((discreteLine m σ₁.1 u.1 : ℕ) : ℤ) + (d₁ + c.1 * (b₁.1 + σ₁.1)) := by
    simp only [s₁', hl1]; push_cast; ring
  have hd2 : ((discreteLine (m + 1) s₂'.1 (u.1 + 2 ^ m * c.1) : ℕ) : ℤ) + d₂ =
      ((discreteLine m σ₂.1 u.1 : ℕ) : ℤ) + (d₂ + c.1 * (b₂.1 + σ₂.1)) := by
    simp only [s₂', hl2]; push_cast; ring
  rw [hd1, hd2]
  congr 1
  exact Fin.ext hx

/-- Two-term multiscale stage transition recurrence for 3D DJT:
$\tilde f^{m+1}(\mathbf{v} \mid b_1, \boldsymbol{\sigma}_1 \mid b_2, \boldsymbol{\sigma}_2 \mid
d_1 \mid d_2) =
\tilde f^m(0, \mathbf{v} \mid \boldsymbol{\sigma}_1 \mid \boldsymbol{\sigma}_2 \mid d_1 \mid d_2)
+ \tilde f^m(1, \mathbf{v} \mid \boldsymbol{\sigma}_1 \mid \boldsymbol{\sigma}_2 \mid
d_1 + b_1 + \lambda(\boldsymbol{\sigma}_1) \mid d_2 + b_2 + \lambda(\boldsymbol{\sigma}_2))$. -/
theorem djt3DPartial_succ (n m : ℕ) (hm : m + 1 ≤ n)
    (f : Fin (2 ^ n) → ℤ → ℤ → G)
    (b₁ b₂ : Fin 2) (σ₁ σ₂ : Fin (2 ^ m)) (v : Fin (2 ^ (n - (m + 1)))) (d₁ d₂ : ℤ) :
    let s₁' : Fin (2 ^ (m + 1)) := ⟨b₁.1 + 2 * σ₁.1, by
      have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩
    let s₂' : Fin (2 ^ (m + 1)) := ⟨b₂.1 + 2 * σ₂.1, by
      have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩
    let v₀ : Fin (2 ^ (n - m)) := ⟨2 * v.1, dblFin0_lt hm v⟩
    let v₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v.1, dblFin1_lt hm v⟩
    djt3DPartial n (m + 1) hm f s₁' s₂' v d₁ d₂ =
      djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₀ d₁ d₂ +
        djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁
          (d₁ + b₁.1 + σ₁.1) (d₂ + b₂.1 + σ₂.1) := by
  intro s₁' s₂' v₀ v₁
  rw [djt3DPartial_apply]
  have hsum :
      (∑ u : Fin (2 ^ (m + 1)),
        f ⟨u.1 + 2 ^ (m + 1) * v.1, by
            have hadd : m + 1 + (n - (m + 1)) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv (m + 1) (n - (m + 1))).symm (u, v)).isLt
            simpa [hadd] using hlt⟩
          ((discreteLine (m + 1) s₁'.1 u.1 : ℕ) + d₁)
          ((discreteLine (m + 1) s₂'.1 u.1 : ℕ) + d₂)) =
      ∑ p : Fin (2 ^ m) × Fin 2,
        f ⟨(p.1.1 + 2 ^ m * p.2.1) + 2 ^ (m + 1) * v.1, dyadicDJT_idx_lt hm p.1 p.2 v⟩
          ((discreteLine (m + 1) s₁'.1 (p.1.1 + 2 ^ m * p.2.1) : ℕ) + d₁)
          ((discreteLine (m + 1) s₂'.1 (p.1.1 + 2 ^ m * p.2.1) : ℕ) + d₂) := by
    refine Fintype.sum_equiv (dyadicSuccDJTEquiv m) _ _ fun u ↦ ?_
    have hv : ((dyadicSuccDJTEquiv m u).1.1 + 2 ^ m * (dyadicSuccDJTEquiv m u).2.1) = u.1 :=
      congrArg Fin.val ((dyadicSuccDJTEquiv m).left_inv u)
    simp only [hv]
  rw [hsum, Fintype.sum_prod_type_right]
  dsimp only
  rw [Fin.sum_univ_two]
  have h0 := djt3DPartial_split_step n m hm f b₁ b₂ σ₁ σ₂ v d₁ d₂ 0
  have h1 := djt3DPartial_split_step n m hm f b₁ b₂ σ₁ σ₂ v d₁ d₂ 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    at h0 h1
  have h0' : (∑ u : Fin (2 ^ m),
      f ⟨(u.1 + 2 ^ m * (0 : Fin 2).1) + 2 ^ (m + 1) * v.1, dyadicDJT_idx_lt hm u 0 v⟩
        ((discreteLine (m + 1) s₁'.1 (u.1 + 2 ^ m * (0 : Fin 2).1) : ℕ) + d₁)
        ((discreteLine (m + 1) s₂'.1 (u.1 + 2 ^ m * (0 : Fin 2).1) : ℕ) + d₂)) =
      djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₀ d₁ d₂ := by
    simpa [s₁', s₂', v₀] using h0
  have h1' : (∑ u : Fin (2 ^ m),
      f ⟨(u.1 + 2 ^ m * (1 : Fin 2).1) + 2 ^ (m + 1) * v.1, dyadicDJT_idx_lt hm u 1 v⟩
        ((discreteLine (m + 1) s₁'.1 (u.1 + 2 ^ m * (1 : Fin 2).1) : ℕ) + d₁)
        ((discreteLine (m + 1) s₂'.1 (u.1 + 2 ^ m * (1 : Fin 2).1) : ℕ) + d₂)) =
      djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁
        (d₁ + (b₁.1 + σ₁.1)) (d₂ + (b₂.1 + σ₂.1)) := by
    simpa [s₁', s₂', v₁] using h1
  rw [h0', h1']
  have ha1 : djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁
      (d₁ + (b₁.1 + σ₁.1)) (d₂ + (b₂.1 + σ₂.1)) =
      djt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁
        (d₁ + b₁.1 + σ₁.1) (d₂ + b₂.1 + σ₂.1) := by
    congr 1 <;> ring
  rw [ha1]

/-- Stage-`m` bit-packed index bijection for Algorithm 3 (`main.tex:555, 584–594`):
packs `(v, s₁, s₂) : Fin (2 ^ (n - m)) × Fin (2 ^ m) × Fin (2 ^ m)` into `Fin (2 ^ (n + m))`
via `v + 2 ^ (n - m) * s₁ + 2 ^ n * s₂`. -/
def djtPackEquiv (n m : ℕ) (hm : m ≤ n) :
    Fin (2 ^ (n - m)) × Fin (2 ^ m) × Fin (2 ^ m) ≃ Fin (2 ^ (n + m)) where
  toFun t := ⟨t.1.1 + 2 ^ (n - m) * t.2.1.1 + 2 ^ n * t.2.2.1, by
    have hv := t.1.isLt
    have hs1 := t.2.1.isLt
    have hs2 := t.2.2.isLt
    have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have hlow : t.1.1 + 2 ^ (n - m) * t.2.1.1 < 2 ^ n := by nlinarith
    have hpow2 : 2 ^ (n + m) = 2 ^ n * 2 ^ m := pow_add 2 n m
    calc
      t.1.1 + 2 ^ (n - m) * t.2.1.1 + 2 ^ n * t.2.2.1
          < 2 ^ n + 2 ^ n * t.2.2.1 := Nat.add_lt_add_right hlow _
      _ = 2 ^ n * (t.2.2.1 + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ hs2
      _ = 2 ^ (n + m) := hpow2.symm⟩
  invFun x :=
    (⟨x.1 % 2 ^ (n - m), Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
     ⟨(x.1 / 2 ^ (n - m)) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
     ⟨x.1 / 2 ^ n, by
       have hx : x.1 < 2 ^ n * 2 ^ m := by rw [← pow_add]; exact x.isLt
       exact Nat.div_lt_of_lt_mul hx⟩)
  left_inv t := by
    have hv := t.1.isLt
    have hs1 := t.2.1.isLt
    have hpos1 : 0 < 2 ^ (n - m) := Nat.two_pow_pos (n - m)
    have hpos2 : 0 < 2 ^ n := Nat.two_pow_pos n
    have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
    have hlow : t.1.1 + 2 ^ (n - m) * t.2.1.1 < 2 ^ n := by nlinarith
    have hsplit : t.1.1 + 2 ^ (n - m) * t.2.1.1 + 2 ^ n * t.2.2.1 =
        t.1.1 + 2 ^ (n - m) * (t.2.1.1 + 2 ^ m * t.2.2.1) := by
      rw [hpow]; ring
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    · apply Prod.ext
      · apply Fin.ext
        dsimp only
        rw [hsplit, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt hv, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs1]
      · apply Fin.ext
        dsimp only
        rw [Nat.add_mul_div_left _ _ hpos2, Nat.div_eq_of_lt hlow, zero_add]
  right_inv x := by
    have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
    have hdiv1 : x.1 / 2 ^ (n - m) / 2 ^ m = x.1 / 2 ^ n := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
    have hmod1 : (x.1 / 2 ^ (n - m)) % 2 ^ m * 2 ^ (n - m) +
        (x.1 / 2 ^ n) * 2 ^ n = (x.1 / 2 ^ (n - m)) * 2 ^ (n - m) := by
      have hd := Nat.div_add_mod (x.1 / 2 ^ (n - m)) (2 ^ m)
      calc
        (x.1 / 2 ^ (n - m)) % 2 ^ m * 2 ^ (n - m) + (x.1 / 2 ^ n) * 2 ^ n
            = (x.1 / 2 ^ (n - m)) % 2 ^ m * 2 ^ (n - m) +
              (x.1 / 2 ^ (n - m) / 2 ^ m) * (2 ^ m * 2 ^ (n - m)) := by
              rw [hdiv1, hpow, mul_comm (2 ^ (n - m)) (2 ^ m)]
        _ = (2 ^ m * (x.1 / 2 ^ (n - m) / 2 ^ m) +
              (x.1 / 2 ^ (n - m)) % 2 ^ m) * 2 ^ (n - m) := by ring
        _ = (x.1 / 2 ^ (n - m)) * 2 ^ (n - m) := by rw [hd]
    apply Fin.ext
    dsimp only
    calc
      x.1 % 2 ^ (n - m) + 2 ^ (n - m) * ((x.1 / 2 ^ (n - m)) % 2 ^ m) +
          2 ^ n * (x.1 / 2 ^ n)
          = x.1 % 2 ^ (n - m) +
            ((x.1 / 2 ^ (n - m)) % 2 ^ m * 2 ^ (n - m) + (x.1 / 2 ^ n) * 2 ^ n) := by ring
      _ = x.1 % 2 ^ (n - m) + (x.1 / 2 ^ (n - m)) * 2 ^ (n - m) := by rw [hmod1]
      _ = 2 ^ (n - m) * (x.1 / 2 ^ (n - m)) + x.1 % 2 ^ (n - m) := by ring
      _ = x.1 := Nat.div_add_mod x.1 (2 ^ (n - m))

@[simp, grind =]
theorem djtPackEquiv_apply_val (n m : ℕ) (hm : m ≤ n)
    (t : Fin (2 ^ (n - m)) × Fin (2 ^ m) × Fin (2 ^ m)) :
    (djtPackEquiv n m hm t : ℕ) = t.1.1 + 2 ^ (n - m) * t.2.1.1 + 2 ^ n * t.2.2.1 :=
  rfl

/-- Exact stage-`(m+1)` write-address bijection for Algorithm 3 (`main.tex:592–594`):
`(v, b₁, σ₁, b₂, σ₂) ↦ v + 2^(n-m-1) * b₁ + 2^(n-m) * σ₁ + 2^n * b₂ + 2^(n+1) * σ₂`. -/
def djtWriteEquiv (n m : ℕ) (hm : m + 1 ≤ n) :
    Fin (2 ^ (n - (m + 1))) × Fin 2 × Fin (2 ^ m) × Fin 2 × Fin (2 ^ m) ≃
      Fin (2 ^ (n + (m + 1))) where
  toFun t := djtPackEquiv n (m + 1) hm
    (t.1,
     ⟨t.2.1.1 + 2 * t.2.2.1.1, by
       have h1 := t.2.1.isLt; have h2 := t.2.2.1.isLt; rw [pow_succ']; omega⟩,
     ⟨t.2.2.2.1.1 + 2 * t.2.2.2.2.1, by
       have h1 := t.2.2.2.1.isLt; have h2 := t.2.2.2.2.isLt; rw [pow_succ']; omega⟩)
  invFun x :=
    let p := (djtPackEquiv n (m + 1) hm).symm x
    (p.1,
     ⟨p.2.1.1 % 2, Nat.mod_lt _ (by omega)⟩,
     ⟨p.2.1.1 / 2, by
       have hp := p.2.1.isLt
       have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
       omega⟩,
     ⟨p.2.2.1 % 2, Nat.mod_lt _ (by omega)⟩,
     ⟨p.2.2.1 / 2, by
       have hp := p.2.2.isLt
       have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
       omega⟩)
  left_inv t := by
    have hb1 : t.2.1.1 + 2 * t.2.2.1.1 < 2 ^ (m + 1) := by
      have h1 := t.2.1.isLt; have h2 := t.2.2.1.isLt; rw [pow_succ']; omega
    have hb2 : t.2.2.2.1.1 + 2 * t.2.2.2.2.1 < 2 ^ (m + 1) := by
      have h1 := t.2.2.2.1.isLt; have h2 := t.2.2.2.2.isLt; rw [pow_succ']; omega
    have hx : (djtPackEquiv n (m + 1) hm).symm (djtPackEquiv n (m + 1) hm
        (t.1, ⟨t.2.1.1 + 2 * t.2.2.1.1, hb1⟩, ⟨t.2.2.2.1.1 + 2 * t.2.2.2.2.1, hb2⟩)) =
        (t.1, ⟨t.2.1.1 + 2 * t.2.2.1.1, hb1⟩, ⟨t.2.2.2.1.1 + 2 * t.2.2.2.2.1, hb2⟩) :=
      (djtPackEquiv n (m + 1) hm).left_inv _
    ext
    · simp [hx]
    · have h1 := t.2.1.isLt
      simp [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · have h1 := t.2.1.isLt
      simp [hx, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt h1]
    · have h1 := t.2.2.2.1.isLt
      simp [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · have h1 := t.2.2.2.1.isLt
      simp [hx, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt h1]
  right_inv x := by
    apply Fin.ext
    have hp1 : ((djtPackEquiv n (m + 1) hm).symm x).2.1.1 % 2 +
        2 * (((djtPackEquiv n (m + 1) hm).symm x).2.1.1 / 2) =
        ((djtPackEquiv n (m + 1) hm).symm x).2.1.1 := by
      rw [add_comm, Nat.div_add_mod]
    have hp2 : ((djtPackEquiv n (m + 1) hm).symm x).2.2.1 % 2 +
        2 * (((djtPackEquiv n (m + 1) hm).symm x).2.2.1 / 2) =
        ((djtPackEquiv n (m + 1) hm).symm x).2.2.1 := by
      rw [add_comm, Nat.div_add_mod]
    have hpack : (djtPackEquiv n (m + 1) hm ((djtPackEquiv n (m + 1) hm).symm x) : ℕ) = x.1 :=
      congrArg Fin.val ((djtPackEquiv n (m + 1) hm).right_inv x)
    simp only [djtPackEquiv_apply_val] at hpack ⊢
    rw [hp1, hp2, hpack]

@[simp, grind =]
theorem djtWriteEquiv_apply_val (n m : ℕ) (hm : m + 1 ≤ n)
    (t : Fin (2 ^ (n - (m + 1))) × Fin 2 × Fin (2 ^ m) × Fin 2 × Fin (2 ^ m)) :
    (djtWriteEquiv n m hm t : ℕ) =
      t.1.1 + 2 ^ (n - (m + 1)) * (t.2.1.1 + 2 * t.2.2.1.1) +
        2 ^ n * (t.2.2.2.1.1 + 2 * t.2.2.2.2.1) := by
  simp [djtWriteEquiv, djtPackEquiv_apply_val]

/-- Packed index embedding into `Fin (2 ^ (2 * n))` at stage `m ≤ n`. -/
def djtPackIdx (n m : ℕ) (hm : m ≤ n)
    (t : Fin (2 ^ (n - m)) × Fin (2 ^ m) × Fin (2 ^ m)) : Fin (2 ^ (2 * n)) :=
  Fin.castLE (Nat.pow_le_pow_right (by omega) (by omega)) (djtPackEquiv n m hm t)

@[simp, grind =]
theorem djtPackIdx_val (n m : ℕ) (hm : m ≤ n)
    (t : Fin (2 ^ (n - m)) × Fin (2 ^ m) × Fin (2 ^ m)) :
    (djtPackIdx n m hm t : ℕ) = t.1.1 + 2 ^ (n - m) * t.2.1.1 + 2 ^ n * t.2.2.1 := by
  simp [djtPackIdx, djtPackEquiv_apply_val]

/-- Clamped buffer read for `basicDJT3D`: returns `0` whenever `d₁ ≥ 2N` or `d₂ ≥ 2N`
(`main.tex:586–590`). -/
def readClampDJT3D (n : ℕ)
    (buf : Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G)
    (idx : Fin (2 ^ (2 * n))) (d₁ d₂ : ℕ) : G :=
  if h : d₁ < 2 * 2 ^ n ∧ d₂ < 2 * 2 ^ n then buf idx ⟨d₁, h.1⟩ ⟨d₂, h.2⟩ else 0

@[grind =]
theorem readClampDJT3D_apply (n : ℕ)
    (buf : Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G)
    (idx : Fin (2 ^ (2 * n))) (d₁ d₂ : ℕ) :
    readClampDJT3D n buf idx d₁ d₂ =
      if h : d₁ < 2 * 2 ^ n ∧ d₂ < 2 * 2 ^ n then buf idx ⟨d₁, h.1⟩ ⟨d₂, h.2⟩ else 0 :=
  rfl

/-- Initial `N^2 × 2N × 2N` buffer for `basicDJT3D` (`main.tex:573–574`): places `f(x, y, z)` at
`(x, N + y, N + z)` and zeros out all other entries. -/
def initDJT3DBuffer (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G :=
  fun idx d₁ d₂ ↦
    if h : idx.1 < 2 ^ n ∧ 2 ^ n ≤ d₁.1 ∧ 2 ^ n ≤ d₂.1 then
      f ⟨idx.1, h.1⟩
        ⟨d₁.1 - 2 ^ n, by have := d₁.isLt; omega⟩
        ⟨d₂.1 - 2 ^ n, by have := d₂.isLt; omega⟩
    else 0

@[grind =]
theorem initDJT3DBuffer_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (idx : Fin (2 ^ (2 * n))) (d₁ d₂ : Fin (2 * 2 ^ n)) :
    initDJT3DBuffer n f idx d₁ d₂ =
      if h : idx.1 < 2 ^ n ∧ 2 ^ n ≤ d₁.1 ∧ 2 ^ n ≤ d₂.1 then
        f ⟨idx.1, h.1⟩
          ⟨d₁.1 - 2 ^ n, by have := d₁.isLt; omega⟩
          ⟨d₂.1 - 2 ^ n, by have := d₂.isLt; omega⟩
      else 0 :=
  rfl

/-- Single stage update `m → m + 1` of Algorithm 3 (`\label{alg:3DDJT}`, `main.tex:576–603`). -/
def basicDJT3DStep (n m : ℕ) (hm : m + 1 ≤ n)
    (buf : Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G) :
    Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G :=
  fun idx d₁ d₂ ↦
    if hlt : idx.1 < 2 ^ (n + (m + 1)) then
      let t := (djtWriteEquiv n m hm).symm ⟨idx.1, hlt⟩
      let v := t.1; let b₁ := t.2.1; let σ₁ := t.2.2.1
      let b₂ := t.2.2.2.1; let σ₂ := t.2.2.2.2
      let v₀ : Fin (2 ^ (n - m)) := ⟨2 * v.1, dblFin0_lt hm v⟩
      let v₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v.1, dblFin1_lt hm v⟩
      let i₀ := djtPackIdx n m (Nat.le_of_succ_le hm) (v₀, σ₁, σ₂)
      let i₁ := djtPackIdx n m (Nat.le_of_succ_le hm) (v₁, σ₁, σ₂)
      readClampDJT3D n buf i₀ d₁.1 d₂.1 +
        readClampDJT3D n buf i₁ (d₁.1 + σ₁.1 + b₁.1) (d₂.1 + σ₂.1 + b₂.1)
    else 0

/-- Definitional formula for `Papers.arxiv_2501_13664.basicDJT3DStep`. -/
theorem basicDJT3DStep_def (n m : ℕ) (hm : m + 1 ≤ n)
    (buf : Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G) :
    basicDJT3DStep n m hm buf =
      fun idx d₁ d₂ ↦
        if hlt : idx.1 < 2 ^ (n + (m + 1)) then
          let t := (djtWriteEquiv n m hm).symm ⟨idx.1, hlt⟩
          let v := t.1; let b₁ := t.2.1; let σ₁ := t.2.2.1
          let b₂ := t.2.2.2.1; let σ₂ := t.2.2.2.2
          let v₀ : Fin (2 ^ (n - m)) := ⟨2 * v.1, dblFin0_lt hm v⟩
          let v₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v.1, dblFin1_lt hm v⟩
          let i₀ := djtPackIdx n m (Nat.le_of_succ_le hm) (v₀, σ₁, σ₂)
          let i₁ := djtPackIdx n m (Nat.le_of_succ_le hm) (v₁, σ₁, σ₂)
          readClampDJT3D n buf i₀ d₁.1 d₂.1 +
            readClampDJT3D n buf i₁ (d₁.1 + σ₁.1 + b₁.1) (d₂.1 + σ₂.1 + b₂.1)
        else 0 :=
  rfl

/-- Buffer state after `m ≤ n` stages of Algorithm 3 (`basicDJT3D`). -/
def basicDJT3DStage (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    (m : ℕ) → m ≤ n → Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G
  | 0, _ => initDJT3DBuffer n f
  | m + 1, hm => basicDJT3DStep n m hm (basicDJT3DStage n f m (Nat.le_of_succ_le hm))

@[simp]
theorem basicDJT3DStage_zero (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (h0 : 0 ≤ n := Nat.zero_le n) :
    basicDJT3DStage n f 0 h0 = initDJT3DBuffer n f :=
  rfl

@[simp]
theorem basicDJT3DStage_succ (n m : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (hm : m + 1 ≤ n) :
    basicDJT3DStage n f (m + 1) hm =
      basicDJT3DStep n m hm (basicDJT3DStage n f m (Nat.le_of_succ_le hm)) :=
  rfl

/-- Full single-dodecant `basicDJT3D` output, applying `separateS1S2` at
stage `n` to yield the 4D array `(s₁, s₂, d₁, d₂)` of dimensions `N × N × 2N × 2N`. -/
def basicDJT3D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : Fin (2 * 2 ^ n)) : G :=
  basicDJT3DStage n f n le_rfl (djtPackIdx n n le_rfl (0, s₁, s₂)) d₁ d₂

/-- Definitional formula for `Papers.arxiv_2501_13664.basicDJT3D`. -/
theorem basicDJT3D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : Fin (2 * 2 ^ n)) :
    basicDJT3D n f s₁ s₂ d₁ d₂ =
      basicDJT3DStage n f n le_rfl (djtPackIdx n n le_rfl (0, s₁, s₂)) d₁ d₂ :=
  rfl

private theorem basicDJT3DStep_pack (n m : ℕ) (hm : m + 1 ≤ n)
    (buf : Fin (2 ^ (2 * n)) → Fin (2 * 2 ^ n) → Fin (2 * 2 ^ n) → G)
    (v : Fin (2 ^ (n - (m + 1)))) (b₁ b₂ : Fin 2) (σ₁ σ₂ : Fin (2 ^ m))
    (d₁ d₂ : Fin (2 * 2 ^ n)) :
    let s₁' : Fin (2 ^ (m + 1)) := ⟨b₁.1 + 2 * σ₁.1, by
      have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩
    let s₂' : Fin (2 ^ (m + 1)) := ⟨b₂.1 + 2 * σ₂.1, by
      have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩
    let hm' := Nat.le_of_succ_le hm
    let v₀ : Fin (2 ^ (n - m)) := ⟨2 * v.1, dblFin0_lt hm v⟩
    let v₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v.1, dblFin1_lt hm v⟩
    basicDJT3DStep n m hm buf (djtPackIdx n (m + 1) hm (v, s₁', s₂')) d₁ d₂ =
      readClampDJT3D n buf (djtPackIdx n m hm' (v₀, σ₁, σ₂)) d₁.1 d₂.1 +
        readClampDJT3D n buf (djtPackIdx n m hm' (v₁, σ₁, σ₂))
          (d₁.1 + σ₁.1 + b₁.1) (d₂.1 + σ₂.1 + b₂.1) := by
  intro s₁' s₂' hm' v₀ v₁
  have hlt : (djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ) < 2 ^ (n + (m + 1)) :=
    (djtPackEquiv n (m + 1) hm (v, s₁', s₂')).isLt
  have hwrite : (djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩ = (v, b₁, σ₁, b₂, σ₂) :=
    (djtWriteEquiv n m hm).symm_apply_eq.mpr (Fin.ext (by
      simp [djtPackIdx_val, djtWriteEquiv_apply_val, s₁', s₂']))
  have hfst : ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).1 = v :=
    congrArg (fun x ↦ x.1) hwrite
  have hb1 : ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).2.1.1 = b₁.1 :=
    congrArg (fun x ↦ x.2.1.1) hwrite
  have hs1 : ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).2.2.1 = σ₁ :=
    congrArg (fun x ↦ x.2.2.1) hwrite
  have hb2 : ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).2.2.2.1.1 = b₂.1 :=
    congrArg (fun x ↦ x.2.2.2.1.1) hwrite
  have hs2 : ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).2.2.2.2 = σ₂ :=
    congrArg (fun x ↦ x.2.2.2.2) hwrite
  rw [basicDJT3DStep_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hv0 : (⟨2 * ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).1.1,
      dblFin0_lt hm _⟩ : Fin (2 ^ (n - m))) = v₀ :=
    Fin.ext (by dsimp only [v₀]; rw [hfst])
  have hv1 : (⟨1 + 2 * ((djtWriteEquiv n m hm).symm
      ⟨(djtPackIdx n (m + 1) hm (v, s₁', s₂') : ℕ), hlt⟩).1.1,
      dblFin1_lt hm _⟩ : Fin (2 ^ (n - m))) = v₁ :=
    Fin.ext (by dsimp only [v₁]; rw [hfst])
  rw [hv0, hv1, hb1, hs1, hb2, hs2]

/-- Clamped read invariant across all stages `0 ≤ m ≤ n`: at bit-packed coordinates
`v + 2^(n-m) * s₁ + 2^n * s₂`, `readClampDJT3D` on `basicDJT3DStage` agrees identically with
`djt3DPartial n m hm (extend3DYZ n f) s₁ s₂ v (d₁ - N) (d₂ - N)`. -/
theorem readClampDJT3D_basicDJT3DStage_eq (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    ∀ (m : ℕ) (hm : m ≤ n) (s₁ s₂ : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d₁Nat d₂Nat : ℕ),
      readClampDJT3D n (basicDJT3DStage n f m hm) (djtPackIdx n m hm (v, s₁, s₂)) d₁Nat d₂Nat =
        djt3DPartial n m hm (extend3DYZ n f) s₁ s₂ v
          ((d₁Nat : ℤ) - (2 ^ n : ℤ)) ((d₂Nat : ℤ) - (2 ^ n : ℤ)) := by
  intro m hm
  induction m with
  | zero =>
    intro s₁ s₂ v d₁Nat d₂Nat
    have hs1 : s₁ = 0 := Fin.ext (by have := s₁.isLt; simp at this; omega)
    have hs2 : s₂ = 0 := Fin.ext (by have := s₂.isLt; simp at this; omega)
    subst hs1 hs2
    simp only [basicDJT3DStage_zero, djt3DPartial_zero, readClampDJT3D_apply,
      initDJT3DBuffer_apply, extend3DYZ_apply]
    have hidx : (djtPackIdx n 0 (Nat.zero_le n) (v, 0, 0) : ℕ) = v.1 := by
      simp [djtPackIdx_val]
    have hidx_lt : (djtPackIdx n 0 (Nat.zero_le n) (v, 0, 0) : ℕ) < 2 ^ n := by
      rw [hidx]; exact v.isLt
    have hx : (⟨(djtPackIdx n 0 (Nat.zero_le n) (v, 0, 0) : ℕ), hidx_lt⟩ : Fin (2 ^ n)) =
        ⟨v.1, v.isLt⟩ := Fin.ext hidx
    have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
    by_cases hlt : d₁Nat < 2 * 2 ^ n ∧ d₂Nat < 2 * 2 ^ n
    · simp only [hlt.1, hlt.2, and_self, ↓reduceDIte]
      by_cases hge : (djtPackIdx n 0 (Nat.zero_le n) (v, 0, 0) : ℕ) < 2 ^ n ∧
          2 ^ n ≤ d₁Nat ∧ 2 ^ n ≤ d₂Nat
      · have hdz : 0 ≤ (d₁Nat : ℤ) - (2 ^ n : ℤ) ∧ (d₁Nat : ℤ) - (2 ^ n : ℤ) < (2 ^ n : ℤ) ∧
            0 ≤ (d₂Nat : ℤ) - (2 ^ n : ℤ) ∧ (d₂Nat : ℤ) - (2 ^ n : ℤ) < (2 ^ n : ℤ) := by
          rw [hN]; refine ⟨by omega, by omega, by omega, by omega⟩
        simp only [hge.1, hge.2.1, hge.2.2, and_self, ↓reduceDIte, hdz.1, hdz.2.1, hdz.2.2.1,
          hdz.2.2.2, hx]
        congr 1
        · ext
          rw [← Int.ofNat_inj, Int.ofNat_sub hge.2.1, Int.toNat_of_nonneg hdz.1, hN]
        · ext
          rw [← Int.ofNat_inj, Int.ofNat_sub hge.2.2, Int.toNat_of_nonneg hdz.2.2.1, hN]
      · have hnot : ¬ (0 ≤ (d₁Nat : ℤ) - (2 ^ n : ℤ) ∧ (d₁Nat : ℤ) - (2 ^ n : ℤ) < (2 ^ n : ℤ) ∧
            0 ≤ (d₂Nat : ℤ) - (2 ^ n : ℤ) ∧ (d₂Nat : ℤ) - (2 ^ n : ℤ) < (2 ^ n : ℤ)) := by
          rw [hN]; omega
        simp only [hge, hnot, ↓reduceDIte]
    · have hnot : ¬ (0 ≤ (d₁Nat : ℤ) - (2 ^ n : ℤ) ∧ (d₁Nat : ℤ) - (2 ^ n : ℤ) < (2 ^ n : ℤ) ∧
          0 ≤ (d₂Nat : ℤ) - (2 ^ n : ℤ) ∧ (d₂Nat : ℤ) - (2 ^ n : ℤ) < (2 ^ n : ℤ)) := by
        rw [hN]; omega
      simp only [hlt, hnot, ↓reduceDIte]
  | succ m ih =>
    intro s₁ s₂ v d₁Nat d₂Nat
    let b₁ : Fin 2 := ⟨s₁.1 % 2, Nat.mod_lt _ (by omega)⟩
    let σ₁ : Fin (2 ^ m) := ⟨s₁.1 / 2, by
      have hs := s₁.isLt
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      omega⟩
    let b₂ : Fin 2 := ⟨s₂.1 % 2, Nat.mod_lt _ (by omega)⟩
    let σ₂ : Fin (2 ^ m) := ⟨s₂.1 / 2, by
      have hs := s₂.isLt
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      omega⟩
    have hs1_eq : s₁ = ⟨b₁.1 + 2 * σ₁.1, by
        have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩ := by
      ext; dsimp [b₁, σ₁]; omega
    have hs2_eq : s₂ = ⟨b₂.1 + 2 * σ₂.1, by
        have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩ := by
      ext; dsimp [b₂, σ₂]; omega
    by_cases hlt : d₁Nat < 2 * 2 ^ n ∧ d₂Nat < 2 * 2 ^ n
    · simp only [readClampDJT3D_apply, hlt, and_self, ↓reduceDIte, basicDJT3DStage_succ]
      rw [hs1_eq, hs2_eq, basicDJT3DStep_pack]
      let hm' := Nat.le_of_succ_le hm
      let v₀ : Fin (2 ^ (n - m)) := ⟨2 * v.1, dblFin0_lt hm v⟩
      let v₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v.1, dblFin1_lt hm v⟩
      rw [ih hm' σ₁ σ₂ v₀ d₁Nat d₂Nat,
        ih hm' σ₁ σ₂ v₁ (d₁Nat + σ₁.1 + b₁.1) (d₂Nat + σ₂.1 + b₂.1)]
      have hdjt := djt3DPartial_succ n m hm (extend3DYZ n f) b₁ b₂ σ₁ σ₂ v
        ((d₁Nat : ℤ) - (2 ^ n : ℤ)) ((d₂Nat : ℤ) - (2 ^ n : ℤ))
      dsimp only at hdjt
      rw [hdjt]
      congr 1
      congr 1 <;> [push_cast; push_cast] <;> ring
    · simp only [readClampDJT3D_apply, hlt, ↓reduceDIte]
      symm
      rw [djt3DPartial_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
      rcases not_and_or.mp hlt with h1 | h2
      · refine extend3DYZ_eq_zero_of_ge₁ n f _ _ ?_
        rw [hN]; omega
      · refine extend3DYZ_eq_zero_of_ge₂ n f _ _ ?_
        rw [hN]; omega

/-- Exact equivalence between Algorithm 3 (`basicDJT3D`) and the mathematical 3D DJT
`djt3DGrid` at displacements `d₁ = (d₁_buf : ℤ) - 2 ^ n`, `d₂ = (d₂_buf : ℤ) - 2 ^ n`. -/
theorem basicDJT3D_eq_djt3DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : Fin (2 * 2 ^ n)) :
    basicDJT3D n f s₁ s₂ d₁ d₂ =
      djt3DGrid n f s₁ s₂ ((d₁.1 : ℤ) - (2 ^ n : ℤ)) ((d₂.1 : ℤ) - (2 ^ n : ℤ)) := by
  have hclamp : readClampDJT3D n (basicDJT3DStage n f n le_rfl)
      (djtPackIdx n n le_rfl (0, s₁, s₂)) d₁.1 d₂.1 =
      basicDJT3D n f s₁ s₂ d₁ d₂ := by
    rw [readClampDJT3D_apply]
    simp [d₁.isLt, d₂.isLt, basicDJT3D_def]
  rw [← hclamp, readClampDJT3D_basicDJT3DStage_eq n f n le_rfl s₁ s₂ 0 d₁.1 d₂.1]
  exact djt3DPartial_self n (extend3DYZ n f) s₁ s₂ 0 _ _

/-- Exact addition operation count for `basicDJT3D` across stages `m = 0 .. n - 1`
(`main.tex:576–603`): stage `m` performs `4 * N^2 * 2^m * 2 * 2^m * 2 * 2^(n - m - 1) =
8 * N^3 * 2^m` single additions (`f₀ + f₁`). -/
def basicDJT3DOpCount (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, 8 * (2 ^ n) ^ 3 * 2 ^ m

/-- Definitional formula for `Papers.arxiv_2501_13664.basicDJT3DOpCount`. -/
theorem basicDJT3DOpCount_def (n : ℕ) :
    basicDJT3DOpCount n = ∑ m ∈ Finset.range n, 8 * (2 ^ n) ^ 3 * 2 ^ m :=
  rfl

private theorem sum_range_two_pow (n : ℕ) :
    ∑ m ∈ Finset.range n, 2 ^ m = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    omega

/-- Closed-form $O(N^4)$ addition count for `basicDJT3D`: `8 * N^3 * (N - 1)`. -/
theorem basicDJT3DOpCount_eq (n : ℕ) :
    basicDJT3DOpCount n = 8 * (2 ^ n) ^ 3 * (2 ^ n - 1) := by
  rw [basicDJT3DOpCount_def, ← Finset.mul_sum, sum_range_two_pow]

end MultiscaleDJT3D

/-! ### 12-Dodecant Family for 3D DJT (`main.tex:558–560`) -/

section GlobalDJT3D

variable {G : Type*} [AddCommMonoid G]

/-- 12-dodecant 3D discrete John transform applying `basicDJT3D` to each cyclically rotated
volume `(repairedDJTInOrder k).apply f` (`main.tex:558–560`). -/
def globalDJT3D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (k : Fin 12) (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : Fin (2 * 2 ^ n)) : G :=
  basicDJT3D n ((repairedDJTInOrder k).apply f) s₁ s₂ d₁ d₂

/-- Definitional expansion of `Papers.arxiv_2501_13664.globalDJT3D`. -/
theorem globalDJT3D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (k : Fin 12) (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : Fin (2 * 2 ^ n)) :
    globalDJT3D n f k s₁ s₂ d₁ d₂ =
      basicDJT3D n ((repairedDJTInOrder k).apply f) s₁ s₂ d₁ d₂ :=
  rfl

/-- Exact equality between `globalDJT3D` and `djt3DGrid` on `(repairedDJTInOrder k).apply f`. -/
theorem globalDJT3D_eq_djt3DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (k : Fin 12) (s₁ s₂ : Fin (2 ^ n)) (d₁ d₂ : Fin (2 * 2 ^ n)) :
    globalDJT3D n f k s₁ s₂ d₁ d₂ =
      djt3DGrid n ((repairedDJTInOrder k).apply f) s₁ s₂
        ((d₁.1 : ℤ) - (2 ^ n : ℤ)) ((d₂.1 : ℤ) - (2 ^ n : ℤ)) :=
  basicDJT3D_eq_djt3DGrid n ((repairedDJTInOrder k).apply f) s₁ s₂ d₁ d₂

end GlobalDJT3D

end Papers.arxiv_2501_13664
