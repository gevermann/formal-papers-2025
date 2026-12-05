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
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# 3D Multiscale Discrete Radon Transform of Planes and 12-Dodecant Cube Construction

This module formalizes Section 3 of the paper:

1. **Single-dodecant 3D DRT of planes**:
   - `Papers.arxiv_2501_13664.drt3D`: discrete plane summation
     $\tilde f(s_1 \mid s_2 \mid d) = \sum_{u_1, u_2 < 2^n} f(u_1, u_2, l^n_{s_1}(u_1) +
     l^n_{s_2}(u_2) + d)$, together with bit-vector form `drt3D_bitVec` and iterated 2D DRT
     decomposition `drt3D_eq_drt2D_comp`.
   - `Papers.arxiv_2501_13664.extend3D` and `Papers.arxiv_2501_13664.drt3DGrid`: specialization
   to `N × N × N` volumes
     (`N = 2 ^ n`) with exact displacement support `-(s₁ + s₂ : ℤ) ≤ d < N`
     (`drt3DGrid_eq_zero_of_lt`, `drt3DGrid_eq_zero_of_le`).
2. **Multiscale partial stages & Algorithm 1**:
   - `Papers.arxiv_2501_13664.drt3DPartial`: stage-`m` partial transform (`0 ≤ m ≤ n`), with base
   identity
     `drt3DPartial_zero`, final identity `drt3DPartial_self`, and 4-term recurrence
     `drt3DPartial_succ`.
   - `Papers.arxiv_2501_13664.drtPackEquiv` and `Papers.arxiv_2501_13664.drtWriteEquiv`: exact
   index bijections for the
     bit-packed memory layout and write addresses of `basicDRT3D`.
   - `Papers.arxiv_2501_13664.basicDRT3D`: bit-packed `N × N × 3N` buffer computation with
   clamping, proved
     identically equal to `drt3DGrid` at `d = (d_buf : ℤ) - 2 * N` (`basicDRT3D_eq_drt3DGrid`),
     supporting non-zero entries strictly within `2N - s₁ - s₂ ≤ d_buf < 3N`, and requiring
     `3 * N ^ 3 * n` additions (`basicDRT3DOpCount`).
3. **12-dodecant global 3D DRT**:
   - `Papers.arxiv_2501_13664.globalDRT3DWith`: parameterized 12-dodecant tile mosaic on `4N × 4N
   × 3N`.
   - `Papers.arxiv_2501_13664.repairedGlobalDRT3D`: full 12-dodecant hemisphere using
   `repairedDRTInOrder`.
   - `Papers.arxiv_2501_13664.alg2GlobalDRT3DReadOnly` and
   `Papers.arxiv_2501_13664.alg2GlobalDRT3DBuggy`: faithful
     models of verbatim Algorithm 2 (`alg2InOrder` without vs with in-place mutation of `f`).

## Main declarations

* `Papers.arxiv_2501_13664.extend3D`, `Papers.arxiv_2501_13664.drt3D`,
  `Papers.arxiv_2501_13664.drt3DGrid`,
  `Papers.arxiv_2501_13664.drt3D_eq_drt2D_comp`
* `Papers.arxiv_2501_13664.drt3DPartial`, `Papers.arxiv_2501_13664.drt3DPartial_zero`,
  `Papers.arxiv_2501_13664.drt3DPartial_succ`, `Papers.arxiv_2501_13664.drt3DPartial_self`
* `Papers.arxiv_2501_13664.drtPackEquiv`, `Papers.arxiv_2501_13664.drtWriteEquiv`,
  `Papers.arxiv_2501_13664.basicDRT3DStage`,
  `Papers.arxiv_2501_13664.basicDRT3D`, `Papers.arxiv_2501_13664.basicDRT3D_eq_drt3DGrid`,
  `Papers.arxiv_2501_13664.basicDRT3D_eq_zero_of_lt`,
  `Papers.arxiv_2501_13664.basicDRT3DOpCount`
* `Papers.arxiv_2501_13664.globalDRT3DWith`, `Papers.arxiv_2501_13664.repairedGlobalDRT3D`,
  `Papers.arxiv_2501_13664.alg2GlobalDRT3DReadOnly`,
  `Papers.arxiv_2501_13664.alg2GlobalDRT3DBuggy`

## Source correspondence

* Section 3.1, `\label{eq:3DfDRT}` (`main.tex:276–281`): `drt3D`, `drt3D_bitVec`, `drt3DGrid`.
* Section 3.1, `\label{eq:map3D}` (`main.tex:284–310`): `drt3DPartial`,
  `drt3DPartial_zero`, `drt3DPartial_succ`, `drt3DPartial_self`.
* Section 3.1, Algorithm 1 (`\label{alg:3DDRT}`, `main.tex:313–362`): `basicDRT3DStage`,
  `basicDRT3D`, `basicDRT3D_eq_drt3DGrid`, `basicDRT3DOpCount`.
* Section 3.2, Algorithm 2 and output support (`\label{alg:3DDRT_cube}`, `main.tex:425–472`):
  `globalDRT3DWith`, `repairedGlobalDRT3D`, `alg2GlobalDRT3DReadOnly`, `alg2GlobalDRT3DBuggy`,
  `basicDRT3D_eq_zero_of_lt`.

## Formalization Notes

See `README.md#formalization-notes` for details on Algorithm 2 `InOrder` rows `5` and `9`
and the in-place `f` mutation in lines `446–450`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13664

/-! ### 3D Grid Extension and Single-Dodecant Forward DRT -/

section ForwardDRT3D

variable {G : Type*} [AddCommMonoid G]

/-- Zero-padding a finite `N × N × N` volume `f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G`
onto `Fin (2 ^ n) × Fin (2 ^ n) × ℤ`. -/
def extend3D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y : Fin (2 ^ n)) (d : ℤ) : G :=
  if h : 0 ≤ d ∧ d < (2 ^ n : ℤ) then
    f x y ⟨d.toNat, by
      have : 0 ≤ d := h.1
      have : d < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2
      omega⟩
  else 0

/-- Definitional formula for `Papers.arxiv_2501_13664.extend3D`. -/
theorem extend3D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y : Fin (2 ^ n)) (d : ℤ) :
    extend3D n f x y d =
      if h : 0 ≤ d ∧ d < (2 ^ n : ℤ) then
        f x y ⟨d.toNat, by
          have : 0 ≤ d := h.1
          have : d < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2
          omega⟩
      else 0 :=
  rfl

@[grind =]
theorem extend3D_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y : Fin (2 ^ n)) (d : ℤ) :
    extend3D n f x y d =
      if h : 0 ≤ d ∧ d < (2 ^ n : ℤ) then
        f x y ⟨d.toNat, by
          have : 0 ≤ d := h.1
          have : d < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2
          omega⟩
      else 0 :=
  rfl

@[simp]
theorem extend3D_natCast (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y z : Fin (2 ^ n)) :
    extend3D n f x y (z.1 : ℤ) = f x y z := by
  have hz : 0 ≤ (z.1 : ℤ) ∧ (z.1 : ℤ) < (2 ^ n : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast z.isLt⟩
  simp [extend3D_apply, hz]

theorem extend3D_eq_zero_of_lt (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y : Fin (2 ^ n)) {d : ℤ} (hd : d < 0) : extend3D n f x y d = 0 := by
  simp [extend3D_apply, not_le.mpr hd]

theorem extend3D_eq_zero_of_ge (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y : Fin (2 ^ n)) {d : ℤ} (hd : (2 ^ n : ℤ) ≤ d) : extend3D n f x y d = 0 := by
  simp [extend3D_apply, not_lt.mpr hd]

/-- Single-dodecant 3D discrete Radon transform:
$\tilde f(s_1 \mid s_2 \mid d) = \sum_{u_1, u_2 < 2^n} f(u_1, u_2, l^n_{s_1}(u_1) +
l^n_{s_2}(u_2) + d)$. -/
def drt3D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) : G :=
  ∑ u₁ : Fin (2 ^ n), ∑ u₂ : Fin (2 ^ n),
    f u₁ u₂ ((discreteLine n s₁.1 u₁.1 + discreteLine n s₂.1 u₂.1 : ℕ) + d)

/-- Definitional formula for `Papers.arxiv_2501_13664.drt3D`. -/
theorem drt3D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3D n f s₁ s₂ d =
      ∑ u₁ : Fin (2 ^ n), ∑ u₂ : Fin (2 ^ n),
        f u₁ u₂ ((discreteLine n s₁.1 u₁.1 + discreteLine n s₂.1 u₂.1 : ℕ) + d) :=
  rfl

@[grind =]
theorem drt3D_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3D n f s₁ s₂ d =
      ∑ u₁ : Fin (2 ^ n), ∑ u₂ : Fin (2 ^ n),
        f u₁ u₂ ((discreteLine n s₁.1 u₁.1 + discreteLine n s₂.1 u₂.1 : ℕ) + d) :=
  rfl

/-- Bit-vector form of `drt3D` matching $\sum_{\mathbf{u}_1, \mathbf{u}_2 \in \mathbb{Z}_2^n}
f(\lambda(\mathbf{u}_1), \lambda(\mathbf{u}_2), l^n_{s_1}(\mathbf{u}_1) +
l^n_{s_2}(\mathbf{u}_2) + d)$. -/
theorem drt3D_bitVec (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3D n f s₁ s₂ d =
      ∑ u₁ : Fin n → Fin 2, ∑ u₂ : Fin n → Fin 2,
        f (binDecodeEquiv n u₁) (binDecodeEquiv n u₂)
          ((discreteLine n s₁.1 (binDecode n u₁) +
            discreteLine n s₂.1 (binDecode n u₂) : ℕ) + d) := by
  rw [drt3D_apply]
  symm
  refine Fintype.sum_equiv (binDecodeEquiv n) _ _ fun u₁ ↦ ?_
  refine Fintype.sum_equiv (binDecodeEquiv n) _ _ fun u₂ ↦ ?_
  simp

/-- Factorization of single-dodecant 3D DRT as an iterated 2D DRT along $x$ then $y$:
`drt3D n f s₁ s₂ d = drt2D n (fun u₁ d' ↦ drt2D n (fun u₂ z ↦ f u₁ u₂ z) s₂ d') s₁ d`. -/
theorem drt3D_eq_drt2D_comp (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3D n f s₁ s₂ d =
      drt2D n (fun u₁ d' ↦ drt2D n (fun u₂ z ↦ f u₁ u₂ z) s₂ d') s₁ d := by
  rw [drt3D_apply, drt2D_apply]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [drt2D_apply]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  congr 1
  push_cast
  ring

@[simp]
theorem drt3D_zero (n : ℕ) (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3D n (fun _ _ _ ↦ (0 : G)) s₁ s₂ d = 0 := by
  simp [drt3D_apply]

theorem drt3D_add (n : ℕ) (f g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3D n (fun x y z ↦ f x y z + g x y z) s₁ s₂ d =
      drt3D n f s₁ s₂ d + drt3D n g s₁ s₂ d := by
  simp [drt3D_apply, Finset.sum_add_distrib]

/-- Finite-grid single-dodecant 3D DRT on `f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G`
zero-padded outside `[0, 2^n)^3`. -/
def drt3DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) : G :=
  drt3D n (extend3D n f) s₁ s₂ d

/-- Definitional formula for `Papers.arxiv_2501_13664.drt3DGrid`. -/
theorem drt3DGrid_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3DGrid n f s₁ s₂ d = drt3D n (extend3D n f) s₁ s₂ d :=
  rfl

@[grind =]
theorem drt3DGrid_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3DGrid n f s₁ s₂ d = drt3D n (extend3D n f) s₁ s₂ d :=
  rfl

/-- Any displacement `d < -(s₁ + s₂ : ℤ)` misses `[0, N)^3` and yields `0`. -/
theorem drt3DGrid_eq_zero_of_lt (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) {d : ℤ} (hd : d < -((s₁.1 : ℤ) + s₂.1)) :
    drt3DGrid n f s₁ s₂ d = 0 := by
  rw [drt3DGrid_apply, drt3D_apply]
  refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦
    extend3D_eq_zero_of_lt n f u₁ u₂ ?_
  have h1 : (discreteLine n s₁.1 u₁.1 : ℤ) ≤ s₁.1 := by
    exact_mod_cast discreteLine_le s₁.isLt u₁.1
  have h2 : (discreteLine n s₂.1 u₂.1 : ℤ) ≤ s₂.1 := by
    exact_mod_cast discreteLine_le s₂.isLt u₂.1
  omega

/-- Any displacement `d ≥ 2 ^ n` misses `[0, N)^3` and yields `0`. -/
theorem drt3DGrid_eq_zero_of_le (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) {d : ℤ} (hd : (2 ^ n : ℤ) ≤ d) :
    drt3DGrid n f s₁ s₂ d = 0 := by
  rw [drt3DGrid_apply, drt3D_apply]
  refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦
    extend3D_eq_zero_of_ge n f u₁ u₂ ?_
  omega

end ForwardDRT3D

/-! ### Multiscale Partial Stages and Algorithm 1 (`basicDRT3D`) -/

section MultiscaleDRT3D

variable {G : Type*} [AddCommMonoid G]

/-- Stage-`m` partial 3D DRT for `m ≤ n`:
$\tilde f^m(\mathbf{s}_1 \mid \mathbf{v}_1 \mid \mathbf{s}_2 \mid \mathbf{v}_2 \mid d) =
\sum_{\mathbf{u}_1, \mathbf{u}_2 \in \mathbb{Z}_2^m}
f(\lambda(\mathbf{u}_1, \mathbf{v}_1), \lambda(\mathbf{u}_2, \mathbf{v}_2),
l^m_{\lambda(\mathbf{s}_1)}(\mathbf{u}_1) + l^m_{\lambda(\mathbf{s}_2)}(\mathbf{u}_2) + d)$. -/
def drt3DPartial (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - m))) (d : ℤ) : G :=
  ∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
    let x : Fin (2 ^ n) :=
      ⟨u₁.1 + 2 ^ m * v₁.1, by
        have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
        have hlt := ((dyadicSplitEquiv m (n - m)).symm (u₁, v₁)).isLt
        simpa [hsum] using hlt⟩
    let y : Fin (2 ^ n) :=
      ⟨u₂.1 + 2 ^ m * v₂.1, by
        have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
        have hlt := ((dyadicSplitEquiv m (n - m)).symm (u₂, v₂)).isLt
        simpa [hsum] using hlt⟩
    f x y ((discreteLine m s₁.1 u₁.1 + discreteLine m s₂.1 u₂.1 : ℕ) + d)

/-- Definitional formula for `Papers.arxiv_2501_13664.drt3DPartial`. -/
theorem drt3DPartial_def (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - m))) (d : ℤ) :
    drt3DPartial n m hm f s₁ s₂ v₁ v₂ d =
      ∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
        let x : Fin (2 ^ n) :=
          ⟨u₁.1 + 2 ^ m * v₁.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u₁, v₁)).isLt
            simpa [hsum] using hlt⟩
        let y : Fin (2 ^ n) :=
          ⟨u₂.1 + 2 ^ m * v₂.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u₂, v₂)).isLt
            simpa [hsum] using hlt⟩
        f x y ((discreteLine m s₁.1 u₁.1 + discreteLine m s₂.1 u₂.1 : ℕ) + d) :=
  rfl

@[grind =]
theorem drt3DPartial_apply (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - m))) (d : ℤ) :
    drt3DPartial n m hm f s₁ s₂ v₁ v₂ d =
      ∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
        let x : Fin (2 ^ n) :=
          ⟨u₁.1 + 2 ^ m * v₁.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u₁, v₁)).isLt
            simpa [hsum] using hlt⟩
        let y : Fin (2 ^ n) :=
          ⟨u₂.1 + 2 ^ m * v₂.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u₂, v₂)).isLt
            simpa [hsum] using hlt⟩
        f x y ((discreteLine m s₁.1 u₁.1 + discreteLine m s₂.1 u₂.1 : ℕ) + d) :=
  rfl

/-- At stage `m = 0`, `drt3DPartial` equals the input function `f`. -/
@[simp]
theorem drt3DPartial_zero (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (v₁ v₂ : Fin (2 ^ (n - 0))) (d : ℤ) :
    drt3DPartial n 0 (Nat.zero_le n) f 0 0 v₁ v₂ d =
      f ⟨v₁.1, v₁.isLt⟩ ⟨v₂.1, v₂.isLt⟩ d := by
  simp [drt3DPartial_apply]

/-- At stage `m = n`, `drt3DPartial` agrees with the full single-dodecant `drt3D`. -/
theorem drt3DPartial_self (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (s₁ s₂ : Fin (2 ^ n)) (v₁ v₂ : Fin (2 ^ (n - n))) (d : ℤ) :
    drt3DPartial n n le_rfl f s₁ s₂ v₁ v₂ d = drt3D n f s₁ s₂ d := by
  have hpow : 2 ^ (n - n) = 1 := by simp
  have hv1 : v₁.1 = 0 := by have := v₁.isLt; omega
  have hv2 : v₂.1 = 0 := by have := v₂.isLt; omega
  simp only [drt3DPartial_apply, drt3D_apply, hv1, hv2, mul_zero, add_zero]

private def dyadicSucc3DEquiv (m : ℕ) : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m) × Fin 2 where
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

@[simp]
private theorem dyadicSucc3DEquiv_symm_val (m : ℕ) (p : Fin (2 ^ m) × Fin 2) :
    ((dyadicSucc3DEquiv m).symm p : ℕ) = p.1.1 + 2 ^ m * p.2.1 :=
  rfl

private theorem dyadic3D_idx_lt {n m : ℕ} (hm : m + 1 ≤ n)
    (u : Fin (2 ^ m)) (c : Fin 2) (v : Fin (2 ^ (n - (m + 1)))) :
    (u.1 + 2 ^ m * c.1) + 2 ^ (m + 1) * v.1 < 2 ^ n := by
  have hu := u.isLt
  have hc : c.1 < 2 := c.isLt
  have hv := v.isLt
  have h1 : u.1 + 2 ^ m * c.1 < 2 ^ (m + 1) := by rw [pow_succ']; nlinarith
  have hpow : 2 ^ n = 2 ^ (m + 1) * 2 ^ (n - (m + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc (u.1 + 2 ^ m * c.1) + 2 ^ (m + 1) * v.1
      < 2 ^ (m + 1) + 2 ^ (m + 1) * v.1 := by omega
    _ = 2 ^ (m + 1) * (1 + v.1) := by ring
    _ ≤ 2 ^ (m + 1) * 2 ^ (n - (m + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ n := hpow.symm

private lemma drt3DPartial_split_step (n m : ℕ) (hm : m + 1 ≤ n)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (b₁ b₂ : Fin 2) (σ₁ σ₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - (m + 1)))) (d : ℤ)
    (c₁ c₂ : Fin 2) :
    let s₁' : Fin (2 ^ (m + 1)) := ⟨b₁.1 + 2 * σ₁.1, by
      have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩
    let s₂' : Fin (2 ^ (m + 1)) := ⟨b₂.1 + 2 * σ₂.1, by
      have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩
    let vc₁ : Fin (2 ^ (n - m)) := ⟨c₁.1 + 2 * v₁.1, by
      have hc := c₁.isLt; have hv := v₁.isLt
      have hpow : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
        rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']
      omega⟩
    let vc₂ : Fin (2 ^ (n - m)) := ⟨c₂.1 + 2 * v₂.1, by
      have hc := c₂.isLt; have hv := v₂.isLt
      have hpow : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
        rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']
      omega⟩
    (∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
      f ⟨(u₁.1 + 2 ^ m * c₁.1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ c₁ v₁⟩
        ⟨(u₂.1 + 2 ^ m * c₂.1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ c₂ v₂⟩
        ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * c₁.1) +
          discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * c₂.1) : ℕ) + d)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ vc₁ vc₂
        (d + c₁.1 * (b₁.1 + σ₁.1) + c₂.1 * (b₂.1 + σ₂.1)) := by
  intro s₁' s₂' vc₁ vc₂
  rw [drt3DPartial_apply]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  have hl1 : discreteLine (m + 1) (b₁.1 + 2 * σ₁.1) (u₁.1 + 2 ^ m * c₁.1) =
      discreteLine m σ₁.1 u₁.1 + c₁.1 * (b₁.1 + σ₁.1) :=
    discreteLine_step_bit m b₁.1 σ₁.1 u₁.1 c₁.1 b₁.isLt c₁.isLt u₁.isLt
  have hl2 : discreteLine (m + 1) (b₂.1 + 2 * σ₂.1) (u₂.1 + 2 ^ m * c₂.1) =
      discreteLine m σ₂.1 u₂.1 + c₂.1 * (b₂.1 + σ₂.1) :=
    discreteLine_step_bit m b₂.1 σ₂.1 u₂.1 c₂.1 b₂.isLt c₂.isLt u₂.isLt
  have hx1 : (u₁.1 + 2 ^ m * c₁.1) + 2 ^ (m + 1) * v₁.1 = u₁.1 + 2 ^ m * vc₁.1 := by
    simp only [vc₁, pow_succ']; ring
  have hy2 : (u₂.1 + 2 ^ m * c₂.1) + 2 ^ (m + 1) * v₂.1 = u₂.1 + 2 ^ m * vc₂.1 := by
    simp only [vc₂, pow_succ']; ring
  have hd : ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * c₁.1) +
      discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * c₂.1) : ℕ) : ℤ) + d =
      ((discreteLine m σ₁.1 u₁.1 + discreteLine m σ₂.1 u₂.1 : ℕ) : ℤ) +
        (d + c₁.1 * (b₁.1 + σ₁.1) + c₂.1 * (b₂.1 + σ₂.1)) := by
    simp only [s₁', s₂', hl1, hl2]
    push_cast
    ring
  rw [hd]
  congr 1
  · exact Fin.ext hx1
  · exact Fin.ext hy2

/-- Four-term multiscale stage transition recurrence for 3D DRT:
$\tilde f^{m+1}(b_1, \boldsymbol{\sigma}_1 \mid \mathbf{v}_1 \mid b_2, \boldsymbol{\sigma}_2 \mid
\mathbf{v}_2 \mid d)$ equals the sum of four stage-`m` values at bits `(0,0)`, `(1,0)`, `(0,1)`,
and `(1,1)` shifted by `b₁ + σ₁` and `b₂ + σ₂`. -/
theorem drt3DPartial_succ (n m : ℕ) (hm : m + 1 ≤ n)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (b₁ b₂ : Fin 2) (σ₁ σ₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - (m + 1)))) (d : ℤ) :
    let s₁' : Fin (2 ^ (m + 1)) := ⟨b₁.1 + 2 * σ₁.1, by
      have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩
    let s₂' : Fin (2 ^ (m + 1)) := ⟨b₂.1 + 2 * σ₂.1, by
      have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩
    let v₁₀ : Fin (2 ^ (n - m)) := ⟨2 * v₁.1, dblFin0_lt hm v₁⟩
    let v₁₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₁.1, dblFin1_lt hm v₁⟩
    let v₂₀ : Fin (2 ^ (n - m)) := ⟨2 * v₂.1, dblFin0_lt hm v₂⟩
    let v₂₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₂.1, dblFin1_lt hm v₂⟩
    drt3DPartial n (m + 1) hm f s₁' s₂' v₁ v₂ d =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₀ v₂₀ d +
        drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₀ (d + b₁.1 + σ₁.1) +
        drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₀ v₂₁ (d + b₂.1 + σ₂.1) +
        drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₁
          (d + b₁.1 + σ₁.1 + b₂.1 + σ₂.1) := by
  intro s₁' s₂' v₁₀ v₁₁ v₂₀ v₂₁
  rw [drt3DPartial_apply]
  have hsum :
      (∑ u₁ : Fin (2 ^ (m + 1)), ∑ u₂ : Fin (2 ^ (m + 1)),
        f ⟨u₁.1 + 2 ^ (m + 1) * v₁.1, by
            have hadd : m + 1 + (n - (m + 1)) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv (m + 1) (n - (m + 1))).symm (u₁, v₁)).isLt
            simpa [hadd] using hlt⟩
          ⟨u₂.1 + 2 ^ (m + 1) * v₂.1, by
            have hadd : m + 1 + (n - (m + 1)) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv (m + 1) (n - (m + 1))).symm (u₂, v₂)).isLt
            simpa [hadd] using hlt⟩
          ((discreteLine (m + 1) s₁'.1 u₁.1 + discreteLine (m + 1) s₂'.1 u₂.1 : ℕ) + d)) =
      ∑ p₁ : Fin (2 ^ m) × Fin 2, ∑ p₂ : Fin (2 ^ m) × Fin 2,
        f ⟨(p₁.1.1 + 2 ^ m * p₁.2.1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm p₁.1 p₁.2 v₁⟩
          ⟨(p₂.1.1 + 2 ^ m * p₂.2.1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm p₂.1 p₂.2 v₂⟩
          ((discreteLine (m + 1) s₁'.1 (p₁.1.1 + 2 ^ m * p₁.2.1) +
            discreteLine (m + 1) s₂'.1 (p₂.1.1 + 2 ^ m * p₂.2.1) : ℕ) + d) := by
    refine Fintype.sum_equiv (dyadicSucc3DEquiv m) _ _ fun u₁ ↦ ?_
    refine Fintype.sum_equiv (dyadicSucc3DEquiv m) _ _ fun u₂ ↦ ?_
    have hv1 : ((dyadicSucc3DEquiv m u₁).1.1 + 2 ^ m * (dyadicSucc3DEquiv m u₁).2.1) = u₁.1 :=
      congrArg Fin.val ((dyadicSucc3DEquiv m).left_inv u₁)
    have hv2 : ((dyadicSucc3DEquiv m u₂).1.1 + 2 ^ m * (dyadicSucc3DEquiv m u₂).2.1) = u₂.1 :=
      congrArg Fin.val ((dyadicSucc3DEquiv m).left_inv u₂)
    simp only [hv1, hv2]
  rw [hsum, Fintype.sum_prod_type_right]
  dsimp only
  have hinner :
      ∀ (u₁ : Fin (2 ^ m)) (c₁ : Fin 2),
        (∑ p₂ : Fin (2 ^ m) × Fin 2,
          f ⟨(u₁.1 + 2 ^ m * c₁.1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ c₁ v₁⟩
            ⟨(p₂.1.1 + 2 ^ m * p₂.2.1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm p₂.1 p₂.2 v₂⟩
            ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * c₁.1) +
              discreteLine (m + 1) s₂'.1 (p₂.1.1 + 2 ^ m * p₂.2.1) : ℕ) + d)) =
        (∑ u₂ : Fin (2 ^ m),
          f ⟨(u₁.1 + 2 ^ m * c₁.1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ c₁ v₁⟩
            ⟨(u₂.1 + 2 ^ m * (0 : Fin 2).1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ 0 v₂⟩
            ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * c₁.1) +
              discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * (0 : Fin 2).1) : ℕ) + d)) +
        (∑ u₂ : Fin (2 ^ m),
          f ⟨(u₁.1 + 2 ^ m * c₁.1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ c₁ v₁⟩
            ⟨(u₂.1 + 2 ^ m * (1 : Fin 2).1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ 1 v₂⟩
            ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * c₁.1) +
              discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * (1 : Fin 2).1) : ℕ) + d)) := by
    intro u₁ c₁
    rw [Fintype.sum_prod_type_right]
    dsimp only
    rw [Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two, hinner, Finset.sum_add_distrib]
  have h00 := drt3DPartial_split_step n m hm f b₁ b₂ σ₁ σ₂ v₁ v₂ d 0 0
  have h10 := drt3DPartial_split_step n m hm f b₁ b₂ σ₁ σ₂ v₁ v₂ d 1 0
  have h01 := drt3DPartial_split_step n m hm f b₁ b₂ σ₁ σ₂ v₁ v₂ d 0 1
  have h11 := drt3DPartial_split_step n m hm f b₁ b₂ σ₁ σ₂ v₁ v₂ d 1 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
    zero_add] at h00 h10 h01 h11
  have h00' : (∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
      f ⟨(u₁.1 + 2 ^ m * (0 : Fin 2).1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ 0 v₁⟩
        ⟨(u₂.1 + 2 ^ m * (0 : Fin 2).1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ 0 v₂⟩
        ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * (0 : Fin 2).1) +
          discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * (0 : Fin 2).1) : ℕ) + d)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₀ v₂₀ d := by
    simpa [s₁', s₂', v₁₀, v₂₀] using h00
  have h10' : (∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
      f ⟨(u₁.1 + 2 ^ m * (1 : Fin 2).1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ 1 v₁⟩
        ⟨(u₂.1 + 2 ^ m * (0 : Fin 2).1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ 0 v₂⟩
        ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * (1 : Fin 2).1) +
          discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * (0 : Fin 2).1) : ℕ) + d)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₀ (d + (b₁.1 + σ₁.1)) := by
    simpa [s₁', s₂', v₁₁, v₂₀] using h10
  have h01' : (∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
      f ⟨(u₁.1 + 2 ^ m * (0 : Fin 2).1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ 0 v₁⟩
        ⟨(u₂.1 + 2 ^ m * (1 : Fin 2).1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ 1 v₂⟩
        ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * (0 : Fin 2).1) +
          discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * (1 : Fin 2).1) : ℕ) + d)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₀ v₂₁ (d + (b₂.1 + σ₂.1)) := by
    simpa [s₁', s₂', v₁₀, v₂₁] using h01
  have h11' : (∑ u₁ : Fin (2 ^ m), ∑ u₂ : Fin (2 ^ m),
      f ⟨(u₁.1 + 2 ^ m * (1 : Fin 2).1) + 2 ^ (m + 1) * v₁.1, dyadic3D_idx_lt hm u₁ 1 v₁⟩
        ⟨(u₂.1 + 2 ^ m * (1 : Fin 2).1) + 2 ^ (m + 1) * v₂.1, dyadic3D_idx_lt hm u₂ 1 v₂⟩
        ((discreteLine (m + 1) s₁'.1 (u₁.1 + 2 ^ m * (1 : Fin 2).1) +
          discreteLine (m + 1) s₂'.1 (u₂.1 + 2 ^ m * (1 : Fin 2).1) : ℕ) + d)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₁
        (d + (b₁.1 + σ₁.1) + (b₂.1 + σ₂.1)) := by
    simpa [s₁', s₂', v₁₁, v₂₁] using h11
  rw [h00', h10', h01', h11']
  have ha0 : drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₀ (d + (b₁.1 + σ₁.1)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₀ (d + b₁.1 + σ₁.1) := by
    ring_nf
  have ha1 : drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₀ v₂₁ (d + (b₂.1 + σ₂.1)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₀ v₂₁ (d + b₂.1 + σ₂.1) := by
    ring_nf
  have ha2 : drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₁
      (d + (b₁.1 + σ₁.1) + (b₂.1 + σ₂.1)) =
      drt3DPartial n m (Nat.le_of_succ_le hm) f σ₁ σ₂ v₁₁ v₂₁
        (d + b₁.1 + σ₁.1 + b₂.1 + σ₂.1) := by
    ring_nf
  rw [ha0, ha1, ha2]
  abel

/-- Bit-packed buffer index bijection `Fin (2 ^ m) × Fin (2 ^ (n - m)) ≃ Fin (2 ^ n)` storing
slope bits `s < 2 ^ m` in the lower `m` bits and remaining coordinate bits `v < 2 ^ (n - m)` in
the upper `n - m` bits (`s + 2 ^ m * v`). -/
def drtPackEquiv (n m : ℕ) (hm : m ≤ n) : Fin (2 ^ m) × Fin (2 ^ (n - m)) ≃ Fin (2 ^ n) where
  toFun p := ⟨p.1.1 + 2 ^ m * p.2.1, by
    have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
    have hlt := ((dyadicSplitEquiv m (n - m)).symm p).isLt
    rw [dyadicSplitEquiv_symm_val, pow_add, ← pow_add, hsum] at hlt
    exact hlt⟩
  invFun x :=
    (⟨x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
     ⟨x.1 / 2 ^ m, by
       have hlt : x.1 < 2 ^ m * 2 ^ (n - m) := by
         rw [← pow_add, Nat.add_sub_cancel' hm]
         exact x.isLt
       exact Nat.div_lt_of_lt_mul hlt⟩)
  left_inv p := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hp1 := p.1.isLt
    ext <;> simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp1]
  right_inv x := by
    ext
    simp only
    rw [add_comm, Nat.div_add_mod]

@[simp, grind =]
theorem drtPackEquiv_apply_val (n m : ℕ) (hm : m ≤ n)
    (p : Fin (2 ^ m) × Fin (2 ^ (n - m))) :
    (drtPackEquiv n m hm p : ℕ) = p.1.1 + 2 ^ m * p.2.1 :=
  rfl

/-- Exact write-index bijection `Fin 2 × Fin (2 ^ m) × Fin (2 ^ (n - (m + 1))) ≃ Fin (2 ^ n)`
for stage `m + 1` of Algorithm 1: `(b, σ, v) ↦ b + 2 * σ + 2 ^ (m + 1) * v`. -/
def drtWriteEquiv (n m : ℕ) (hm : m + 1 ≤ n) :
    Fin 2 × Fin (2 ^ m) × Fin (2 ^ (n - (m + 1))) ≃ Fin (2 ^ n) where
  toFun t := drtPackEquiv n (m + 1) hm
    (⟨t.1.1 + 2 * t.2.1.1, by
      have h1 := t.1.isLt; have h2 := t.2.1.isLt; rw [pow_succ']; omega⟩, t.2.2)
  invFun x :=
    let p := (drtPackEquiv n (m + 1) hm).symm x
    (⟨p.1.1 % 2, Nat.mod_lt _ (by omega)⟩,
     ⟨p.1.1 / 2, by
       have hp := p.1.isLt
       have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
       omega⟩,
     p.2)
  left_inv t := by
    have hbnd : t.1.1 + 2 * t.2.1.1 < 2 ^ (m + 1) := by
      have h1 := t.1.isLt; have h2 := t.2.1.isLt; rw [pow_succ']; omega
    have hx : (drtPackEquiv n (m + 1) hm).symm (drtPackEquiv n (m + 1) hm
        (⟨t.1.1 + 2 * t.2.1.1, hbnd⟩, t.2.2)) =
        (⟨t.1.1 + 2 * t.2.1.1, hbnd⟩, t.2.2) :=
      (drtPackEquiv n (m + 1) hm).left_inv _
    ext
    · have h1 := t.1.isLt
      simp [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · have h1 := t.1.isLt
      simp [hx, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt h1]
    · simp [hx]
  right_inv x := by
    apply Fin.ext
    have hdiv : ((drtPackEquiv n (m + 1) hm).symm x).1.1 % 2 +
        2 * (((drtPackEquiv n (m + 1) hm).symm x).1.1 / 2) =
        ((drtPackEquiv n (m + 1) hm).symm x).1.1 := by
      rw [add_comm, Nat.div_add_mod]
    have hpack : (drtPackEquiv n (m + 1) hm ((drtPackEquiv n (m + 1) hm).symm x) : ℕ) = x.1 :=
      congrArg Fin.val ((drtPackEquiv n (m + 1) hm).right_inv x)
    simp only [drtPackEquiv_apply_val] at hpack ⊢
    rw [hdiv, hpack]

@[simp, grind =]
theorem drtWriteEquiv_apply_val (n m : ℕ) (hm : m + 1 ≤ n)
    (t : Fin 2 × Fin (2 ^ m) × Fin (2 ^ (n - (m + 1)))) :
    (drtWriteEquiv n m hm t : ℕ) = t.1.1 + 2 * t.2.1.1 + 2 ^ (m + 1) * t.2.2.1 := by
  simp [drtWriteEquiv, drtPackEquiv_apply_val]

/-- Clamped buffer read for `basicDRT3D`: returns `0` whenever `d ≥ 3 * 2 ^ n` (`main.tex:335`).
-/
def readClamp3D (n : ℕ) (buf : Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G)
    (x y : Fin (2 ^ n)) (d : ℕ) : G :=
  if h : d < 3 * 2 ^ n then buf x y ⟨d, h⟩ else 0

@[grind =]
theorem readClamp3D_apply (n : ℕ) (buf : Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G)
    (x y : Fin (2 ^ n)) (d : ℕ) :
    readClamp3D n buf x y d = if h : d < 3 * 2 ^ n then buf x y ⟨d, h⟩ else 0 :=
  rfl

/-- Initial `N × N × 3N` buffer for `basicDRT3D` (`main.tex:322–323`): places `f(x, y, z)` at
`d_buf = 2 * N + z` and zeros out `[0, 2N)`. -/
def initDRT3DBuffer (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G :=
  fun x y d ↦
    if h : 2 * 2 ^ n ≤ d.1 then f x y ⟨d.1 - 2 * 2 ^ n, by have := d.isLt; omega⟩ else 0

@[grind =]
theorem initDRT3DBuffer_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (x y : Fin (2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    initDRT3DBuffer n f x y d =
      if h : 2 * 2 ^ n ≤ d.1 then f x y ⟨d.1 - 2 * 2 ^ n, by have := d.isLt; omega⟩ else 0 :=
  rfl

/-- Single stage update `m → m + 1` of Algorithm 1 (`\label{alg:3DDRT}`, `main.tex:326–356`). -/
def basicDRT3DStep (n m : ℕ) (hm : m + 1 ≤ n)
    (buf : Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G) :
    Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G :=
  fun idx₁ idx₂ d ↦
    let t₁ := (drtWriteEquiv n m hm).symm idx₁
    let t₂ := (drtWriteEquiv n m hm).symm idx₂
    let b₁ := t₁.1.1; let σ₁ := t₁.2.1; let v₁ := t₁.2.2
    let b₂ := t₂.1.1; let σ₂ := t₂.2.1; let v₂ := t₂.2.2
    let v₁₀ : Fin (2 ^ (n - m)) := ⟨2 * v₁.1, dblFin0_lt hm v₁⟩
    let v₁₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₁.1, dblFin1_lt hm v₁⟩
    let v₂₀ : Fin (2 ^ (n - m)) := ⟨2 * v₂.1, dblFin0_lt hm v₂⟩
    let v₂₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₂.1, dblFin1_lt hm v₂⟩
    let i₁₀ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₁, v₁₀)
    let i₁₁ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₁, v₁₁)
    let i₂₀ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₂, v₂₀)
    let i₂₁ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₂, v₂₁)
    readClamp3D n buf i₁₀ i₂₀ d.1 +
      readClamp3D n buf i₁₁ i₂₀ (d.1 + σ₁.1 + b₁) +
      readClamp3D n buf i₁₀ i₂₁ (d.1 + σ₂.1 + b₂) +
      readClamp3D n buf i₁₁ i₂₁ (d.1 + σ₁.1 + σ₂.1 + b₁ + b₂)

/-- Definitional formula for `Papers.arxiv_2501_13664.basicDRT3DStep`. -/
theorem basicDRT3DStep_def (n m : ℕ) (hm : m + 1 ≤ n)
    (buf : Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G) :
    basicDRT3DStep n m hm buf =
      fun idx₁ idx₂ d ↦
        let t₁ := (drtWriteEquiv n m hm).symm idx₁
        let t₂ := (drtWriteEquiv n m hm).symm idx₂
        let b₁ := t₁.1.1; let σ₁ := t₁.2.1; let v₁ := t₁.2.2
        let b₂ := t₂.1.1; let σ₂ := t₂.2.1; let v₂ := t₂.2.2
        let v₁₀ : Fin (2 ^ (n - m)) := ⟨2 * v₁.1, dblFin0_lt hm v₁⟩
        let v₁₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₁.1, dblFin1_lt hm v₁⟩
        let v₂₀ : Fin (2 ^ (n - m)) := ⟨2 * v₂.1, dblFin0_lt hm v₂⟩
        let v₂₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₂.1, dblFin1_lt hm v₂⟩
        let i₁₀ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₁, v₁₀)
        let i₁₁ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₁, v₁₁)
        let i₂₀ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₂, v₂₀)
        let i₂₁ := drtPackEquiv n m (Nat.le_of_succ_le hm) (σ₂, v₂₁)
        readClamp3D n buf i₁₀ i₂₀ d.1 +
          readClamp3D n buf i₁₁ i₂₀ (d.1 + σ₁.1 + b₁) +
          readClamp3D n buf i₁₀ i₂₁ (d.1 + σ₂.1 + b₂) +
          readClamp3D n buf i₁₁ i₂₁ (d.1 + σ₁.1 + σ₂.1 + b₁ + b₂) :=
  rfl

/-- Buffer state after `m ≤ n` stages of Algorithm 1 (`basicDRT3D`). -/
def basicDRT3DStage (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    (m : ℕ) → m ≤ n → Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G
  | 0, _ => initDRT3DBuffer n f
  | m + 1, hm => basicDRT3DStep n m hm (basicDRT3DStage n f m (Nat.le_of_succ_le hm))

@[simp]
theorem basicDRT3DStage_zero (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (h0 : 0 ≤ n := Nat.zero_le n) :
    basicDRT3DStage n f 0 h0 = initDRT3DBuffer n f :=
  rfl

@[simp]
theorem basicDRT3DStage_succ (n m : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (hm : m + 1 ≤ n) :
    basicDRT3DStage n f (m + 1) hm =
      basicDRT3DStep n m hm (basicDRT3DStage n f m (Nat.le_of_succ_le hm)) :=
  rfl

/-- Full single-dodecant `basicDRT3D` output, returning an `N × N × 3N`
array. -/
def basicDRT3D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G :=
  basicDRT3DStage n f n le_rfl

/-- Definitional formula for `Papers.arxiv_2501_13664.basicDRT3D`. -/
theorem basicDRT3D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    basicDRT3D n f = basicDRT3DStage n f n le_rfl :=
  rfl

/-- Evaluation of `basicDRT3DStep` at bit-packed slope-coordinate indices `(s₁, v₁)` and
`(s₂, v₂)` where `s₁ = b₁ + 2 * σ₁` and `s₂ = b₂ + 2 * σ₂`. -/
private theorem basicDRT3DStep_pack (n m : ℕ) (hm : m + 1 ≤ n)
    (buf : Fin (2 ^ n) → Fin (2 ^ n) → Fin (3 * 2 ^ n) → G)
    (b₁ b₂ : Fin 2) (σ₁ σ₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - (m + 1))))
    (d : Fin (3 * 2 ^ n)) :
    let s₁' : Fin (2 ^ (m + 1)) := ⟨b₁.1 + 2 * σ₁.1, by
      have hb := b₁.isLt; have hσ := σ₁.isLt; rw [pow_succ']; omega⟩
    let s₂' : Fin (2 ^ (m + 1)) := ⟨b₂.1 + 2 * σ₂.1, by
      have hb := b₂.isLt; have hσ := σ₂.isLt; rw [pow_succ']; omega⟩
    let hm' := Nat.le_of_succ_le hm
    let v₁₀ : Fin (2 ^ (n - m)) := ⟨2 * v₁.1, dblFin0_lt hm v₁⟩
    let v₁₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₁.1, dblFin1_lt hm v₁⟩
    let v₂₀ : Fin (2 ^ (n - m)) := ⟨2 * v₂.1, dblFin0_lt hm v₂⟩
    let v₂₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₂.1, dblFin1_lt hm v₂⟩
    basicDRT3DStep n m hm buf
        (drtPackEquiv n (m + 1) hm (s₁', v₁)) (drtPackEquiv n (m + 1) hm (s₂', v₂)) d =
      readClamp3D n buf (drtPackEquiv n m hm' (σ₁, v₁₀)) (drtPackEquiv n m hm' (σ₂, v₂₀)) d.1 +
        readClamp3D n buf (drtPackEquiv n m hm' (σ₁, v₁₁)) (drtPackEquiv n m hm' (σ₂, v₂₀))
          (d.1 + σ₁.1 + b₁.1) +
        readClamp3D n buf (drtPackEquiv n m hm' (σ₁, v₁₀)) (drtPackEquiv n m hm' (σ₂, v₂₁))
          (d.1 + σ₂.1 + b₂.1) +
        readClamp3D n buf (drtPackEquiv n m hm' (σ₁, v₁₁)) (drtPackEquiv n m hm' (σ₂, v₂₁))
          (d.1 + σ₁.1 + σ₂.1 + b₁.1 + b₂.1) := by
  intro s₁' s₂' hm' v₁₀ v₁₁ v₂₀ v₂₁
  have hs1 : (drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₁', v₁)) =
      (b₁, σ₁, v₁) :=
    (drtWriteEquiv n m hm).symm_apply_eq.mpr (Fin.ext (by
      simp [drtPackEquiv_apply_val, drtWriteEquiv_apply_val, s₁']))
  have hs2 : (drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₂', v₂)) =
      (b₂, σ₂, v₂) :=
    (drtWriteEquiv n m hm).symm_apply_eq.mpr (Fin.ext (by
      simp [drtPackEquiv_apply_val, drtWriteEquiv_apply_val, s₂']))
  have hfst1 : ((drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₁', v₁))).1.1 = b₁.1 :=
    congrArg (fun x ↦ x.1.1) hs1
  have hsnd1 : ((drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₁', v₁))).2.1 = σ₁ :=
    congrArg (fun x ↦ x.2.1) hs1
  have hth1 : ((drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₁', v₁))).2.2 = v₁ :=
    congrArg (fun x ↦ x.2.2) hs1
  have hfst2 : ((drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₂', v₂))).1.1 = b₂.1 :=
    congrArg (fun x ↦ x.1.1) hs2
  have hsnd2 : ((drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₂', v₂))).2.1 = σ₂ :=
    congrArg (fun x ↦ x.2.1) hs2
  have hth2 : ((drtWriteEquiv n m hm).symm (drtPackEquiv n (m + 1) hm (s₂', v₂))).2.2 = v₂ :=
    congrArg (fun x ↦ x.2.2) hs2
  dsimp only [basicDRT3DStep]
  have hv10 : (⟨2 * ((drtWriteEquiv n m hm).symm
      (drtPackEquiv n (m + 1) hm (s₁', v₁))).2.2.1, dblFin0_lt hm _⟩ : Fin (2 ^ (n - m))) = v₁₀ :=
    Fin.ext (by dsimp only [v₁₀]; rw [hth1])
  have hv11 : (⟨1 + 2 * ((drtWriteEquiv n m hm).symm
      (drtPackEquiv n (m + 1) hm (s₁', v₁))).2.2.1, dblFin1_lt hm _⟩ : Fin (2 ^ (n - m))) = v₁₁ :=
    Fin.ext (by dsimp only [v₁₁]; rw [hth1])
  have hv20 : (⟨2 * ((drtWriteEquiv n m hm).symm
      (drtPackEquiv n (m + 1) hm (s₂', v₂))).2.2.1, dblFin0_lt hm _⟩ : Fin (2 ^ (n - m))) = v₂₀ :=
    Fin.ext (by dsimp only [v₂₀]; rw [hth2])
  have hv21 : (⟨1 + 2 * ((drtWriteEquiv n m hm).symm
      (drtPackEquiv n (m + 1) hm (s₂', v₂))).2.2.1, dblFin1_lt hm _⟩ : Fin (2 ^ (n - m))) = v₂₁ :=
    Fin.ext (by dsimp only [v₂₁]; rw [hth2])
  rw [hfst1, hsnd1, hfst2, hsnd2, hv10, hv11, hv20, hv21]

/-- Clamped read invariant across all stages `0 ≤ m ≤ n`: at bit-packed coordinates
`(s₁ + 2^m * v₁, s₂ + 2^m * v₂, dNat)`, `readClamp3D` on `basicDRT3DStage` agrees identically
with `drt3DPartial n m hm (extend3D n f) s₁ s₂ v₁ v₂ ((dNat : ℤ) - 2 * 2 ^ n)`. -/
theorem readClamp3D_basicDRT3DStage_eq (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    ∀ (m : ℕ) (hm : m ≤ n) (s₁ s₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ (n - m))) (dNat : ℕ),
      readClamp3D n (basicDRT3DStage n f m hm)
          (drtPackEquiv n m hm (s₁, v₁)) (drtPackEquiv n m hm (s₂, v₂)) dNat =
        drt3DPartial n m hm (extend3D n f) s₁ s₂ v₁ v₂ ((dNat : ℤ) - 2 * (2 ^ n : ℤ)) := by
  intro m hm
  induction m with
  | zero =>
    intro s₁ s₂ v₁ v₂ dNat
    have hs1 : s₁ = 0 := Fin.ext (by have := s₁.isLt; simp at this; omega)
    have hs2 : s₂ = 0 := Fin.ext (by have := s₂.isLt; simp at this; omega)
    subst hs1 hs2
    simp only [basicDRT3DStage, drt3DPartial_zero, readClamp3D_apply, initDRT3DBuffer_apply,
      extend3D_apply]
    have hidx1 : (drtPackEquiv n 0 (Nat.zero_le n) (0, v₁) : ℕ) = v₁.1 := by
      simp [drtPackEquiv]
    have hidx2 : (drtPackEquiv n 0 (Nat.zero_le n) (0, v₂) : ℕ) = v₂.1 := by
      simp [drtPackEquiv]
    have hx1 : drtPackEquiv n 0 (Nat.zero_le n) (0, v₁) = ⟨v₁.1, v₁.isLt⟩ := Fin.ext hidx1
    have hx2 : drtPackEquiv n 0 (Nat.zero_le n) (0, v₂) = ⟨v₂.1, v₂.isLt⟩ := Fin.ext hidx2
    have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
    by_cases hlt : dNat < 3 * 2 ^ n
    · simp only [hlt, ↓reduceDIte]
      by_cases hge : 2 * 2 ^ n ≤ dNat
      · have hdz : 0 ≤ (dNat : ℤ) - 2 * (2 ^ n : ℤ) ∧
            (dNat : ℤ) - 2 * (2 ^ n : ℤ) < (2 ^ n : ℤ) := by
          rw [hN]; constructor <;> omega
        simp only [hge, ↓reduceDIte, hdz, hx1, hx2]
        congr 1
        ext
        rw [← Int.ofNat_inj, Int.ofNat_sub hge, Int.toNat_of_nonneg hdz.1, hN]
        norm_cast
      · have hnot : ¬ (0 ≤ (dNat : ℤ) - 2 * (2 ^ n : ℤ) ∧
            (dNat : ℤ) - 2 * (2 ^ n : ℤ) < (2 ^ n : ℤ)) := by rw [hN]; omega
        simp only [hge, ↓reduceDIte, hnot]
    · have hnot : ¬ (0 ≤ (dNat : ℤ) - 2 * (2 ^ n : ℤ) ∧
          (dNat : ℤ) - 2 * (2 ^ n : ℤ) < (2 ^ n : ℤ)) := by rw [hN]; omega
      simp only [hlt, ↓reduceDIte, hnot]
  | succ m ih =>
    intro s₁ s₂ v₁ v₂ dNat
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
    by_cases hlt : dNat < 3 * 2 ^ n
    · simp only [readClamp3D_apply, hlt, ↓reduceDIte, basicDRT3DStage_succ]
      rw [hs1_eq, hs2_eq, basicDRT3DStep_pack]
      let hm' := Nat.le_of_succ_le hm
      let v₁₀ : Fin (2 ^ (n - m)) := ⟨2 * v₁.1, dblFin0_lt hm v₁⟩
      let v₁₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₁.1, dblFin1_lt hm v₁⟩
      let v₂₀ : Fin (2 ^ (n - m)) := ⟨2 * v₂.1, dblFin0_lt hm v₂⟩
      let v₂₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v₂.1, dblFin1_lt hm v₂⟩
      rw [ih hm' σ₁ σ₂ v₁₀ v₂₀ dNat, ih hm' σ₁ σ₂ v₁₁ v₂₀ (dNat + σ₁.1 + b₁.1),
        ih hm' σ₁ σ₂ v₁₀ v₂₁ (dNat + σ₂.1 + b₂.1),
        ih hm' σ₁ σ₂ v₁₁ v₂₁ (dNat + σ₁.1 + σ₂.1 + b₁.1 + b₂.1)]
      have hdrt := drt3DPartial_succ n m hm (extend3D n f) b₁ b₂ σ₁ σ₂ v₁ v₂
        ((dNat : ℤ) - 2 * (2 ^ n : ℤ))
      dsimp only at hdrt
      rw [hdrt]
      congr 1
      · congr 1
        · congr 1
          · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · simp only [readClamp3D_apply, hlt, ↓reduceDIte]
      symm
      rw [drt3DPartial_apply]
      refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
      refine extend3D_eq_zero_of_ge n f _ _ ?_
      have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
      rw [hN]
      omega

/-- Exact equivalence between Algorithm 1 (`basicDRT3D`) and the mathematical 3D DRT
`drt3DGrid` at displacement `d = (d_buf : ℤ) - 2 * 2 ^ n`. -/
theorem basicDRT3D_eq_drt3DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    basicDRT3D n f s₁ s₂ d = drt3DGrid n f s₁ s₂ ((d.1 : ℤ) - 2 * (2 ^ n : ℤ)) := by
  have hpack₁ : drtPackEquiv n n le_rfl (s₁, 0) = s₁ := by
    ext; simp [drtPackEquiv]
  have hpack₂ : drtPackEquiv n n le_rfl (s₂, 0) = s₂ := by
    ext; simp [drtPackEquiv]
  have hclamp : readClamp3D n (basicDRT3DStage n f n le_rfl)
      (drtPackEquiv n n le_rfl (s₁, 0)) (drtPackEquiv n n le_rfl (s₂, 0)) d.1 =
      basicDRT3D n f s₁ s₂ d := by
    rw [hpack₁, hpack₂, readClamp3D_apply]
    simp [d.isLt, basicDRT3D_def]
  rw [← hclamp, readClamp3D_basicDRT3DStage_eq n f n le_rfl s₁ s₂ 0 0 d.1]
  exact drt3DPartial_self n (extend3D n f) s₁ s₂ 0 0 _

/-- Displacements with `d.1 + s₁.1 + s₂.1 < 2 * 2 ^ n` miss `[0, N)^3` and vanish in
`basicDRT3D` (`main.tex:470`), leaving at most `N + s₁ + s₂` nonzero entries (`N` for
`s₁ = s₂ = 0`, `3N - 2` for `s₁ = s₂ = N - 1`). -/
theorem basicDRT3D_eq_zero_of_lt (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s₁ s₂ : Fin (2 ^ n)) (d : Fin (3 * 2 ^ n)) (hd : d.1 + s₁.1 + s₂.1 < 2 * 2 ^ n) :
    basicDRT3D n f s₁ s₂ d = 0 := by
  rw [basicDRT3D_eq_drt3DGrid]
  refine drt3DGrid_eq_zero_of_lt n f s₁ s₂ ?_
  have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
  omega

/-- Exact addition operation count for `basicDRT3D` across `n` stages (`main.tex:325–358`):
each of `n` stages updates `N * N * 3N = 3 * N ^ 3` output cells using `3` additions,
yielding `9 * N ^ 3 * n` additions (`3 * N ^ 3 * n` 4-term writes). -/
def basicDRT3DOpCount (n : ℕ) : ℕ :=
  n * (3 * (2 ^ n) ^ 3 * 3)

/-- Definitional formula for `Papers.arxiv_2501_13664.basicDRT3DOpCount`. -/
theorem basicDRT3DOpCount_def (n : ℕ) :
    basicDRT3DOpCount n = n * (3 * (2 ^ n) ^ 3 * 3) :=
  rfl

theorem basicDRT3DOpCount_eq (n : ℕ) :
    basicDRT3DOpCount n = 9 * (2 ^ n) ^ 3 * n := by
  simp only [basicDRT3DOpCount]
  ring

end MultiscaleDRT3D

/-! ### Global 12-Dodecant Cube 3D DRT -/

section GlobalDRT3D

private theorem div_lt_four_of_lt_four_mul {x N : ℕ} (hx : x < 4 * N) : x / N < 4 := by
  have hlt : x < N * 4 := by omega
  exact Nat.div_lt_of_lt_mul hlt

private theorem tile_add_lt_four_mul {c q N : ℕ} (hc : c < 4) (hq : q < N) : c * N + q < 4 * N :=
  calc
    c * N + q < c * N + N := by omega
    _ = (c + 1) * N := by ring
    _ ≤ 4 * N := Nat.mul_le_mul_right N hc

/-- Tile index `X / 2^n ∈ Fin 4` in the `4N × 4N` global 3D DRT mosaic. -/
def tileCoord (n : ℕ) (X : Fin (4 * 2 ^ n)) : Fin 4 :=
  ⟨X.1 / 2 ^ n, by
    have hX := X.isLt
    have hlt : X.1 < 2 ^ n * 4 := by omega
    exact Nat.div_lt_of_lt_mul hlt⟩

@[simp]
theorem tileCoord_val (n : ℕ) (X : Fin (4 * 2 ^ n)) :
    (tileCoord n X : ℕ) = X.1 / 2 ^ n :=
  rfl

private theorem tileLookup_aux (n : ℕ) (k : Fin 12) (q : Fin (2 ^ n) × Fin (2 ^ n)) :
    let N := 2 ^ n
    let X : Fin (4 * N) := ⟨(alg2DodecantCoords k).1.1 * N + q.1.1,
      tile_add_lt_four_mul (alg2DodecantCoords k).1.isLt q.1.isLt⟩
    let Y : Fin (4 * N) := ⟨(alg2DodecantCoords k).2.1 * N + q.2.1,
      tile_add_lt_four_mul (alg2DodecantCoords k).2.isLt q.2.isLt⟩
    (tileCoord n X, tileCoord n Y) = alg2DodecantCoords k ∧
      ((⟨X.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
        ⟨Y.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩) : Fin N × Fin N) = q := by
  intro N X Y
  have hpos : 0 < N := Nat.two_pow_pos n
  have hq1 : q.1.1 < N := q.1.isLt
  have hq2 : q.2.1 < N := q.2.isLt
  have hdivX : X.1 / N = (alg2DodecantCoords k).1.1 := by
    dsimp only [X]
    rw [mul_comm _ N, Nat.mul_add_div hpos, Nat.div_eq_of_lt hq1, add_zero]
  have hdivY : Y.1 / N = (alg2DodecantCoords k).2.1 := by
    dsimp only [Y]
    rw [mul_comm _ N, Nat.mul_add_div hpos, Nat.div_eq_of_lt hq2, add_zero]
  have hmodX : X.1 % N = q.1.1 := by
    dsimp only [X]
    rw [mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1]
  have hmodY : Y.1 % N = q.2.1 := by
    dsimp only [Y]
    rw [mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]
  constructor
  · exact Prod.ext (Fin.ext hdivX) (Fin.ext hdivY)
  · exact Prod.ext (Fin.ext hmodX) (Fin.ext hmodY)

/-- Sequential in-place state of volume `f` after executing iterations `0 .. k` of verbatim
Algorithm 2 (`main.tex:444–451`), where `f` is overwritten in place on every iteration. -/
def alg2MutatedState {G : Type*} (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    ℕ → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G
  | 0 => (alg2InOrder 0).apply f
  | k + 1 =>
    if hk : k + 1 < 12 then
      (alg2InOrder ⟨k + 1, hk⟩).apply (alg2MutatedState n f k)
    else alg2MutatedState n f k

@[simp]
theorem alg2MutatedState_zero {G : Type*} (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    alg2MutatedState n f 0 = (alg2InOrder 0).apply f :=
  rfl

theorem alg2MutatedState_succ {G : Type*} (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) (k : ℕ) :
    alg2MutatedState n f (k + 1) =
      if hk : k + 1 < 12 then
        (alg2InOrder ⟨k + 1, hk⟩).apply (alg2MutatedState n f k)
      else alg2MutatedState n f k :=
  rfl

variable {G : Type*} [AddCommMonoid G]

/-- Parameterized 12-dodecant 3D DRT mapping each dodecant `k : Fin 12` under signed axis
permutation `inOrder k` into its `(4N, 4N, 3N)` global mosaic tile using `alg2OutOrder` and
`alg2DodecantCoords` (`main.tex:443–466`). -/
noncomputable def globalDRT3DWith (inOrder : Fin 12 → SignedAxisPerm) (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n)) : G :=
  let N := 2 ^ n
  let tile : Fin 4 × Fin 4 := (tileCoord n X, tileCoord n Y)
  if h : ∃ k : Fin 12, alg2DodecantCoords k = tile then
    let k := Classical.choose h
    let q : Fin N × Fin N :=
      (⟨X.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
       ⟨Y.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
    let s := (outOrderSlopeEquiv N k).symm q
    basicDRT3D n ((inOrder k).apply f) s.1 s.2 d
  else 0

/-- Definitional expansion of `Papers.arxiv_2501_13664.globalDRT3DWith`. -/
theorem globalDRT3DWith_def (inOrder : Fin 12 → SignedAxisPerm) (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    globalDRT3DWith inOrder n f X Y d =
      let N := 2 ^ n
      let tile : Fin 4 × Fin 4 := (tileCoord n X, tileCoord n Y)
      if h : ∃ k : Fin 12, alg2DodecantCoords k = tile then
        let k := Classical.choose h
        let q : Fin N × Fin N :=
          (⟨X.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
           ⟨Y.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
        let s := (outOrderSlopeEquiv N k).symm q
        basicDRT3D n ((inOrder k).apply f) s.1 s.2 d
      else 0 :=
  rfl

/-- Tile-level lookup for `globalDRT3DWith`: at global block `(dC.1, dC.2) = alg2DodecantCoords k`
and permuted slope coordinates `outOrderSlopeEquiv N k (s₁, s₂)`, `globalDRT3DWith` agrees
identically with `basicDRT3D n ((inOrder k).apply f) s₁ s₂ d`. -/
theorem globalDRT3DWith_tile (inOrder : Fin 12 → SignedAxisPerm) (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (k : Fin 12) (s₁ s₂ : Fin (2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    let N := 2 ^ n
    let q := outOrderSlopeEquiv N k (s₁, s₂)
    let X : Fin (4 * N) := ⟨(alg2DodecantCoords k).1.1 * N + q.1.1, by
      have hc := (alg2DodecantCoords k).1.isLt; have hq := q.1.isLt
      exact calc (alg2DodecantCoords k).1.1 * N + q.1.1
          < (alg2DodecantCoords k).1.1 * N + N := by omega
        _ = ((alg2DodecantCoords k).1.1 + 1) * N := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_right N hc⟩
    let Y : Fin (4 * N) := ⟨(alg2DodecantCoords k).2.1 * N + q.2.1, by
      have hc := (alg2DodecantCoords k).2.isLt; have hq := q.2.isLt
      exact calc (alg2DodecantCoords k).2.1 * N + q.2.1
          < (alg2DodecantCoords k).2.1 * N + N := by omega
        _ = ((alg2DodecantCoords k).2.1 + 1) * N := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_right N hc⟩
    globalDRT3DWith inOrder n f X Y d = basicDRT3D n ((inOrder k).apply f) s₁ s₂ d := by
  intro N q X Y
  obtain ⟨htile, hq_eq⟩ := tileLookup_aux n k q
  have hex : ∃ k' : Fin 12, alg2DodecantCoords k' = (tileCoord n X, tileCoord n Y) :=
    ⟨k, htile.symm⟩
  have hk_eq : Classical.choose hex = k :=
    alg2DodecantCoords_injective ((Classical.choose_spec hex).trans htile)
  rw [globalDRT3DWith_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex), hk_eq]
  have hq_eq' : (⟨X.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
      ⟨Y.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩) = q := hq_eq
  rw [hq_eq']
  dsimp only [q]
  rw [Equiv.symm_apply_apply]

/-- Corner blocks outside the 12 dodecant cells vanish identically in `globalDRT3DWith`. -/
theorem globalDRT3DWith_eq_zero_of_outside (inOrder : Fin 12 → SignedAxisPerm) (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n))
    (hout : ∀ k : Fin 12, alg2DodecantCoords k ≠ (tileCoord n X, tileCoord n Y)) :
    globalDRT3DWith inOrder n f X Y d = 0 := by
  have hnot : ¬ ∃ k : Fin 12, alg2DodecantCoords k = (tileCoord n X, tileCoord n Y) := by
    rintro ⟨k, hk⟩
    exact hout k hk
  simp [globalDRT3DWith, hnot]

/-- Repaired 12-dodecant 3D DRT of a cube using `repairedDRTInOrder` on read-only copies of `f`.
-/
noncomputable def repairedGlobalDRT3D (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    Fin (4 * 2 ^ n) → Fin (4 * 2 ^ n) → Fin (3 * 2 ^ n) → G :=
  globalDRT3DWith repairedDRTInOrder n f

/-- Definitional expansion of `Papers.arxiv_2501_13664.repairedGlobalDRT3D`. -/
theorem repairedGlobalDRT3D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    repairedGlobalDRT3D n f X Y d = globalDRT3DWith repairedDRTInOrder n f X Y d :=
  rfl

/-- Verbatim Algorithm 2 global 3D DRT using `alg2InOrder` on read-only copies of `f`. -/
noncomputable def alg2GlobalDRT3DReadOnly (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    Fin (4 * 2 ^ n) → Fin (4 * 2 ^ n) → Fin (3 * 2 ^ n) → G :=
  globalDRT3DWith alg2InOrder n f

/-- Definitional expansion of `Papers.arxiv_2501_13664.alg2GlobalDRT3DReadOnly`. -/
theorem alg2GlobalDRT3DReadOnly_def (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    alg2GlobalDRT3DReadOnly n f X Y d = globalDRT3DWith alg2InOrder n f X Y d :=
  rfl

/-- Verbatim in-place mutation trace of Algorithm 2 (`main.tex:444–466`): tile `k` computes
`basicDRT3D` on `alg2MutatedState n f k.1` rather than `(alg2InOrder k).apply f`. -/
noncomputable def alg2GlobalDRT3DBuggy (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n)) : G :=
  let N := 2 ^ n
  let tile : Fin 4 × Fin 4 := (tileCoord n X, tileCoord n Y)
  if h : ∃ k : Fin 12, alg2DodecantCoords k = tile then
    let k := Classical.choose h
    let q : Fin N × Fin N :=
      (⟨X.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
       ⟨Y.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
    let s := (outOrderSlopeEquiv N k).symm q
    basicDRT3D n (alg2MutatedState n f k.1) s.1 s.2 d
  else 0

/-- Definitional expansion of `Papers.arxiv_2501_13664.alg2GlobalDRT3DBuggy`. -/
theorem alg2GlobalDRT3DBuggy_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (X Y : Fin (4 * 2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    alg2GlobalDRT3DBuggy n f X Y d =
      let N := 2 ^ n
      let tile : Fin 4 × Fin 4 := (tileCoord n X, tileCoord n Y)
      if h : ∃ k : Fin 12, alg2DodecantCoords k = tile then
        let k := Classical.choose h
        let q : Fin N × Fin N :=
          (⟨X.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
           ⟨Y.1 % N, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
        let s := (outOrderSlopeEquiv N k).symm q
        basicDRT3D n (alg2MutatedState n f k.1) s.1 s.2 d
      else 0 :=
  rfl

/-- Tile-level lookup for `alg2GlobalDRT3DBuggy` showing each tile `k` receives the cumulative
mutated state `alg2MutatedState n f k.1`. -/
theorem alg2GlobalDRT3DBuggy_tile (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G)
    (k : Fin 12) (s₁ s₂ : Fin (2 ^ n)) (d : Fin (3 * 2 ^ n)) :
    let N := 2 ^ n
    let q := outOrderSlopeEquiv N k (s₁, s₂)
    let X : Fin (4 * N) := ⟨(alg2DodecantCoords k).1.1 * N + q.1.1, by
      have hc := (alg2DodecantCoords k).1.isLt; have hq := q.1.isLt
      exact calc (alg2DodecantCoords k).1.1 * N + q.1.1
          < (alg2DodecantCoords k).1.1 * N + N := by omega
        _ = ((alg2DodecantCoords k).1.1 + 1) * N := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_right N hc⟩
    let Y : Fin (4 * N) := ⟨(alg2DodecantCoords k).2.1 * N + q.2.1, by
      have hc := (alg2DodecantCoords k).2.isLt; have hq := q.2.isLt
      exact calc (alg2DodecantCoords k).2.1 * N + q.2.1
          < (alg2DodecantCoords k).2.1 * N + N := by omega
        _ = ((alg2DodecantCoords k).2.1 + 1) * N := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_right N hc⟩
    alg2GlobalDRT3DBuggy n f X Y d = basicDRT3D n (alg2MutatedState n f k.1) s₁ s₂ d := by
  intro N q X Y
  obtain ⟨htile, hq_eq⟩ := tileLookup_aux n k q
  have hex : ∃ k' : Fin 12, alg2DodecantCoords k' = (tileCoord n X, tileCoord n Y) :=
    ⟨k, htile.symm⟩
  have hk_eq : Classical.choose hex = k :=
    alg2DodecantCoords_injective ((Classical.choose_spec hex).trans htile)
  rw [alg2GlobalDRT3DBuggy_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex), hk_eq]
  have hq_eq' : (⟨X.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
      ⟨Y.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩) = q := hq_eq
  rw [hq_eq']
  dsimp only [q]
  rw [Equiv.symm_apply_apply]

end GlobalDRT3D

end Papers.arxiv_2501_13664
