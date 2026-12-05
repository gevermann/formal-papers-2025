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

public import Papers.arxiv_2501_13664.DiscreteLines

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Conventional 2D Multiscale Discrete Radon Transform, Full Sinogram, and Exact Injectivity

This module formalizes the 2D multiscale discrete Radon transform (DRT) on dyadic `N × N` grids
(`N = 2 ^ n`) over arbitrary additive commutative monoids (`[AddCommMonoid G]`, e.g., `ℕ`, `ℤ`,
`ℝ`, `ZMod 256`) and proves exact algebraic injectivity over `[AddCommGroup G]`:

1. **Discrete 2D DRT and stage invariant**:
   - `Papers.arxiv_2501_13664.drt2D`: single-quadrant summation
     $\tilde f(s, d) = \sum_{u < 2^n} f(\lambda(\mathbf{u}), l^n_s(\mathbf{u}) + d)$.
   - `Papers.arxiv_2501_13664.drt2DPartial`: partial transform $\tilde f^m(\mathbf{s} \mid
   \mathbf{v} \mid d)$
     at scale `0 ≤ m ≤ n`, shown to satisfy the initial identity at `m = 0`, the stage
     transition recurrence `drt2DPartial_succ` for all `m < n`, and the
     final identity `drt2DPartial_self` at `m = n`.
2. **Bounded support and 4-quadrant full sinogram**:
   - `Papers.arxiv_2501_13664.drt2DGrid`: specialization to `N × N` grids zero-padded in `ℤ`,
   supported
     strictly within `-(s : ℤ) ≤ d < N` (`-(N - 1) ≤ d ≤ N - 1`, i.e., `2N - 1` displacements).
   - `Papers.arxiv_2501_13664.sinogram2DQuad`: combining 4 mirrored/transposed quadrant runs
   covering
     angles in $[0^\circ, 45^\circ]$, $[-45^\circ, 0^\circ]$, $[45^\circ, 90^\circ]$, and
     $[90^\circ, 135^\circ]$.
3. **Exact algebraic injectivity**:
   - `Papers.arxiv_2501_13664.eq_zero_of_drt2D_eq_zero`: subtracting the `s = 2k` and `s = 2k + 1`
   sums
     yields a telescoping difference in the right half (`2^n ≤ x`), proving injectivity on any
     vertically compactly supported grid over `[AddCommGroup G]` by induction on `n`.
   - `Papers.arxiv_2501_13664.drt2DGrid_injective`: injectivity of single-quadrant `drt2DGrid`
   using only
     the `2N - 1` displacements `-(N - 1) ≤ d < N`.

## Main declarations

* `Papers.arxiv_2501_13664.extend2D`, `Papers.arxiv_2501_13664.drt2D`,
  `Papers.arxiv_2501_13664.drt2DGrid`,
  `Papers.arxiv_2501_13664.drt2DPartial`, `Papers.arxiv_2501_13664.drt2DPartial_zero`,
  `Papers.arxiv_2501_13664.drt2DPartial_succ`, `Papers.arxiv_2501_13664.drt2DPartial_self`
* `Papers.arxiv_2501_13664.drt2DGrid_eq_zero_of_lt`,
  `Papers.arxiv_2501_13664.drt2DGrid_eq_zero_of_le`,
  `Papers.arxiv_2501_13664.sinogram2DQuad`
* `Papers.arxiv_2501_13664.drt2D_even_odd_sub`,
  `Papers.arxiv_2501_13664.eq_zero_of_drt2D_eq_zero`,
  `Papers.arxiv_2501_13664.drt2DGrid_injective`

## Source correspondence

* Section 2.1, `\label{eq:GotzfDRT}` (`main.tex:176`): `drt2D`, `drt2D_bitVec`, `drt2DGrid`.
* Section 2.1, `\label{eq:our2Dfm}` and `\label{eq:map2D}` (`main.tex:188–206`): `drt2DPartial`,
  `drt2DPartial_bitVec`, `drt2DPartial_zero`, `drt2DPartial_succ`, `drt2DPartial_self`.
* Section 1.2 & Section 2.2, displacement bounds and 4-quadrant full sinogram
  (`main.tex:98, 226–234`): `drt2DGrid_eq_zero_of_lt`, `drt2DGrid_eq_zero_of_le`, `sinogram2DQuad`.
* Section 1.3 & Section 5, exact algebraic invertibility (`main.tex:49, 816`):
  `drt2D_even_odd_sub`, `eq_zero_of_drt2D_eq_zero`, `drt2DGrid_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13664

/-! ### Grid Extension and 2D Forward DRT -/

section ForwardDRT2D

variable {G : Type*} [AddCommMonoid G]

/-- Zero-padding a finite `N × N` grid `f : Fin (2 ^ n) → Fin (2 ^ n) → G` onto `Fin (2 ^ n) ×
ℤ`. -/
def extend2D (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (x : Fin (2 ^ n)) (d : ℤ) : G :=
  if h : 0 ≤ d ∧ d < (2 ^ n : ℤ) then
    f x ⟨d.toNat, by
      have : 0 ≤ d := h.1
      have : d < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2
      omega⟩
  else 0

/-- Definitional formula for `Papers.arxiv_2501_13664.extend2D`. -/
theorem extend2D_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (x : Fin (2 ^ n)) (d : ℤ) :
    extend2D n f x d =
      if h : 0 ≤ d ∧ d < (2 ^ n : ℤ) then
        f x ⟨d.toNat, by
          have : 0 ≤ d := h.1
          have : d < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2
          omega⟩
      else 0 :=
  rfl

@[grind =]
theorem extend2D_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (x : Fin (2 ^ n)) (d : ℤ) :
    extend2D n f x d =
      if h : 0 ≤ d ∧ d < (2 ^ n : ℤ) then
        f x ⟨d.toNat, by
          have : 0 ≤ d := h.1
          have : d < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h.2
          omega⟩
      else 0 :=
  rfl

@[simp]
theorem extend2D_natCast (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (x y : Fin (2 ^ n)) :
    extend2D n f x (y.1 : ℤ) = f x y := by
  have hy : 0 ≤ (y.1 : ℤ) ∧ (y.1 : ℤ) < (2 ^ n : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast y.isLt⟩
  simp [extend2D_apply, hy]

theorem extend2D_eq_zero_of_lt (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (x : Fin (2 ^ n))
    {d : ℤ} (hd : d < 0) : extend2D n f x d = 0 := by
  simp [extend2D_apply, not_le.mpr hd]

theorem extend2D_eq_zero_of_ge (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (x : Fin (2 ^ n))
    {d : ℤ} (hd : (2 ^ n : ℤ) ≤ d) : extend2D n f x d = 0 := by
  simp [extend2D_apply, not_lt.mpr hd]

/-- Single-quadrant 2D discrete Radon transform of
`f : Fin (2 ^ n) → ℤ → G`: $\tilde f(s, d) = \sum_{u < 2^n} f(u, l^n_s(u) + d)$. -/
def drt2D (n : ℕ) (f : Fin (2 ^ n) → ℤ → G) (s : Fin (2 ^ n)) (d : ℤ) : G :=
  ∑ u : Fin (2 ^ n), f u ((discreteLine n s.1 u.1 : ℕ) + d)

/-- Definitional formula for `Papers.arxiv_2501_13664.drt2D`. -/
theorem drt2D_def (n : ℕ) (f : Fin (2 ^ n) → ℤ → G) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2D n f s d = ∑ u : Fin (2 ^ n), f u ((discreteLine n s.1 u.1 : ℕ) + d) :=
  rfl

@[grind =]
theorem drt2D_apply (n : ℕ) (f : Fin (2 ^ n) → ℤ → G) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2D n f s d = ∑ u : Fin (2 ^ n), f u ((discreteLine n s.1 u.1 : ℕ) + d) :=
  rfl

/-- Bit-vector form of `drt2D` matching $\sum_{\mathbf{u} \in \mathbb{Z}_2^n}
f(\lambda(\mathbf{u}), l^n_s(\mathbf{u}) + d)$. -/
theorem drt2D_bitVec (n : ℕ) (f : Fin (2 ^ n) → ℤ → G) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2D n f s d =
      ∑ u : Fin n → Fin 2, f (binDecodeEquiv n u)
        ((discreteLine n s.1 (binDecode n u) : ℕ) + d) := by
  rw [drt2D_apply]
  symm
  exact Fintype.sum_equiv (binDecodeEquiv n) _ _ fun u ↦ by simp

@[simp]
theorem drt2D_zero (n : ℕ) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2D n (fun _ _ ↦ (0 : G)) s d = 0 := by
  simp [drt2D_apply]

theorem drt2D_add (n : ℕ) (f g : Fin (2 ^ n) → ℤ → G) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2D n (fun x z ↦ f x z + g x z) s d = drt2D n f s d + drt2D n g s d := by
  simp [drt2D_apply, Finset.sum_add_distrib]

/-- Stage-`m` partial 2D discrete Radon transform for `m ≤ n`:
$\tilde f^m(\mathbf{s} \mid \mathbf{v} \mid d) =
\sum_{\mathbf{u} \in \mathbb{Z}_2^m} f(\lambda(\mathbf{u}, \mathbf{v}),
l^m_{\lambda(\mathbf{s})}(\mathbf{u}) + d)$. -/
def drt2DPartial (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → ℤ → G)
    (s : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d : ℤ) : G :=
  ∑ u : Fin (2 ^ m),
    let idx : Fin (2 ^ n) :=
      ⟨u.1 + 2 ^ m * v.1, by
        have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
        have hlt := ((dyadicSplitEquiv m (n - m)).symm (u, v)).isLt
        simpa [hsum] using hlt⟩
    f idx ((discreteLine m s.1 u.1 : ℕ) + d)

/-- Definitional formula for `Papers.arxiv_2501_13664.drt2DPartial`. -/
theorem drt2DPartial_def (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → ℤ → G)
    (s : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d : ℤ) :
    drt2DPartial n m hm f s v d =
      ∑ u : Fin (2 ^ m),
        let idx : Fin (2 ^ n) :=
          ⟨u.1 + 2 ^ m * v.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u, v)).isLt
            simpa [hsum] using hlt⟩
        f idx ((discreteLine m s.1 u.1 : ℕ) + d) :=
  rfl

@[grind =]
theorem drt2DPartial_apply (n m : ℕ) (hm : m ≤ n) (f : Fin (2 ^ n) → ℤ → G)
    (s : Fin (2 ^ m)) (v : Fin (2 ^ (n - m))) (d : ℤ) :
    drt2DPartial n m hm f s v d =
      ∑ u : Fin (2 ^ m),
        let idx : Fin (2 ^ n) :=
          ⟨u.1 + 2 ^ m * v.1, by
            have hsum : m + (n - m) = n := Nat.add_sub_cancel' hm
            have hlt := ((dyadicSplitEquiv m (n - m)).symm (u, v)).isLt
            simpa [hsum] using hlt⟩
        f idx ((discreteLine m s.1 u.1 : ℕ) + d) :=
  rfl

/-- At stage `m = 0`, `drt2DPartial` reduces directly to the input function `f`. -/
@[simp]
theorem drt2DPartial_zero (n : ℕ) (f : Fin (2 ^ n) → ℤ → G) (v : Fin (2 ^ (n - 0))) (d : ℤ) :
    drt2DPartial n 0 (Nat.zero_le n) f 0 v d = f ⟨v.1, v.isLt⟩ d := by
  simp [drt2DPartial_apply]

/-- At the final stage `m = n`, `drt2DPartial` agrees with the full transform `drt2D`. -/
theorem drt2DPartial_self (n : ℕ) (f : Fin (2 ^ n) → ℤ → G) (s : Fin (2 ^ n))
    (v : Fin (2 ^ (n - n))) (d : ℤ) :
    drt2DPartial n n le_rfl f s v d = drt2D n f s d := by
  have hpow : 2 ^ (n - n) = 1 := by simp
  have hv : v.1 = 0 := by have := v.isLt; omega
  simp only [drt2DPartial_apply, drt2D_apply, hv, mul_zero, add_zero]

private def dyadicSuccEquiv (m : ℕ) : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m) × Fin 2 where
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
private theorem dyadicSuccEquiv_symm_val (m : ℕ) (p : Fin (2 ^ m) × Fin 2) :
    ((dyadicSuccEquiv m).symm p : ℕ) = p.1.1 + 2 ^ m * p.2.1 :=
  rfl

/-- Bound `2 * v < 2 ^ (n - m)` when `v < 2 ^ (n - (m + 1))` and `m + 1 ≤ n`. -/
theorem dblFin0_lt {n m : ℕ} (hm : m + 1 ≤ n) (v : Fin (2 ^ (n - (m + 1)))) :
    2 * v.1 < 2 ^ (n - m) := by
  have hv := v.isLt
  have hpow : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
    rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']
  omega

/-- Bound `1 + 2 * v < 2 ^ (n - m)` when `v < 2 ^ (n - (m + 1))` and `m + 1 ≤ n`. -/
theorem dblFin1_lt {n m : ℕ} (hm : m + 1 ≤ n) (v : Fin (2 ^ (n - (m + 1)))) :
    1 + 2 * v.1 < 2 ^ (n - m) := by
  have hv := v.isLt
  have hpow : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
    rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ']
  omega

/-- Stage transition recurrence:
$\tilde f^{m+1}(s_{n-m-1}, \boldsymbol{\sigma} \mid \mathbf{v} \mid d) =
\tilde f^m(\boldsymbol{\sigma} \mid 0, \mathbf{v} \mid d) +
\tilde f^m(\boldsymbol{\sigma} \mid 1, \mathbf{v} \mid d + s_{n-m-1} +
\lambda(\boldsymbol{\sigma}))$. -/
theorem drt2DPartial_succ (n m : ℕ) (hm : m + 1 ≤ n) (f : Fin (2 ^ n) → ℤ → G)
    (b : Fin 2) (σ : Fin (2 ^ m)) (v : Fin (2 ^ (n - (m + 1)))) (d : ℤ) :
    let s' : Fin (2 ^ (m + 1)) := ⟨b.1 + 2 * σ.1, by
      have hb := b.isLt; have hσ := σ.isLt; rw [pow_succ']; omega⟩
    let v₀ : Fin (2 ^ (n - m)) := ⟨2 * v.1, dblFin0_lt hm v⟩
    let v₁ : Fin (2 ^ (n - m)) := ⟨1 + 2 * v.1, dblFin1_lt hm v⟩
    drt2DPartial n (m + 1) hm f s' v d =
      drt2DPartial n m (Nat.le_of_succ_le hm) f σ v₀ d +
        drt2DPartial n m (Nat.le_of_succ_le hm) f σ v₁ (d + b.1 + σ.1) := by
  intro s' v₀ v₁
  rw [drt2DPartial_apply]
  have hsum :
      (∑ u : Fin (2 ^ (m + 1)),
        f ⟨u.1 + 2 ^ (m + 1) * v.1, by
          have hadd : m + 1 + (n - (m + 1)) = n := Nat.add_sub_cancel' hm
          have hlt := ((dyadicSplitEquiv (m + 1) (n - (m + 1))).symm (u, v)).isLt
          simpa [hadd] using hlt⟩ ((discreteLine (m + 1) s'.1 u.1 : ℕ) + d)) =
      ∑ p : Fin (2 ^ m) × Fin 2,
        f ⟨(p.1.1 + 2 ^ m * p.2.1) + 2 ^ (m + 1) * v.1, by
          have hadd : m + 1 + (n - (m + 1)) = n := Nat.add_sub_cancel' hm
          have hlt := ((dyadicSplitEquiv (m + 1) (n - (m + 1))).symm
            ((dyadicSuccEquiv m).symm p, v)).isLt
          simpa [hadd] using hlt⟩
          ((discreteLine (m + 1) s'.1 (p.1.1 + 2 ^ m * p.2.1) : ℕ) + d) :=
    Fintype.sum_equiv (dyadicSuccEquiv m) _ _ fun u ↦ by
      have hval : ((dyadicSuccEquiv m u).1.1 + 2 ^ m * (dyadicSuccEquiv m u).2.1) = u.1 :=
        congrArg Fin.val ((dyadicSuccEquiv m).left_inv u)
      simp only [hval]
  rw [hsum, Fintype.sum_prod_type_right, Fin.sum_univ_two, drt2DPartial_apply, drt2DPartial_apply]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hl : discreteLine (m + 1) (b.1 + 2 * σ.1) (u.1 + 2 ^ m * 0) =
        discreteLine m σ.1 u.1 := by
      simpa using discreteLine_step_bit m b.1 σ.1 u.1 0 b.isLt (by omega) u.isLt
    have hidx : u.1 + 2 ^ m * 0 + 2 ^ (m + 1) * v.1 = u.1 + 2 ^ m * (2 * v.1) := by
      rw [pow_succ']; ring
    simp only [Fin.val_zero, s', v₀, hl]
    congr 1
    exact Fin.ext hidx
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hl : discreteLine (m + 1) (b.1 + 2 * σ.1) (u.1 + 2 ^ m * 1) =
        discreteLine m σ.1 u.1 + (b.1 + σ.1) := by
      simpa using discreteLine_step_bit m b.1 σ.1 u.1 1 b.isLt (by omega) u.isLt
    have hidx : u.1 + 2 ^ m * 1 + 2 ^ (m + 1) * v.1 = u.1 + 2 ^ m * (1 + 2 * v.1) := by
      rw [pow_succ']; ring
    have hd : ((discreteLine m σ.1 u.1 + (b.1 + σ.1) : ℕ) : ℤ) + d =
        (discreteLine m σ.1 u.1 : ℤ) + (d + b.1 + σ.1) := by
      push_cast; ring
    simp only [Fin.val_one, s', v₁, hl, hd]
    congr 1
    exact Fin.ext hidx

/-- Finite-grid 2D DRT on `f : Fin (2 ^ n) → Fin (2 ^ n) → G` zero-padded off `[0, 2^n)`. -/
def drt2DGrid (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (s : Fin (2 ^ n)) (d : ℤ) : G :=
  drt2D n (extend2D n f) s d

/-- Definitional formula for `Papers.arxiv_2501_13664.drt2DGrid`. -/
theorem drt2DGrid_def (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2DGrid n f s d = drt2D n (extend2D n f) s d :=
  rfl

@[grind =]
theorem drt2DGrid_apply (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (s : Fin (2 ^ n)) (d : ℤ) :
    drt2DGrid n f s d = drt2D n (extend2D n f) s d :=
  rfl

/-- Any displacement `d < -(s : ℤ)` misses the `[0, N)^2` grid and yields `0`. -/
theorem drt2DGrid_eq_zero_of_lt (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s : Fin (2 ^ n)) {d : ℤ} (hd : d < -(s.1 : ℤ)) :
    drt2DGrid n f s d = 0 := by
  rw [drt2DGrid_apply, drt2D_apply]
  refine Finset.sum_eq_zero fun u _ ↦ extend2D_eq_zero_of_lt n f u ?_
  have hle : (discreteLine n s.1 u.1 : ℤ) ≤ (s.1 : ℤ) := by
    exact_mod_cast discreteLine_le s.isLt u.1
  omega

/-- Any displacement `d ≥ 2 ^ n` misses the `[0, N)^2` grid and yields `0`. -/
theorem drt2DGrid_eq_zero_of_le (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s : Fin (2 ^ n)) {d : ℤ} (hd : (2 ^ n : ℤ) ≤ d) :
    drt2DGrid n f s d = 0 := by
  rw [drt2DGrid_apply, drt2D_apply]
  refine Finset.sum_eq_zero fun u _ ↦ extend2D_eq_zero_of_ge n f u ?_
  omega

/-- The 4-quadrant full sinogram (`§2.2`): applies single-quadrant `drt2DGrid` to the 4 axis
mirror/transpose symmetries covering `[0°, 45°]`, `[-45°, 0°]`, `[45°, 90°]`, and `[90°, 135°]`.
-/
def sinogram2DQuad (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G) (q : Fin 4)
    (s : Fin (2 ^ n)) (d : ℤ) : G :=
  let N := 2 ^ n
  let flipFin (y : Fin N) : Fin N := ⟨N - 1 - y.1, by have := y.isLt; omega⟩
  match q with
  | 0 => drt2DGrid n f s d
  | 1 => drt2DGrid n (fun x y ↦ f x (flipFin y)) s d
  | 2 => drt2DGrid n (fun x y ↦ f y x) s d
  | 3 => drt2DGrid n (fun x y ↦ f (flipFin y) x) s d

private lemma extend2D_flip_eq (n : ℕ) (g : Fin (2 ^ n) → G) (z : ℤ) :
    extend2D n (fun _ y ↦ g ⟨2 ^ n - 1 - y.1, by have := y.isLt; omega⟩) 0 z =
      extend2D n (fun _ y ↦ g y) 0 ((2 ^ n : ℤ) - 1 - z) := by
  have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
  simp only [extend2D_apply]
  split_ifs with h1 h2 h2
  · have hge1 : 0 ≤ z := h1.1
    have hlt1 : z < ((2 ^ n : ℕ) : ℤ) := by rw [← hN]; exact h1.2
    have hge2 : 0 ≤ ((2 ^ n : ℕ) : ℤ) - 1 - z := by rw [← hN] at *; exact h2.1
    have hlt2 : ((2 ^ n : ℕ) : ℤ) - 1 - z < ((2 ^ n : ℕ) : ℤ) := by rw [← hN] at *; exact h2.2
    have hsub : (2 ^ n : ℤ) - 1 - z = ((2 ^ n : ℕ) : ℤ) - 1 - z := by rw [hN]
    have hval : 2 ^ n - 1 - z.toNat = ((2 ^ n : ℤ) - 1 - z).toNat := by rw [hsub]; omega
    congr 1
    exact Fin.ext hval
  · exfalso; apply h2; omega
  · exfalso; apply h1; omega
  · rfl

@[simp, grind =]
theorem sinogram2DQuad_zero (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s : Fin (2 ^ n)) (d : ℤ) :
    sinogram2DQuad n f 0 s d = drt2DGrid n f s d :=
  rfl

/-- Quadrant `1` (`[-45°, 0°]`) sums `f(x, N - 1 - (l^n_s(x) + d))` along descending discrete
lines. -/
theorem sinogram2DQuad_one (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s : Fin (2 ^ n)) (d : ℤ) :
    sinogram2DQuad n f 1 s d =
      ∑ x : Fin (2 ^ n),
        extend2D n f x ((2 ^ n : ℤ) - 1 - ((discreteLine n s.1 x.1 : ℕ) + d)) := by
  simp only [sinogram2DQuad, drt2DGrid_apply, drt2D_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact extend2D_flip_eq n (f x) ((discreteLine n s.1 x.1 : ℕ) + d)

/-- Quadrant `2` (`[45°, 90°]`) sums `f(l^n_s(y) + d, y)` along predominantly vertical lines. -/
theorem sinogram2DQuad_two (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s : Fin (2 ^ n)) (d : ℤ) :
    sinogram2DQuad n f 2 s d =
      ∑ y : Fin (2 ^ n),
        extend2D n (fun y' x' ↦ f x' y') y ((discreteLine n s.1 y.1 : ℕ) + d) :=
  rfl

/-- Quadrant `3` (`[90°, 135°]`) sums `f(N - 1 - (l^n_s(y) + d), y)` along negatively sloped
vertical lines. -/
theorem sinogram2DQuad_three (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → G)
    (s : Fin (2 ^ n)) (d : ℤ) :
    sinogram2DQuad n f 3 s d =
      ∑ y : Fin (2 ^ n),
        extend2D n (fun y' x' ↦ f x' y') y
          ((2 ^ n : ℤ) - 1 - ((discreteLine n s.1 y.1 : ℕ) + d)) := by
  simp only [sinogram2DQuad, drt2DGrid_apply, drt2D_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact extend2D_flip_eq n (fun x ↦ f x y) ((discreteLine n s.1 y.1 : ℕ) + d)

end ForwardDRT2D

/-! ### Exact Algebraic Injectivity over `[AddCommGroup G]` -/

section Injectivity2D

variable {G : Type*} [AddCommGroup G]

private lemma drt2D_split_sum (n : ℕ) (f : Fin (2 ^ (n + 1)) → ℤ → G)
    (s : Fin (2 ^ (n + 1))) (d : ℤ) :
    let fLeft : Fin (2 ^ n) → ℤ → G := fun x z ↦ f ⟨x.1, by
      have := x.isLt; rw [pow_succ']; omega⟩ z
    let fRight : Fin (2 ^ n) → ℤ → G := fun x z ↦ f ⟨x.1 + 2 ^ n, by
      have := x.isLt; rw [pow_succ']; omega⟩ z
    drt2D (n + 1) f s d =
      (∑ x : Fin (2 ^ n), fLeft x ((discreteLine (n + 1) s.1 x.1 : ℕ) + d)) +
        ∑ x : Fin (2 ^ n), fRight x ((discreteLine (n + 1) s.1 (x.1 + 2 ^ n) : ℕ) + d) := by
  intro fLeft fRight
  rw [drt2D_apply]
  have hsum :
      (∑ u : Fin (2 ^ (n + 1)), f u ((discreteLine (n + 1) s.1 u.1 : ℕ) + d)) =
      ∑ p : Fin (2 ^ n) × Fin 2,
        f ((dyadicSuccEquiv n).symm p)
          ((discreteLine (n + 1) s.1 (p.1.1 + 2 ^ n * p.2.1) : ℕ) + d) :=
    Fintype.sum_equiv (dyadicSuccEquiv n) _ _ fun u ↦ by
      have hval : ((dyadicSuccEquiv n u).1.1 + 2 ^ n * (dyadicSuccEquiv n u).2.1) = u.1 :=
        congrArg Fin.val ((dyadicSuccEquiv n).left_inv u)
      simp only [hval, Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : (dyadicSuccEquiv n).symm (x, 1) =
      ⟨x.1 + 2 ^ n, by have := x.isLt; rw [pow_succ']; omega⟩ :=
    Fin.ext (by simp [dyadicSuccEquiv])
  simp only [hx, Fin.val_one, mul_one, fRight]

private lemma discreteLine_two_mul_left {n : ℕ} (k x : Fin (2 ^ n)) :
    discreteLine (n + 1) (2 * k.1) x.1 = discreteLine n k.1 x.1 := by
  have hbit : x.1.testBit n = false := Nat.testBit_eq_false_of_lt x.isLt
  rw [discreteLine_two_mul (Nat.zero_lt_succ n) k.1 x.1]
  simp [hbit, Nat.mod_eq_of_lt x.isLt]

private lemma discreteLine_two_mul_right {n : ℕ} (k x : Fin (2 ^ n)) :
    discreteLine (n + 1) (2 * k.1) (x.1 + 2 ^ n) = discreteLine n k.1 x.1 + k.1 := by
  have hbit : (x.1 + 2 ^ n).testBit n = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show x.1 + 2 ^ n = x.1 + 2 ^ n * 1 by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt x.isLt, zero_add]
    simp
  have hmod : (x.1 + 2 ^ n) % 2 ^ n = x.1 := by
    rw [show x.1 + 2 ^ n = x.1 + 2 ^ n * 1 by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt x.isLt]
  rw [discreteLine_two_mul (Nat.zero_lt_succ n) k.1 (x.1 + 2 ^ n)]
  simp [hbit, hmod]

/-- Subtracting the `2k` and `2k + 1` lines cancels the left half `x < 2 ^ n` and yields a
unit-step displacement difference of the right half `x ≥ 2 ^ n`. -/
theorem drt2D_even_odd_sub (n : ℕ) (f : Fin (2 ^ (n + 1)) → ℤ → G)
    (k : Fin (2 ^ n)) (d : ℤ) :
    let k0 : Fin (2 ^ (n + 1)) := ⟨2 * k.1, by have := k.isLt; rw [pow_succ']; omega⟩
    let k1 : Fin (2 ^ (n + 1)) := ⟨2 * k.1 + 1, by have := k.isLt; rw [pow_succ']; omega⟩
    let fRight : Fin (2 ^ n) → ℤ → G := fun x z ↦ f ⟨x.1 + 2 ^ n, by
      have := x.isLt; rw [pow_succ']; omega⟩ z
    drt2D (n + 1) f k0 d - drt2D (n + 1) f k1 d =
      drt2D n fRight k (d + k.1) - drt2D n fRight k (d + k.1 + 1) := by
  intro k0 k1 fRight
  let fLeft : Fin (2 ^ n) → ℤ → G := fun x z ↦ f ⟨x.1, by
    have := x.isLt; rw [pow_succ']; omega⟩ z
  have hk1L (x : Fin (2 ^ n)) : discreteLine (n + 1) k1.1 x.1 = discreteLine n k.1 x.1 := by
    have hbit : x.1.testBit n = false := Nat.testBit_eq_false_of_lt x.isLt
    rw [discreteLine_two_mul_add_one (Nat.zero_lt_succ n) k.1 x.1]
    simp [hbit, Nat.mod_eq_of_lt x.isLt]
  have hk1R (x : Fin (2 ^ n)) :
      discreteLine (n + 1) k1.1 (x.1 + 2 ^ n) = discreteLine n k.1 x.1 + (k.1 + 1) := by
    have hbit : (x.1 + 2 ^ n).testBit n = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show x.1 + 2 ^ n = x.1 + 2 ^ n * 1 by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt x.isLt, zero_add]
      simp
    have hmod : (x.1 + 2 ^ n) % 2 ^ n = x.1 := by
      rw [show x.1 + 2 ^ n = x.1 + 2 ^ n * 1 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt x.isLt]
    rw [discreteLine_two_mul_add_one (Nat.zero_lt_succ n) k.1 (x.1 + 2 ^ n)]
    simp [hbit, hmod]
  rw [drt2D_split_sum n f k0 d, drt2D_split_sum n f k1 d]
  have hL : (∑ x : Fin (2 ^ n), fLeft x ((discreteLine (n + 1) k0.1 x.1 : ℕ) + d)) =
      ∑ x : Fin (2 ^ n), fLeft x ((discreteLine (n + 1) k1.1 x.1 : ℕ) + d) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show k0.1 = 2 * k.1 from rfl, discreteLine_two_mul_left k x, hk1L x]
  have hR0 : (∑ x : Fin (2 ^ n), fRight x ((discreteLine (n + 1) k0.1 (x.1 + 2 ^ n) : ℕ) + d)) =
      drt2D n fRight k (d + k.1) := by
    rw [drt2D_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show k0.1 = 2 * k.1 from rfl, discreteLine_two_mul_right k x]
    push_cast
    ring_nf
  have hR1 : (∑ x : Fin (2 ^ n), fRight x ((discreteLine (n + 1) k1.1 (x.1 + 2 ^ n) : ℕ) + d)) =
      drt2D n fRight k (d + k.1 + 1) := by
    rw [drt2D_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hk1R x]
    push_cast
    ring_nf
  rw [hL, hR0, hR1]
  abel

/-- Exact algebraic injectivity of single-quadrant 2D DRT over any `[AddCommGroup G]`:
if `f : Fin (2 ^ n) → ℤ → G` vanishes outside `[a, b)` and `drt2D n f s d = 0` for all
slopes `s : Fin (2 ^ n)` and displacements `a - s ≤ d < b`, then `f = 0`. -/
theorem eq_zero_of_drt2D_eq_zero {n : ℕ} {a b : ℤ}
    (f : Fin (2 ^ n) → ℤ → G)
    (hsupp : ∀ x (z : ℤ), z < a ∨ b ≤ z → f x z = 0)
    (hdrt : ∀ (s : Fin (2 ^ n)) (d : ℤ), a - s.1 ≤ d → d < b → drt2D n f s d = 0) :
    ∀ x (z : ℤ), f x z = 0 := by
  induction n with
  | zero =>
    intro x z
    have hx0 : x = 0 := Fin.ext (by have := x.isLt; simp at this; omega)
    subst hx0
    by_cases hz : z < a ∨ b ≤ z
    · exact hsupp 0 z hz
    · have hz' : a ≤ z ∧ z < b := by omega
      have h0 : drt2D 0 f 0 z = 0 := hdrt 0 z (by simpa using hz'.1) hz'.2
      simpa [drt2D_apply] using h0
  | succ n ih =>
    let fLeft : Fin (2 ^ n) → ℤ → G := fun x z ↦ f ⟨x.1, by
      have := x.isLt; rw [pow_succ']; omega⟩ z
    let fRight : Fin (2 ^ n) → ℤ → G := fun x z ↦ f ⟨x.1 + 2 ^ n, by
      have := x.isLt; rw [pow_succ']; omega⟩ z
    have hsuppL : ∀ x (z : ℤ), z < a ∨ b ≤ z → fLeft x z = 0 :=
      fun x z hz ↦ hsupp _ z hz
    have hsuppR : ∀ x (z : ℤ), z < a ∨ b ≤ z → fRight x z = 0 :=
      fun x z hz ↦ hsupp _ z hz
    have hR_vanish_above : ∀ (k : Fin (2 ^ n)) (c : ℤ), b ≤ c → drt2D n fRight k c = 0 := by
      intro k c hc
      rw [drt2D_apply]
      refine Finset.sum_eq_zero fun x _ ↦ hsuppR x _ (Or.inr (by omega))
    have hR_step_eq : ∀ (k : Fin (2 ^ n)) (c : ℤ), a - k.1 ≤ c → c < b →
        drt2D n fRight k c = drt2D n fRight k (c + 1) := by
      intro k c hca hcb
      let k0 : Fin (2 ^ (n + 1)) := ⟨2 * k.1, by have := k.isLt; rw [pow_succ']; omega⟩
      let k1 : Fin (2 ^ (n + 1)) := ⟨2 * k.1 + 1, by have := k.isLt; rw [pow_succ']; omega⟩
      have hd0 : a - (k0.1 : ℤ) ≤ c - k.1 := by simp only [k0]; omega
      have hd1 : a - (k1.1 : ℤ) ≤ c - k.1 := by simp only [k1]; omega
      have hdb : c - k.1 < b := by omega
      have h0 := hdrt k0 (c - k.1) hd0 hdb
      have h1 := hdrt k1 (c - k.1) hd1 hdb
      have hsub : drt2D (n + 1) f k0 (c - k.1) - drt2D (n + 1) f k1 (c - k.1) =
          drt2D n fRight k (c - k.1 + k.1) - drt2D n fRight k (c - k.1 + k.1 + 1) :=
        drt2D_even_odd_sub n f k (c - k.1)
      have hc0 : c - k.1 + k.1 = c := by ring
      rw [h0, h1, sub_zero, hc0] at hsub
      exact sub_eq_zero.mp hsub.symm
    have hdrtR : ∀ (k : Fin (2 ^ n)) (c : ℤ), a - k.1 ≤ c → c < b → drt2D n fRight k c = 0 := by
      intro k c hca hcb
      have hdown : ∀ (t : ℕ) (c' : ℤ), c' = b - (t : ℤ) → a - k.1 ≤ c' →
          drt2D n fRight k c' = 0 := by
        intro t
        induction t with
        | zero =>
          intro c' hceq _
          exact hR_vanish_above k c' (by omega)
        | succ t iht =>
          intro c' hceq hcge
          push_cast at hceq
          have hcb' : c' < b := by omega
          rw [hR_step_eq k c' hcge hcb']
          exact iht (c' + 1) (by omega) (by omega)
      obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hcb.le)
      exact hdown t c (by omega) hca
    have hfR : ∀ x (z : ℤ), fRight x z = 0 := ih fRight hsuppR hdrtR
    have hdrtL : ∀ (k : Fin (2 ^ n)) (d : ℤ), a - k.1 ≤ d → d < b → drt2D n fLeft k d = 0 := by
      intro k d hda hdb
      let k0 : Fin (2 ^ (n + 1)) := ⟨2 * k.1, by have := k.isLt; rw [pow_succ']; omega⟩
      have hd0 : a - (k0.1 : ℤ) ≤ d := by simp only [k0]; omega
      have h0 := hdrt k0 d hd0 hdb
      have hsplit : drt2D (n + 1) f k0 d = drt2D n fLeft k d + drt2D n fRight k (d + k.1) := by
        rw [drt2D_split_sum n f k0 d]
        congr 1
        · rw [drt2D_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [show k0.1 = 2 * k.1 from rfl, discreteLine_two_mul_left k x]
        · rw [drt2D_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [show k0.1 = 2 * k.1 from rfl, discreteLine_two_mul_right k x]
          congr 1
          push_cast
          ring
      have hRzero : drt2D n fRight k (d + k.1) = 0 := by
        rw [drt2D_apply]
        exact Finset.sum_eq_zero fun x _ ↦ hfR x _
      rw [hRzero, add_zero] at hsplit
      rw [← hsplit, h0]
    have hfL : ∀ x (z : ℤ), fLeft x z = 0 := ih fLeft hsuppL hdrtL
    intro x z
    by_cases hlt : x.1 < 2 ^ n
    · exact hfL ⟨x.1, hlt⟩ z
    · have hge : 2 ^ n ≤ x.1 := Nat.le_of_not_lt hlt
      let xVal := x.1
      have hxlt : xVal < 2 ^ (n + 1) := x.isLt
      rw [pow_succ'] at hxlt
      have hx' : x.1 - 2 ^ n < 2 ^ n := by dsimp [xVal] at hxlt; omega
      have hres := hfR ⟨x.1 - 2 ^ n, hx'⟩ z
      simpa [fRight, Nat.sub_add_cancel hge] using hres

/-- Exact injectivity of single-quadrant 2D DRT `drt2DGrid` over `[AddCommGroup G]` using only
the `2N - 1` displacements `-(N - 1) ≤ d < N`. -/
theorem drt2DGrid_injective (n : ℕ) {f g : Fin (2 ^ n) → Fin (2 ^ n) → G}
    (h : ∀ (s : Fin (2 ^ n)) (d : ℤ), -((2 ^ n : ℤ) - 1) ≤ d → d < (2 ^ n : ℤ) →
      drt2DGrid n f s d = drt2DGrid n g s d) :
    f = g := by
  have hzero := eq_zero_of_drt2D_eq_zero (n := n) (a := 0) (b := (2 ^ n : ℤ))
    (fun x z ↦ extend2D n (fun x' y' ↦ f x' y' - g x' y') x z)
    (fun x z hz ↦ by
      rcases hz with hlt | hge
      · exact extend2D_eq_zero_of_lt n _ x hlt
      · exact extend2D_eq_zero_of_ge n _ x hge)
    (fun s d hda hdb ↦ by
      have hdrt : drt2D n (extend2D n (fun x' y' ↦ f x' y' - g x' y')) s d =
          drt2DGrid n f s d - drt2DGrid n g s d := by
        simp only [drt2DGrid_apply, drt2D_apply, extend2D_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs <;> simp
      rw [hdrt]
      have hslt : (s.1 : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast s.isLt
      have hds : -((2 ^ n : ℤ) - 1) ≤ d := by omega
      exact sub_eq_zero.mpr (h s d hds hdb))
  ext x y
  have hxy := hzero x (y.1 : ℤ)
  rw [extend2D_natCast] at hxy
  exact sub_eq_zero.mp hxy

end Injectivity2D

end Papers.arxiv_2501_13664
