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

public import Papers.arxiv_2501_13664.DJT3D
public import Papers.arxiv_2501_13664.DRT3D

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjoint Transforms, Exact Injectivity, Multigrid Operators, and Errata Witnesses

This module formalizes Section 5 of the paper together with compiling
counterexamples documenting the Algorithm 2 discrepancies:

1. **3D DRT and 3D DJT backprojection recurrences and closed-form adjoints (`§5.1`)**:
   - `Papers.arxiv_2501_13664.drt3DBackprojDown` and `Papers.arxiv_2501_13664.drt3DAdjoint`:
     stage-by-stage backprojection from scale `n` down to scale `0`, proved equal at `m = 0` to the
     exact discrete transpose $\sum_{s_1, s_2 < 2^n} g(s_1, s_2, z - l^n_{s_1}(u_1) -
     l^n_{s_2}(u_2))$, and satisfying exact inner-product adjointness (`drt3D_adjoint_inner`).
   - `Papers.arxiv_2501_13664.djt3DBackprojDown` and `Papers.arxiv_2501_13664.djt3DAdjoint`:
     stage-by-stage backprojection for 3D DJT, proved equal at `m = 0` to
     $\sum_{s_1, s_2 < 2^n} g(s_1, s_2, y - l^n_{s_1}(u), z - l^n_{s_2}(u))$, and satisfying
     exact inner-product adjointness (`djt3D_adjoint_inner`).
2. **Exact algebraic injectivity of single-dodecant 3D DRT (`§1.3` & `§5.2`)**:
   - `Papers.arxiv_2501_13664.drt3DGrid_injective`: exact injectivity over any `[AddCommGroup G]`
     via iterated 2D DRT factorization.
3. **Multigrid high-pass filter, prolongation, and restriction (`§5.2`, `main.tex:761–786`)**:
   - `Papers.arxiv_2501_13664.multigridHighPass3D`: the $3 \times 3 \times 3$ high-pass kernel
     $h$, proved symmetric and zero-sum (`multigridHighPass3D_sum_eq_zero`).
   - `Papers.arxiv_2501_13664.prolong3D` and `Papers.arxiv_2501_13664.restrictDRT3D`:
     image-domain prolongation $\mathcal{P}$ and Radon-domain restriction $\mathcal{S}$, proved
     injective (`prolong3D_injective`) and consistent on zero-slope projections
     (`restrictDRT3D_drt3D_prolong3D_zero`).
4. **Algorithm 2 in-place mutation counterexample**:
   - `Papers.arxiv_2501_13664.alg2GlobalDRT3DBuggy_ne_readOnly`: concrete $2 \times 2 \times 2$
     integer volume where verbatim Algorithm 2's in-place overwrites produce a different output
     from applying each `InOrder` row to the original input.

## Main declarations

* `Papers.arxiv_2501_13664.bitRev`, `Papers.arxiv_2501_13664.drt3DAdjoint`,
  `Papers.arxiv_2501_13664.drt3DBackprojDown`, `Papers.arxiv_2501_13664.drt3DBackprojDown_zero`,
  `Papers.arxiv_2501_13664.drt3D_adjoint_inner`
* `Papers.arxiv_2501_13664.djt3DAdjoint`, `Papers.arxiv_2501_13664.djt3DBackprojDown`,
  `Papers.arxiv_2501_13664.djt3DBackprojDown_zero`,
  `Papers.arxiv_2501_13664.djt3D_adjoint_inner`
* `Papers.arxiv_2501_13664.drt3DGrid_injective`
* `Papers.arxiv_2501_13664.multigridHighPass3D`,
  `Papers.arxiv_2501_13664.multigridHighPass3D_sum_eq_zero`,
  `Papers.arxiv_2501_13664.prolong3D`, `Papers.arxiv_2501_13664.prolong3D_injective`,
  `Papers.arxiv_2501_13664.restrictDRT3D`,
  `Papers.arxiv_2501_13664.restrictDRT3D_drt3D_prolong3D_zero`
* `Papers.arxiv_2501_13664.alg2GlobalDRT3DBuggy_ne_readOnly`

## Source correspondence

* Section 5.1, `\label{eq:invmap3D}` and `\label{eq:invmap3Dsummation}` (`main.tex:636–663`):
  `drt3DBackprojDown`, `drt3DBackprojDown_zero`, `drt3DAdjoint`, `drt3D_adjoint_inner`.
* Section 5.1, `\label{eq:invmap3DJsummation}` (`main.tex:664–673`):
  `djt3DBackprojDown`, `djt3DBackprojDown_zero`, `djt3DAdjoint`, `djt3D_adjoint_inner`.
* Section 1.3 & Section 5.2, exact discrete invertibility (`main.tex:49, 760`):
  `drt3DGrid_injective`.
* Section 5.2, multigrid filter $h$, prolongation $\mathcal{P}$, and restriction $\mathcal{S}$
  (`main.tex:761–786`): `div_two_lt_pow`, `multigridHighPass3D`, `multigridHighPass3D_sum_eq_zero`,
  `prolong3D`, `prolong3D_injective`, `restrictDRT3D`, `restrictDRT3D_drt3D_prolong3D_zero`.
* Section 3.2, Algorithm 2 (`\label{alg:3DDRT_cube}`, `main.tex:444–451`):
  `alg2GlobalDRT3DBuggy_ne_readOnly`.

## Formalization Notes

See `README.md#formalization-notes` for details on Algorithm 2's in-place mutation of `f`
(`alg2GlobalDRT3DBuggy_ne_readOnly`).
-/

@[expose] public section

namespace Papers.arxiv_2501_13664

/-! ### Bit-Reversal and 3D DRT / 3D DJT Adjoint Backprojections -/

section Adjoint3D

/-- Helper showing `(x : ℕ) / 2 < 2 ^ k` for `x : Fin (2 ^ (k + 1))`. -/
theorem div_two_lt_pow {k : ℕ} (x : Fin (2 ^ (k + 1))) : x.1 / 2 < 2 ^ k :=
  Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.isLt)

/-- Bit-reversal on `k`-bit indices `Fin (2 ^ k)`: maps `c + 2 * v` (`c < 2`, `v < 2 ^ k`) to
`bitRev k v + 2 ^ k * c`. -/
def bitRev : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k)
  | 0, _ => 0
  | k + 1, x =>
    let c := x.1 % 2
    let v : Fin (2 ^ k) := ⟨x.1 / 2, div_two_lt_pow x⟩
    ⟨(bitRev k v).1 + 2 ^ k * c, by
      have hv := (bitRev k v).isLt
      have hc : c < 2 := Nat.mod_lt _ (by omega)
      rw [pow_succ']
      nlinarith⟩

@[simp]
theorem bitRev_zero (x : Fin (2 ^ 0)) : bitRev 0 x = 0 :=
  rfl

theorem bitRev_succ_val (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    (bitRev (k + 1) x : ℕ) =
      (bitRev k ⟨x.1 / 2, div_two_lt_pow x⟩ : ℕ) + 2 ^ k * (x.1 % 2) :=
  rfl

/-- Closed-form single-dodecant 3D DRT adjoint (`§5.1`):
`(R* g)(u₁, u₂, z) = ∑_{s₁, s₂ < 2^n} g(s₁, s₂, z - l^n_{s₁}(u₁) - l^n_{s₂}(u₂))`. -/
def drt3DAdjoint {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (u₁ u₂ : Fin (2 ^ n)) (z : ℤ) : G :=
  ∑ s₁ : Fin (2 ^ n), ∑ s₂ : Fin (2 ^ n),
    g s₁ s₂ (z - (discreteLine n s₁.1 u₁.1 : ℕ) - (discreteLine n s₂.1 u₂.1 : ℕ))

/-- Definitional expansion of `drt3DAdjoint`. -/
theorem drt3DAdjoint_def {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G)
    (u₁ u₂ : Fin (2 ^ n)) (z : ℤ) :
    drt3DAdjoint n g u₁ u₂ z =
      ∑ s₁ : Fin (2 ^ n), ∑ s₂ : Fin (2 ^ n),
        g s₁ s₂ (z - (discreteLine n s₁.1 u₁.1 : ℕ) - (discreteLine n s₂.1 u₂.1 : ℕ)) :=
  rfl

private lemma discreteLine_two_pow_sub_one :
    ∀ (k x : ℕ), discreteLine k (2 ^ k - 1) x = x % 2 ^ k
  | 0, x => by simp [Nat.mod_one]
  | k + 1, x => by
    rw [discreteLine_succ]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    have htop : (2 ^ (k + 1) - 1 + 1) / 2 = 2 ^ k := by rw [hpow]; omega
    rw [hdiv, htop, discreteLine_two_pow_sub_one k x, Nat.testBit_eq_decide_div_mod_eq]
    have hmod_lt : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
    have h01 : x / 2 ^ k % 2 = 0 ∨ x / 2 ^ k % 2 = 1 := by omega
    have hsplit2 : x % (2 * 2 ^ k) = x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) := by
      have hx1 : x = (2 * 2 ^ k) * (x / 2 ^ k / 2) + (x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2)) := by
        have h1 := Nat.div_add_mod x (2 ^ k)
        have h2 := Nat.div_add_mod (x / 2 ^ k) 2
        calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := h1.symm
          _ = 2 ^ k * (2 * (x / 2 ^ k / 2) + x / 2 ^ k % 2) + x % 2 ^ k := by
              conv_lhs => rw [← h2]
          _ = (2 * 2 ^ k) * (x / 2 ^ k / 2) + (x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2)) := by ring
      have hlt : x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) < 2 * 2 ^ k := by
        have hr1 : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        rcases h01 with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
      conv_lhs => rw [hx1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hpow, hsplit2]
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma discreteLine_add_two_pow_mul_msb (k r b u : ℕ)
    (hr : r < 2 ^ k) (hb : b < 2) (hu : u < 2 ^ (k + 1)) :
    discreteLine (k + 1) (r + 2 ^ k * b) u =
      discreteLine k r (u / 2) + b * (u / 2 + u % 2) := by
  rw [discreteLine_eq_sum (k + 1), Fin.sum_univ_castSucc, discreteLine_eq_sum k]
  have hlast :
      (if u.testBit (k + 1 - 1 - (Fin.last k).1) = true then
        ((r + 2 ^ k * b) / 2 ^ (Fin.last k).1 + 1) / 2 else 0) = b * (u % 2) := by
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    have hdiv : (r + 2 ^ k * b) / 2 ^ k = b := by
      rw [mul_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, zero_add]
    rw [hdiv]
    have hmod_lt : u % 2 < 2 := Nat.mod_lt _ (by omega)
    have h01 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]; omega
  rw [hlast]
  have hcast :
      (∑ i : Fin k,
        if u.testBit (k + 1 - 1 - (i.castSucc).1) = true then
          ((r + 2 ^ k * b) / 2 ^ (i.castSucc).1 + 1) / 2 else 0) =
      (∑ i : Fin k,
        if (u / 2).testBit (k - 1 - i.1) = true then (r / 2 ^ i.1 + 1) / 2 else 0) +
      b * (∑ i : Fin k,
        if (u / 2).testBit (k - 1 - i.1) = true then 2 ^ (k - 1 - i.1) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc]
    have hidx : k + 1 - 1 - i.1 = (k - 1 - i.1) + 1 := by omega
    have hbit : u.testBit (k + 1 - 1 - i.1) = (u / 2).testBit (k - 1 - i.1) := by
      rw [hidx, Nat.testBit_succ]
    rw [hbit]
    split_ifs with htb
    · have hk_split : 2 ^ k = 2 ^ i.1 * (2 * 2 ^ (k - 1 - i.1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hdiv1 : (r + 2 ^ k * b) / 2 ^ i.1 = r / 2 ^ i.1 + 2 * (2 ^ (k - 1 - i.1) * b) := by
        rw [hk_split, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1), mul_assoc]
      have hdiv2 : (r / 2 ^ i.1 + 2 * (2 ^ (k - 1 - i.1) * b) + 1) / 2 =
          (r / 2 ^ i.1 + 1) / 2 + b * 2 ^ (k - 1 - i.1) := by
        have h1 : r / 2 ^ i.1 + 2 * (2 ^ (k - 1 - i.1) * b) + 1 =
            (r / 2 ^ i.1 + 1) + 2 * (b * 2 ^ (k - 1 - i.1)) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]
      rw [hdiv1, hdiv2]
    · simp
  rw [hcast]
  have hpop :
      (∑ i : Fin k,
        if (u / 2).testBit (k - 1 - i.1) = true then 2 ^ (k - 1 - i.1) else 0) = u / 2 := by
    have hsum := discreteLine_eq_sum k (2 ^ k - 1) (u / 2)
    have h2 := discreteLine_two_pow_sub_one k (u / 2)
    have hu_half : u / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hu)
    have heq :
        (∑ i : Fin k, if (u / 2).testBit (k - 1 - i.1) = true then 2 ^ (k - 1 - i.1) else 0) =
        ∑ i : Fin k,
          if (u / 2).testBit (k - 1 - i.1) = true then
            ((2 ^ k - 1) / 2 ^ i.1 + 1) / 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · have hk_split : 2 ^ k = 2 ^ i.1 * (2 * 2 ^ (k - 1 - i.1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hpos1 : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
        have hpos2 : 1 ≤ 2 ^ (k - 1 - i.1) := Nat.one_le_two_pow
        have hd : (2 ^ k - 1) / 2 ^ i.1 = 2 * 2 ^ (k - 1 - i.1) - 1 := by
          rw [hk_split, Nat.div_eq_iff (Nat.two_pow_pos i.1), Nat.sub_mul, one_mul,
            mul_comm _ (2 ^ i.1)]
          omega
        rw [hd]
        omega
      · rfl
    rw [heq, ← hsum, h2, Nat.mod_eq_of_lt hu_half]
  rw [hpop]
  ring

private lemma bitRev_succ_div_two :
    ∀ (k : ℕ) (v : Fin (2 ^ (k + 1))),
      (bitRev (k + 1) v).1 / 2 =
        (bitRev k ⟨v.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩).1
  | 0, v => by simp [bitRev]
  | k + 1, v => by
    rw [bitRev_succ_val (k + 1) v]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h1 : ((bitRev (k + 1) ⟨v.1 / 2, div_two_lt_pow v⟩).1 + 2 ^ (k + 1) * (v.1 % 2)) / 2 =
        (bitRev (k + 1) ⟨v.1 / 2, div_two_lt_pow v⟩).1 / 2 + 2 ^ k * (v.1 % 2) := by
      generalize (bitRev (k + 1) ⟨v.1 / 2, div_two_lt_pow v⟩).1 = x
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by omega)]
    rw [h1, bitRev_succ_div_two k ⟨v.1 / 2, div_two_lt_pow v⟩,
      bitRev_succ_val k ⟨v.1 % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩]
    have hmod_eq : v.1 % 2 ^ (k + 1) = v.1 % (2 * 2 ^ k) := by rw [hpow]
    have hmod_val : v.1 % (2 * 2 ^ k) = 2 * (v.1 / 2 % 2 ^ k) + v.1 % 2 := by
      have h1' := Nat.div_add_mod v.1 2
      have h2' := Nat.div_add_mod (v.1 / 2) (2 ^ k)
      have hv : v.1 = (2 * 2 ^ k) * (v.1 / 2 / 2 ^ k) + (2 * (v.1 / 2 % 2 ^ k) + v.1 % 2) := by
        calc v.1 = 2 * (v.1 / 2) + v.1 % 2 := h1'.symm
          _ = 2 * (2 ^ k * (v.1 / 2 / 2 ^ k) + v.1 / 2 % 2 ^ k) + v.1 % 2 := by
              conv_lhs => rw [← h2']
          _ = (2 * 2 ^ k) * (v.1 / 2 / 2 ^ k) + (2 * (v.1 / 2 % 2 ^ k) + v.1 % 2) := by ring
      have hlt : 2 * (v.1 / 2 % 2 ^ k) + v.1 % 2 < 2 * 2 ^ k := by
        have hr1 : v.1 / 2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hr2 : v.1 % 2 < 2 := Nat.mod_lt _ (by omega)
        omega
      conv_lhs => rw [hv]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    congr 1
    · congr 1
      congr 1
      ext
      dsimp
      omega
    · congr 1
      dsimp
      omega

private lemma discreteLine_msb_bitRev (k : ℕ) (r : Fin (2 ^ k)) (b : Fin 2)
    (v : Fin (2 ^ (k + 1))) :
    let v' : Fin (2 ^ k) := ⟨v.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let u : ℕ := (bitRev (k + 1) v).1
    discreteLine (k + 1) (r.1 + 2 ^ k * b.1) u =
      discreteLine k r.1 (bitRev k v').1 + b.1 * (u / 2 + u % 2) := by
  intro v' u
  rw [discreteLine_add_two_pow_mul_msb k r.1 b.1 u r.isLt b.isLt (bitRev (k + 1) v).isLt]
  congr 1
  dsimp [u, v']
  rw [bitRev_succ_div_two k v]

/-- Stage-by-stage 3D DRT backprojection (`\label{eq:invmap3Dsummation}`, `main.tex:656–662`),
stepping downward `k = 0 .. n` (where `k = n - m` is the number of remaining stages to scale `0`).
-/
def drt3DBackprojDown {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G) :
    (k : ℕ) → k ≤ n → Fin (2 ^ (n - k)) → Fin (2 ^ (n - k)) →
      Fin (2 ^ k) → Fin (2 ^ k) → ℤ → G
  | 0, _ => fun σ₁ σ₂ _ _ d ↦
    g ⟨σ₁.1, by simp⟩ ⟨σ₂.1, by simp⟩ d
  | k + 1, hk => fun σ₁ σ₂ v₁ v₂ d ↦
    let u₁ : ℕ := (bitRev (k + 1) v₁).1
    let u₂ : ℕ := (bitRev (k + 1) v₂).1
    let w₁ : ℤ := ((u₁ / 2 + u₁ % 2 : ℕ) : ℤ)
    let w₂ : ℤ := ((u₂ / 2 + u₂ % 2 : ℕ) : ℤ)
    let v₁' : Fin (2 ^ k) := ⟨v₁.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let v₂' : Fin (2 ^ k) := ⟨v₂.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
      let s₁' : Fin (2 ^ (n - k)) := ⟨b₁.1 + 2 * σ₁.1, by
        have hb := b₁.isLt; have hσ := σ₁.isLt
        have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
        omega⟩
      let s₂' : Fin (2 ^ (n - k)) := ⟨b₂.1 + 2 * σ₂.1, by
        have hb := b₂.isLt; have hσ := σ₂.isLt
        have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
        omega⟩
      drt3DBackprojDown n g k (Nat.le_of_succ_le hk) s₁' s₂' v₁' v₂'
        (d - (b₁.1 : ℤ) * w₁ - (b₂.1 : ℤ) * w₂)

private lemma backproj_idx_lt {n k : ℕ} (hk : k + 1 ≤ n)
    (b : Fin 2) (σ : Fin (2 ^ (n - (k + 1)))) (r : Fin (2 ^ k)) :
    r.1 + 2 ^ k * (b.1 + 2 * σ.1) < 2 ^ n := by
  have hb := b.isLt
  have hσ := σ.isLt
  have hr := r.isLt
  have hpow1 : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
  have hpow2 : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_succ_le hk)]
  calc
    r.1 + 2 ^ k * (b.1 + 2 * σ.1)
        < 2 ^ k + 2 ^ k * (b.1 + 2 * σ.1) := Nat.add_lt_add_right hr _
    _ = 2 ^ k * (1 + b.1 + 2 * σ.1) := by ring
    _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ n := hpow2.symm

@[simp]
theorem drt3DBackprojDown_base {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G) (h0 : 0 ≤ n)
    (σ₁ σ₂ : Fin (2 ^ (n - 0))) (v₁ v₂ : Fin (2 ^ 0)) (d : ℤ) :
    drt3DBackprojDown n g 0 h0 σ₁ σ₂ v₁ v₂ d =
      g ⟨σ₁.1, by simp⟩ ⟨σ₂.1, by simp⟩ d :=
  rfl

/-- Closed-form invariant for `drt3DBackprojDown` at `k` remaining steps (`m = n - k`). -/
theorem drt3DBackprojDown_eq_sum {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G) :
    ∀ (k : ℕ) (hk : k ≤ n) (σ₁ σ₂ : Fin (2 ^ (n - k))) (v₁ v₂ : Fin (2 ^ k)) (d : ℤ),
      drt3DBackprojDown n g k hk σ₁ σ₂ v₁ v₂ d =
        ∑ r₁ : Fin (2 ^ k), ∑ r₂ : Fin (2 ^ k),
          g ⟨r₁.1 + 2 ^ k * σ₁.1, by
              have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₁.isLt; have hσ := σ₁.isLt
              calc r₁.1 + 2 ^ k * σ₁.1 < 2 ^ k + 2 ^ k * σ₁.1 := by omega
                _ = 2 ^ k * (1 + σ₁.1) := by ring
                _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            ⟨r₂.1 + 2 ^ k * σ₂.1, by
              have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₂.isLt; have hσ := σ₂.isLt
              calc r₂.1 + 2 ^ k * σ₂.1 < 2 ^ k + 2 ^ k * σ₂.1 := by omega
                _ = 2 ^ k * (1 + σ₂.1) := by ring
                _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            (d - (discreteLine k r₁.1 (bitRev k v₁).1 : ℕ) -
              (discreteLine k r₂.1 (bitRev k v₂).1 : ℕ)) := by
  intro k hk
  induction k with
  | zero =>
    intro σ₁ σ₂ v₁ v₂ d
    have : Unique (Fin (2 ^ 0)) :=
      ⟨⟨⟨0, by simp⟩⟩, fun i ↦ Fin.ext (by have := i.isLt; simp at this; omega)⟩
    rw [drt3DBackprojDown_base, Fintype.sum_unique, Fintype.sum_unique]
    simp
  | succ k ih =>
    intro σ₁ σ₂ v₁ v₂ d
    let u₁ : ℕ := (bitRev (k + 1) v₁).1
    let u₂ : ℕ := (bitRev (k + 1) v₂).1
    let w₁ : ℤ := ((u₁ / 2 + u₁ % 2 : ℕ) : ℤ)
    let w₂ : ℤ := ((u₂ / 2 + u₂ % 2 : ℕ) : ℤ)
    let v₁' : Fin (2 ^ k) := ⟨v₁.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let v₂' : Fin (2 ^ k) := ⟨v₂.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    change ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
      drt3DBackprojDown n g k (Nat.le_of_succ_le hk)
        ⟨b₁.1 + 2 * σ₁.1, by
          have hb := b₁.isLt; have hσ := σ₁.isLt
          have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
            rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
          omega⟩
        ⟨b₂.1 + 2 * σ₂.1, by
          have hb := b₂.isLt; have hσ := σ₂.isLt
          have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
            rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
          omega⟩
        v₁' v₂'
        (d - (b₁.1 : ℤ) * w₁ - (b₂.1 : ℤ) * w₂) = _
    have hstep :
        (∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          drt3DBackprojDown n g k (Nat.le_of_succ_le hk)
            ⟨b₁.1 + 2 * σ₁.1, by
              have hb := b₁.isLt; have hσ := σ₁.isLt
              have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
                rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
              omega⟩
            ⟨b₂.1 + 2 * σ₂.1, by
              have hb := b₂.isLt; have hσ := σ₂.isLt
              have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
                rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
              omega⟩
            v₁' v₂'
            (d - (b₁.1 : ℤ) * w₁ - (b₂.1 : ℤ) * w₂)) =
        ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ r₁ : Fin (2 ^ k), ∑ r₂ : Fin (2 ^ k),
          g ⟨r₁.1 + 2 ^ k * (b₁.1 + 2 * σ₁.1), backproj_idx_lt hk b₁ σ₁ r₁⟩
            ⟨r₂.1 + 2 ^ k * (b₂.1 + 2 * σ₂.1), backproj_idx_lt hk b₂ σ₂ r₂⟩
            (d - (b₁.1 : ℤ) * w₁ - (b₂.1 : ℤ) * w₂ -
              (discreteLine k r₁.1 (bitRev k v₁').1 : ℕ) -
              (discreteLine k r₂.1 (bitRev k v₂').1 : ℕ)) := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk)]
    rw [hstep]
    have hsplit :
        (∑ r₁ : Fin (2 ^ (k + 1)), ∑ r₂ : Fin (2 ^ (k + 1)),
          g ⟨r₁.1 + 2 ^ (k + 1) * σ₁.1, by
              have hpow : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₁.isLt; have hσ := σ₁.isLt
              calc r₁.1 + 2 ^ (k + 1) * σ₁.1 < 2 ^ (k + 1) + 2 ^ (k + 1) * σ₁.1 := by omega
                _ = 2 ^ (k + 1) * (1 + σ₁.1) := by ring
                _ ≤ 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            ⟨r₂.1 + 2 ^ (k + 1) * σ₂.1, by
              have hpow : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₂.isLt; have hσ := σ₂.isLt
              calc r₂.1 + 2 ^ (k + 1) * σ₂.1 < 2 ^ (k + 1) + 2 ^ (k + 1) * σ₂.1 := by omega
                _ = 2 ^ (k + 1) * (1 + σ₂.1) := by ring
                _ ≤ 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            (d - (discreteLine (k + 1) r₁.1 (bitRev (k + 1) v₁).1 : ℕ) -
              (discreteLine (k + 1) r₂.1 (bitRev (k + 1) v₂).1 : ℕ))) =
        ∑ p₁ : Fin (2 ^ k) × Fin 2, ∑ p₂ : Fin (2 ^ k) × Fin 2,
          g ⟨(p₁.1.1 + 2 ^ k * p₁.2.1) + 2 ^ (k + 1) * σ₁.1, by
              have hidx := backproj_idx_lt hk p₁.2 σ₁ p₁.1
              have heq : (p₁.1.1 + 2 ^ k * p₁.2.1) + 2 ^ (k + 1) * σ₁.1 =
                  p₁.1.1 + 2 ^ k * (p₁.2.1 + 2 * σ₁.1) := by rw [pow_succ']; ring
              omega⟩
            ⟨(p₂.1.1 + 2 ^ k * p₂.2.1) + 2 ^ (k + 1) * σ₂.1, by
              have hidx := backproj_idx_lt hk p₂.2 σ₂ p₂.1
              have heq : (p₂.1.1 + 2 ^ k * p₂.2.1) + 2 ^ (k + 1) * σ₂.1 =
                  p₂.1.1 + 2 ^ k * (p₂.2.1 + 2 * σ₂.1) := by rw [pow_succ']; ring
              omega⟩
            (d - (discreteLine (k + 1) (p₁.1.1 + 2 ^ k * p₁.2.1) (bitRev (k + 1) v₁).1 : ℕ) -
              (discreteLine (k + 1) (p₂.1.1 + 2 ^ k * p₂.2.1) (bitRev (k + 1) v₂).1 : ℕ)) := by
      refine Fintype.sum_equiv (dyadicSplitEquiv k 1) _ _ fun r₁ ↦ ?_
      refine Fintype.sum_equiv (dyadicSplitEquiv k 1) _ _ fun r₂ ↦ ?_
      have h1 : (dyadicSplitEquiv k 1 r₁).1.1 + 2 ^ k * (dyadicSplitEquiv k 1 r₁).2.1 = r₁.1 := by
        rw [dyadicSplitEquiv_fst_val, dyadicSplitEquiv_snd_val, add_comm, Nat.div_add_mod]
      have h2 : (dyadicSplitEquiv k 1 r₂).1.1 + 2 ^ k * (dyadicSplitEquiv k 1 r₂).2.1 = r₂.1 := by
        rw [dyadicSplitEquiv_fst_val, dyadicSplitEquiv_snd_val, add_comm, Nat.div_add_mod]
      congr 1
      · exact Fin.ext (by dsimp; rw [h1])
      · exact Fin.ext (by dsimp; rw [h2])
      · rw [h1, h2]
    rw [hsplit]
    simp only [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 ^ k))))
      (t := (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun b₂ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hl1 : discreteLine (k + 1) (r₁.1 + 2 ^ k * b₁.1) (bitRev (k + 1) v₁).1 =
        discreteLine k r₁.1 (bitRev k v₁').1 + b₁.1 * (u₁ / 2 + u₁ % 2) :=
      discreteLine_msb_bitRev k r₁ b₁ v₁
    have hl2 : discreteLine (k + 1) (r₂.1 + 2 ^ k * b₂.1) (bitRev (k + 1) v₂).1 =
        discreteLine k r₂.1 (bitRev k v₂').1 + b₂.1 * (u₂ / 2 + u₂ % 2) :=
      discreteLine_msb_bitRev k r₂ b₂ v₂
    have hx1 : (r₁.1 + 2 ^ k * b₁.1) + 2 ^ (k + 1) * σ₁.1 =
        r₁.1 + 2 ^ k * (b₁.1 + 2 * σ₁.1) := by rw [pow_succ']; ring
    have hx2 : (r₂.1 + 2 ^ k * b₂.1) + 2 ^ (k + 1) * σ₂.1 =
        r₂.1 + 2 ^ k * (b₂.1 + 2 * σ₂.1) := by rw [pow_succ']; ring
    have hd : d - (b₁.1 : ℤ) * w₁ - (b₂.1 : ℤ) * w₂ -
        (discreteLine k r₁.1 (bitRev k v₁').1 : ℕ) -
        (discreteLine k r₂.1 (bitRev k v₂').1 : ℕ) =
        d - (discreteLine (k + 1) (r₁.1 + 2 ^ k * b₁.1) (bitRev (k + 1) v₁).1 : ℕ) -
          (discreteLine (k + 1) (r₂.1 + 2 ^ k * b₂.1) (bitRev (k + 1) v₂).1 : ℕ) := by
      rw [hl1, hl2]
      dsimp [w₁, w₂]
      ring
    rw [hd]
    congr 1
    · exact Fin.ext hx1.symm
    · exact Fin.ext hx2.symm

/-- At scale `0` (`k = n`), `drt3DBackprojDown` equals the closed-form 3D DRT adjoint
`drt3DAdjoint` evaluated at bit-reversed coordinates `(bitRev n v₁, bitRev n v₂)`. -/
theorem drt3DBackprojDown_zero {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → G) (v₁ v₂ : Fin (2 ^ n)) (d : ℤ) :
    drt3DBackprojDown n g n le_rfl 0 0 v₁ v₂ d =
      drt3DAdjoint n g (bitRev n v₁) (bitRev n v₂) d := by
  rw [drt3DBackprojDown_eq_sum n g n le_rfl 0 0 v₁ v₂ d, drt3DAdjoint_def]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp

/-- Exact discrete inner-product adjointness for single-dodecant 3D DRT over any
`[CommSemiring R]`: $\langle \mathcal{R} f, g \rangle = \langle f, \mathcal{R}^* g \rangle$. -/
theorem drt3D_adjoint_inner {R : Type*} [CommSemiring R] (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → R)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → R)
    {a b c e : ℤ}
    (hf : ∀ u₁ u₂ (z : ℤ), z < a ∨ b ≤ z → f u₁ u₂ z = 0)
    (hca : c ≤ a - 2 * ((2 ^ n : ℤ) - 1))
    (hbe : b ≤ e) :
    (∑ s₁ : Fin (2 ^ n), ∑ s₂ : Fin (2 ^ n),
      ∑ d ∈ Finset.Ico c e, drt3D n f s₁ s₂ d * g s₁ s₂ d) =
    ∑ u₁ : Fin (2 ^ n), ∑ u₂ : Fin (2 ^ n),
      ∑ z ∈ Finset.Ico a b, f u₁ u₂ z * drt3DAdjoint n g u₁ u₂ z := by
  simp only [drt3D_apply, drt3DAdjoint_def, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => enter [2]; ext u₁; enter [2]; ext u₂; rw [Finset.sum_comm]
  conv_rhs => enter [2]; ext u₁; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  conv_rhs => enter [2]; ext u₁; enter [2]; ext u₂; rw [Finset.sum_comm]
  conv_rhs => enter [2]; ext u₁; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  let shift : ℤ := (discreteLine n s₁.1 u₁.1 + discreteLine n s₂.1 u₂.1 : ℕ)
  have hshift_nonneg : 0 ≤ shift := Int.natCast_nonneg _
  have hshift_le : shift ≤ 2 * ((2 ^ n : ℤ) - 1) := by
    have h1 : (discreteLine n s₁.1 u₁.1 : ℤ) ≤ (2 ^ n : ℤ) - 1 := by
      have := discreteLine_le s₁.isLt u₁.1
      have hs := s₁.isLt
      zify at this hs
      omega
    have h2 : (discreteLine n s₂.1 u₂.1 : ℤ) ≤ (2 ^ n : ℤ) - 1 := by
      have := discreteLine_le s₂.isLt u₂.1
      have hs := s₂.isLt
      zify at this hs
      omega
    dsimp [shift]
    omega
  have hbij :
      (∑ d ∈ Finset.Ico c e, f u₁ u₂ (shift + d) * g s₁ s₂ d) =
        ∑ z ∈ Finset.Ico (shift + c) (shift + e), f u₁ u₂ z * g s₁ s₂ (z - shift) := by
    refine Finset.sum_nbij (fun d ↦ shift + d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_Ico] at hd ⊢
      omega
    · intro d₁ _ d₂ _ h
      exact add_left_cancel h
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_Ico] at hz
      refine ⟨z - shift, ?_, by ring⟩
      rw [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro d _
      ring_nf
  rw [hbij]
  have hsub : Finset.Ico a b ⊆ Finset.Ico (shift + c) (shift + e) := by
    intro z hz
    simp only [Finset.mem_Ico] at hz ⊢
    omega
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro z _ hznot
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hznot
    rw [hf u₁ u₂ z hznot, zero_mul]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz : z - (discreteLine n s₁.1 u₁.1 : ℕ) - (discreteLine n s₂.1 u₂.1 : ℕ) = z - shift := by
      dsimp [shift]; ring
    rw [hz]

/-- Closed-form single-dodecant 3D DJT adjoint (`§5.1`):
`(J* g)(u, y, z) = ∑_{s₁, s₂ < 2^n} g(s₁, s₂, y - l^n_{s₁}(u), z - l^n_{s₂}(u))`. -/
def djt3DAdjoint {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → G)
    (u : Fin (2 ^ n)) (y z : ℤ) : G :=
  ∑ s₁ : Fin (2 ^ n), ∑ s₂ : Fin (2 ^ n),
    g s₁ s₂ (y - (discreteLine n s₁.1 u.1 : ℕ)) (z - (discreteLine n s₂.1 u.1 : ℕ))

/-- Definitional expansion of `djt3DAdjoint`. -/
theorem djt3DAdjoint_def {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → G)
    (u : Fin (2 ^ n)) (y z : ℤ) :
    djt3DAdjoint n g u y z =
      ∑ s₁ : Fin (2 ^ n), ∑ s₂ : Fin (2 ^ n),
        g s₁ s₂ (y - (discreteLine n s₁.1 u.1 : ℕ)) (z - (discreteLine n s₂.1 u.1 : ℕ)) :=
  rfl

/-- Stage-by-stage 3D DJT backprojection (`\label{eq:invmap3DJsummation}`, `main.tex:665–673`),
stepping downward `k = 0 .. n`. -/
def djt3DBackprojDown {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → G) :
    (k : ℕ) → k ≤ n → Fin (2 ^ (n - k)) → Fin (2 ^ (n - k)) →
      Fin (2 ^ k) → ℤ → ℤ → G
  | 0, _ => fun σ₁ σ₂ _ d₁ d₂ ↦
    g ⟨σ₁.1, by simp⟩ ⟨σ₂.1, by simp⟩ d₁ d₂
  | k + 1, hk => fun σ₁ σ₂ v d₁ d₂ ↦
    let u : ℕ := (bitRev (k + 1) v).1
    let w : ℤ := ((u / 2 + u % 2 : ℕ) : ℤ)
    let v' : Fin (2 ^ k) := ⟨v.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
      let s₁' : Fin (2 ^ (n - k)) := ⟨b₁.1 + 2 * σ₁.1, by
        have hb := b₁.isLt; have hσ := σ₁.isLt
        have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
        omega⟩
      let s₂' : Fin (2 ^ (n - k)) := ⟨b₂.1 + 2 * σ₂.1, by
        have hb := b₂.isLt; have hσ := σ₂.isLt
        have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
        omega⟩
      djt3DBackprojDown n g k (Nat.le_of_succ_le hk) s₁' s₂' v'
        (d₁ - (b₁.1 : ℤ) * w) (d₂ - (b₂.1 : ℤ) * w)

@[simp]
theorem djt3DBackprojDown_base {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → G) (h0 : 0 ≤ n)
    (σ₁ σ₂ : Fin (2 ^ (n - 0))) (v : Fin (2 ^ 0)) (d₁ d₂ : ℤ) :
    djt3DBackprojDown n g 0 h0 σ₁ σ₂ v d₁ d₂ =
      g ⟨σ₁.1, by simp⟩ ⟨σ₂.1, by simp⟩ d₁ d₂ :=
  rfl

/-- Closed-form invariant for `djt3DBackprojDown` at `k` remaining steps (`m = n - k`). -/
theorem djt3DBackprojDown_eq_sum {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → G) :
    ∀ (k : ℕ) (hk : k ≤ n) (σ₁ σ₂ : Fin (2 ^ (n - k))) (v : Fin (2 ^ k)) (d₁ d₂ : ℤ),
      djt3DBackprojDown n g k hk σ₁ σ₂ v d₁ d₂ =
        ∑ r₁ : Fin (2 ^ k), ∑ r₂ : Fin (2 ^ k),
          g ⟨r₁.1 + 2 ^ k * σ₁.1, by
              have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₁.isLt; have hσ := σ₁.isLt
              calc r₁.1 + 2 ^ k * σ₁.1 < 2 ^ k + 2 ^ k * σ₁.1 := by omega
                _ = 2 ^ k * (1 + σ₁.1) := by ring
                _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            ⟨r₂.1 + 2 ^ k * σ₂.1, by
              have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₂.isLt; have hσ := σ₂.isLt
              calc r₂.1 + 2 ^ k * σ₂.1 < 2 ^ k + 2 ^ k * σ₂.1 := by omega
                _ = 2 ^ k * (1 + σ₂.1) := by ring
                _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            (d₁ - (discreteLine k r₁.1 (bitRev k v).1 : ℕ))
            (d₂ - (discreteLine k r₂.1 (bitRev k v).1 : ℕ)) := by
  intro k hk
  induction k with
  | zero =>
    intro σ₁ σ₂ v d₁ d₂
    have : Unique (Fin (2 ^ 0)) :=
      ⟨⟨⟨0, by simp⟩⟩, fun i ↦ Fin.ext (by have := i.isLt; simp at this; omega)⟩
    rw [djt3DBackprojDown_base, Fintype.sum_unique, Fintype.sum_unique]
    simp
  | succ k ih =>
    intro σ₁ σ₂ v d₁ d₂
    let u : ℕ := (bitRev (k + 1) v).1
    let w : ℤ := ((u / 2 + u % 2 : ℕ) : ℤ)
    let v' : Fin (2 ^ k) := ⟨v.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    change ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
      djt3DBackprojDown n g k (Nat.le_of_succ_le hk)
        ⟨b₁.1 + 2 * σ₁.1, by
          have hb := b₁.isLt; have hσ := σ₁.isLt
          have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
            rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
          omega⟩
        ⟨b₂.1 + 2 * σ₂.1, by
          have hb := b₂.isLt; have hσ := σ₂.isLt
          have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
            rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
          omega⟩
        v'
        (d₁ - (b₁.1 : ℤ) * w)
        (d₂ - (b₂.1 : ℤ) * w) = _
    have hstep :
        (∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          djt3DBackprojDown n g k (Nat.le_of_succ_le hk)
            ⟨b₁.1 + 2 * σ₁.1, by
              have hb := b₁.isLt; have hσ := σ₁.isLt
              have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
                rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
              omega⟩
            ⟨b₂.1 + 2 * σ₂.1, by
              have hb := b₂.isLt; have hσ := σ₂.isLt
              have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
                rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
              omega⟩
            v'
            (d₁ - (b₁.1 : ℤ) * w)
            (d₂ - (b₂.1 : ℤ) * w)) =
        ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ r₁ : Fin (2 ^ k), ∑ r₂ : Fin (2 ^ k),
          g ⟨r₁.1 + 2 ^ k * (b₁.1 + 2 * σ₁.1), backproj_idx_lt hk b₁ σ₁ r₁⟩
            ⟨r₂.1 + 2 ^ k * (b₂.1 + 2 * σ₂.1), backproj_idx_lt hk b₂ σ₂ r₂⟩
            (d₁ - (b₁.1 : ℤ) * w -
              (discreteLine k r₁.1 (bitRev k v').1 : ℕ))
            (d₂ - (b₂.1 : ℤ) * w -
              (discreteLine k r₂.1 (bitRev k v').1 : ℕ)) := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [ih (Nat.le_of_succ_le hk)]
    rw [hstep]
    have hsplit :
        (∑ r₁ : Fin (2 ^ (k + 1)), ∑ r₂ : Fin (2 ^ (k + 1)),
          g ⟨r₁.1 + 2 ^ (k + 1) * σ₁.1, by
              have hpow : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₁.isLt; have hσ := σ₁.isLt
              calc r₁.1 + 2 ^ (k + 1) * σ₁.1 < 2 ^ (k + 1) + 2 ^ (k + 1) * σ₁.1 := by omega
                _ = 2 ^ (k + 1) * (1 + σ₁.1) := by ring
                _ ≤ 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            ⟨r₂.1 + 2 ^ (k + 1) * σ₂.1, by
              have hpow : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := by
                rw [← pow_add, Nat.add_sub_cancel' hk]
              have hr := r₂.isLt; have hσ := σ₂.isLt
              calc r₂.1 + 2 ^ (k + 1) * σ₂.1 < 2 ^ (k + 1) + 2 ^ (k + 1) * σ₂.1 := by omega
                _ = 2 ^ (k + 1) * (1 + σ₂.1) := by ring
                _ ≤ 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ n := hpow.symm⟩
            (d₁ - (discreteLine (k + 1) r₁.1 (bitRev (k + 1) v).1 : ℕ))
            (d₂ - (discreteLine (k + 1) r₂.1 (bitRev (k + 1) v).1 : ℕ))) =
        ∑ p₁ : Fin (2 ^ k) × Fin 2, ∑ p₂ : Fin (2 ^ k) × Fin 2,
          g ⟨(p₁.1.1 + 2 ^ k * p₁.2.1) + 2 ^ (k + 1) * σ₁.1, by
              have hidx := backproj_idx_lt hk p₁.2 σ₁ p₁.1
              have heq : (p₁.1.1 + 2 ^ k * p₁.2.1) + 2 ^ (k + 1) * σ₁.1 =
                  p₁.1.1 + 2 ^ k * (p₁.2.1 + 2 * σ₁.1) := by rw [pow_succ']; ring
              omega⟩
            ⟨(p₂.1.1 + 2 ^ k * p₂.2.1) + 2 ^ (k + 1) * σ₂.1, by
              have hidx := backproj_idx_lt hk p₂.2 σ₂ p₂.1
              have heq : (p₂.1.1 + 2 ^ k * p₂.2.1) + 2 ^ (k + 1) * σ₂.1 =
                  p₂.1.1 + 2 ^ k * (p₂.2.1 + 2 * σ₂.1) := by rw [pow_succ']; ring
              omega⟩
            (d₁ - (discreteLine (k + 1) (p₁.1.1 + 2 ^ k * p₁.2.1) (bitRev (k + 1) v).1 : ℕ))
            (d₂ - (discreteLine (k + 1) (p₂.1.1 + 2 ^ k * p₂.2.1) (bitRev (k + 1) v).1 : ℕ)) := by
      refine Fintype.sum_equiv (dyadicSplitEquiv k 1) _ _ fun r₁ ↦ ?_
      refine Fintype.sum_equiv (dyadicSplitEquiv k 1) _ _ fun r₂ ↦ ?_
      have h1 : (dyadicSplitEquiv k 1 r₁).1.1 + 2 ^ k * (dyadicSplitEquiv k 1 r₁).2.1 = r₁.1 := by
        rw [dyadicSplitEquiv_fst_val, dyadicSplitEquiv_snd_val, add_comm, Nat.div_add_mod]
      have h2 : (dyadicSplitEquiv k 1 r₂).1.1 + 2 ^ k * (dyadicSplitEquiv k 1 r₂).2.1 = r₂.1 := by
        rw [dyadicSplitEquiv_fst_val, dyadicSplitEquiv_snd_val, add_comm, Nat.div_add_mod]
      congr 1
      · exact Fin.ext (by dsimp; rw [h1])
      · exact Fin.ext (by dsimp; rw [h2])
      · rw [h1]
      · rw [h2]
    rw [hsplit]
    simp only [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 ^ k))))
      (t := (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun b₂ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hl1 : discreteLine (k + 1) (r₁.1 + 2 ^ k * b₁.1) (bitRev (k + 1) v).1 =
        discreteLine k r₁.1 (bitRev k v').1 + b₁.1 * (u / 2 + u % 2) :=
      discreteLine_msb_bitRev k r₁ b₁ v
    have hl2 : discreteLine (k + 1) (r₂.1 + 2 ^ k * b₂.1) (bitRev (k + 1) v).1 =
        discreteLine k r₂.1 (bitRev k v').1 + b₂.1 * (u / 2 + u % 2) :=
      discreteLine_msb_bitRev k r₂ b₂ v
    have hx1 : (r₁.1 + 2 ^ k * b₁.1) + 2 ^ (k + 1) * σ₁.1 =
        r₁.1 + 2 ^ k * (b₁.1 + 2 * σ₁.1) := by rw [pow_succ']; ring
    have hx2 : (r₂.1 + 2 ^ k * b₂.1) + 2 ^ (k + 1) * σ₂.1 =
        r₂.1 + 2 ^ k * (b₂.1 + 2 * σ₂.1) := by rw [pow_succ']; ring
    have hd1 : d₁ - (b₁.1 : ℤ) * w -
        (discreteLine k r₁.1 (bitRev k v').1 : ℕ) =
        d₁ - (discreteLine (k + 1) (r₁.1 + 2 ^ k * b₁.1) (bitRev (k + 1) v).1 : ℕ) := by
      rw [hl1]; dsimp [w]; ring
    have hd2 : d₂ - (b₂.1 : ℤ) * w -
        (discreteLine k r₂.1 (bitRev k v').1 : ℕ) =
        d₂ - (discreteLine (k + 1) (r₂.1 + 2 ^ k * b₂.1) (bitRev (k + 1) v).1 : ℕ) := by
      rw [hl2]; dsimp [w]; ring
    rw [hd1, hd2]
    congr 1
    · exact Fin.ext hx1.symm
    · exact Fin.ext hx2.symm

/-- At scale `0` (`k = n`), `djt3DBackprojDown` equals the closed-form 3D DJT adjoint
`djt3DAdjoint` evaluated at `bitRev n v`. -/
theorem djt3DBackprojDown_zero {G : Type*} [AddCommMonoid G] (n : ℕ)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → G) (v : Fin (2 ^ n)) (d₁ d₂ : ℤ) :
    djt3DBackprojDown n g n le_rfl 0 0 v d₁ d₂ =
      djt3DAdjoint n g (bitRev n v) d₁ d₂ := by
  rw [djt3DBackprojDown_eq_sum n g n le_rfl 0 0 v d₁ d₂, djt3DAdjoint_def]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp

/-- Exact discrete inner-product adjointness for single-dodecant 3D DJT over any
`[CommSemiring R]`: $\langle \mathcal{J} f, g \rangle = \langle f, \mathcal{J}^* g \rangle$. -/
theorem djt3D_adjoint_inner {R : Type*} [CommSemiring R] (n : ℕ)
    (f : Fin (2 ^ n) → ℤ → ℤ → R)
    (g : Fin (2 ^ n) → Fin (2 ^ n) → ℤ → ℤ → R)
    {a b c e : ℤ}
    (hf : ∀ u (y z : ℤ), (y < a ∨ b ≤ y) ∨ (z < a ∨ b ≤ z) → f u y z = 0)
    (hca : c ≤ a - ((2 ^ n : ℤ) - 1))
    (hbe : b ≤ e) :
    (∑ s₁ : Fin (2 ^ n), ∑ s₂ : Fin (2 ^ n),
      ∑ d₁ ∈ Finset.Ico c e, ∑ d₂ ∈ Finset.Ico c e,
        djt3D n f s₁ s₂ d₁ d₂ * g s₁ s₂ d₁ d₂) =
    ∑ u : Fin (2 ^ n),
      ∑ y ∈ Finset.Ico a b, ∑ z ∈ Finset.Ico a b,
        f u y z * djt3DAdjoint n g u y z := by
  simp only [djt3D_apply, djt3DAdjoint_def, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => enter [2]; ext u; enter [2]; ext y; rw [Finset.sum_comm]
  conv_rhs => enter [2]; ext u; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  conv_rhs => enter [2]; ext u; enter [2]; ext y; rw [Finset.sum_comm]
  conv_rhs => enter [2]; ext u; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  conv_lhs => enter [2]; ext d₁; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let sh₁ : ℤ := (discreteLine n s₁.1 u.1 : ℕ)
  let sh₂ : ℤ := (discreteLine n s₂.1 u.1 : ℕ)
  have hsh₁_nonneg : 0 ≤ sh₁ := Int.natCast_nonneg _
  have hsh₂_nonneg : 0 ≤ sh₂ := Int.natCast_nonneg _
  have hsh₁_le : sh₁ ≤ (2 ^ n : ℤ) - 1 := by
    have := discreteLine_le s₁.isLt u.1; have hs := s₁.isLt; zify at this hs; dsimp [sh₁]; omega
  have hsh₂_le : sh₂ ≤ (2 ^ n : ℤ) - 1 := by
    have := discreteLine_le s₂.isLt u.1; have hs := s₂.isLt; zify at this hs; dsimp [sh₂]; omega
  have hbij₁ :
      (∑ d₁ ∈ Finset.Ico c e, ∑ d₂ ∈ Finset.Ico c e, f u (sh₁ + d₁) (sh₂ + d₂) * g s₁ s₂ d₁ d₂) =
        ∑ y ∈ Finset.Ico (sh₁ + c) (sh₁ + e), ∑ d₂ ∈ Finset.Ico c e,
          f u y (sh₂ + d₂) * g s₁ s₂ (y - sh₁) d₂ := by
    refine Finset.sum_nbij (fun d₁ ↦ sh₁ + d₁) ?_ ?_ ?_ ?_
    · intro d₁ hd₁; simp only [Finset.mem_Ico] at hd₁ ⊢; omega
    · intro x₁ _ x₂ _ h; exact add_left_cancel h
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_Ico] at hy
      refine ⟨y - sh₁, ?_, by ring⟩
      rw [Finset.mem_coe, Finset.mem_Ico]; omega
    · intro d₁ _
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      ring_nf
  rw [hbij₁]
  have hsub₁ : Finset.Ico a b ⊆ Finset.Ico (sh₁ + c) (sh₁ + e) := by
    intro y hy; simp only [Finset.mem_Ico] at hy ⊢; omega
  refine (Finset.sum_subset hsub₁ ?_).symm.trans ?_
  · intro y _ hynot
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hynot
    refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
    rw [hf u y (sh₂ + d₂) (Or.inl hynot), zero_mul]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hbij₂ :
        (∑ d₂ ∈ Finset.Ico c e, f u y (sh₂ + d₂) * g s₁ s₂ (y - sh₁) d₂) =
          ∑ z ∈ Finset.Ico (sh₂ + c) (sh₂ + e), f u y z * g s₁ s₂ (y - sh₁) (z - sh₂) := by
      refine Finset.sum_nbij (fun d₂ ↦ sh₂ + d₂) ?_ ?_ ?_ ?_
      · intro d₂ hd₂; simp only [Finset.mem_Ico] at hd₂ ⊢; omega
      · intro x₁ _ x₂ _ h; exact add_left_cancel h
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_Ico] at hz
        refine ⟨z - sh₂, ?_, by ring⟩
        rw [Finset.mem_coe, Finset.mem_Ico]; omega
      · intro d₂ _; ring_nf
    rw [hbij₂]
    have hsub₂ : Finset.Ico a b ⊆ Finset.Ico (sh₂ + c) (sh₂ + e) := by
      intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
    refine (Finset.sum_subset hsub₂ ?_).symm.trans ?_
    · intro z _ hznot
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hznot
      rw [hf u y z (Or.inr hznot), zero_mul]
    · exact Finset.sum_congr rfl fun z _ ↦ rfl

end Adjoint3D

/-! ### Exact Algebraic Injectivity of Single-Dodecant 3D DRT -/

section Injectivity3D

/-- Exact algebraic injectivity of single-dodecant 3D DRT `drt3DGrid` over any `[AddCommGroup G]`,
proved by factoring through `drt2DGrid_injective` twice (`drt3D_eq_drt2D_comp`). -/
theorem drt3DGrid_injective {G : Type*} [AddCommGroup G] (n : ℕ)
    {f g : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G}
    (hdrt : ∀ (s₁ s₂ : Fin (2 ^ n)) (d : ℤ),
      -2 * ((2 ^ n : ℤ) - 1) ≤ d → d < (2 ^ n : ℤ) →
        drt3DGrid n f s₁ s₂ d = drt3DGrid n g s₁ s₂ d) :
    f = g := by
  let h : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G := fun x y z ↦ f x y z - g x y z
  have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
  have hdiff : ∀ (s₁ s₂ : Fin (2 ^ n)) (d : ℤ),
      -2 * ((2 ^ n : ℤ) - 1) ≤ d → d < (2 ^ n : ℤ) →
        drt3DGrid n h s₁ s₂ d = 0 := by
    intro s₁ s₂ d hd1 hd2
    have hlin : drt3DGrid n h s₁ s₂ d = drt3DGrid n f s₁ s₂ d - drt3DGrid n g s₁ s₂ d := by
      simp only [drt3DGrid_apply, drt3D_apply, extend3D_apply, ← Finset.sum_sub_distrib, h]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      split_ifs <;> simp
    rw [hlin, sub_eq_zero]
    exact hdrt s₁ s₂ d hd1 hd2
  have hslice_zero : ∀ (s₂ : Fin (2 ^ n)) (x : Fin (2 ^ n)) (d' : ℤ),
      drt2DGrid n (fun y z ↦ h x y z) s₂ d' = 0 := by
    intro s₂
    have hs₂_lt : (s₂.1 : ℤ) < (2 ^ n : ℤ) := by rw [hN]; exact_mod_cast s₂.isLt
    exact eq_zero_of_drt2D_eq_zero (n := n)
      (a := -((2 ^ n : ℤ) - 1)) (b := (2 ^ n : ℤ))
      (fun x d' ↦ drt2DGrid n (fun y z ↦ h x y z) s₂ d')
      (fun x d' hd' ↦ by
        rcases hd' with hlt | hge
        · exact drt2DGrid_eq_zero_of_lt n _ s₂ (by omega)
        · exact drt2DGrid_eq_zero_of_le n _ s₂ hge)
      (fun s₁ d hd1 hd2 ↦ by
        have hs₁_lt : (s₁.1 : ℤ) < (2 ^ n : ℤ) := by rw [hN]; exact_mod_cast s₁.isLt
        have hcomp := drt3D_eq_drt2D_comp n (extend3D n h) s₁ s₂ d
        have h0 : drt3DGrid n h s₁ s₂ d = 0 := hdiff s₁ s₂ d (by omega) hd2
        rw [drt3DGrid_apply] at h0
        rw [h0] at hcomp
        symm
        refine hcomp.trans ?_
        rw [drt2D_apply]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        dsimp only
        rw [drt2DGrid_apply]
        rfl)
  ext x y z
  have hyz : (fun y' z' ↦ h x y' z') = (fun _ _ ↦ (0 : G)) :=
    drt2DGrid_injective n fun s₂ d' _ _ ↦ by
      rw [hslice_zero s₂ x d', drt2DGrid_apply]
      simp [drt2D_apply, extend2D_apply]
  have hxyz : h x y z = 0 := congrFun (congrFun hyz y) z
  exact sub_eq_zero.mp hxyz

end Injectivity3D

/-! ### Multigrid High-Pass Filter, Prolongation, and Restriction (`§5.2`) -/

section Multigrid3D

/-- The $3 \times 3 \times 3$ discrete high-pass filter $h$ from Section 5.2 (`main.tex:763–776`).
-/
def multigridHighPass3D (i j k : Fin 3) : ℚ :=
  if i = 1 then
    if j = 1 ∧ k = 1 then 7 / 8
    else if j = 1 ∨ k = 1 then -1 / 16
    else -1 / 32
  else
    if j = 1 ∧ k = 1 then -1 / 16
    else if j = 1 ∨ k = 1 then -1 / 32
    else -1 / 64

/-- The 27 entries of the 3D multigrid high-pass filter `multigridHighPass3D` sum to `0`
(annihilating constant volumes). -/
theorem multigridHighPass3D_sum_eq_zero :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, multigridHighPass3D i j k = 0 := by
  simp only [Fin.sum_univ_three, multigridHighPass3D]
  norm_num

/-- Image-domain dyadic prolongation operator $\mathcal{P}$ (`main.tex:778–781`), replicating each
voxel of a `2 ^ n` cube across a `2 × 2 × 2` block in the `2 ^ (n + 1)` cube. -/
def prolong3D {G : Type*} (n : ℕ) (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → G) :
    Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)) → G :=
  fun i j k ↦
    f ⟨i.1 / 2, div_two_lt_pow i⟩ ⟨j.1 / 2, div_two_lt_pow j⟩ ⟨k.1 / 2, div_two_lt_pow k⟩

/-- Prolongation $\mathcal{P}$ is injective on all `2 ^ n × 2 ^ n × 2 ^ n` volumes. -/
theorem prolong3D_injective {G : Type*} (n : ℕ) :
    Function.Injective (prolong3D (G := G) n) := by
  intro f g hfg
  ext x y z
  have hx : 2 * x.1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hy : 2 * y.1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hz : 2 * z.1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have heval := congrFun (congrFun (congrFun hfg ⟨2 * x.1, hx⟩) ⟨2 * y.1, hy⟩) ⟨2 * z.1, hz⟩
  simpa [prolong3D] using heval

/-- Radon-domain dyadic restriction operator $\mathcal{S}$ (`main.tex:783–785`):
`(\mathcal{S} R)(s₁, s₂, d) = (1 / 8) * (R(2s₁, 2s₂, 2d) + R(2s₁, 2s₂, 2d + 1))`. -/
def restrictDRT3D (n : ℕ)
    (R : Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)) → ℤ → ℚ)
    (s₁ s₂ : Fin (2 ^ n)) (d : ℤ) : ℚ :=
  let s₁' : Fin (2 ^ (n + 1)) := ⟨2 * s₁.1, by have h := s₁.isLt; rw [pow_succ']; omega⟩
  let s₂' : Fin (2 ^ (n + 1)) := ⟨2 * s₂.1, by have h := s₂.isLt; rw [pow_succ']; omega⟩
  (1 / 8 : ℚ) * (R s₁' s₂' (2 * d) + R s₁' s₂' (2 * d + 1))

private lemma two_mul_add_bit_lt {n : ℕ} (x : Fin (2 ^ n)) (b : Fin 2) :
    2 * x.1 + b.1 < 2 ^ (n + 1) := by
  have hx := x.isLt
  have hb := b.isLt
  rw [pow_succ']
  omega

private lemma prolong3D_block_eq (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → ℚ)
    (b₁ b₂ : Fin 2) (x y : Fin (2 ^ n)) (c : ℤ) :
    extend3D (n + 1) (prolong3D n f)
      ⟨2 * x.1 + b₁.1, two_mul_add_bit_lt x b₁⟩
      ⟨2 * y.1 + b₂.1, two_mul_add_bit_lt y b₂⟩ c =
    extend3D (n + 1) (prolong3D n f)
      ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
      ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ c := by
  have hb₁ := b₁.isLt
  have hb₂ := b₂.isLt
  simp only [extend3D_apply, prolong3D]
  split_ifs with hc
  · congr 1
    · ext; dsimp; omega
    · ext; dsimp; omega
  · rfl

private lemma extend3D_prolong3D_sum_slice (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → ℚ) (c : ℤ) :
    (∑ u₁ : Fin (2 ^ (n + 1)), ∑ u₂ : Fin (2 ^ (n + 1)),
      extend3D (n + 1) (prolong3D n f) u₁ u₂ c) =
    4 * ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
        ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ c := by
  let split2 : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n) × Fin 2 :=
    { toFun := fun u ↦
        (⟨u.1 / 2, div_two_lt_pow u⟩, ⟨u.1 % 2, Nat.mod_lt _ (by omega)⟩)
      invFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, two_mul_add_bit_lt p.1 p.2⟩
      left_inv := fun u ↦ Fin.ext (Nat.div_add_mod u.1 2)
      right_inv := fun p ↦ by
        have hb := p.2.isLt
        ext <;> dsimp <;> omega }
  have heq₁ :
      (∑ u₁ : Fin (2 ^ (n + 1)), ∑ u₂ : Fin (2 ^ (n + 1)),
        extend3D (n + 1) (prolong3D n f) u₁ u₂ c) =
      ∑ p₁ : Fin (2 ^ n) × Fin 2, ∑ p₂ : Fin (2 ^ n) × Fin 2,
        extend3D (n + 1) (prolong3D n f)
          ⟨2 * p₁.1.1 + p₁.2.1, two_mul_add_bit_lt p₁.1 p₁.2⟩
          ⟨2 * p₂.1.1 + p₂.2.1, two_mul_add_bit_lt p₂.1 p₂.2⟩ c := by
    refine Fintype.sum_equiv split2 _ _ fun u₁ ↦ ?_
    refine Fintype.sum_equiv split2 _ _ fun u₂ ↦ ?_
    have h1 : split2.symm (split2 u₁) = u₁ := split2.left_inv u₁
    have h2 : split2.symm (split2 u₂) = u₂ := split2.left_inv u₂
    exact congrArg₂ (fun a b ↦ extend3D (n + 1) (prolong3D n f) a b c) h1.symm h2.symm
  rw [heq₁, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  simp_rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
  have hs00 : (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1 + (0 : Fin 2).1, two_mul_add_bit_lt x 0⟩
        ⟨2 * y.1 + (0 : Fin 2).1, two_mul_add_bit_lt y 0⟩ c) =
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        extend3D (n + 1) (prolong3D n f)
          ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
          ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ c :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ prolong3D_block_eq n f 0 0 x y c
  have hs01 : (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1 + (0 : Fin 2).1, two_mul_add_bit_lt x 0⟩
        ⟨2 * y.1 + (1 : Fin 2).1, two_mul_add_bit_lt y 1⟩ c) =
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        extend3D (n + 1) (prolong3D n f)
          ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
          ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ c :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ prolong3D_block_eq n f 0 1 x y c
  have hs10 : (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1 + (1 : Fin 2).1, two_mul_add_bit_lt x 1⟩
        ⟨2 * y.1 + (0 : Fin 2).1, two_mul_add_bit_lt y 0⟩ c) =
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        extend3D (n + 1) (prolong3D n f)
          ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
          ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ c :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ prolong3D_block_eq n f 1 0 x y c
  have hs11 : (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1 + (1 : Fin 2).1, two_mul_add_bit_lt x 1⟩
        ⟨2 * y.1 + (1 : Fin 2).1, two_mul_add_bit_lt y 1⟩ c) =
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        extend3D (n + 1) (prolong3D n f)
          ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
          ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ c :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ prolong3D_block_eq n f 1 1 x y c
  simp only [Finset.sum_add_distrib]
  rw [hs00, hs01, hs10, hs11]
  ring

/-- Consistency of $\mathcal{S} \circ \mathcal{R} \circ \mathcal{P} = \mathcal{R}$ at normal
slopes `(s₁, s₂) = (0, 0)`, explaining the exact `1 / 8` normalization in `restrictDRT3D`. -/
theorem restrictDRT3D_drt3D_prolong3D_zero (n : ℕ)
    (f : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n) → ℚ) (d : ℤ) :
    restrictDRT3D n (drt3D (n + 1) (extend3D (n + 1) (prolong3D n f))) 0 0 d =
      drt3DGrid n f 0 0 d := by
  simp only [restrictDRT3D, drt3D_apply, drt3DGrid_apply, Fin.val_zero, mul_zero,
    discreteLine_zero_left, Nat.cast_zero, zero_add]
  rw [extend3D_prolong3D_sum_slice n f (2 * d), extend3D_prolong3D_sum_slice n f (2 * d + 1)]
  have hN : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
  have hN1 : (2 ^ (n + 1) : ℤ) = 2 * ((2 ^ n : ℕ) : ℤ) := by push_cast; ring
  have hz : ∀ (x y : Fin (2 ^ n)),
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
        ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ (2 * d) +
      extend3D (n + 1) (prolong3D n f)
        ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
        ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ (2 * d + 1) =
      2 * extend3D n f x y d := by
    intro x y
    simp only [extend3D_apply, prolong3D]
    by_cases hd : 0 ≤ d ∧ d < (2 ^ n : ℤ)
    · have hd0 : 0 ≤ 2 * d ∧ 2 * d < (2 ^ (n + 1) : ℤ) := by rw [hN] at hd; rw [hN1]; omega
      have hd1 : 0 ≤ 2 * d + 1 ∧ 2 * d + 1 < (2 ^ (n + 1) : ℤ) := by
        rw [hN] at hd; rw [hN1]; omega
      simp only [hd.1, hd.2, hd0.1, hd0.2, hd1.1, hd1.2, and_self, ↓reduceDIte]
      have hidx0 : (2 * d).toNat / 2 = d.toNat := by omega
      have hidx1 : (2 * d + 1).toNat / 2 = d.toNat := by omega
      have hx0 : 2 * x.1 / 2 = x.1 := by omega
      have hy0 : 2 * y.1 / 2 = y.1 := by omega
      have hp0 : f ⟨2 * x.1 / 2, by omega⟩ ⟨2 * y.1 / 2, by omega⟩
          ⟨(2 * d).toNat / 2, by omega⟩ = f x y ⟨d.toNat, by omega⟩ := by
        congr 1 <;> exact Fin.ext (by assumption)
      have hp1 : f ⟨2 * x.1 / 2, by omega⟩ ⟨2 * y.1 / 2, by omega⟩
          ⟨(2 * d + 1).toNat / 2, by omega⟩ = f x y ⟨d.toNat, by omega⟩ := by
        congr 1 <;> exact Fin.ext (by assumption)
      rw [hp0, hp1]
      ring
    · have hd0 : ¬ (0 ≤ 2 * d ∧ 2 * d < (2 ^ (n + 1) : ℤ)) := by rw [hN] at hd; rw [hN1]; omega
      have hd1 : ¬ (0 ≤ 2 * d + 1 ∧ 2 * d + 1 < (2 ^ (n + 1) : ℤ)) := by
        rw [hN] at hd; rw [hN1]; omega
      simp only [hd, hd0, hd1, ↓reduceDIte, add_zero, mul_zero]
  calc
    (1 / 8 : ℚ) *
        (4 * ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
            extend3D (n + 1) (prolong3D n f)
              ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
              ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ (2 * d) +
          4 * ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
            extend3D (n + 1) (prolong3D n f)
              ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
              ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ (2 * d + 1))
      = (1 / 2 : ℚ) * ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
          (extend3D (n + 1) (prolong3D n f)
              ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
              ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ (2 * d) +
            extend3D (n + 1) (prolong3D n f)
              ⟨2 * x.1, by have hx := x.isLt; rw [pow_succ']; omega⟩
              ⟨2 * y.1, by have hy := y.isLt; rw [pow_succ']; omega⟩ (2 * d + 1)) := by
        simp only [Finset.sum_add_distrib]
        ring
    _ = (1 / 2 : ℚ) * ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), (2 * extend3D n f x y d) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hz x y
    _ = ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), extend3D n f x y d := by
        simp only [← Finset.mul_sum]
        ring

end Multigrid3D

/-! ### Algorithm 2 In-Place Mutation Counterexample -/

section Algorithm2Counterexample

/-- Concrete $2 \times 2 \times 2$ (`n = 1`) integer volume supported at `(1, 0, 0)`, witnessing
that verbatim Algorithm 2's in-place mutation of `f` (`alg2GlobalDRT3DBuggy`) disagrees with
applying each `InOrder` row to a read-only input (`alg2GlobalDRT3DReadOnly`). -/
theorem alg2GlobalDRT3DBuggy_ne_readOnly :
    let f : Fin (2 ^ 1) → Fin (2 ^ 1) → Fin (2 ^ 1) → ℤ :=
      fun x y z ↦ if x.1 = 1 ∧ y.1 = 0 ∧ z.1 = 0 then 1 else 0
    alg2GlobalDRT3DBuggy 1 f ≠ alg2GlobalDRT3DReadOnly 1 f := by
  intro f h
  have htile1 : alg2GlobalDRT3DBuggy 1 f
      ⟨(alg2DodecantCoords 2).1.1 * 2 + (outOrderSlopeEquiv 2 2 (0, 1)).1.1, by decide⟩
      ⟨(alg2DodecantCoords 2).2.1 * 2 + (outOrderSlopeEquiv 2 2 (0, 1)).2.1, by decide⟩
      ⟨3, by decide⟩ =
      basicDRT3D 1 (alg2MutatedState 1 f 2) 0 1 ⟨3, by decide⟩ :=
    alg2GlobalDRT3DBuggy_tile 1 f 2 0 1 ⟨3, by decide⟩
  have htile2 : alg2GlobalDRT3DReadOnly 1 f
      ⟨(alg2DodecantCoords 2).1.1 * 2 + (outOrderSlopeEquiv 2 2 (0, 1)).1.1, by decide⟩
      ⟨(alg2DodecantCoords 2).2.1 * 2 + (outOrderSlopeEquiv 2 2 (0, 1)).2.1, by decide⟩
      ⟨3, by decide⟩ =
      basicDRT3D 1 ((alg2InOrder 2).apply f) 0 1 ⟨3, by decide⟩ :=
    globalDRT3DWith_tile alg2InOrder 1 f 2 0 1 ⟨3, by decide⟩
  have heq := congrFun (congrFun (congrFun h
    ⟨(alg2DodecantCoords 2).1.1 * 2 + (outOrderSlopeEquiv 2 2 (0, 1)).1.1, by decide⟩)
    ⟨(alg2DodecantCoords 2).2.1 * 2 + (outOrderSlopeEquiv 2 2 (0, 1)).2.1, by decide⟩)
    ⟨3, by decide⟩
  rw [htile1, htile2] at heq
  revert heq
  decide

end Algorithm2Counterexample

end Papers.arxiv_2501_13664
