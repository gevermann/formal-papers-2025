module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, A. Petravchuk, "Module
   structure of the Lie algebra $W_n(K)$ over $sl_n(K)$", arXiv:2505.21709,
   https://arxiv.org/abs/2505.21709. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21709.MainDecomposition
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Dimensions and Lie Bracket Products of Homogeneous Submodules (Proposition 1 and Corollary 1)

This module proves Proposition 1 (`products`) and Corollary 1 of the paper:

- **Proposition 1(1)**: exact dimension formulas
  $\dim_{\mathbb{K}} W_n^{[i]} = n \binom{n+i}{i+1}$,
  $\dim_{\mathbb{K}} N_i = \binom{n+i-1}{i}$, and
  $\dim_{\mathbb{K}} M_i = \frac{(n+i+1)(n+i-1)!}{(i+1)!(n-2)!}$ for $n \ge 2$ and $i \ge 0$.
- **Proposition 1(2)**: $[S, T]$ is a $W_n^{[0]}$-submodule whenever $S, T \subseteq W_n$ are
  $W_n^{[0]}$-submodules (defined as `lieBracketSubmodule` in `Defs.lean`).
- **Proposition 1(3)**: $[M_i, M_j] = M_{i+j}$ for all $i, j \ge 0$.
- **Proposition 1(4)**: $[N_i, N_j] = N_{i+j}$ for $i \ne j$ and $[N_i, N_i] = 0$.
- **Proposition 1(5)**: $[M_i, N_j] = W_n^{[i+j]}$ for $i, j \ge 1$, while $[M_0, N_0] = 0$,
  $[M_0, N_j] = N_j$ ($j \ge 1$), and $[M_i, N_0] = M_i$ ($i \ge 1$).
- **Proposition 1(6)**: $[W_n^{[-1]}, N_j] = W_n^{[j-1]}$ for all $j \ge 0$.
- **Corollary 1**: $[W_n^{[i]}, W_n^{[j]}] = W_n^{[i+j]}$ for all $i, j \ge -1$ except
  $i = j = 0$, where $[W_n^{[0]}, W_n^{[0]}] = M_0 \simeq \mathfrak{sl}_n(\mathbb{K})$
  (and $[W_n^{[-1]}, W_n^{[-1]}] = 0 = W_n^{[-2]}$).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_21709.finrank_homComp`, `finrank_eulerMult`,
  `finrank_divFree_mul`, `finrank_divFree`: Proposition 1(1).
- `Papers.arxiv_2505_21709.lieBracket_divFree_divFree`: Proposition 1(3).
- `Papers.arxiv_2505_21709.lieBracket_eulerMult_self`,
  `Papers.arxiv_2505_21709.lieBracket_eulerMult_eulerMult_of_ne`: Proposition 1(4).
- `Papers.arxiv_2505_21709.lieBracket_divFree_eulerMult_zero_zero`,
  `Papers.arxiv_2505_21709.lieBracket_divFree_eulerMult_zero_pos`,
  `Papers.arxiv_2505_21709.lieBracket_divFree_eulerMult_pos_zero`,
  `Papers.arxiv_2505_21709.lieBracket_divFree_eulerMult_pos_pos`: Proposition 1(5).
- `Papers.arxiv_2505_21709.lieBracket_neg_one_eulerMult`: Proposition 1(6).
- `Papers.arxiv_2505_21709.lieBracket_homComp_zero_zero`,
  `Papers.arxiv_2505_21709.lieBracket_homComp_neg_one_neg_one`,
  `Papers.arxiv_2505_21709.lieBracket_homComp_neg_one_nat`,
  `Papers.arxiv_2505_21709.lieBracket_homComp_nat_nat_of_ne_zero`,
  `Papers.arxiv_2505_21709.corollary1_lieBracket_homComp`: Corollary 1.

## Source correspondence

- `main.tex` (`arXiv:2505.21709`):
  - Proposition 1 (`products`, lines 411–452): parts (1)–(6).
  - Corollary 1 (lines 454–461): `corollary1_lieBracket_homComp`,
    `lieBracket_homComp_zero_zero`, `lieBracket_homComp_neg_one_neg_one`,
    `lieBracket_homComp_nat_nat_of_ne_zero`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_21709

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-! ### Part A: Dimension Formulas (Proposition 1(1)) -/

section Dimensions

variable {K : Type*} [Field K] {n : ℕ}

private theorem isHomogeneous_X_pow' (i : Fin n) (m : ℕ) :
    ((X i : MvPolynomial (Fin n) K) ^ m).IsHomogeneous m := by
  simpa using (isHomogeneous_X K i).pow m

/-- **Proposition 1(1a)** (`products`, line 414):
$\dim_K W_n^{[i]} = n \binom{n + i}{i + 1}$ for $n \ge 1$ and $i \ge 0$. -/
theorem finrank_homComp (hn : 1 ≤ n) (i : ℕ) :
    Module.finrank K (homCompLieSubmodule K n (i : ℤ)) = n * (n + i).choose (i + 1) := by
  have hi : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by omega
  have heq : homCompLieSubmodule K n (i : ℤ) = homCompLieSubmodule K n (((i + 1 : ℕ) : ℤ) - 1) :=
    by rw [hi]
  let e1 : homCompLieSubmodule K n (i : ℤ) ≃ₗ[K] homComp K n (((i + 1 : ℕ) : ℤ) - 1) :=
    { toFun := fun D => ⟨D.1, by
        rw [hi]
        exact mem_homCompLieSubmodule_iff.mp D.2⟩
      invFun := fun D => ⟨D.1, by
        rw [mem_homCompLieSubmodule_iff, ← hi]
        exact D.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin := (e1.trans (homCompEquiv K n (i + 1))).finrank_eq
  rw [hfin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq]
  have hidx : n + (i + 1) - 1 = n + i := by omega
  rw [hidx]

/-- Linear equivalence $K[x_1, \dots, x_n]_i \simeq_K N_i$ sending $f \mapsto f E_n$. -/
private noncomputable def homogeneousEquivEulerMult (hn : 1 ≤ n) (i : ℕ) :
    homogeneousSubmodule (Fin n) K i ≃ₗ[K] eulerMultWnSubmodule K n i := by
  refine LinearEquiv.ofBijective
    { toFun := fun f => ⟨f.1 • euler K n, mem_eulerMultWnSubmodule_iff.mpr ⟨f.1, f.2, rfl⟩⟩
      map_add' := fun f g => by
        apply Subtype.ext
        exact add_smul f.1 g.1 (euler K n)
      map_smul' := fun c f => by
        apply Subtype.ext
        change (c • f.1) • euler K n = c • (f.1 • euler K n)
        exact smul_assoc c f.1 (euler K n) }
    ⟨?_, ?_⟩
  · intro f g hfg
    apply Subtype.ext
    have hval : f.1 • euler K n = g.1 • euler K n := congrArg Subtype.val hfg
    have hX := congrArg (fun D : Wn K n => D (X (⟨0, by omega⟩ : Fin n))) hval
    simp only [smul_apply, smul_eq_mul, euler_X] at hX
    exact mul_right_cancel₀ (X_ne_zero (⟨0, by omega⟩ : Fin n)) hX
  · rintro ⟨D, hD⟩
    rcases mem_eulerMultWnSubmodule_iff.mp hD with ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩

/-- **Proposition 1(1b)** (`products`, line 414):
$\dim_K N_i = \binom{n + i - 1}{i}$ for $n \ge 1$ and $i \ge 0$. -/
theorem finrank_eulerMult (hn : 1 ≤ n) (i : ℕ) :
    Module.finrank K (eulerMultWnSubmodule K n i) = (n + i - 1).choose i := by
  rw [← (homogeneousEquivEulerMult (K := K) hn i).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]

/-- **Proposition 1(1c), multiplicative form** (`products`, line 414):
$(i+1)!(n-2)! \cdot \dim_K M_i = (n+i+1)(n+i-1)!$ for $n \ge 2$ and $i \ge 0$. -/
theorem finrank_divFree_mul [CharZero K] (hn : 2 ≤ n) (i : ℕ) :
    ((i + 1).factorial * (n - 2).factorial) * Module.finrank K (divFreeWnSubmodule K n i) =
      (n + i + 1) * (n + i - 1).factorial := by
  have hsum : Module.finrank K (divFreeWnSubmodule K n i) +
      Module.finrank K (eulerMultWnSubmodule K n i) =
      Module.finrank K (homCompLieSubmodule K n (i : ℤ)) := by
    have hcompl : IsCompl (divFreeSubmodule K n i).toSubmodule
        (eulerMultSubmodule K n i).toSubmodule := by
      have hc := isCompl_divFree_eulerMult (K := K) hn i
      constructor
      · rw [disjoint_iff]
        ext D
        simp only [Submodule.mem_inf, LieSubmodule.mem_toSubmodule, Submodule.mem_bot]
        constructor
        · intro h
          have hmem : D ∈ divFreeSubmodule K n i ⊓ eulerMultSubmodule K n i := h
          rw [disjoint_iff.mp hc.disjoint, LieSubmodule.mem_bot] at hmem
          exact hmem
        · rintro rfl
          exact ⟨(divFreeSubmodule K n i).zero_mem, (eulerMultSubmodule K n i).zero_mem⟩
      · rw [codisjoint_iff]
        ext D
        simp only [Submodule.mem_sup, LieSubmodule.mem_toSubmodule, Submodule.mem_top, iff_true]
        have hmem : D ∈ divFreeSubmodule K n i ⊔ eulerMultSubmodule K n i := by
          rw [codisjoint_iff.mp hc.codisjoint]
          exact LieSubmodule.mem_top D
        exact Submodule.mem_sup.mp hmem
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [← (divFreeSubmoduleEquiv K n i).toLinearEquiv.finrank_eq,
      ← (eulerMultSubmoduleEquiv K n i).toLinearEquiv.finrank_eq]
    exact hadd
  rw [finrank_eulerMult (by omega), finrank_homComp (by omega)] at hsum
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub2 : k + 2 - 2 = k := by omega
  have hsub1 : k + 2 + i - 1 = k + 1 + i := by omega
  rw [hsub1] at hsum
  rw [hsub2, hsub1]
  set a := Module.finrank K (divFreeWnSubmodule K (k + 2) i)
  have hchoose1 : (k + 2 + i).choose (i + 1) * (i + 1).factorial * (k + 1).factorial =
      (k + 2 + i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := k + 2 + i) (k := i + 1) (by omega)
    have hdiff : k + 2 + i - (i + 1) = k + 1 := by omega
    rwa [hdiff] at h
  have hchoose2 : (k + 1 + i).choose i * i.factorial * (k + 1).factorial =
      (k + 1 + i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := k + 1 + i) (k := i) (by omega)
    have hdiff : k + 1 + i - i = k + 1 := by omega
    rwa [hdiff] at h
  have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hfac_i : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
  have hfac_tot : (k + 2 + i).factorial = (k + 2 + i) * (k + 1 + i).factorial := by
    have heq : k + 2 + i = (k + 1 + i) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have hmul : (k + 1) * ((i + 1).factorial * k.factorial * a) +
      (i + 1) * (k + 1 + i).factorial =
      (k + 2) * (k + 2 + i) * (k + 1 + i).factorial := by
    calc (k + 1) * ((i + 1).factorial * k.factorial * a) + (i + 1) * (k + 1 + i).factorial
        = (k + 1) * ((i + 1).factorial * k.factorial * a) +
            (i + 1) * ((k + 1 + i).choose i * i.factorial * (k + 1).factorial) := by
          rw [hchoose2]
      _ = (i + 1).factorial * (k + 1).factorial * (a + (k + 1 + i).choose i) := by
          rw [hfac_k, hfac_i]; ring
      _ = (i + 1).factorial * (k + 1).factorial * ((k + 2) * (k + 2 + i).choose (i + 1)) := by
          rw [hsum]
      _ = (k + 2) * ((k + 2 + i).choose (i + 1) * (i + 1).factorial * (k + 1).factorial) := by
          ring
      _ = (k + 2) * (k + 2 + i).factorial := by rw [hchoose1]
      _ = (k + 2) * (k + 2 + i) * (k + 1 + i).factorial := by rw [hfac_tot]; ring
  have hlin : (k + 1) * ((i + 1).factorial * k.factorial * a) =
      (k + 1) * ((k + 2 + i + 1) * (k + 1 + i).factorial) := by
    have hcoeff : (k + 2) * (k + 2 + i) = (k + 1) * (k + 2 + i + 1) + (i + 1) := by ring
    have hmul' : (k + 1) * ((i + 1).factorial * k.factorial * a) + (i + 1) * (k + 1 + i).factorial =
        (k + 1) * ((k + 2 + i + 1) * (k + 1 + i).factorial) + (i + 1) * (k + 1 + i).factorial := by
      calc (k + 1) * ((i + 1).factorial * k.factorial * a) + (i + 1) * (k + 1 + i).factorial
          = (k + 2) * (k + 2 + i) * (k + 1 + i).factorial := hmul
        _ = ((k + 1) * (k + 2 + i + 1) + (i + 1)) * (k + 1 + i).factorial := by rw [hcoeff]
        _ = (k + 1) * ((k + 2 + i + 1) * (k + 1 + i).factorial) +
              (i + 1) * (k + 1 + i).factorial := by ring
    exact Nat.add_right_cancel hmul'
  exact Nat.mul_left_cancel (by omega : 0 < k + 1) hlin

/-- Exact divisibility for the dimension formula of $M_i$. -/
theorem finrank_divFree_dvd [CharZero K] (hn : 2 ≤ n) (i : ℕ) :
    ((i + 1).factorial * (n - 2).factorial) ∣ (n + i + 1) * (n + i - 1).factorial :=
  ⟨Module.finrank K (divFreeWnSubmodule K n i), (finrank_divFree_mul (K := K) hn i).symm⟩

/-- **Proposition 1(1c)** (`products`, line 414):
$\dim_K M_i = \frac{(n + i + 1)(n + i - 1)!}{(i + 1)!(n - 2)!}$ for $n \ge 2$ and $i \ge 0$. -/
theorem finrank_divFree [CharZero K] (hn : 2 ≤ n) (i : ℕ) :
    Module.finrank K (divFreeWnSubmodule K n i) =
      (n + i + 1) * (n + i - 1).factorial / ((i + 1).factorial * (n - 2).factorial) := by
  have hpos : 0 < (i + 1).factorial * (n - 2).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [← finrank_divFree_mul (K := K) hn i, Nat.mul_div_cancel_left _ hpos]

end Dimensions

/-! ### Part B: Lie Bracket Products of $M_i$, $N_j$, and $W_n^{[-1]}$ (Proposition 1(3)–(6)) -/

section BracketProducts

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}

private theorem eq_divFree_of_le_of_ne_bot (hn : 2 ≤ n) (m : ℕ)
    {S : LieSubmodule K (W0Subalgebra K n) (Wn K n)}
    (hle : S ≤ divFreeWnSubmodule K n m) (hne : S ≠ ⊥) :
    S = divFreeWnSubmodule K n m := by
  have hnot : eulerMaxVec K hn m ∉ divFreeWnSubmodule K n m := by
    intro hM
    have hdisj := disjoint_iff.mp (isCompl_divFree_eulerMult (K := K) hn m).disjoint
    have hmem : (⟨eulerMaxVec K hn m, mem_homCompLieSubmodule_iff.mpr
        (eulerMaxVec_mem_homComp hn m)⟩ : homCompLieSubmodule K n (m : ℤ)) ∈
        divFreeSubmodule K n m ⊓ eulerMultSubmodule K n m :=
      ⟨mem_divFreeSubmodule_iff.mpr (mem_divFreeWnSubmodule_iff.mp hM).2,
        mem_eulerMultSubmodule_iff.mpr (mem_eulerMultWnSubmodule_iff.mp
          (eulerMaxVec_mem_eulerMultWnSubmodule hn m))⟩
    rw [hdisj, LieSubmodule.mem_bot] at hmem
    exact eulerMaxVec_ne_zero hn m (congrArg Subtype.val hmem)
  rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn m
      (hle.trans (divFreeWnSubmodule_le_homComp m)) with h0 | hM | hN | htop
  · exact absurd h0 hne
  · exact hM
  · exact absurd (hle (hN ▸ eulerMaxVec_mem_eulerMultWnSubmodule hn m)) hnot
  · exact absurd (hle (htop ▸ mem_homCompLieSubmodule_iff.mpr (eulerMaxVec_mem_homComp hn m))) hnot

private theorem eq_eulerMult_of_le_of_ne_bot (hn : 2 ≤ n) (m : ℕ)
    {S : LieSubmodule K (W0Subalgebra K n) (Wn K n)}
    (hle : S ≤ eulerMultWnSubmodule K n m) (hne : S ≠ ⊥) :
    S = eulerMultWnSubmodule K n m := by
  rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn m
      (hle.trans (eulerMultWnSubmodule_le_homComp m)) with h0 | hM | hN | htop
  · exact absurd h0 hne
  · exfalso
    have hdf : divFreeMaxVec K hn m ∈ eulerMultWnSubmodule K n m :=
      hle (hM ▸ divFreeMaxVec_mem_divFreeWnSubmodule hn m)
    rcases mem_eulerMultWnSubmodule_iff.mp hdf with ⟨f, hf, hEq⟩
    have hdiv : divergence K n (divFreeMaxVec K hn m) = 0 := divergence_divFreeMaxVec hn m
    rw [hEq, divergence_smul_euler hf] at hdiv
    have hmn : ((m + n : ℕ) : K) ≠ 0 := by exact_mod_cast (show m + n ≠ 0 by omega)
    have hf0 : f = 0 := (smul_eq_zero.mp hdiv).resolve_left hmn
    exact divFreeMaxVec_ne_zero hn m (by rw [hEq, hf0, zero_smul])
  · exact hN
  · exfalso
    have hdf : divFreeMaxVec K hn m ∈ eulerMultWnSubmodule K n m :=
      hle (htop ▸ mem_homCompLieSubmodule_iff.mpr (divFreeMaxVec_mem_homComp hn m))
    rcases mem_eulerMultWnSubmodule_iff.mp hdf with ⟨f, hf, hEq⟩
    have hdiv : divergence K n (divFreeMaxVec K hn m) = 0 := divergence_divFreeMaxVec hn m
    rw [hEq, divergence_smul_euler hf] at hdiv
    have hmn : ((m + n : ℕ) : K) ≠ 0 := by exact_mod_cast (show m + n ≠ 0 by omega)
    have hf0 : f = 0 := (smul_eq_zero.mp hdiv).resolve_left hmn
    exact divFreeMaxVec_ne_zero hn m (by rw [hEq, hf0, zero_smul])

omit [CharZero K] [IsAlgClosed K] in
private theorem not_mem_eulerMult_of_cross_ne_zero (hn : 2 ≤ n) {m : ℕ} {D : Wn K n}
    (hcross : X (⟨1, by omega⟩ : Fin n) * D (X ⟨0, by omega⟩) -
      X (⟨0, by omega⟩ : Fin n) * D (X ⟨1, by omega⟩) ≠ 0) :
    D ∉ eulerMultWnSubmodule K n m := by
  intro hD
  rcases mem_eulerMultWnSubmodule_iff.mp hD with ⟨f, _, rfl⟩
  apply hcross
  simp only [smul_apply, smul_eq_mul, euler_X]
  ring

/-- **Proposition 1(3)** (`products`, line 416): $[M_i, M_j] = M_{i+j}$ for all $i, j \ge 0$. -/
theorem lieBracket_divFree_divFree (hn : 2 ≤ n) (i j : ℕ) :
    lieBracketSubmodule K n (divFreeWnSubmodule K n i) (divFreeWnSubmodule K n j) =
      divFreeWnSubmodule K n (i + j) := by
  have hle : lieBracketSubmodule K n (divFreeWnSubmodule K n i) (divFreeWnSubmodule K n j) ≤
      divFreeWnSubmodule K n (i + j) := by
    rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    rw [mem_divFreeWnSubmodule_iff] at hD₁ hD₂ ⊢
    refine ⟨by simpa [Nat.cast_add] using lie_mem_homComp hD₁.1 hD₂.1, ?_⟩
    rw [divergence_lie, hD₁.2, hD₂.2, map_zero, map_zero, sub_self]
  apply eq_divFree_of_le_of_ne_bot hn (i + j) hle
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have : 0 = 1 := Fin.mk.inj h
    omega
  let D₁ : Wn K n := (X i0 : MvPolynomial (Fin n) K) ^ (i + 1) • pderiv (R := K) i1
  let D₂ : Wn K n := (X i1 : MvPolynomial (Fin n) K) ^ (j + 1) • pderiv (R := K) i0
  have hD₁ : D₁ ∈ divFreeWnSubmodule K n i := by
    rw [mem_divFreeWnSubmodule_iff]
    refine ⟨?_, ?_⟩
    · have h := smul_pderiv_mem_homComp (isHomogeneous_X_pow' (K := K) i0 (i + 1)) i1
      have hi : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by omega
      rwa [hi] at h
    · rw [divergence_smul, divergence_pderiv, mul_zero, zero_add, pderiv_pow,
        pderiv_X_of_ne h01, mul_zero]
  have hD₂ : D₂ ∈ divFreeWnSubmodule K n j := by
    rw [mem_divFreeWnSubmodule_iff]
    refine ⟨?_, ?_⟩
    · have h := smul_pderiv_mem_homComp (isHomogeneous_X_pow' (K := K) i1 (j + 1)) i0
      have hj : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
      rwa [hj] at h
    · rw [divergence_smul, divergence_pderiv, mul_zero, zero_add, pderiv_pow,
        pderiv_X_of_ne h01.symm, mul_zero]
  intro hbot
  have hmem : ⁅D₁, D₂⁆ ∈ (⊥ : LieSubmodule K (W0Subalgebra K n) (Wn K n)) :=
    hbot ▸ lie_mem_lieBracketSubmodule hD₁ hD₂
  have h0 : ⁅D₁, D₂⁆ = 0 := (LieSubmodule.mem_bot _).mp hmem
  have hX0 := congrArg (fun D : Wn K n => D (X i0)) h0
  rw [Derivation.commutator_apply, zero_apply] at hX0
  have hD1X0 : D₁ (X i0) = 0 := by
    simp [D₁, pderiv_X_of_ne h01]
  have hD2X0 : D₂ (X i0) = X i1 ^ (j + 1) := by
    simp [D₂]
  rw [hD1X0, hD2X0, map_zero, sub_zero] at hX0
  simp only [D₁, smul_apply, smul_eq_mul, pderiv_pow, pderiv_X_self, mul_one,
    Nat.add_sub_cancel] at hX0
  have hne : (X i0 : MvPolynomial (Fin n) K) ^ (i + 1) *
      (((j + 1 : ℕ) : MvPolynomial (Fin n) K) * X i1 ^ j) ≠ 0 := by
    have hjK : ((j + 1 : ℕ) : MvPolynomial (Fin n) K) ≠ 0 := by
      rw [← C_eq_natCast]
      exact (map_ne_zero C).mpr (Nat.cast_ne_zero.mpr (by omega))
    exact mul_ne_zero (pow_ne_zero _ (X_ne_zero i0))
      (mul_ne_zero hjK (pow_ne_zero _ (X_ne_zero i1)))
  exact hne hX0

omit [CharZero K] [IsAlgClosed K] in
private theorem lie_smul_euler_smul_euler {f g : MvPolynomial (Fin n) K} {i j : ℕ}
    (hf : f.IsHomogeneous i) (hg : g.IsHomogeneous j) :
    ⁅f • euler K n, g • euler K n⁆ = (((j : K) - (i : K)) • (f * g)) • euler K n := by
  rw [smul_lie_derivation, lie_smul_derivation, lie_self, smul_zero, add_zero]
  simp only [smul_apply, smul_eq_mul, euler_apply_of_isHomogeneous hf,
    euler_apply_of_isHomogeneous hg]
  rw [smul_smul, ← sub_smul]
  congr 1
  simp only [mul_smul_comm, sub_smul]
  ring_nf

omit [CharZero K] [IsAlgClosed K] in
/-- **Proposition 1(4b)** (`products`, line 417): $[N_i, N_i] = 0$ for all $i \ge 0$. -/
theorem lieBracket_eulerMult_self (i : ℕ) :
    lieBracketSubmodule K n (eulerMultWnSubmodule K n i) (eulerMultWnSubmodule K n i) = ⊥ := by
  rw [eq_bot_iff, lieBracketSubmodule_le_iff]
  intro D₁ hD₁ D₂ hD₂
  rcases mem_eulerMultWnSubmodule_iff.mp hD₁ with ⟨f, hf, rfl⟩
  rcases mem_eulerMultWnSubmodule_iff.mp hD₂ with ⟨g, hg, rfl⟩
  rw [LieSubmodule.mem_bot, lie_smul_euler_smul_euler hf hg, sub_self, zero_smul, zero_smul]

/-- **Proposition 1(4a)** (`products`, line 417):
$[N_i, N_j] = N_{i+j}$ for all $i, j \ge 0$ with $i \ne j$. -/
theorem lieBracket_eulerMult_eulerMult_of_ne (hn : 2 ≤ n) {i j : ℕ} (hij : i ≠ j) :
    lieBracketSubmodule K n (eulerMultWnSubmodule K n i) (eulerMultWnSubmodule K n j) =
      eulerMultWnSubmodule K n (i + j) := by
  have hle : lieBracketSubmodule K n (eulerMultWnSubmodule K n i) (eulerMultWnSubmodule K n j) ≤
      eulerMultWnSubmodule K n (i + j) := by
    rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    rcases mem_eulerMultWnSubmodule_iff.mp hD₁ with ⟨f, hf, rfl⟩
    rcases mem_eulerMultWnSubmodule_iff.mp hD₂ with ⟨g, hg, rfl⟩
    rw [lie_smul_euler_smul_euler hf hg, mem_eulerMultWnSubmodule_iff]
    refine ⟨((j : K) - (i : K)) • (f * g), ?_, rfl⟩
    have hmul := hf.mul hg
    have hC := (isHomogeneous_C (Fin n) ((j : K) - (i : K))).mul hmul
    rw [zero_add, C_mul'] at hC
    exact hC
  apply eq_eulerMult_of_le_of_ne_bot hn (i + j) hle
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let f : MvPolynomial (Fin n) K := X i0 ^ i
  let g : MvPolynomial (Fin n) K := X i1 ^ j
  have hf : f.IsHomogeneous i := isHomogeneous_X_pow' i0 i
  have hg : g.IsHomogeneous j := isHomogeneous_X_pow' i1 j
  intro hbot
  have hmem : ⁅f • euler K n, g • euler K n⁆ ∈
      (⊥ : LieSubmodule K (W0Subalgebra K n) (Wn K n)) :=
    hbot ▸ lie_mem_lieBracketSubmodule
      (mem_eulerMultWnSubmodule_iff.mpr ⟨f, hf, rfl⟩)
      (mem_eulerMultWnSubmodule_iff.mpr ⟨g, hg, rfl⟩)
  have h0 : ⁅f • euler K n, g • euler K n⁆ = 0 := (LieSubmodule.mem_bot _).mp hmem
  rw [lie_smul_euler_smul_euler hf hg] at h0
  have hX0 := congrArg (fun D : Wn K n => D (X i0)) h0
  simp only [smul_apply, smul_eq_mul, euler_X, zero_apply] at hX0
  have hdiff : (j : K) - (i : K) ≠ 0 := by
    intro h
    exact hij (Nat.cast_injective (sub_eq_zero.mp h)).symm
  have hne : (((j : K) - (i : K)) • (f * g)) * X i0 ≠ 0 := by
    rw [smul_mul_assoc]
    exact smul_ne_zero hdiff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero i0))
      (pow_ne_zero _ (X_ne_zero i1))) (X_ne_zero i0))
  exact hne hX0

omit [CharZero K] [IsAlgClosed K] in
/-- **Proposition 1(5a)** (`products`, line 419): $[M_0, N_0] = 0$. -/
theorem lieBracket_divFree_eulerMult_zero_zero :
    lieBracketSubmodule K n (divFreeWnSubmodule K n 0) (eulerMultWnSubmodule K n 0) = ⊥ := by
  rw [eq_bot_iff, lieBracketSubmodule_le_iff]
  intro D₁ hD₁ D₂ hD₂
  rcases mem_eulerMultWnSubmodule_iff.mp hD₂ with ⟨f, hf, rfl⟩
  have hC : f = C (f.coeff 0) := by
    ext s
    by_cases hs : s = 0
    · subst hs; simp
    · simp only [coeff_C, Ne.symm hs, ↓reduceIte]
      by_contra hne
      have hdeg := hf hne
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
      apply hs
      ext idx
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hsi
      have hi : idx ∈ s.support := Finsupp.mem_support_iff.mpr hsi
      have hle : s idx ≤ ∑ x ∈ s.support, s x :=
        Finset.single_le_sum (f := fun x => s x) (fun _ _ => Nat.zero_le _) hi
      omega
  rw [LieSubmodule.mem_bot, hC, lie_smul_derivation, MvPolynomial.derivation_C, zero_smul,
    zero_add, ← lie_skew,
    lie_euler_eq_zero_of_mem_homComp_zero (mem_divFreeWnSubmodule_iff.mp hD₁).1, neg_zero,
    smul_zero]

/-- **Proposition 1(5b)** (`products`, line 421): $[M_0, N_j] = N_j$ for all $j \ge 1$. -/
theorem lieBracket_divFree_eulerMult_zero_pos (hn : 2 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    lieBracketSubmodule K n (divFreeWnSubmodule K n 0) (eulerMultWnSubmodule K n j) =
      eulerMultWnSubmodule K n j := by
  have hle : lieBracketSubmodule K n (divFreeWnSubmodule K n 0) (eulerMultWnSubmodule K n j) ≤
      eulerMultWnSubmodule K n j := by
    rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    have hW0 : D₁ ∈ W0Subalgebra K n :=
      mem_W0Subalgebra_iff.mpr (mem_divFreeWnSubmodule_iff.mp hD₁).1
    exact (eulerMultWnSubmodule K n j).lie_mem (x := ⟨D₁, hW0⟩) hD₂
  apply eq_eulerMult_of_le_of_ne_bot hn j hle
  let i0 : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let H0 : Wn K n := (X i0 : MvPolynomial (Fin n) K) • pderiv (R := K) i0 -
    (X iLast : MvPolynomial (Fin n) K) • pderiv (R := K) iLast
  have hH0 : H0 ∈ divFreeWnSubmodule K n 0 := by
    rw [mem_divFreeWnSubmodule_iff]
    refine ⟨Submodule.sub_mem _
        (by simpa using smul_pderiv_mem_homComp (isHomogeneous_X K i0) i0)
        (by simpa using smul_pderiv_mem_homComp (isHomogeneous_X K iLast) iLast), ?_⟩
    rw [divergence_sub, divergence_smul, divergence_smul, divergence_pderiv, divergence_pderiv,
      mul_zero, mul_zero, zero_add, zero_add, pderiv_X_self, pderiv_X_self, sub_self]
  intro hbot
  have hmem : ⁅H0, eulerMaxVec K hn j⁆ ∈
      (⊥ : LieSubmodule K (W0Subalgebra K n) (Wn K n)) :=
    hbot ▸ lie_mem_lieBracketSubmodule hH0 (eulerMaxVec_mem_eulerMultWnSubmodule hn j)
  have h0 : ⁅H0, eulerMaxVec K hn j⁆ = 0 := (LieSubmodule.mem_bot _).mp hmem
  have hcart : ⁅H0, eulerMaxVec K hn j⁆ = (j : K) • eulerMaxVec K hn j := by
    have h := lie_cartan_eulerMaxVec (K := K) hn j (α := i0) (by simp [i0]; omega)
    simpa [H0, i0, iLast] using h
  rw [hcart] at h0
  have hjK : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eulerMaxVec_ne_zero hn j ((smul_eq_zero.mp h0).resolve_left hjK)

omit [IsAlgClosed K] in
/-- **Proposition 1(5c)** (`products`, line 423): $[M_i, N_0] = M_i$ for all $i \ge 1$. -/
theorem lieBracket_divFree_eulerMult_pos_zero {i : ℕ} (hi : 1 ≤ i) :
    lieBracketSubmodule K n (divFreeWnSubmodule K n i) (eulerMultWnSubmodule K n 0) =
      divFreeWnSubmodule K n i := by
  apply le_antisymm
  · rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    have hW0 : D₂ ∈ W0Subalgebra K n :=
      mem_W0Subalgebra_iff.mpr
        (mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp 0 hD₂))
    rw [← lie_skew]
    exact Submodule.neg_mem _ ((divFreeWnSubmodule K n i).lie_mem (x := ⟨D₂, hW0⟩) hD₁)
  · intro D hD
    have hE : euler K n ∈ eulerMultWnSubmodule K n 0 :=
      mem_eulerMultWnSubmodule_iff.mpr ⟨1, isHomogeneous_one (Fin n) K, (one_smul _ _).symm⟩
    have hlie : ⁅D, euler K n⁆ = (-(i : K)) • D := by
      rw [← lie_skew, lie_euler_of_mem_homComp (mem_divFreeWnSubmodule_iff.mp hD).1]
      simp
    have hiK : (-(i : K)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hDeq : D = (-(i : K))⁻¹ • ⁅D, euler K n⁆ := by
      rw [hlie, inv_smul_smul₀ hiK]
    rw [hDeq]
    exact Submodule.smul_mem _ _ (lie_mem_lieBracketSubmodule hD hE)

/-- **Proposition 1(5)** (`products`, line 418):
$[M_i, N_j] = W_n^{[i+j]}$ for all $i \ge 1$ and $j \ge 1$. -/
theorem lieBracket_divFree_eulerMult_pos_pos (hn : 2 ≤ n) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    lieBracketSubmodule K n (divFreeWnSubmodule K n i) (eulerMultWnSubmodule K n j) =
      homCompLieSubmodule K n ((i + j : ℕ) : ℤ) := by
  have hle : lieBracketSubmodule K n (divFreeWnSubmodule K n i) (eulerMultWnSubmodule K n j) ≤
      homCompLieSubmodule K n ((i + j : ℕ) : ℤ) := by
    rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    have h1 := (mem_divFreeWnSubmodule_iff.mp hD₁).1
    have h2 := mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp j hD₂)
    simpa [Nat.cast_add] using lie_mem_homComp h1 h2
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have : 0 = 1 := Fin.mk.inj h
    omega
  let D₁ : Wn K n := (X i1 : MvPolynomial (Fin n) K) ^ (i + 1) • pderiv (R := K) i0
  let D₂ : Wn K n := (X i0 : MvPolynomial (Fin n) K) ^ j • euler K n
  have hD₁_hom : D₁ ∈ homComp K n (i : ℤ) := by
    have h := smul_pderiv_mem_homComp (isHomogeneous_X_pow' (K := K) i1 (i + 1)) i0
    have hidx : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by omega
    rwa [hidx] at h
  have hD₁_div : divergence K n D₁ = 0 := by
    rw [divergence_smul, divergence_pderiv, mul_zero, zero_add, pderiv_pow,
      pderiv_X_of_ne h01.symm, mul_zero]
  have hD₁ : D₁ ∈ divFreeWnSubmodule K n i := mem_divFreeWnSubmodule_iff.mpr ⟨hD₁_hom, hD₁_div⟩
  have hD₂ : D₂ ∈ eulerMultWnSubmodule K n j :=
    mem_eulerMultWnSubmodule_iff.mpr ⟨X i0 ^ j, isHomogeneous_X_pow' i0 j, rfl⟩
  let T : Wn K n := ⁅D₁, D₂⁆
  have hT_mem : T ∈ lieBracketSubmodule K n (divFreeWnSubmodule K n i)
      (eulerMultWnSubmodule K n j) := lie_mem_lieBracketSubmodule hD₁ hD₂
  have hT_div : divergence K n T ≠ 0 := by
    rw [show T = ⁅D₁, D₂⁆ from rfl, divergence_lie, hD₁_div, map_zero, sub_zero]
    rw [show D₂ = X i0 ^ j • euler K n from rfl,
      divergence_smul_euler (isHomogeneous_X_pow' i0 j), D₁.map_smul]
    simp only [D₁, smul_apply, smul_eq_mul, pderiv_pow, pderiv_X_self, mul_one]
    have hjn : ((j + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjK : (j : MvPolynomial (Fin n) K) ≠ 0 := by
      rw [← C_eq_natCast]
      exact (map_ne_zero C).mpr (Nat.cast_ne_zero.mpr (by omega))
    exact smul_ne_zero hjn (mul_ne_zero (pow_ne_zero _ (X_ne_zero i1))
      (mul_ne_zero hjK (pow_ne_zero _ (X_ne_zero i0))))
  have hT_not_M : T ∉ divFreeWnSubmodule K n (i + j) := fun h =>
    hT_div (mem_divFreeWnSubmodule_iff.mp h).2
  have hT_eq : T = D₁ (X i0 ^ j) • euler K n -
      (i : K) • ((X i0 : MvPolynomial (Fin n) K) ^ j • D₁) := by
    rw [show T = ⁅D₁, X i0 ^ j • euler K n⁆ from rfl, lie_smul_derivation, ← lie_skew,
      lie_euler_of_mem_homComp hD₁_hom]
    simp only [Int.cast_natCast, smul_neg, sub_eq_add_neg]
    congr 1
    ext1
    simp [smul_apply, smul_eq_mul]
  have hT_not_N : T ∉ eulerMultWnSubmodule K n (i + j) := by
    apply not_mem_eulerMult_of_cross_ne_zero hn
    change X i1 * T (X i0) - X i0 * T (X i1) ≠ 0
    rw [hT_eq]
    simp only [sub_apply, smul_apply, smul_eq_mul, euler_X, D₁, pderiv_X_self, mul_one,
      pderiv_X_of_ne h01.symm, mul_zero]
    have hsimp : X i1 * (X i1 ^ (i + 1) * (pderiv (R := K) i0) (X i0 ^ j) * X i0 -
        (i : K) • (X i0 ^ j * X i1 ^ (i + 1))) -
        X i0 * (X i1 ^ (i + 1) * (pderiv (R := K) i0) (X i0 ^ j) * X i1 - (i : K) • 0) =
        -((i : K) • (X i1 * (X i0 ^ j * X i1 ^ (i + 1)))) := by
      simp only [smul_zero, sub_zero, mul_sub, mul_smul_comm]
      ring
    rw [hsimp]
    have hiK : (i : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact neg_ne_zero.mpr (smul_ne_zero hiK (mul_ne_zero (X_ne_zero i1)
      (mul_ne_zero (pow_ne_zero _ (X_ne_zero i0)) (pow_ne_zero _ (X_ne_zero i1)))))
  rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn (i + j) hle with
    h0 | hM | hN | htop
  · exfalso
    rw [h0, LieSubmodule.mem_bot] at hT_mem
    exact hT_div (by rw [hT_mem, map_zero])
  · exact absurd (hM ▸ hT_mem) hT_not_M
  · exact absurd (hN ▸ hT_mem) hT_not_N
  · exact htop

/-- **Proposition 1(6)** (`products`, line 424):
$[W_n^{[-1]}, N_j] = W_n^{[j-1]}$ for all $j \ge 0$. -/
theorem lieBracket_neg_one_eulerMult (hn : 2 ≤ n) (j : ℕ) :
    lieBracketSubmodule K n (homCompLieSubmodule K n (-1)) (eulerMultWnSubmodule K n j) =
      homCompLieSubmodule K n ((j : ℤ) - 1) := by
  have hle : lieBracketSubmodule K n (homCompLieSubmodule K n (-1))
      (eulerMultWnSubmodule K n j) ≤ homCompLieSubmodule K n ((j : ℤ) - 1) := by
    rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    have h1 := mem_homCompLieSubmodule_iff.mp hD₁
    have h2 := mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp j hD₂)
    have h := lie_mem_homComp h1 h2
    have hidx : (-1 : ℤ) + (j : ℤ) = (j : ℤ) - 1 := by omega
    rw [mem_homCompLieSubmodule_iff]
    rwa [hidx] at h
  cases j with
  | zero =>
    apply le_antisymm hle
    intro D hD
    have hE : euler K n ∈ eulerMultWnSubmodule K n 0 :=
      mem_eulerMultWnSubmodule_iff.mpr ⟨1, isHomogeneous_one (Fin n) K, (one_smul _ _).symm⟩
    have hlie : ⁅D, euler K n⁆ = D := by
      rw [← lie_skew, lie_euler_of_mem_homComp (mem_homCompLieSubmodule_iff.mp hD)]
      simp
    rw [← hlie]
    exact lie_mem_lieBracketSubmodule hD hE
  | succ k =>
    have hidx : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hidx] at hle ⊢
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have : 0 = 1 := Fin.mk.inj h
      omega
    let D₁ : Wn K n := pderiv (R := K) i0
    let D₂ : Wn K n := (X i0 : MvPolynomial (Fin n) K) ^ (k + 1) • euler K n
    have hD₁ : D₁ ∈ homCompLieSubmodule K n (-1) :=
      mem_homCompLieSubmodule_iff.mpr (pderiv_mem_homComp_neg_one i0)
    have hD₂ : D₂ ∈ eulerMultWnSubmodule K n (k + 1) :=
      mem_eulerMultWnSubmodule_iff.mpr ⟨X i0 ^ (k + 1), isHomogeneous_X_pow' i0 (k + 1), rfl⟩
    let T : Wn K n := ⁅D₁, D₂⁆
    have hT_mem : T ∈ lieBracketSubmodule K n (homCompLieSubmodule K n (-1))
        (eulerMultWnSubmodule K n (k + 1)) := lie_mem_lieBracketSubmodule hD₁ hD₂
    have hT_div : divergence K n T ≠ 0 := by
      rw [show T = ⁅D₁, D₂⁆ from rfl, divergence_lie, show D₁ = pderiv i0 from rfl,
        divergence_pderiv, map_zero, sub_zero,
        show D₂ = X i0 ^ (k + 1) • euler K n from rfl,
        divergence_smul_euler (isHomogeneous_X_pow' i0 (k + 1)),
        (pderiv (R := K) i0).map_smul, pderiv_pow,
        pderiv_X_self, mul_one, Nat.add_sub_cancel]
      have hkn : ((k + 1 + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 : ((k + 1 : ℕ) : MvPolynomial (Fin n) K) ≠ 0 := by
        rw [← C_eq_natCast]
        exact (map_ne_zero C).mpr (Nat.cast_ne_zero.mpr (by omega))
      exact smul_ne_zero hkn (mul_ne_zero hk1 (pow_ne_zero _ (X_ne_zero i0)))
    have hT_not_M : T ∉ divFreeWnSubmodule K n k := fun h =>
      hT_div (mem_divFreeWnSubmodule_iff.mp h).2
    have hT_eq : T = D₁ (X i0 ^ (k + 1)) • euler K n +
        (X i0 : MvPolynomial (Fin n) K) ^ (k + 1) • D₁ := by
      rw [show T = ⁅D₁, X i0 ^ (k + 1) • euler K n⁆ from rfl, lie_smul_derivation]
      have hcomm : ⁅D₁, euler K n⁆ = D₁ := by
        rw [← lie_skew, lie_euler_of_mem_homComp (pderiv_mem_homComp_neg_one i0)]
        simp [D₁]
      rw [hcomm]
    have hT_not_N : T ∉ eulerMultWnSubmodule K n k := by
      apply not_mem_eulerMult_of_cross_ne_zero hn
      change X i1 * T (X i0) - X i0 * T (X i1) ≠ 0
      rw [hT_eq]
      simp only [add_apply, smul_apply, smul_eq_mul, euler_X, D₁, pderiv_X_self, mul_one,
        pderiv_X_of_ne h01.symm, mul_zero, add_zero]
      have hsimp : X i1 * ((pderiv (R := K) i0) (X i0 ^ (k + 1)) * X i0 + X i0 ^ (k + 1)) -
          X i0 * ((pderiv (R := K) i0) (X i0 ^ (k + 1)) * X i1) = X i1 * X i0 ^ (k + 1) := by ring
      rw [hsimp]
      exact mul_ne_zero (X_ne_zero i1) (pow_ne_zero _ (X_ne_zero i0))
    rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn k hle with
      h0 | hM | hN | htop
    · exfalso
      rw [h0, LieSubmodule.mem_bot] at hT_mem
      exact hT_div (by rw [hT_mem, map_zero])
    · exact absurd (hM ▸ hT_mem) hT_not_M
    · exact absurd (hN ▸ hT_mem) hT_not_N
    · exact htop

/-! ### Part C: Exactness of the Standard Grading (Corollary 1) -/

omit [CharZero K] [IsAlgClosed K] in
/-- **Corollary 1 (part 1)** (line 456): $[W_n^{[-1]}, W_n^{[-1]}] = 0$. -/
theorem lieBracket_homComp_neg_one_neg_one :
    lieBracketSubmodule K n (homCompLieSubmodule K n (-1)) (homCompLieSubmodule K n (-1)) = ⊥ := by
  rw [eq_bot_iff, lieBracketSubmodule_le_iff]
  intro D₁ hD₁ D₂ hD₂
  have h := lie_mem_homComp (mem_homCompLieSubmodule_iff.mp hD₁)
    (mem_homCompLieSubmodule_iff.mp hD₂)
  rw [homComp_of_lt_neg_one (by omega), Submodule.mem_bot] at h
  exact (LieSubmodule.mem_bot _).mpr h

/-- **Corollary 1 (part 2)** (line 456): $[W_n^{[-1]}, W_n^{[m]}] = W_n^{[m-1]}$ for all $m \ge 0$.
-/
theorem lieBracket_homComp_neg_one_nat (hn : 2 ≤ n) (m : ℕ) :
    lieBracketSubmodule K n (homCompLieSubmodule K n (-1)) (homCompLieSubmodule K n (m : ℤ)) =
      homCompLieSubmodule K n ((m : ℤ) - 1) := by
  apply le_antisymm
  · rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    have h := lie_mem_homComp (mem_homCompLieSubmodule_iff.mp hD₁)
      (mem_homCompLieSubmodule_iff.mp hD₂)
    have hidx : (-1 : ℤ) + (m : ℤ) = (m : ℤ) - 1 := by omega
    rw [mem_homCompLieSubmodule_iff]
    rwa [hidx] at h
  · rw [← lieBracket_neg_one_eulerMult (K := K) hn m]
    exact lieBracketSubmodule_mono le_rfl (eulerMultWnSubmodule_le_homComp m)

/-- **Corollary 1 (part 3)** (line 456):
$[W_n^{[0]}, W_n^{[0]}] = M_0$ (which is isomorphic to $\mathfrak{sl}_n(K)$ via `slEquivM0`). -/
theorem lieBracket_homComp_zero_zero (hn : 2 ≤ n) :
    lieBracketSubmodule K n (homCompLieSubmodule K n 0) (homCompLieSubmodule K n 0) =
      divFreeWnSubmodule K n 0 := by
  apply le_antisymm
  · rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    rw [mem_divFreeWnSubmodule_iff]
    have h1 := mem_homCompLieSubmodule_iff.mp hD₁
    have h2 := mem_homCompLieSubmodule_iff.mp hD₂
    refine ⟨by simpa using lie_mem_homComp h1 h2, ?_⟩
    rw [divergence_lie]
    have hd1 : (divergence K n D₁).IsHomogeneous 0 := divergence_isHomogeneous_of_mem_homComp h1
    have hd2 : (divergence K n D₂).IsHomogeneous 0 := divergence_isHomogeneous_of_mem_homComp h2
    have hC : ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous 0 → f = C (f.coeff 0) := by
      intro f hf
      ext s
      by_cases hs : s = 0
      · subst hs; simp
      · simp only [coeff_C, Ne.symm hs, ↓reduceIte]
        by_contra hne
        have hdeg := hf hne
        simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
        apply hs
        ext idx
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hsi
        have hi : idx ∈ s.support := Finsupp.mem_support_iff.mpr hsi
        have hle : s idx ≤ ∑ x ∈ s.support, s x :=
          Finset.single_le_sum (f := fun x => s x) (fun _ _ => Nat.zero_le _) hi
        omega
    rw [hC _ hd1, hC _ hd2, MvPolynomial.derivation_C, MvPolynomial.derivation_C, sub_self]
  · rw [← lieBracket_divFree_divFree (K := K) hn 0 0]
    exact lieBracketSubmodule_mono (divFreeWnSubmodule_le_homComp 0)
      (divFreeWnSubmodule_le_homComp 0)

/-- **Corollary 1 (part 4)** (line 456):
$[W_n^{[i]}, W_n^{[j]}] = W_n^{[i+j]}$ for all $i, j \ge 0$ except $i = j = 0$. -/
theorem lieBracket_homComp_nat_nat_of_ne_zero (hn : 2 ≤ n) {i j : ℕ} (hij : ¬ (i = 0 ∧ j = 0)) :
    lieBracketSubmodule K n (homCompLieSubmodule K n (i : ℤ)) (homCompLieSubmodule K n (j : ℤ)) =
      homCompLieSubmodule K n ((i + j : ℕ) : ℤ) := by
  apply le_antisymm
  · rw [lieBracketSubmodule_le_iff]
    intro D₁ hD₁ D₂ hD₂
    simpa [Nat.cast_add] using lie_mem_homComp (mem_homCompLieSubmodule_iff.mp hD₁)
      (mem_homCompLieSubmodule_iff.mp hD₂)
  · by_cases hi : i = 0
    · subst hi
      have hj : 1 ≤ j := by omega
      have hM : divFreeWnSubmodule K n j ≤
          lieBracketSubmodule K n (homCompLieSubmodule K n 0)
            (homCompLieSubmodule K n (j : ℤ)) := by
        have h := lieBracket_divFree_divFree (K := K) hn 0 j
        simp only [zero_add] at h
        rw [← h]
        exact lieBracketSubmodule_mono (divFreeWnSubmodule_le_homComp 0)
          (divFreeWnSubmodule_le_homComp j)
      have hN : eulerMultWnSubmodule K n j ≤
          lieBracketSubmodule K n (homCompLieSubmodule K n 0)
            (homCompLieSubmodule K n (j : ℤ)) := by
        rw [← lieBracket_divFree_eulerMult_zero_pos (K := K) hn hj]
        exact lieBracketSubmodule_mono (divFreeWnSubmodule_le_homComp 0)
          (eulerMultWnSubmodule_le_homComp j)
      intro D hD
      simp only [zero_add] at hD ⊢
      have htop := codisjoint_iff.mp (isCompl_divFree_eulerMult (K := K) hn j).codisjoint
      have hmem : (⟨D, hD⟩ : homCompLieSubmodule K n (j : ℤ)) ∈
          divFreeSubmodule K n j ⊔ eulerMultSubmodule K n j := by
        rw [htop]
        exact LieSubmodule.mem_top _
      rcases Submodule.mem_sup.mp hmem with ⟨DM, hDM, DN, hDN, hsum⟩
      have hEq : D = DM.1 + DN.1 := (congrArg Subtype.val hsum).symm
      rw [hEq]
      exact Submodule.add_mem _
        (hM (mem_divFreeWnSubmodule_iff.mpr ⟨mem_homCompLieSubmodule_iff.mp DM.2,
          mem_divFreeSubmodule_iff.mp hDM⟩))
        (hN (mem_eulerMultWnSubmodule_iff.mpr (mem_eulerMultSubmodule_iff.mp hDN)))
    · by_cases hj : j = 0
      · subst hj
        have hi' : 1 ≤ i := by omega
        rw [lieBracketSubmodule_comm]
        have hM : divFreeWnSubmodule K n i ≤
            lieBracketSubmodule K n (homCompLieSubmodule K n 0)
              (homCompLieSubmodule K n (i : ℤ)) := by
          have h := lieBracket_divFree_divFree (K := K) hn 0 i
          simp only [zero_add] at h
          rw [← h]
          exact lieBracketSubmodule_mono (divFreeWnSubmodule_le_homComp 0)
            (divFreeWnSubmodule_le_homComp i)
        have hN : eulerMultWnSubmodule K n i ≤
            lieBracketSubmodule K n (homCompLieSubmodule K n 0)
              (homCompLieSubmodule K n (i : ℤ)) := by
          rw [← lieBracket_divFree_eulerMult_zero_pos (K := K) hn hi']
          exact lieBracketSubmodule_mono (divFreeWnSubmodule_le_homComp 0)
            (eulerMultWnSubmodule_le_homComp i)
        intro D hD
        simp only [add_zero] at hD ⊢
        have htop := codisjoint_iff.mp (isCompl_divFree_eulerMult (K := K) hn i).codisjoint
        have hmem : (⟨D, hD⟩ : homCompLieSubmodule K n (i : ℤ)) ∈
            divFreeSubmodule K n i ⊔ eulerMultSubmodule K n i := by
          rw [htop]
          exact LieSubmodule.mem_top _
        rcases Submodule.mem_sup.mp hmem with ⟨DM, hDM, DN, hDN, hsum⟩
        have hEq : D = DM.1 + DN.1 := (congrArg Subtype.val hsum).symm
        rw [hEq]
        exact Submodule.add_mem _
          (hM (mem_divFreeWnSubmodule_iff.mpr ⟨mem_homCompLieSubmodule_iff.mp DM.2,
            mem_divFreeSubmodule_iff.mp hDM⟩))
          (hN (mem_eulerMultWnSubmodule_iff.mpr (mem_eulerMultSubmodule_iff.mp hDN)))
      · rw [← lieBracket_divFree_eulerMult_pos_pos (K := K) hn (by omega : 1 ≤ i)
            (by omega : 1 ≤ j)]
        exact lieBracketSubmodule_mono (divFreeWnSubmodule_le_homComp i)
          (eulerMultWnSubmodule_le_homComp j)

/-- **Corollary 1 (unified statement)** (lines 454–461):
For all $i, j \ge -1$ except $i = j = 0$, $[W_n^{[i]}, W_n^{[j]}] = W_n^{[i+j]}$
(where $W_n^{[-2]} = 0$). -/
theorem corollary1_lieBracket_homComp (hn : 2 ≤ n) {i j : ℤ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (hij : ¬ (i = 0 ∧ j = 0)) :
    lieBracketSubmodule K n (homCompLieSubmodule K n i) (homCompLieSubmodule K n j) =
      homCompLieSubmodule K n (i + j) := by
  by_cases hi1 : i = -1
  · subst hi1
    by_cases hj1 : j = -1
    · subst hj1
      rw [lieBracket_homComp_neg_one_neg_one]
      ext D
      simp only [LieSubmodule.mem_bot, mem_homCompLieSubmodule_iff]
      rw [homComp_of_lt_neg_one (by omega), Submodule.mem_bot]
    · have hj0 : 0 ≤ j := by omega
      lift j to ℕ using hj0
      have h := lieBracket_homComp_neg_one_nat (K := K) hn j
      have hidx : (-1 : ℤ) + (j : ℤ) = (j : ℤ) - 1 := by omega
      rwa [hidx]
  · have hi0 : 0 ≤ i := by omega
    lift i to ℕ using hi0
    by_cases hj1 : j = -1
    · subst hj1
      rw [lieBracketSubmodule_comm]
      have h := lieBracket_homComp_neg_one_nat (K := K) hn i
      have hidx : (i : ℤ) + (-1 : ℤ) = (i : ℤ) - 1 := by omega
      rwa [hidx]
    · have hj0 : 0 ≤ j := by omega
      lift j to ℕ using hj0
      have hne : ¬ (i = 0 ∧ j = 0) := by
        rintro ⟨rfl, rfl⟩
        exact hij ⟨rfl, rfl⟩
      simpa [Nat.cast_add] using lieBracket_homComp_nat_nat_of_ne_zero (K := K) hn hne

end BracketProducts

end

end Papers.arxiv_2505_21709
