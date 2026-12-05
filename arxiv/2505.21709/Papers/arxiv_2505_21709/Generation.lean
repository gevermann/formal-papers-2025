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

public import Papers.arxiv_2505_21709.BracketProducts
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Data.Rat.Cast.CharZero

/-!
# Generation of $W_n(\mathbb{K})$ over $L = W_n^{[-1]} \oplus W_n^{[0]}$ and Maximality of $W_c$

This module proves Theorem 2 (`Th2`) and Corollary 2 of the paper, together with concrete
non-vacuity instantiations on `AlgebraicClosure ℚ` for $n = 2$ and $n = 3$:

- **Gradedness lemma**: any Lie subalgebra $U \subseteq W_n(\mathbb{K})$ containing the Euler
  derivation $E_n$ is homogeneous with respect to the standard grading (`homPart_mem_of_euler_mem`).
- **Proper subalgebra $L + N_1$**: $W_n^{[-1]} \oplus W_n^{[0]} \oplus N_1$ is a proper Lie
  subalgebra of $W_n(\mathbb{K})$ (`affineSupEulerMultOne`, `affineSupEulerMultOne_ne_top`).
- **Theorem 2 (`Th2`)**: for $n \ge 2$, an element $D = D_{-1} + D_0 + \dots + D_k$
  ($k \ge 1$, $D_k \ne 0$) generates $W_n(\mathbb{K})$ together with
  $L = W_n^{[-1]} \oplus W_n^{[0]}$ if and only if $\mathrm{div}\, D$ is not constant and either
  $k \ge 2$, or $k = 1$ and $D_1 \notin N_1$ (equivalently, $D_1$ is not a polynomial multiple of
  $E_n$).
- **Corollary 2**: for $n \ge 2$, the constant-divergence subalgebra $W_c$ is a maximal Lie
  subalgebra of $W_n(\mathbb{K})$ (`corollary2_isCoatom_constDivSubalgebra`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_21709.homPart_mem_of_euler_mem`: gradedness of subalgebras containing $E_n$.
- `Papers.arxiv_2505_21709.affineSupEulerMultOne`, `affineSupEulerMultOne_ne_top`: the proper
  Lie subalgebra $L + N_1 \subsetneq W_n(\mathbb{K})$.
- `Papers.arxiv_2505_21709.mem_eulerMultWnSubmodule_iff_exists_smul_euler`: equivalence between
  $D_m \in N_m$ and $D_m = f E_n$ for some $f \in \mathbb{K}[x_1, \dots, x_n]$.
- `Papers.arxiv_2505_21709.theorem2_lieSpan_affine_eq_top_iff`: Theorem 2 (`Th2`).
- `Papers.arxiv_2505_21709.corollary2_isCoatom_constDivSubalgebra`: Corollary 2.
- `Papers.arxiv_2505_21709.nonvacuity_algebraicClosure_rat`: concrete joint instantiation of
  Theorems 1–2, Propositions 1–2, and Corollaries 1–2 on `AlgebraicClosure ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2505.21709`):
  - Theorem 2 (`Th2`, lines 479–496): `theorem2_lieSpan_affine_eq_top_iff`.
  - Corollary 2 (lines 501–503): `corollary2_isCoatom_constDivSubalgebra`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_21709

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-! ### Part A: Gradedness of Subalgebras Containing $E_n$ -/

section GradedSubalgebra

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private theorem homPart_sum_range {N : ℕ} (D : Wn K n) (k : ℕ) :
    homPart K n k (∑ m ∈ Finset.range N, homPart K n m D) =
      if k < N then homPart K n k D else 0 := by
  rw [map_sum]
  have hterm : ∀ m ∈ Finset.range N,
      homPart K n k (homPart K n m D) = if k = m then homPart K n k D else 0 := by
    intro m _
    rw [homPart_eq_of_mem_homComp (homPart_mem_homComp m D)]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < N := Finset.mem_range.mp hb
    have hne : k ≠ b := by omega
    simp [hne]

private theorem homPart_mem_of_euler_mem_aux {U : LieSubalgebra K (Wn K n)}
    (hE : euler K n ∈ U) :
    ∀ (N : ℕ) {S : Wn K n}, S ∈ U →
      (∑ m ∈ Finset.range N, homPart K n m S = S) →
      ∀ m : ℕ, m < N → homPart K n m S ∈ U := by
  intro N
  induction N with
  | zero =>
    intro S _ _ m hm
    omega
  | succ N ih =>
    intro S hS hsum m hm
    let T : Wn K n := ⁅euler K n, S⁆ - (((N : ℤ) - 1 : ℤ) : K) • S
    have hTU : T ∈ U := U.sub_mem (U.lie_mem hE hS) (U.smul_mem _ hS)
    have hT_eq : T = ∑ j ∈ Finset.range N,
        (((j : ℤ) - (N : ℤ) : ℤ) : K) • homPart K n j S := by
      have hlie : ⁅euler K n, S⁆ =
          ∑ j ∈ Finset.range (N + 1), (((j : ℤ) - 1 : ℤ) : K) • homPart K n j S := by
        conv_lhs => rw [← hsum]
        rw [lie_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := lie_euler_of_mem_homComp (K := K) (homPart_mem_homComp j S)
        simpa [zsmul_eq_mul] using h
      have hsmul : (((N : ℤ) - 1 : ℤ) : K) • S =
          ∑ j ∈ Finset.range (N + 1), (((N : ℤ) - 1 : ℤ) : K) • homPart K n j S := by
        conv_lhs => rw [← hsum]
        rw [Finset.smul_sum]
      calc T = ⁅euler K n, S⁆ - (((N : ℤ) - 1 : ℤ) : K) • S := rfl
        _ = (∑ j ∈ Finset.range (N + 1), (((j : ℤ) - 1 : ℤ) : K) • homPart K n j S) -
            (∑ j ∈ Finset.range (N + 1), (((N : ℤ) - 1 : ℤ) : K) • homPart K n j S) := by
          rw [hlie, hsmul]
        _ = ∑ j ∈ Finset.range (N + 1),
            ((((j : ℤ) - 1 : ℤ) : K) - (((N : ℤ) - 1 : ℤ) : K)) • homPart K n j S := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
        _ = ∑ j ∈ Finset.range N,
            (((j : ℤ) - (N : ℤ) : ℤ) : K) • homPart K n j S := by
          rw [Finset.sum_range_succ, sub_self, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          push_cast
          ring
    have hT_part : ∀ j : ℕ, j < N →
        homPart K n j T = (((j : ℤ) - (N : ℤ) : ℤ) : K) • homPart K n j S := by
      intro j hj
      rw [hT_eq, map_sum]
      rw [Finset.sum_eq_single j]
      · simp [homPart_eq_of_mem_homComp (homPart_mem_homComp j S)]
      · intro b _ hbj
        simp [homPart_eq_of_mem_homComp (homPart_mem_homComp b S), Ne.symm hbj]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hj) hnot
    have hT_sum : ∑ j ∈ Finset.range N, homPart K n j T = T := by
      conv_rhs => rw [hT_eq]
      refine Finset.sum_congr rfl fun j hj => hT_part j (Finset.mem_range.mp hj)
    have hlt_mem : ∀ j : ℕ, j < N → homPart K n j S ∈ U := by
      intro j hj
      have hjT : homPart K n j T ∈ U := ih hTU hT_sum j hj
      rw [hT_part j hj] at hjT
      have hne : ((((j : ℤ) - (N : ℤ)) : ℤ) : K) ≠ 0 := by
        exact_mod_cast (show (j : ℤ) - (N : ℤ) ≠ 0 by omega)
      have hmul := U.smul_mem ((((j : ℤ) - (N : ℤ) : ℤ) : K)⁻¹) hjT
      rwa [inv_smul_smul₀ hne] at hmul
    by_cases hmN : m < N
    · exact hlt_mem m hmN
    · have hmEq : m = N := by omega
      rw [hmEq]
      have hsum_lt : (∑ j ∈ Finset.range N, homPart K n j S) ∈ U :=
        U.toSubmodule.sum_mem fun j hj => hlt_mem j (Finset.mem_range.mp hj)
      have hEq : homPart K n N S = S - ∑ j ∈ Finset.range N, homPart K n j S :=
        eq_sub_of_add_eq' (by rw [← Finset.sum_range_succ, hsum])
      rw [hEq]
      exact U.sub_mem hS hsum_lt

/-- Any Lie subalgebra $U \subseteq W_n(K)$ containing the Euler derivation $E_n$ is graded:
every homogeneous part of an element $S \in U$ belongs to $U$. -/
theorem homPart_mem_of_euler_mem {U : LieSubalgebra K (Wn K n)}
    (hE : euler K n ∈ U) {S : Wn K n} (hS : S ∈ U) (m : ℕ) :
    homPart K n m S ∈ U := by
  obtain ⟨N, hN⟩ := exists_sum_homPart S
  by_cases hm : m < N
  · exact homPart_mem_of_euler_mem_aux hE N hS hN m hm
  · have h0 : homPart K n m S = 0 := by
      conv_lhs => rw [← hN]
      rw [homPart_sum_range]
      simp [hm]
    rw [h0]
    exact U.zero_mem

end GradedSubalgebra

/-! ### Part B: The Proper Subalgebra $L + N_1$ and Constant-Divergence Criteria -/

/-- The Lie subalgebra $L + N_1 = W_n^{[-1]} \oplus W_n^{[0]} \oplus N_1 \subseteq W_n(K)$
(the projective vector fields on $K^n$). -/
noncomputable def affineSupEulerMultOne (K : Type*) [Field K] (n : ℕ) :
    LieSubalgebra K (Wn K n) :=
  { (affineSubalgebra K n).toSubmodule ⊔ (eulerMultWnSubmodule K n 1).toSubmodule with
    lie_mem' := by
      intro x y hx hy
      change x ∈ (affineSubalgebra K n).toSubmodule ⊔ (eulerMultWnSubmodule K n 1).toSubmodule at hx
      change y ∈ (affineSubalgebra K n).toSubmodule ⊔ (eulerMultWnSubmodule K n 1).toSubmodule at hy
      change ⁅x, y⁆ ∈ (affineSubalgebra K n).toSubmodule ⊔ (eulerMultWnSubmodule K n 1).toSubmodule
      rw [Submodule.mem_sup] at hx hy
      rcases hx with ⟨xL, hxL, xN, hxN, rfl⟩
      rcases hy with ⟨yL, hyL, yN, hyN, rfl⟩
      have hLL : ⁅xL, yL⁆ ∈ (affineSubalgebra K n).toSubmodule ⊔
          (eulerMultWnSubmodule K n 1).toSubmodule :=
        Submodule.mem_sup_left ((affineSubalgebra K n).lie_mem hxL hyL)
      have hLN : ∀ a ∈ affineSubalgebra K n, ∀ b ∈ eulerMultWnSubmodule K n 1,
          ⁅a, b⁆ ∈ (affineSubalgebra K n).toSubmodule ⊔
            (eulerMultWnSubmodule K n 1).toSubmodule := by
        intro a ha b hb
        rw [mem_affineSubalgebra_iff, Submodule.mem_sup] at ha
        rcases ha with ⟨a1, ha1, a0, ha0, rfl⟩
        rw [add_lie]
        refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · change ⁅a1, b⁆ ∈ affineSubalgebra K n
          rw [mem_affineSubalgebra_iff]
          apply Submodule.mem_sup_right
          have hb1 : b ∈ homComp K n 1 :=
            mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp 1 hb)
          simpa using lie_mem_homComp ha1 hb1
        · exact (eulerMultWnSubmodule K n 1).lie_mem (x := ⟨a0, mem_W0Subalgebra_iff.mpr ha0⟩) hb
      have hNL : ⁅xN, yL⁆ ∈ (affineSubalgebra K n).toSubmodule ⊔
          (eulerMultWnSubmodule K n 1).toSubmodule := by
        rw [← lie_skew]
        exact Submodule.neg_mem _ (hLN yL hyL xN hxN)
      have hNN : ⁅xN, yN⁆ = 0 := by
        have hmem : ⁅xN, yN⁆ ∈ lieBracketSubmodule K n (eulerMultWnSubmodule K n 1)
            (eulerMultWnSubmodule K n 1) := lie_mem_lieBracketSubmodule hxN hyN
        rw [lieBracket_eulerMult_self, LieSubmodule.mem_bot] at hmem
        exact hmem
      rw [add_lie, lie_add, lie_add, hNN, add_zero]
      exact Submodule.add_mem _ (Submodule.add_mem _ hLL (hLN xL hxL yN hyN)) hNL }

section SubalgebraHelpers

variable {K : Type*} [Field K] {n : ℕ}

@[simp]
theorem mem_affineSupEulerMultOne_iff {D : Wn K n} :
    D ∈ affineSupEulerMultOne K n ↔
      D ∈ (affineSubalgebra K n).toSubmodule ⊔ (eulerMultWnSubmodule K n 1).toSubmodule := Iff.rfl

/-- $L \le L + N_1$. -/
theorem affineSubalgebra_le_affineSupEulerMultOne :
    affineSubalgebra K n ≤ affineSupEulerMultOne K n :=
  fun _ hD => Submodule.mem_sup_left hD

/-- $L + N_1$ is a proper subalgebra of $W_n(K)$ for $n \ge 2$ and $\mathrm{char}\,K = 0$. -/
theorem affineSupEulerMultOne_ne_top [CharZero K] (hn : 2 ≤ n) :
    affineSupEulerMultOne K n ≠ ⊤ := by
  intro htop
  have hmem : divFreeMaxVec K hn 1 ∈ affineSupEulerMultOne K n := by
    rw [htop]
    exact LieSubalgebra.mem_top _
  rw [mem_affineSupEulerMultOne_iff, Submodule.mem_sup] at hmem
  rcases hmem with ⟨A, hA, B, hB, hAB⟩
  have hA' : A ∈ affineSubalgebra K n := hA
  have hpartA : homPart K n 2 A = 0 := by
    rw [mem_affineSubalgebra_iff, Submodule.mem_sup] at hA'
    rcases hA' with ⟨A1, hA1, A0, hA0, rfl⟩
    rw [map_add, homPart_eq_of_mem_homComp (m := 0) (by simpa using hA1),
      homPart_eq_of_mem_homComp (m := 1) (by simpa using hA0)]
    simp
  have hpartB : homPart K n 2 B = B := by
    have hB1 : B ∈ homComp K n (((2 : ℕ) : ℤ) - 1) := by
      simpa using mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp 1 hB)
    simp [homPart_eq_of_mem_homComp hB1]
  have hpartM : homPart K n 2 (divFreeMaxVec K hn 1) = divFreeMaxVec K hn 1 := by
    have hM1 : divFreeMaxVec K hn 1 ∈ homComp K n (((2 : ℕ) : ℤ) - 1) := by
      simpa using divFreeMaxVec_mem_homComp (K := K) hn 1
    simp [homPart_eq_of_mem_homComp hM1]
  have hEq : divFreeMaxVec K hn 1 = B := by
    have h := congrArg (homPart K n 2) hAB
    rw [map_add, hpartA, zero_add, hpartB, hpartM] at h
    exact h.symm
  rcases mem_eulerMultWnSubmodule_iff.mp hB with ⟨f, hf, rfl⟩
  have hdiv : divergence K n (f • euler K n) = 0 := by
    rw [← hEq]
    exact divergence_divFreeMaxVec hn 1
  rw [divergence_smul_euler hf] at hdiv
  have hmn : ((1 + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : f = 0 := (smul_eq_zero.mp hdiv).resolve_left hmn
  exact divFreeMaxVec_ne_zero hn 1 (by rw [hEq, hf0, zero_smul])

/-- For a homogeneous derivation $D \in W_n^{[m]}$ ($m \ge 0$), membership in $N_m$ is equivalent
to being a polynomial multiple $f E_n$ of the Euler derivation (the phrasing "proportional to
$E_n$" in Theorem 2). -/
theorem mem_eulerMultWnSubmodule_iff_exists_smul_euler (hn : 1 ≤ n) {m : ℕ} {D : Wn K n}
    (hD : D ∈ homComp K n (m : ℤ)) :
    D ∈ eulerMultWnSubmodule K n m ↔ ∃ f : MvPolynomial (Fin n) K, D = f • euler K n := by
  constructor
  · intro h
    rcases mem_eulerMultWnSubmodule_iff.mp h with ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    rw [mem_eulerMultWnSubmodule_iff]
    refine ⟨f, ?_, rfl⟩
    let i0 : Fin n := ⟨0, by omega⟩
    have h0 : ((f • euler K n) (X i0)).IsHomogeneous (m + 1) := by
      have h := (mem_homComp_iff (by omega)).mp hD i0
      have hm : ((m : ℤ) + 1).toNat = m + 1 := by omega
      rwa [hm] at h
    simp only [smul_apply, smul_eq_mul, euler_X] at h0
    intro s hs
    have hs' : (f * X i0).coeff (s + Finsupp.single i0 1) ≠ 0 := by
      rwa [coeff_mul_X]
    have hdeg := h0 hs'
    have hw : (Finsupp.weight 1) (Finsupp.single i0 1) = 1 := by
      simp [Finsupp.weight_apply]
    rw [map_add, hw] at hdeg
    omega

/-- $W_c$ is a proper Lie subalgebra of $W_n(K)$ for $n \ge 1$ and $\mathrm{char}\,K = 0$. -/
theorem constDivSubalgebra_ne_top [CharZero K] (hn : 1 ≤ n) :
    constDivSubalgebra K n ≠ ⊤ := by
  intro htop
  let i0 : Fin n := ⟨0, by omega⟩
  let D : Wn K n := (X i0 : MvPolynomial (Fin n) K) ^ 2 • pderiv (R := K) i0
  have hmem : D ∈ constDivSubalgebra K n := by
    rw [htop]
    exact LieSubalgebra.mem_top _
  rcases mem_constDivSubalgebra_iff.mp hmem with ⟨c, hc⟩
  have hdiv : divergence K n D = (2 : K) • X i0 := by
    rw [divergence_smul, divergence_pderiv, mul_zero, zero_add, pderiv_pow, pderiv_X_self, mul_one]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← C_mul', map_ofNat]
  rw [hdiv] at hc
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (Finsupp.single i0 1)) hc
  simp only [coeff_smul, coeff_X, ↓reduceIte, smul_eq_mul, mul_one, coeff_C] at hcoeff
  have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i0 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp only [hne, ↓reduceIte] at hcoeff
  exact two_ne_zero hcoeff

/-- $L$ is strictly contained in $W_c$ for $n \ge 2$ (noting $M_1 \subseteq W_c \setminus L$). -/
theorem affineSubalgebra_lt_constDivSubalgebra (hn : 2 ≤ n) :
    affineSubalgebra K n < constDivSubalgebra K n := by
  refine lt_of_le_of_ne affineSubalgebra_le_constDivSubalgebra ?_
  intro hEq
  have hmem : divFreeMaxVec K hn 1 ∈ affineSubalgebra K n := by
    rw [hEq, mem_constDivSubalgebra_iff]
    exact ⟨0, by rw [divergence_divFreeMaxVec hn 1, map_zero]⟩
  have hpart : homPart K n 2 (divFreeMaxVec K hn 1) = divFreeMaxVec K hn 1 := by
    have hM1 : divFreeMaxVec K hn 1 ∈ homComp K n (((2 : ℕ) : ℤ) - 1) := by
      simpa using divFreeMaxVec_mem_homComp (K := K) hn 1
    simp [homPart_eq_of_mem_homComp hM1]
  rw [mem_affineSubalgebra_iff, Submodule.mem_sup] at hmem
  rcases hmem with ⟨A1, hA1, A0, hA0, hsum⟩
  have h0 : homPart K n 2 (A1 + A0) = 0 := by
    rw [map_add, homPart_eq_of_mem_homComp (m := 0) (by simpa using hA1),
      homPart_eq_of_mem_homComp (m := 1) (by simpa using hA0)]
    simp
  rw [hsum, hpart] at h0
  exact divFreeMaxVec_ne_zero hn 1 h0

end SubalgebraHelpers

/-! ### Part C: Theorem 2 (`Th2`) and Corollary 2 -/

section MainApplications

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}

private noncomputable def lieSubmoduleOfSubalgebra {U : LieSubalgebra K (Wn K n)}
    (hL : affineSubalgebra K n ≤ U) :
    LieSubmodule K (W0Subalgebra K n) (Wn K n) where
  carrier := U
  add_mem' h₁ h₂ := U.add_mem h₁ h₂
  zero_mem' := U.zero_mem
  smul_mem' c _ h := U.smul_mem c h
  lie_mem {x _} hD :=
    U.lie_mem (hL (mem_affineSubalgebra_iff.mpr (Submodule.mem_sup_right
      (mem_W0Subalgebra_iff.mp x.2)))) hD

omit [CharZero K] [IsAlgClosed K] in
private theorem lieBracketSubmodule_subset_of_subalgebra {U : LieSubalgebra K (Wn K n)}
    (hL : affineSubalgebra K n ≤ U) {S T : LieSubmodule K (W0Subalgebra K n) (Wn K n)}
    (hSU : (S : Set (Wn K n)) ⊆ U) (hTU : (T : Set (Wn K n)) ⊆ U) :
    (lieBracketSubmodule K n S T : Set (Wn K n)) ⊆ U := by
  have hle : lieBracketSubmodule K n S T ≤ lieSubmoduleOfSubalgebra hL :=
    lieBracketSubmodule_le_iff.mpr fun s hs t ht => U.lie_mem (hSU hs) (hTU ht)
  exact fun _ hx => hle hx

private theorem eq_top_of_affine_le_of_homComp_le (hn : 2 ≤ n) {U : LieSubalgebra K (Wn K n)}
    (hL : affineSubalgebra K n ≤ U) {r : ℕ} (hr : 1 ≤ r)
    (hUr : (homComp K n (r : ℤ) : Set (Wn K n)) ⊆ U) :
    U = ⊤ := by
  have hW_neg1 : (homCompLieSubmodule K n (-1) : Set (Wn K n)) ⊆ U := fun D hD =>
    hL (mem_affineSubalgebra_iff.mpr (Submodule.mem_sup_left (mem_homCompLieSubmodule_iff.mp hD)))
  have hW0 : (homComp K n 0 : Set (Wn K n)) ⊆ U := fun D hD =>
    hL (mem_affineSubalgebra_iff.mpr (Submodule.mem_sup_right hD))
  have hdesc : ∀ d : ℕ, d < r → (homComp K n ((r - d : ℕ) : ℤ) : Set (Wn K n)) ⊆ U := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hUr
    | succ d ih =>
      intro hd
      have hprev : (homCompLieSubmodule K n ((r - d : ℕ) : ℤ) : Set (Wn K n)) ⊆ U :=
        fun D hD => ih (by omega) (mem_homCompLieSubmodule_iff.mp hD)
      have hstep := lieBracket_homComp_neg_one_nat (K := K) hn (r - d)
      have hidx : ((r - d : ℕ) : ℤ) - 1 = ((r - (d + 1) : ℕ) : ℤ) := by omega
      rw [hidx] at hstep
      intro D hD
      have hD' : D ∈ lieBracketSubmodule K n (homCompLieSubmodule K n (-1))
          (homCompLieSubmodule K n ((r - d : ℕ) : ℤ)) := by
        rw [hstep]
        exact mem_homCompLieSubmodule_iff.mpr hD
      exact lieBracketSubmodule_subset_of_subalgebra hL hW_neg1 hprev hD'
  have hW1 : (homCompLieSubmodule K n 1 : Set (Wn K n)) ⊆ U := by
    have h := hdesc (r - 1) (by omega)
    have hr1 : r - (r - 1) = 1 := by omega
    intro D hD
    have hD' : D ∈ homComp K n ((r - (r - 1) : ℕ) : ℤ) := by
      simpa [hr1] using mem_homCompLieSubmodule_iff.mp hD
    exact h hD'
  have hasc : ∀ m : ℕ, (homComp K n (m : ℤ) : Set (Wn K n)) ⊆ U := by
    intro m
    induction m with
    | zero => simpa using hW0
    | succ m ih =>
      cases m with
      | zero =>
        intro D hD
        exact hW1 (mem_homCompLieSubmodule_iff.mpr (by simpa using hD))
      | succ k =>
        have hstep := lieBracket_homComp_nat_nat_of_ne_zero (K := K) hn (i := 1) (j := k + 1)
          (by omega)
        have hidx : ((1 + (k + 1) : ℕ) : ℤ) = (((k + 1 + 1 : ℕ)) : ℤ) := by omega
        have h1cast : ((1 : ℕ) : ℤ) = (1 : ℤ) := rfl
        rw [hidx, h1cast] at hstep
        have hih : (homCompLieSubmodule K n ((k + 1 : ℕ) : ℤ) : Set (Wn K n)) ⊆ U :=
          fun D hD => ih (mem_homCompLieSubmodule_iff.mp hD)
        intro D hD
        have hD' : D ∈ lieBracketSubmodule K n (homCompLieSubmodule K n 1)
            (homCompLieSubmodule K n ((k + 1 : ℕ) : ℤ)) := by
          rw [hstep]
          exact mem_homCompLieSubmodule_iff.mpr hD
        exact lieBracketSubmodule_subset_of_subalgebra hL hW1 hih hD'
  rw [eq_top_iff]
  intro S _
  obtain ⟨N, hN⟩ := exists_sum_homPart S
  rw [← hN]
  refine U.toSubmodule.sum_mem fun m _ => ?_
  cases m with
  | zero => exact hW_neg1 (mem_homCompLieSubmodule_iff.mpr (by simpa using homPart_mem_homComp 0 S))
  | succ j =>
    have hidx : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
    exact hasc j (by simpa [hidx] using homPart_mem_homComp (j + 1) S)

private def subalgebraHomSlice {U : LieSubalgebra K (Wn K n)}
    (hL : affineSubalgebra K n ≤ U) (m : ℕ) :
    LieSubmodule K (W0Subalgebra K n) (Wn K n) where
  carrier := {D : Wn K n | D ∈ U ∧ D ∈ homComp K n (m : ℤ)}
  add_mem' {_ _} h₁ h₂ := ⟨U.add_mem h₁.1 h₂.1, Submodule.add_mem _ h₁.2 h₂.2⟩
  zero_mem' := ⟨U.zero_mem, Submodule.zero_mem _⟩
  smul_mem' c {_} h := ⟨U.smul_mem c h.1, Submodule.smul_mem _ c h.2⟩
  lie_mem {x D} hD := by
    have hx0 : x.1 ∈ homComp K n 0 := mem_W0Subalgebra_iff.mp x.2
    have hxU : x.1 ∈ U := hL (mem_affineSubalgebra_iff.mpr (Submodule.mem_sup_right hx0))
    exact ⟨U.lie_mem hxU hD.1, by simpa using lie_mem_homComp hx0 hD.2⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem sum_homPart_of_top {D : Wn K n} {k : ℕ}
    (hD_top : ∀ m : ℕ, k + 1 < m → homPart K n m D = 0) :
    ∑ m ∈ Finset.range (k + 2), homPart K n m D = D := by
  obtain ⟨N, hN⟩ := exists_sum_homPart D
  conv_rhs => rw [← hN]
  by_cases hle : k + 2 ≤ N
  · refine Finset.sum_subset (Finset.range_mono hle) ?_
    intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    exact hD_top m (by omega)
  · symm
    refine Finset.sum_subset (Finset.range_mono (by omega : N ≤ k + 2)) ?_
    intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    conv_lhs => rw [← hN]
    rw [homPart_sum_range]
    simp [show ¬ m < N by omega]

omit [CharZero K] [IsAlgClosed K] in
private theorem exists_pos_div_ne_zero_of_not_mem_constDiv {D : Wn K n} {k : ℕ}
    (hD_top : ∀ m : ℕ, k + 1 < m → homPart K n m D = 0)
    (hnot : D ∉ constDivSubalgebra K n) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ divergence K n (homPart K n (s + 1) D) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hnot
  rw [mem_constDivSubalgebra_iff]
  have hsum := sum_homPart_of_top hD_top
  have hdiv : divergence K n D = divergence K n (homPart K n 1 D) := by
    conv_lhs => rw [← hsum]
    rw [map_sum]
    rw [Finset.sum_eq_single 1]
    · intro b hb hb1
      rw [Finset.mem_range] at hb
      cases b with
      | zero =>
        exact divergence_eq_zero_of_mem_homComp_neg_one (by simpa using homPart_mem_homComp 0 D)
      | succ s =>
        exact hall s (by omega) (by omega)
    · intro hnot1
      exact absurd (Finset.mem_range.mpr (by omega)) hnot1
  rw [hdiv]
  have hhom : (divergence K n (homPart K n 1 D)).IsHomogeneous 0 :=
    divergence_isHomogeneous_of_mem_homComp (by simpa using homPart_mem_homComp 1 D)
  refine ⟨(divergence K n (homPart K n 1 D)).coeff 0, ?_⟩
  ext s
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [coeff_C, Ne.symm hs, ↓reduceIte]
    by_contra hne
    have hdeg := hhom hne
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    apply hs
    ext idx
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hsi
    have hi : idx ∈ s.support := Finsupp.mem_support_iff.mpr hsi
    have hle : s idx ≤ ∑ x ∈ s.support, s x :=
      Finset.single_le_sum (f := fun x => s x) (fun _ _ => Nat.zero_le _) hi
    omega

/-- **Theorem 2** (`Th2`, lines 479–481): let $L = W_n^{[-1]} \oplus W_n^{[0]}$ ($n \ge 2$).
An element $D = D_{-1} + D_0 + \dots + D_k$ ($k \ge 1$, $D_k \ne 0$) generates together with $L$
the entire Lie algebra $W_n(K)$ if and only if $\mathrm{div}\, D \ne \mathrm{const}$ and either
$k \ge 2$, or $k = 1$ and $D_1 \notin N_1$ (equivalently, $D_1$ is not a polynomial multiple of
$E_n$). -/
theorem theorem2_lieSpan_affine_eq_top_iff (hn : 2 ≤ n) {D : Wn K n} {k : ℕ}
    (hk : 1 ≤ k)
    (hD_top : ∀ m : ℕ, k + 1 < m → homPart K n m D = 0)
    (hDk : homPart K n (k + 1) D ≠ 0) :
    LieSubalgebra.lieSpan K (Wn K n) ((affineSubalgebra K n : Set (Wn K n)) ∪ {D}) = ⊤ ↔
      D ∉ constDivSubalgebra K n ∧
        (2 ≤ k ∨ (k = 1 ∧ homPart K n 2 D ∉ eulerMultWnSubmodule K n 1)) := by
  set U : LieSubalgebra K (Wn K n) :=
    LieSubalgebra.lieSpan K (Wn K n) ((affineSubalgebra K n : Set (Wn K n)) ∪ {D})
  have hL : affineSubalgebra K n ≤ U := fun x hx =>
    LieSubalgebra.subset_lieSpan (Or.inl hx)
  have hDU : D ∈ U := LieSubalgebra.subset_lieSpan (Or.inr rfl)
  constructor
  · intro hUtop
    refine ⟨?_, ?_⟩
    · intro hDWc
      have hU_le : U ≤ constDivSubalgebra K n := by
        rw [LieSubalgebra.lieSpan_le]
        rintro x (hx | rfl)
        · exact affineSubalgebra_le_constDivSubalgebra hx
        · exact hDWc
      rw [hUtop, top_le_iff] at hU_le
      exact constDivSubalgebra_ne_top (K := K) (by omega) hU_le
    · by_cases hk2 : 2 ≤ k
      · exact Or.inl hk2
      · right
        have hk1 : k = 1 := by omega
        refine ⟨hk1, fun hD1 => ?_⟩
        have hD_mem : D ∈ affineSupEulerMultOne K n := by
          rw [← sum_homPart_of_top hD_top, hk1]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have h01 : homPart K n 0 D + homPart K n 1 D ∈ affineSubalgebra K n :=
            mem_affineSubalgebra_iff.mpr (Submodule.add_mem_sup
              (by simpa using homPart_mem_homComp 0 D) (by simpa using homPart_mem_homComp 1 D))
          exact (affineSupEulerMultOne K n).add_mem
            (affineSubalgebra_le_affineSupEulerMultOne h01) (Submodule.mem_sup_right hD1)
        have hU_le : U ≤ affineSupEulerMultOne K n := by
          rw [LieSubalgebra.lieSpan_le]
          rintro x (hx | rfl)
          · exact affineSubalgebra_le_affineSupEulerMultOne hx
          · exact hD_mem
        rw [hUtop, top_le_iff] at hU_le
        exact affineSupEulerMultOne_ne_top (K := K) hn hU_le
  · rintro ⟨hD_not_Wc, hk_cond⟩
    have hE : euler K n ∈ U :=
      hL (mem_affineSubalgebra_iff.mpr (Submodule.mem_sup_right euler_mem_homComp_zero))
    have hpartU : ∀ m : ℕ, homPart K n m D ∈ U := homPart_mem_of_euler_mem hE hDU
    have hslice_le : ∀ m : ℕ, subalgebraHomSlice hL m ≤ homCompLieSubmodule K n (m : ℤ) :=
      fun _ _ h => mem_homCompLieSubmodule_iff.mpr h.2
    have hslice_sub : ∀ m : ℕ, (subalgebraHomSlice hL m : Set (Wn K n)) ⊆ U :=
      fun _ _ h => h.1
    have hDk_mem : homPart K n (k + 1) D ∈ subalgebraHomSlice hL k := by
      refine ⟨hpartU (k + 1), ?_⟩
      have h := homPart_mem_homComp (k + 1) D
      have hidx : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      rwa [hidx] at h
    have hUk_ne_bot : subalgebraHomSlice hL k ≠ ⊥ := by
      intro h0
      rw [h0, LieSubmodule.mem_bot] at hDk_mem
      exact hDk hDk_mem
    rcases hk_cond with hk2 | ⟨rfl, hD1_not_N⟩
    · -- Case k ≥ 2
      rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn k (hslice_le k) with
        h0 | hM | hN | htop
      · exact absurd h0 hUk_ne_bot
      · -- U_k = M_k: find 1 ≤ s ≤ k with div(D_s) ≠ 0
        obtain ⟨s, hs1, hsk, hdiv_s⟩ := exists_pos_div_ne_zero_of_not_mem_constDiv hD_top hD_not_Wc
        have hDs_mem : homPart K n (s + 1) D ∈ subalgebraHomSlice hL s := by
          refine ⟨hpartU (s + 1), ?_⟩
          have h := homPart_mem_homComp (s + 1) D
          have hidx : (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) := by omega
          rwa [hidx] at h
        rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn s (hslice_le s) with
          hs0 | hsM | hsN | hstop
        · exfalso
          rw [hs0, LieSubmodule.mem_bot] at hDs_mem
          exact hdiv_s (by rw [hDs_mem, map_zero])
        · exfalso
          rw [hsM, mem_divFreeWnSubmodule_iff] at hDs_mem
          exact hdiv_s hDs_mem.2
        · -- U_s = N_s: [U_k, U_s] = [M_k, N_s] = W_n^{[k + s]} ⊆ U
          have hbr := lieBracket_divFree_eulerMult_pos_pos (K := K) hn (by omega : 1 ≤ k) hs1
          have hWks : (homComp K n ((k + s : ℕ) : ℤ) : Set (Wn K n)) ⊆ U := by
            intro x hx
            have hx' : x ∈ lieBracketSubmodule K n (subalgebraHomSlice hL k)
                (subalgebraHomSlice hL s) := by
              rw [hM, hsN, hbr]
              exact mem_homCompLieSubmodule_iff.mpr hx
            exact lieBracketSubmodule_subset_of_subalgebra hL (hslice_sub k) (hslice_sub s) hx'
          exact eq_top_of_affine_le_of_homComp_le hn hL (by omega : 1 ≤ k + s) hWks
        · have hWs : (homComp K n (s : ℤ) : Set (Wn K n)) ⊆ U := by
            intro x hx
            exact hslice_sub s (hstop.symm ▸ mem_homCompLieSubmodule_iff.mpr hx)
          exact eq_top_of_affine_le_of_homComp_le hn hL hs1 hWs
      · -- U_k = N_k: [W_n^{[-1]}, N_k] = W_n^{[k - 1]} ⊆ U with k - 1 ≥ 1
        have hW_neg1 : (homCompLieSubmodule K n (-1) : Set (Wn K n)) ⊆ U := fun x hx =>
          hL (mem_affineSubalgebra_iff.mpr
            (Submodule.mem_sup_left (mem_homCompLieSubmodule_iff.mp hx)))
        have hbr := lieBracket_neg_one_eulerMult (K := K) hn k
        have hidx : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
        rw [hidx] at hbr
        have hWk1 : (homComp K n ((k - 1 : ℕ) : ℤ) : Set (Wn K n)) ⊆ U := by
          intro x hx
          have hx' : x ∈ lieBracketSubmodule K n (homCompLieSubmodule K n (-1))
              (subalgebraHomSlice hL k) := by
            rw [hN, hbr]
            exact mem_homCompLieSubmodule_iff.mpr hx
          exact lieBracketSubmodule_subset_of_subalgebra hL hW_neg1 (hslice_sub k) hx'
        exact eq_top_of_affine_le_of_homComp_le hn hL (by omega : 1 ≤ k - 1) hWk1
      · -- U_k = W_n^{[k]}
        have hWk : (homComp K n (k : ℤ) : Set (Wn K n)) ⊆ U := by
          intro x hx
          exact hslice_sub k (htop.symm ▸ mem_homCompLieSubmodule_iff.mpr hx)
        exact eq_top_of_affine_le_of_homComp_le hn hL hk hWk
    · -- Case k = 1, D_1 ∉ N_1
      obtain ⟨s, hs1, hsk, hdiv_s⟩ := exists_pos_div_ne_zero_of_not_mem_constDiv hD_top hD_not_Wc
      have hsEq : s = 1 := by omega
      subst hsEq
      rcases eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp hn 1 (hslice_le 1) with
        h0 | hM | hN | htop
      · exact absurd h0 hUk_ne_bot
      · exfalso
        rw [hM, mem_divFreeWnSubmodule_iff] at hDk_mem
        exact hdiv_s hDk_mem.2
      · exact absurd (hN ▸ hDk_mem) hD1_not_N
      · have hW1 : (homComp K n (1 : ℕ) : Set (Wn K n)) ⊆ U := by
          intro x hx
          exact hslice_sub 1 (htop.symm ▸ mem_homCompLieSubmodule_iff.mpr hx)
        exact eq_top_of_affine_le_of_homComp_le hn hL (by omega : 1 ≤ 1) hW1

/-- **Corollary 2** (lines 501–503): for $n \ge 2$, the constant-divergence subalgebra
$W_c \subseteq W_n(K)$ is a maximal Lie subalgebra of $W_n(K)$. -/
theorem corollary2_isCoatom_constDivSubalgebra (hn : 2 ≤ n) :
    IsCoatom (constDivSubalgebra K n) := by
  classical
  refine ⟨constDivSubalgebra_ne_top (K := K) (by omega), fun H hlt => ?_⟩
  have hle : constDivSubalgebra K n ≤ H := le_of_lt hlt
  have hne : constDivSubalgebra K n ≠ H := ne_of_lt hlt
  have hex : ∃ D ∈ H, D ∉ constDivSubalgebra K n := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hle h)
  obtain ⟨D, hDH, hDWc⟩ := hex
  obtain ⟨N, hN⟩ := exists_sum_homPart D
  have hex_pos : ∃ m : ℕ, 2 ≤ m ∧ homPart K n m D ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hDWc
    apply affineSubalgebra_le_constDivSubalgebra
    rw [← hN]
    refine (affineSubalgebra K n).toSubmodule.sum_mem fun m _ => ?_
    cases m with
    | zero =>
      exact mem_affineSubalgebra_iff.mpr
        (Submodule.mem_sup_left (by simpa using homPart_mem_homComp 0 D))
    | succ m =>
      cases m with
      | zero =>
        exact mem_affineSubalgebra_iff.mpr
          (Submodule.mem_sup_right (by simpa using homPart_mem_homComp 1 D))
      | succ r =>
        rw [hall (r + 2) (by omega)]
        exact (affineSubalgebra K n).zero_mem
  let S : Finset ℕ := (Finset.range N).filter (fun m => homPart K n m D ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨m, hm2, hm0⟩ := hex_pos
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm0⟩⟩
    by_contra hge
    have hzero : homPart K n m D = 0 := by
      conv_lhs => rw [← hN]
      rw [homPart_sum_range]
      simp [hge]
    exact hm0 hzero
  let mMax : ℕ := S.max' hS_ne
  have hmMax_mem : mMax ∈ S := Finset.max'_mem S hS_ne
  have hmMax_ne : homPart K n mMax D ≠ 0 := (Finset.mem_filter.mp hmMax_mem).2
  have hmMax_ge2 : 2 ≤ mMax := by
    obtain ⟨m, hm2, hm0⟩ := hex_pos
    have hmS : m ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm0⟩
      by_contra hge
      have hzero : homPart K n m D = 0 := by
        conv_lhs => rw [← hN]
        rw [homPart_sum_range]
        simp [hge]
      exact hm0 hzero
    exact le_trans hm2 (Finset.le_max' S m hmS)
  have hD_top : ∀ m : ℕ, mMax < m → homPart K n m D = 0 := by
    intro m hm
    by_contra hne0
    have hmN : m < N := by
      by_contra hge
      have hzero : homPart K n m D = 0 := by
        conv_lhs => rw [← hN]
        rw [homPart_sum_range]
        simp [hge]
      exact hne0 hzero
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hne0⟩
    have hleMax : m ≤ mMax := Finset.le_max' S m hmS
    omega
  let k : ℕ := mMax - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 1 = mMax := by omega
  have hL_le_H : affineSubalgebra K n ≤ H := affineSubalgebra_le_constDivSubalgebra.trans hle
  by_cases hcond : 2 ≤ k ∨ (k = 1 ∧ homPart K n 2 D ∉ eulerMultWnSubmodule K n 1)
  · have hspan := (theorem2_lieSpan_affine_eq_top_iff (K := K) hn hk1
        (by simpa [hkm] using hD_top) (by simpa [hkm] using hmMax_ne)).mpr ⟨hDWc, hcond⟩
    rw [eq_top_iff, ← hspan, LieSubalgebra.lieSpan_le]
    rintro x (hx | rfl)
    · exact hL_le_H hx
    · exact hDH
  · push Not at hcond
    have hkEq1 : k = 1 := by omega
    have hD1_N : homPart K n 2 D ∈ eulerMultWnSubmodule K n 1 := hcond.2 hkEq1
    let D' : Wn K n := D + divFreeMaxVec K hn 1
    have hM_Wc : divFreeMaxVec K hn 1 ∈ constDivSubalgebra K n :=
      mem_constDivSubalgebra_iff.mpr ⟨0, by rw [divergence_divFreeMaxVec hn 1, map_zero]⟩
    have hD'H : D' ∈ H := H.add_mem hDH (hle hM_Wc)
    have hD'_not_Wc : D' ∉ constDivSubalgebra K n := by
      intro hmem
      apply hDWc
      have hsub : D' - divFreeMaxVec K hn 1 ∈ constDivSubalgebra K n :=
        (constDivSubalgebra K n).sub_mem hmem hM_Wc
      simpa [D'] using hsub
    have hM_hom : divFreeMaxVec K hn 1 ∈ homComp K n (((2 : ℕ) : ℤ) - 1) := by
      simpa using divFreeMaxVec_mem_homComp (K := K) hn 1
    have hD'_top : ∀ m : ℕ, 1 + 1 < m → homPart K n m D' = 0 := by
      intro m hm
      rw [map_add, hD_top m (by omega), homPart_eq_of_mem_homComp hM_hom]
      simp [show m ≠ 2 by omega]
    have hD'_part2 : homPart K n 2 D' = homPart K n 2 D + divFreeMaxVec K hn 1 := by
      rw [map_add, homPart_eq_of_mem_homComp hM_hom]
      simp
    have hD'_not_N : homPart K n 2 D' ∉ eulerMultWnSubmodule K n 1 := by
      intro hmem
      rw [hD'_part2] at hmem
      have hM_in_N : divFreeMaxVec K hn 1 ∈ eulerMultWnSubmodule K n 1 := by
        have hsub := (eulerMultWnSubmodule K n 1).sub_mem hmem hD1_N
        simpa using hsub
      rcases mem_eulerMultWnSubmodule_iff.mp hM_in_N with ⟨f, hf, hEq⟩
      have hdiv : divergence K n (divFreeMaxVec K hn 1) = 0 := divergence_divFreeMaxVec hn 1
      rw [hEq, divergence_smul_euler hf] at hdiv
      have hmn : ((1 + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf0 : f = 0 := (smul_eq_zero.mp hdiv).resolve_left hmn
      exact divFreeMaxVec_ne_zero hn 1 (by rw [hEq, hf0, zero_smul])
    have hD'_2ne : homPart K n (1 + 1) D' ≠ 0 := fun h0 =>
      hD'_not_N (by simp [h0])
    have hspan := (theorem2_lieSpan_affine_eq_top_iff (K := K) hn (k := 1) le_rfl
        hD'_top hD'_2ne).mpr ⟨hD'_not_Wc, Or.inr ⟨rfl, hD'_not_N⟩⟩
    rw [eq_top_iff, ← hspan, LieSubalgebra.lieSpan_le]
    rintro x (hx | rfl)
    · exact hL_le_H hx
    · exact hD'H

end MainApplications

/-! ### Part D: Concrete Non-Vacuity Verification -/

section NonVacuity

/-- Concrete non-vacuity instantiation on `AlgebraicClosure ℚ` for $n = 2$ and $n = 3$:
all hypotheses of Theorems 1–2, Propositions 1–2, and Corollaries 1–2 hold jointly on genuine
infinite-dimensional derivation Lie algebras, including the exceptional $\mathfrak{sl}_2$
isomorphism $M_0 \simeq N_2$ and an explicit generator $x_1^2 \frac{\partial}{\partial x_1}$ of
$W_2(\overline{\mathbb{Q}})$ over $L$. -/
theorem nonvacuity_algebraicClosure_rat :
    (IsCompl (divFreeSubmodule (AlgebraicClosure ℚ) 2 1)
      (eulerMultSubmodule (AlgebraicClosure ℚ) 2 1)) ∧
    Module.finrank (AlgebraicClosure ℚ) (divFreeWnSubmodule (AlgebraicClosure ℚ) 2 1) = 4 ∧
    Module.finrank (AlgebraicClosure ℚ) (eulerMultWnSubmodule (AlgebraicClosure ℚ) 2 1) = 2 ∧
    Nonempty (divFreeWnSubmodule (AlgebraicClosure ℚ) 2 0 ≃ₗ⁅AlgebraicClosure ℚ,
      M0Subalgebra (AlgebraicClosure ℚ) 2⁆ eulerMultWnSubmodule (AlgebraicClosure ℚ) 2 2) ∧
    IsEmpty (divFreeWnSubmodule (AlgebraicClosure ℚ) 2 0 ≃ₗ⁅AlgebraicClosure ℚ,
      W0Subalgebra (AlgebraicClosure ℚ) 2⁆ eulerMultWnSubmodule (AlgebraicClosure ℚ) 2 2) ∧
    IsEmpty (divFreeWnSubmodule (AlgebraicClosure ℚ) 3 0 ≃ₗ⁅AlgebraicClosure ℚ,
      M0Subalgebra (AlgebraicClosure ℚ) 3⁆ eulerMultWnSubmodule (AlgebraicClosure ℚ) 3 2) ∧
    LieSubalgebra.lieSpan (AlgebraicClosure ℚ) (Wn (AlgebraicClosure ℚ) 2)
      ((affineSubalgebra (AlgebraicClosure ℚ) 2 : Set (Wn (AlgebraicClosure ℚ) 2)) ∪
        {((X (0 : Fin 2) : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) ^ 2 •
          pderiv (R := AlgebraicClosure ℚ) (0 : Fin 2))}) = ⊤ ∧
    IsCoatom (constDivSubalgebra (AlgebraicClosure ℚ) 2) ∧
    IsCoatom (constDivSubalgebra (AlgebraicClosure ℚ) 3) := by
  refine ⟨isCompl_divFree_eulerMult (by omega) 1, ?_, ?_, ?_, ?_, ?_, ?_,
    corollary2_isCoatom_constDivSubalgebra (by omega),
    corollary2_isCoatom_constDivSubalgebra (by omega)⟩
  · rw [finrank_divFree (by omega) 1]
    norm_num
  · rw [finrank_eulerMult (by omega) 1]
    norm_num
  · exact (nonempty_divFree_M0Equiv_eulerMult_iff (by omega) 0 2).mpr ⟨rfl, rfl⟩
  · exact isEmpty_divFree_W0Equiv_eulerMult (by omega) 0 2
  · rw [← not_nonempty_iff, nonempty_divFree_M0Equiv_eulerMult_iff (by omega) 0 2]
    omega
  · let D : Wn (AlgebraicClosure ℚ) 2 :=
      (X (0 : Fin 2) : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) ^ 2 •
        pderiv (R := AlgebraicClosure ℚ) (0 : Fin 2)
    have hD_hom : D ∈ homComp (AlgebraicClosure ℚ) 2 (((2 : ℕ) : ℤ) - 1) := by
      have h := smul_pderiv_mem_homComp
        (by simpa using (isHomogeneous_X (AlgebraicClosure ℚ) (0 : Fin 2)).pow 2) (0 : Fin 2)
      exact h
    have hD_top : ∀ m : ℕ, 1 + 1 < m → homPart (AlgebraicClosure ℚ) 2 m D = 0 := by
      intro m hm
      rw [homPart_eq_of_mem_homComp hD_hom]
      simp [show m ≠ 2 by omega]
    have hD_part2 : homPart (AlgebraicClosure ℚ) 2 2 D = D := by
      rw [homPart_eq_of_mem_homComp hD_hom]
      simp
    have hD_ne : homPart (AlgebraicClosure ℚ) 2 (1 + 1) D ≠ 0 := by
      rw [hD_part2]
      intro h0
      have hX := congrArg (fun E : Wn (AlgebraicClosure ℚ) 2 => E (X (0 : Fin 2))) h0
      simp only [D, smul_apply, smul_eq_mul, pderiv_X_self, mul_one, zero_apply] at hX
      exact pow_ne_zero 2 (X_ne_zero (0 : Fin 2)) hX
    have hD_not_Wc : D ∉ constDivSubalgebra (AlgebraicClosure ℚ) 2 := by
      intro hmem
      rcases mem_constDivSubalgebra_iff.mp hmem with ⟨c, hc⟩
      have hdiv : divergence (AlgebraicClosure ℚ) 2 D =
          (2 : AlgebraicClosure ℚ) • X (0 : Fin 2) := by
        rw [divergence_smul, divergence_pderiv, mul_zero, zero_add, pderiv_pow, pderiv_X_self,
          mul_one]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← C_mul', map_ofNat]
      rw [hdiv] at hc
      have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) =>
        p.coeff (Finsupp.single (0 : Fin 2) 1)) hc
      simp only [coeff_smul, coeff_X, ↓reduceIte, smul_eq_mul, mul_one, coeff_C] at hcoeff
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hne, ↓reduceIte] at hcoeff
      exact two_ne_zero hcoeff
    have hD_not_N1 : homPart (AlgebraicClosure ℚ) 2 2 D ∉
        eulerMultWnSubmodule (AlgebraicClosure ℚ) 2 1 := by
      rw [hD_part2]
      intro hmem
      rcases mem_eulerMultWnSubmodule_iff.mp hmem with ⟨f, _, hEq⟩
      have hX1 := congrArg (fun E : Wn (AlgebraicClosure ℚ) 2 => E (X (1 : Fin 2))) hEq
      have hX0 := congrArg (fun E : Wn (AlgebraicClosure ℚ) 2 => E (X (0 : Fin 2))) hEq
      simp only [D, smul_apply, smul_eq_mul, pderiv_X_self, mul_one,
        pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, euler_X] at hX0 hX1
      have hf0 : f = 0 := (mul_eq_zero.mp hX1.symm).resolve_right (X_ne_zero (1 : Fin 2))
      rw [hf0, zero_mul] at hX0
      exact pow_ne_zero 2 (X_ne_zero (0 : Fin 2)) hX0
    exact (theorem2_lieSpan_affine_eq_top_iff (by omega) (k := 1) le_rfl hD_top hD_ne).mpr
      ⟨hD_not_Wc, Or.inr ⟨rfl, hD_not_N1⟩⟩

end NonVacuity

end

end Papers.arxiv_2505_21709
