module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2508_14169.Approximation

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Characteristic-4 Obstruction, Characteristic-2 Isomorphism, and Main Theorem

This module proves the characteristic-$4$ non-isomorphism criterion, constructs the explicit
involutive characteristic-$2$ group-algebra isomorphism between `GroupG n m ℓ` and `GroupH n m ℓ`,
establishes both parts of the main theorem, and records concrete corollaries over $\mathbb{Z}/4$,
$\mathbb{Z}/2^k$ ($k \ge 2$), $\mathbb{Z}$, and $\mathbb{Z}/2$, including an explicit benchmark at
$(n, m, \ell) = (4, 3, 2)$, all proved under standard Lean axioms.

## Main declarations

* `prop_char4_isEmpty_algEquiv`, `prop_char4_not_algEquiv`: non-existence of an $S$-algebra
  isomorphism $S[G] \simeq_{\mathrm{alg}} S[H]$ under `[CharP S 4]`, maximal $\mathfrak{n}$,
  $2 \in \mathfrak{n}$, and $2 \notin \mathfrak{n}^2$.
* `zmodTwoAlgEquiv`, `charTwoAlgEquiv`, `main_theorem_char2_algEquiv`: explicit involutive
  isomorphism $R[G] \simeq_{\mathrm{alg}} R[H]$ for any commutative ring $R$ of characteristic $2$
  and parameters $2 \le \ell < m < n$.
* `main_theorem_char4_isEmpty_algEquiv`, `main_theorem_char4_not_algEquiv`, `main_theorem_A`:
  both directions of the main theorem over any commutative ring $R$ with ideal $\mathfrak{r}$.
* `not_algEquiv_zmod_four`, `not_algEquiv_zmod_two_pow`, `not_algEquiv_int`,
  `nonempty_algEquiv_zmod_two`, `benchmark_four_three_two`: concrete arithmetic corollaries and
  joint satisfiability witness at $(4, 3, 2)$.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * `\label{prop:char4}` (lines 785–787, 978–1034): `prop_char4_isEmpty_algEquiv`,
    `prop_char4_not_algEquiv`.
  * `\label{main:A}` (lines 185–207, 1036–1045): `main_theorem_char4_not_algEquiv`,
    `main_theorem_char2_algEquiv`, `main_theorem_A`.
  * Abstract and introduction corollaries (lines 133, 150, 162–182): `not_algEquiv_zmod_four`,
    `not_algEquiv_zmod_two_pow`, `not_algEquiv_int`, `nonempty_algEquiv_zmod_two`,
    `benchmark_four_three_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14169

/-! ### 1. Characteristic-4 Non-Isomorphism Criterion -/

section PropCharFour

private lemma ideal_pow_antitone_main {A : Type*} [Semiring A] (I : Ideal A) :
    Antitone fun k : ℕ ↦ I ^ k :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ m => rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.smul_le_right

private lemma algY_pow_two_pow_succ_eq_zero (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algY S n m ℓ ^ (2 ^ (m + 1)) = 0 := by
  have hY := single_sub_one_pow_two_pow_of_four_eq_zero (CharP.cast_eq_zero S 4) (genY n m ℓ)
    (n := m + 1) (by omega)
  have hym1 : genY n m ℓ ^ (2 ^ (m + 1)) = 1 := by
    rw [pow_succ, pow_mul, genY_pow, one_pow]
  rw [algY_def, hY, Nat.add_sub_cancel, genY_pow, hym1, ← MonoidAlgebra.one_def, sub_self,
    mul_zero, add_zero]

private lemma mem_maximal_of_smul_mem_succ {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S)
    [𝔫.IsMaximal] {k : ℕ} {x : MonoidAlgebra S G} (hxk : x ∈ relAugIdeal G 𝔫 ^ k)
    (hx_not : x ∉ relAugIdeal G 𝔫 ^ (k + 1)) {r : S} (hrx : r • x ∈ relAugIdeal G 𝔫 ^ (k + 1)) :
    r ∈ 𝔫 := by
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  by_contra hr_not
  have hne : Ideal.Quotient.mk 𝔫 r ≠ 0 := fun h0 ↦ hr_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk 𝔫 r)⁻¹
  have h1_sub : 1 - u * r ∈ 𝔫 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hu, inv_mul_cancel₀ hne,
      sub_self]
  have hx_eq : x = u • (r • x) + (1 - u * r) • x := by
    rw [smul_smul, sub_smul, one_smul, add_sub_cancel]
  have hmem : x ∈ relAugIdeal G 𝔫 ^ (k + 1) := by
    rw [hx_eq]
    exact add_mem (smul_mem_relAugIdeal_pow u hrx) (smul_mem_relAugIdeal_pow_succ h1_sub hxk)
  exact hx_not hmem

private lemma lie_center_left {S A : Type*} [CommRing S] [Ring A] [Algebra S A] {z x : A}
    (hz : z ∈ Subalgebra.center S A) : ⁅z, x⁆ = 0 := by
  rw [Ring.lie_def, (Subalgebra.mem_center_iff.mp hz x).symm, sub_self]

private lemma lie_add_left {A : Type*} [Ring A] (x y z : A) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Ring.lie_def]; noncomm_ring

private lemma lie_sub_left {A : Type*} [Ring A] (x y z : A) :
    ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Ring.lie_def]; noncomm_ring

private lemma lie_smul_left {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (r : S) (x y : A) :
    ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_self_eq_zero {A : Type*} [Ring A] (x : A) : ⁅x, x⁆ = 0 := by
  rw [Ring.lie_def, sub_self]

private lemma lie_skew_ring {A : Type*} [Ring A] (x y : A) : ⁅x, y⁆ = -⁅y, x⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

private lemma comm_eq_implies_quad_mem {S : Type*} [CommRing S] [CharP S 4] (𝔫 : Ideal S)
    [𝔫.IsMaximal] (h2_mem : (2 : S) ∈ 𝔫) (h2_not_sq : (2 : S) ∉ 𝔫 ^ 2) {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) {W : MonoidAlgebra S (GroupH n m ℓ)}
    (hW_center : W ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ))) {s t : S}
    (hW_approx : W - (s ^ 2 • algA S n m ℓ ^ 2 + t ^ 2 • algB S n m ℓ ^ 2 + (s * t) • algC S n m ℓ +
      (2 * s) • algA S n m ℓ + (2 * t) • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3) :
    t + t ^ 2 + s * t ∈ 𝔫 ∧ s + s ^ 2 + s * t ∈ 𝔫 := by
  let A := algA S n m ℓ; let B := algB S n m ℓ; let C := algC S n m ℓ
  let zA := A ^ 2 - 2 * A; let zB := B ^ 2 - 2 * B
  have hzA : zA ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) :=
    algA_sq_sub_two_mul_mem_center S n m ℓ
  have hzB : zB ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) :=
    algB_sq_sub_two_mul_mem_center S n m ℓ
  let z := s ^ 2 • zA + t ^ 2 • zB
  have hz : z ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) :=
    Subalgebra.add_mem _ (Subalgebra.smul_mem _ hzA _) (Subalgebra.smul_mem _ hzB _)
  let e := W - (s ^ 2 • A ^ 2 + t ^ 2 • B ^ 2 + (s * t) • C + (2 * s) • A + (2 * t) • B)
  have he3 : e ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 := hW_approx
  have h2smul : ∀ (r : S) (P : MonoidAlgebra S (GroupH n m ℓ)),
      r • (2 * P) = (2 * r) • P := fun r P ↦ by
    rw [show (2 : MonoidAlgebra S (GroupH n m ℓ)) * P = (2 : S) • P by
      rw [Algebra.smul_def, map_ofNat], smul_smul, mul_comm]
  have hW_decomp : W = z + (2 * (s + s ^ 2)) • A + (2 * (t + t ^ 2)) • B + (s * t) • C + e := by
    have hA2 : A ^ 2 = zA + 2 * A := (sub_add_cancel (A ^ 2) (2 * A)).symm
    have hB2 : B ^ 2 = zB + 2 * B := (sub_add_cancel (B ^ 2) (2 * B)).symm
    have heq : W = (s ^ 2 • A ^ 2 + t ^ 2 • B ^ 2 + (s * t) • C + (2 * s) • A + (2 * t) • B) +
        e := by dsimp only [e]; abel
    rw [heq, hA2, hB2, smul_add, smul_add, h2smul, h2smul]
    simp only [z, mul_add, add_smul]
    abel
  have hA1 := mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)
  have hB1 := mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)
  have h2C3 : 2 * C ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 :=
    two_mul_mem_relAugIdeal_pow_succ h2_mem (algC_mem_relAugIdeal_sq 𝔫 n m ℓ)
  have h2C_not4 : 2 * C ∉ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
    two_mul_algC_notMem_relAugIdeal_pow_four h2_mem h2_not_sq hℓ (by omega) (by omega)
  have hBA := lie_algB_algA_sub_algC_mem_pow_three (S := S) 𝔫 n m ℓ
  have hCA := lie_algC_algA_sub_two_mul_algC_mem_pow_four (S := S) 𝔫 h2_mem n m ℓ
  have hCB := lie_algC_algB_sub_two_mul_algC_mem_pow_four (S := S) 𝔫 h2_mem n m ℓ
  have h2C_smul : ∀ r : S, (2 * r) • C = r • (2 * C) := fun r ↦ (h2smul r C).symm
  have hcommA : (t + t ^ 2 + s * t) • (2 * C) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
    have h0 : ⁅W, A⁆ = 0 := lie_center_left hW_center
    rw [hW_decomp, lie_add_left, lie_add_left, lie_add_left, lie_add_left, lie_center_left hz,
      lie_smul_left, lie_self_eq_zero, smul_zero, zero_add, zero_add, lie_smul_left,
      lie_smul_left] at h0
    have hid : (t + t ^ 2 + s * t) • (2 * C) =
        -(((2 * (t + t ^ 2)) • (⁅B, A⁆ - C) + (s * t) • (⁅C, A⁆ - 2 * C)) + ⁅e, A⁆) := by
      have hsum : (2 * (t + t ^ 2)) • (⁅B, A⁆ - C) + (s * t) • (⁅C, A⁆ - 2 * C) + ⁅e, A⁆ =
          ((2 * (t + t ^ 2)) • ⁅B, A⁆ + (s * t) • ⁅C, A⁆ + ⁅e, A⁆) -
            (t + t ^ 2 + s * t) • (2 * C) := by
        rw [smul_sub, smul_sub, h2C_smul (t + t ^ 2), add_smul (t + t ^ 2) (s * t)]
        abel
      rw [hsum, h0, zero_sub, neg_neg]
    rw [hid]
    refine neg_mem (add_mem (add_mem ?_ ?_) (lie_mem_relAugIdeal_pow_add he3 hA1))
    · rw [← h2smul]
      exact smul_mem_relAugIdeal_pow _ (two_mul_mem_relAugIdeal_pow_succ h2_mem hBA)
    · exact smul_mem_relAugIdeal_pow _ hCA
  have hcommB : (s + s ^ 2 + s * t) • (2 * C) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
    have h0 : ⁅W, B⁆ = 0 := lie_center_left hW_center
    rw [hW_decomp, lie_add_left, lie_add_left, lie_add_left, lie_add_left, lie_center_left hz,
      lie_smul_left, lie_smul_left, lie_self_eq_zero, smul_zero, zero_add, add_zero,
      lie_smul_left] at h0
    have hAB_neg : (2 * (s + s ^ 2)) • ⁅A, B⁆ = (2 * (s + s ^ 2)) • ⁅B, A⁆ := by
      rw [lie_skew_ring A B, ← h2smul, ← h2smul, mul_neg,
        (two_mul_eq_neg_two_mul_algebra_of_four_eq_zero (CharP.cast_eq_zero S 4) ⁅B, A⁆).symm]
    rw [hAB_neg] at h0
    have hid : (s + s ^ 2 + s * t) • (2 * C) =
        -(((2 * (s + s ^ 2)) • (⁅B, A⁆ - C) + (s * t) • (⁅C, B⁆ - 2 * C)) + ⁅e, B⁆) := by
      have hsum : (2 * (s + s ^ 2)) • (⁅B, A⁆ - C) + (s * t) • (⁅C, B⁆ - 2 * C) + ⁅e, B⁆ =
          ((2 * (s + s ^ 2)) • ⁅B, A⁆ + (s * t) • ⁅C, B⁆ + ⁅e, B⁆) -
            (s + s ^ 2 + s * t) • (2 * C) := by
        rw [smul_sub, smul_sub, h2C_smul (s + s ^ 2), add_smul (s + s ^ 2) (s * t)]
        abel
      rw [hsum, h0, zero_sub, neg_neg]
    rw [hid]
    refine neg_mem (add_mem (add_mem ?_ ?_) (lie_mem_relAugIdeal_pow_add he3 hB1))
    · rw [← h2smul]
      exact smul_mem_relAugIdeal_pow _ (two_mul_mem_relAugIdeal_pow_succ h2_mem hBA)
    · exact smul_mem_relAugIdeal_pow _ hCB
  exact ⟨mem_maximal_of_smul_mem_succ 𝔫 h2C3 h2C_not4 hcommA,
    mem_maximal_of_smul_mem_succ 𝔫 h2C3 h2C_not4 hcommB⟩

/-- Characteristic-$4$ non-isomorphism criterion: if $2 \le \ell < m < n$ and $S$ is a commutative
ring of characteristic $4$ with a maximal ideal $\mathfrak{n}$ satisfying $2 \in \mathfrak{n}$ and
$2 \notin \mathfrak{n}^2$, then there is no $S$-algebra isomorphism
$S[G(n, m, \ell)] \simeq_{\mathrm{alg}} S[H(n, m, \ell)]$. -/
theorem prop_char4_isEmpty_algEquiv {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n)
    {S : Type*} [CommRing S] [CharP S 4] (𝔫 : Ideal S) [𝔫.IsMaximal] (h2_mem : (2 : S) ∈ 𝔫)
    (h2_not_sq : (2 : S) ∉ 𝔫 ^ 2) :
    IsEmpty (MonoidAlgebra S (GroupG n m ℓ) ≃ₐ[S] MonoidAlgebra S (GroupH n m ℓ)) := by
  refine ⟨fun φ ↦ ?_⟩
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have hchar2 : CharP (S ⧸ 𝔫) 2 := charP_quotient_two_of_isMaximal_of_two_mem 𝔫 h2_mem
  obtain ⟨ψ, haug⟩ := exists_augmentation_preserving_algEquiv φ
  have hψY_aug : ψ (algY S n m ℓ) ∈ augIdeal S (GroupH n m ℓ) :=
    (mem_augIdeal_iff_of_augmentation_eq haug (algY S n m ℓ)).mpr (algY_mem_augIdeal S n m ℓ)
  have hψY_rel : ψ (algY S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 :=
    augIdeal_le_relAugIdeal _ 𝔫 hψY_aug
  have hψY_not_sq : ψ (algY S n m ℓ) ∉ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 := by
    intro hmem
    have hY2 := (mem_relAugIdeal_pow_iff_of_augmentation_eq haug 𝔫 2 (algY S n m ℓ)).mp hmem
    exact algY_notMem_relAugIdeal_sq 𝔫 h2_mem (by omega) (by omega) hY2
  obtain ⟨⟨α, β⟩, hcoords, _⟩ :=
    existsUnique_quotient_coords_of_mem_augIdeal 𝔫 h2_mem (by omega) (by omega) hψY_aug
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective β
  have hψY_sub : ψ (algY S n m ℓ) - (s • algA S n m ℓ + t • algB S n m ℓ) ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 := by
    rw [sub_mem_relAugIdeal_sq_iff_quotient_coords 𝔫 hψY_rel s t, hs, ht]; exact hcoords
  have hst_mem : (s + t) ^ (2 ^ (m + 1)) ∈ 𝔫 := by
    have hpow := pow_two_pow_succ_sub_mem_of_sub_mem_sq 𝔫 h2_mem hℓm hψY_sub
    have hψY_pow : ψ (algY S n m ℓ) ^ (2 ^ (m + 1)) = 0 := by
      rw [← map_pow, algY_pow_two_pow_succ_eq_zero, map_zero]
    rw [hψY_pow, zero_sub, neg_mem_iff, Nat.add_comm 1] at hpow
    have hA_not : algA S n m ℓ ^ (2 ^ (m + 1)) ∉
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ (2 ^ (m + 1) + 1) := by
      rw [Nat.add_comm _ 1]
      exact algA_pow_two_pow_succ_notMem_relAugIdeal_pow h2_mem h2_not_sq (by omega) hmn
    exact mem_maximal_of_smul_mem_succ 𝔫
      (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) (2 ^ (m + 1))) hA_not hpow
  have hαβ_add : α + β = 0 := by
    have hpow0 : (α + β) ^ (2 ^ (m + 1)) = 0 := by
      rw [← hs, ← ht, ← map_add, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hst_mem
    exact eq_zero_of_pow_eq_zero hpow0
  let W := ψ (algY S n m ℓ) ^ 2 + 2 * ψ (algY S n m ℓ)
  have hW_center : W ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) := by
    rw [Subalgebra.mem_center_iff]
    intro u
    obtain ⟨v, rfl⟩ := ψ.surjective u
    have hY_cent :=
      Subalgebra.mem_center_iff.mp (algY_sq_add_two_mul_mem_center S n m ℓ) v
    have hW_eq : W = ψ (algY S n m ℓ ^ 2 + 2 * algY S n m ℓ) := by
      dsimp only [W]; rw [map_add, map_pow, map_mul, map_ofNat]
    rw [hW_eq, ← map_mul, ← map_mul, hY_cent]
  have hW_approx : W - (s ^ 2 • algA S n m ℓ ^ 2 + t ^ 2 • algB S n m ℓ ^ 2 +
      (s * t) • algC S n m ℓ + (2 * s) • algA S n m ℓ + (2 * t) • algB S n m ℓ) ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 := by
    have hsq := sq_sub_mem_pow_three_of_sub_mem_sq 𝔫 h2_mem hψY_sub
    have h2lin : 2 * (ψ (algY S n m ℓ) - (s • algA S n m ℓ + t • algB S n m ℓ)) ∈
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 :=
      two_mul_mem_relAugIdeal_pow_succ h2_mem hψY_sub
    have hid : W - (s ^ 2 • algA S n m ℓ ^ 2 + t ^ 2 • algB S n m ℓ ^ 2 +
        (s * t) • algC S n m ℓ + (2 * s) • algA S n m ℓ + (2 * t) • algB S n m ℓ) =
        (ψ (algY S n m ℓ) ^ 2 -
          (s ^ 2 • algA S n m ℓ ^ 2 + t ^ 2 • algB S n m ℓ ^ 2 + (s * t) • algC S n m ℓ)) +
          2 * (ψ (algY S n m ℓ) - (s • algA S n m ℓ + t • algB S n m ℓ)) := by
      have h2sm : ∀ (r : S) (P : MonoidAlgebra S (GroupH n m ℓ)),
          2 * (r • P) = (2 * r) • P := fun r P ↦ by
        rw [two_mul, two_mul, add_smul]
      dsimp only [W]
      rw [mul_sub, mul_add, h2sm, h2sm]; abel
    rw [hid]; exact add_mem hsq h2lin
  obtain ⟨_, hs_quad⟩ :=
    comm_eq_implies_quad_mem 𝔫 h2_mem h2_not_sq hℓ hℓm hmn hW_center hW_approx
  have hα_quad : α + α ^ 2 + α * β = 0 := by
    have h0 : Ideal.Quotient.mk 𝔫 (s + s ^ 2 + s * t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hs_quad
    simpa [hs, ht] using h0
  have h2F : (2 : S ⧸ 𝔫) = 0 := CharP.cast_eq_zero (S ⧸ 𝔫) 2
  have hβα : β = α := by
    have h1 : β = -α := eq_neg_of_add_eq_zero_right hαβ_add
    have hneg : -α = α := by
      have h2a : α + α = 0 := by rw [← two_mul, h2F, zero_mul]
      exact (eq_neg_of_add_eq_zero_right h2a).symm
    exact h1.trans hneg
  have hα0 : α = 0 := by
    rw [hβα, ← sq, add_assoc, ← two_mul, h2F, zero_mul, add_zero] at hα_quad
    exact hα_quad
  have hβ0 : β = 0 := hβα.trans hα0
  have hs_mem : s ∈ 𝔫 := Ideal.Quotient.eq_zero_iff_mem.mp (hs.trans hα0)
  have ht_mem : t ∈ 𝔫 := Ideal.Quotient.eq_zero_iff_mem.mp (ht.trans hβ0)
  have hlin2 : s • algA S n m ℓ + t • algB S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 :=
    add_mem
      (smul_mem_relAugIdeal_pow_succ hs_mem
        (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)))
      (smul_mem_relAugIdeal_pow_succ ht_mem
        (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)))
  have hψY2 : ψ (algY S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 := by
    simpa only [sub_add_cancel] using add_mem hψY_sub hlin2
  exact hψY_not_sq hψY2

/-- Negated `Nonempty` form of the characteristic-$4$ non-isomorphism criterion. -/
theorem prop_char4_not_algEquiv {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n)
    {S : Type*} [CommRing S] [CharP S 4] (𝔫 : Ideal S) [𝔫.IsMaximal] (h2_mem : (2 : S) ∈ 𝔫)
    (h2_not_sq : (2 : S) ∉ 𝔫 ^ 2) :
    ¬ Nonempty (MonoidAlgebra S (GroupG n m ℓ) ≃ₐ[S] MonoidAlgebra S (GroupH n m ℓ)) :=
  not_nonempty_iff.mpr (prop_char4_isEmpty_algEquiv hℓ hℓm hmn 𝔫 h2_mem h2_not_sq)

end PropCharFour

/-! ### 2. Explicit Involutive Characteristic-2 Group-Algebra Isomorphism -/

section CharTwoIsomorphism

private lemma closure_pair_groupG_eq_top (n m ℓ : ℕ) :
    Subgroup.closure ({genX n m ℓ, genY n m ℓ} : Set (GroupG n m ℓ)) = ⊤ := by
  rw [eq_top_iff, ← closure_groupG_eq_top n m ℓ, Subgroup.closure_le]
  rintro g (rfl | rfl | rfl)
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)
  · rw [← paperComm_genY_genX n m ℓ, paperComm_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr rfl)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl))))
      (Subgroup.subset_closure (Or.inr rfl)))
      (Subgroup.subset_closure (Or.inl rfl))

private lemma closure_pair_groupH_eq_top (n m ℓ : ℕ) :
    Subgroup.closure ({genA n m ℓ, genB n m ℓ} : Set (GroupH n m ℓ)) = ⊤ := by
  rw [eq_top_iff, ← closure_groupH_eq_top n m ℓ, Subgroup.closure_le]
  rintro g (rfl | rfl | rfl)
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)
  · rw [← paperComm_genB_genA n m ℓ, paperComm_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr rfl)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl))))
      (Subgroup.subset_closure (Or.inr rfl)))
      (Subgroup.subset_closure (Or.inl rfl))

private lemma charTwo_add_self {A : Type*} [Ring A] (h2 : (2 : A) = 0) (x : A) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

private lemma charTwo_neg_eq {A : Type*} [Ring A] (h2 : (2 : A) = 0) (x : A) : -x = x :=
  (eq_neg_of_add_eq_zero_right (charTwo_add_self h2 x)).symm

private lemma charTwo_sub_eq_add {A : Type*} [Ring A] (h2 : (2 : A) = 0) (x y : A) :
    x - y = x + y := by
  rw [sub_eq_add_neg, charTwo_neg_eq h2]

private lemma charTwo_add_pow_two_pow {A : Type*} [Ring A] (h2 : (2 : A) = 0) {x y : A}
    (hcomm : Commute x y) : ∀ k : ℕ, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, charTwo_add_pow_two_pow h2 hcomm k]
    have hcomm_k : Commute (x ^ (2 ^ k)) (y ^ (2 ^ k)) := (hcomm.pow_left _).pow_right _
    calc (x ^ (2 ^ k) + y ^ (2 ^ k)) ^ 2
        = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 +
            (x ^ (2 ^ k) * y ^ (2 ^ k) + y ^ (2 ^ k) * x ^ (2 ^ k)) := by noncomm_ring
      _ = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 +
            (x ^ (2 ^ k) * y ^ (2 ^ k) + x ^ (2 ^ k) * y ^ (2 ^ k)) := by rw [hcomm_k.eq]
      _ = (x ^ (2 ^ k)) ^ 2 + (y ^ (2 ^ k)) ^ 2 := by rw [charTwo_add_self h2, add_zero]

private lemma group_comm_rel_of_sq_mem_center {U : Type*} [Group U] {u v : U}
    (hu : u ^ 2 ∈ Subgroup.center U) (hv : v ^ 2 ∈ Subgroup.center U) :
    paperComm (paperComm u v) u = (paperComm u v ^ 2)⁻¹ ∧
      paperComm (paperComm u v) v = (paperComm u v ^ 2)⁻¹ := by
  let w := paperComm u v
  have hwu : u⁻¹ * w * u = w⁻¹ := by
    have hu2 : ∀ t : U, t * (u ^ 2)⁻¹ = (u ^ 2)⁻¹ * t := fun t ↦
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hu) t
    have h1 : (u ^ 2)⁻¹ * (v⁻¹ * u) = v⁻¹ * u * (u ^ 2)⁻¹ := (hu2 (v⁻¹ * u)).symm
    have hinv : w⁻¹ = v⁻¹ * u⁻¹ * v * u := by dsimp only [w]; rw [paperComm_def]; group
    calc u⁻¹ * w * u = (u ^ 2)⁻¹ * (v⁻¹ * u) * v * u := by dsimp only [w]; rw [paperComm_def]; group
      _ = v⁻¹ * u * (u ^ 2)⁻¹ * v * u := by rw [h1]
      _ = v⁻¹ * u⁻¹ * v * u := by group
      _ = w⁻¹ := hinv.symm
  have hwv : v⁻¹ * w * v = w⁻¹ := by
    have hv2 : ∀ t : U, t * v ^ 2 = v ^ 2 * t := Subgroup.mem_center_iff.mp hv
    have hprod : w * (v⁻¹ * w * v) = 1 := by
      calc w * (v⁻¹ * w * v)
          = u⁻¹ * v⁻¹ * u * v * (v⁻¹ * (u⁻¹ * v⁻¹ * u * v) * v) := by
              dsimp only [w]; rw [paperComm_def]
        _ = u⁻¹ * (v⁻¹ * (u * (v * v⁻¹) * u⁻¹ * v⁻¹) * u * (v * v)) := by group
        _ = u⁻¹ * (v⁻¹ * (u * u⁻¹) * v⁻¹) * u * v ^ 2 := by rw [mul_inv_cancel, sq]; group
        _ = u⁻¹ * (v ^ 2)⁻¹ * (u * v ^ 2) := by
              rw [mul_inv_cancel]; rw [sq, mul_inv_rev]; group
        _ = u⁻¹ * (v ^ 2)⁻¹ * (v ^ 2 * u) := by rw [hv2 u]
        _ = 1 := by group
    exact eq_inv_of_mul_eq_one_right hprod
  constructor
  · change paperComm w u = (w ^ 2)⁻¹
    calc paperComm w u = w⁻¹ * (u⁻¹ * w * u) := by rw [paperComm_def]; group
      _ = w⁻¹ * w⁻¹ := by rw [hwu]
      _ = (w ^ 2)⁻¹ := by group
  · change paperComm w v = (w ^ 2)⁻¹
    calc paperComm w v = w⁻¹ * (v⁻¹ * w * v) := by rw [paperComm_def]; group
      _ = w⁻¹ * w⁻¹ := by rw [hwv]
      _ = (w ^ 2)⁻¹ := by group

private lemma commute_single_of_closure_pair {G : Type*} [Group G] {u v : G}
    (hcl : Subgroup.closure ({u, v} : Set G) = ⊤) {x : MonoidAlgebra (ZMod 2) G}
    (hxu : Commute x (MonoidAlgebra.single u 1)) (hxv : Commute x (MonoidAlgebra.single v 1)) :
    x ∈ Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) G) := by
  have hsingle : ∀ g : G, Commute x (MonoidAlgebra.single g (1 : ZMod 2)) := by
    let S : Subgroup G :=
      { carrier := {g : G | Commute x (MonoidAlgebra.single g (1 : ZMod 2))}
        one_mem' := by
          change Commute x (MonoidAlgebra.single (1 : G) 1)
          rw [← MonoidAlgebra.one_def]; exact Commute.one_right x
        mul_mem' := fun {a b} ha hb ↦ by
          change Commute x (MonoidAlgebra.single (a * b) 1)
          rw [show MonoidAlgebra.single (a * b) (1 : ZMod 2) =
              MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1 by
            rw [MonoidAlgebra.single_mul_single, one_mul]]
          exact ha.mul_right hb
        inv_mem' := fun {a} ha ↦ by
          change Commute x (MonoidAlgebra.single a⁻¹ 1)
          have hmul : MonoidAlgebra.single a (1 : ZMod 2) * MonoidAlgebra.single a⁻¹ 1 = 1 := by
            rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, MonoidAlgebra.one_def]
          have hmul' : MonoidAlgebra.single a⁻¹ (1 : ZMod 2) * MonoidAlgebra.single a 1 = 1 := by
            rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, MonoidAlgebra.one_def]
          change x * MonoidAlgebra.single a⁻¹ 1 = MonoidAlgebra.single a⁻¹ 1 * x
          calc x * MonoidAlgebra.single a⁻¹ 1
              = 1 * (x * MonoidAlgebra.single a⁻¹ 1) := (one_mul _).symm
            _ = (MonoidAlgebra.single a⁻¹ 1 * MonoidAlgebra.single a 1) *
                  (x * MonoidAlgebra.single a⁻¹ 1) := by rw [hmul']
            _ = MonoidAlgebra.single a⁻¹ 1 *
                  ((MonoidAlgebra.single a 1 * x) * MonoidAlgebra.single a⁻¹ 1) := by
                simp only [mul_assoc]
            _ = MonoidAlgebra.single a⁻¹ 1 *
                  ((x * MonoidAlgebra.single a 1) * MonoidAlgebra.single a⁻¹ 1) := by rw [ha.eq]
            _ = MonoidAlgebra.single a⁻¹ 1 *
                  (x * (MonoidAlgebra.single a 1 * MonoidAlgebra.single a⁻¹ 1)) := by
                simp only [mul_assoc]
            _ = MonoidAlgebra.single a⁻¹ 1 * x := by rw [hmul, mul_one] }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← hcl, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hxu
      · exact hxv
    intro g; exact eq_top_iff.mp htop (Subgroup.mem_top g)
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_mul, mul_add, hp, hq]
  | single g r =>
    have hr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ZMod 2) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hr, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hsingle g).eq]

private lemma single_sum_sq_mem_center {G : Type*} [Group G] {u v : G}
    (hcl : Subgroup.closure ({u, v} : Set G) = ⊤) (hu2 : u ^ 2 ∈ Subgroup.center G)
    (hv2 : v ^ 2 ∈ Subgroup.center G) :
    (1 + MonoidAlgebra.single u (1 : ZMod 2) + MonoidAlgebra.single v 1) ^ 2 ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) G) := by
  let A := MonoidAlgebra (ZMod 2) G
  have h2 : (2 : A) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) A) h2z
  let su : A := MonoidAlgebra.single u 1
  let sv : A := MonoidAlgebra.single v 1
  have hsq : (1 + su + sv) ^ 2 = 1 + su ^ 2 + sv ^ 2 + (su * sv + sv * su) := by
    calc (1 + su + sv) ^ 2
        = 1 + su ^ 2 + sv ^ 2 + (su * sv + sv * su) + (su + su) + (sv + sv) := by noncomm_ring
      _ = 1 + su ^ 2 + sv ^ 2 + (su * sv + sv * su) := by
          rw [charTwo_add_self h2, charTwo_add_self h2, add_zero, add_zero]
  have hsu2_cent : su ^ 2 ∈ Subalgebra.center (ZMod 2) A := by
    have hsub := single_sub_one_mem_center_of_mem_center (S := ZMod 2) hu2
    have heq : su ^ 2 = (MonoidAlgebra.single (u ^ 2) (1 : ZMod 2) - 1) + 1 := by
      dsimp only [su]; rw [MonoidAlgebra.single_pow, one_pow, sub_add_cancel]
    rw [heq]; exact Subalgebra.add_mem _ hsub (Subalgebra.one_mem _)
  have hsv2_cent : sv ^ 2 ∈ Subalgebra.center (ZMod 2) A := by
    have hsub := single_sub_one_mem_center_of_mem_center (S := ZMod 2) hv2
    have heq : sv ^ 2 = (MonoidAlgebra.single (v ^ 2) (1 : ZMod 2) - 1) + 1 := by
      dsimp only [sv]; rw [MonoidAlgebra.single_pow, one_pow, sub_add_cancel]
    rw [heq]; exact Subalgebra.add_mem _ hsub (Subalgebra.one_mem _)
  have hcross_cent : su * sv + sv * su ∈ Subalgebra.center (ZMod 2) A := by
    refine commute_single_of_closure_pair hcl ?_ ?_
    · change (su * sv + sv * su) * su = su * (su * sv + sv * su)
      have hcu : su ^ 2 * sv = sv * su ^ 2 := (Subalgebra.mem_center_iff.mp hsu2_cent sv).symm
      calc (su * sv + sv * su) * su = su * sv * su + sv * su ^ 2 := by noncomm_ring
        _ = su * sv * su + su ^ 2 * sv := by rw [hcu]
        _ = su * (su * sv + sv * su) := by noncomm_ring
    · change (su * sv + sv * su) * sv = sv * (su * sv + sv * su)
      have hcv : sv ^ 2 * su = su * sv ^ 2 := (Subalgebra.mem_center_iff.mp hsv2_cent su).symm
      calc (su * sv + sv * su) * sv = su * sv ^ 2 + sv * su * sv := by noncomm_ring
        _ = sv ^ 2 * su + sv * su * sv := by rw [hcv]
        _ = sv * (su * sv + sv * su) := by noncomm_ring
  rw [hsq]
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _)
    hsu2_cent) hsv2_cent) hcross_cent

private lemma single_sum_pow_two_pow {G : Type*} [Group G] {u v w : G} {m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hu2 : u ^ 2 ∈ Subgroup.center G) (hv2 : v ^ 2 ∈ Subgroup.center G)
    (hvu : paperComm v u = w) (hwu : paperComm w u = (w ^ 2)⁻¹)
    (hwv : paperComm w v = (w ^ 2)⁻¹) (hwℓ : w ^ (2 ^ ℓ) = 1) :
    (1 + MonoidAlgebra.single u (1 : ZMod 2) + MonoidAlgebra.single v 1) ^ (2 ^ m) =
      1 + MonoidAlgebra.single (u ^ (2 ^ m)) 1 + MonoidAlgebra.single (v ^ (2 ^ m)) 1 := by
  let A := MonoidAlgebra (ZMod 2) G
  have h2 : (2 : A) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) A) h2z
  let su : A := MonoidAlgebra.single u 1
  let sv : A := MonoidAlgebra.single v 1
  let sw : A := MonoidAlgebra.single w 1
  have hvu_mul : v * u = u * v * w := by rw [← hvu, paperComm_def]; group
  have huv_w_comm : u * v * w = w * (u * v) := by
    have hw_conj_u : u⁻¹ * w * u = w⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hwu
    have hw_conj_v : v⁻¹ * w * v = w⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hwv
    calc u * v * w = u * (v * w) := by group
      _ = u * (w⁻¹ * v) := by
          have : v * w = w⁻¹ * v := by
            calc v * w = v * (v⁻¹ * w⁻¹ * v) := by
                  rw [show v⁻¹ * w⁻¹ * v = (v⁻¹ * w * v)⁻¹ by group, hw_conj_v, inv_inv]
              _ = w⁻¹ * v := by group
          rw [this]
      _ = (u * w⁻¹) * v := by group
      _ = (w * u) * v := by
          have : u * w⁻¹ = w * u := by
            calc u * w⁻¹ = u * (u⁻¹ * w * u) := by rw [hw_conj_u]
              _ = w * u := by group
          rw [this]
      _ = w * (u * v) := by group
  have hsu2_cent : su ^ 2 ∈ Subalgebra.center (ZMod 2) A := by
    have hsub := single_sub_one_mem_center_of_mem_center (S := ZMod 2) hu2
    have heq : su ^ 2 = (MonoidAlgebra.single (u ^ 2) (1 : ZMod 2) - 1) + 1 := by
      dsimp only [su]; rw [MonoidAlgebra.single_pow, one_pow, sub_add_cancel]
    rw [heq]; exact Subalgebra.add_mem _ hsub (Subalgebra.one_mem _)
  have hsv2_cent : sv ^ 2 ∈ Subalgebra.center (ZMod 2) A := by
    have hsub := single_sub_one_mem_center_of_mem_center (S := ZMod 2) hv2
    have heq : sv ^ 2 = (MonoidAlgebra.single (v ^ 2) (1 : ZMod 2) - 1) + 1 := by
      dsimp only [sv]; rw [MonoidAlgebra.single_pow, one_pow, sub_add_cancel]
    rw [heq]; exact Subalgebra.add_mem _ hsub (Subalgebra.one_mem _)
  have hsq : (1 + su + sv) ^ 2 = (1 + su ^ 2 + sv ^ 2) + (su * sv) * (1 + sw) := by
    have hcross : su * sv + sv * su = (su * sv) * (1 + sw) := by
      dsimp only [su, sv, sw]
      rw [mul_add, mul_one, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, one_mul, hvu_mul]
    calc (1 + su + sv) ^ 2
        = (1 + su ^ 2 + sv ^ 2) + (su * sv + sv * su) + (su + su) + (sv + sv) := by noncomm_ring
      _ = (1 + su ^ 2 + sv ^ 2) + (su * sv) * (1 + sw) := by
          rw [hcross, charTwo_add_self h2, charTwo_add_self h2, add_zero, add_zero]
  have h12_cent : 1 + su ^ 2 + sv ^ 2 ∈ Subalgebra.center (ZMod 2) A :=
    Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) hsu2_cent) hsv2_cent
  have hcomm_main : Commute (1 + su ^ 2 + sv ^ 2) ((su * sv) * (1 + sw)) :=
    (Subalgebra.mem_center_iff.mp h12_cent _).symm
  have hcomm_1u : Commute (1 : A) (su ^ 2) := Commute.one_left _
  have hcomm_1uv : Commute (1 + su ^ 2) (sv ^ 2) :=
    (Subalgebra.mem_center_iff.mp (Subalgebra.add_mem _ (Subalgebra.one_mem _) hsu2_cent) _).symm
  have hpow_m : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hcomm_uv_w : Commute (su * sv) (1 + sw) := by
    change (su * sv) * (1 + sw) = (1 + sw) * (su * sv)
    dsimp only [su, sv, sw]
    rw [mul_add, add_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
      huv_w_comm]
  have hw_kill : (1 + sw) ^ (2 ^ (m - 1)) = 0 := by
    rw [charTwo_add_pow_two_pow h2 (Commute.one_left sw), one_pow]
    have hm1 : 2 ^ (m - 1) = 2 ^ ℓ * 2 ^ (m - 1 - ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hsw_pow : sw ^ (2 ^ (m - 1)) = 1 := by
      dsimp only [sw]
      rw [MonoidAlgebra.single_pow, one_pow, hm1, pow_mul, hwℓ, one_pow, MonoidAlgebra.one_def]
    rw [hsw_pow, charTwo_add_self h2]
  have hpow_eq : (1 + su + sv) ^ (2 ^ m) = ((1 + su + sv) ^ 2) ^ (2 ^ (m - 1)) := by
    rw [← pow_mul, hpow_m]
  rw [hpow_eq, hsq, charTwo_add_pow_two_pow h2 hcomm_main,
    charTwo_add_pow_two_pow h2 hcomm_1uv, charTwo_add_pow_two_pow h2 hcomm_1u,
    hcomm_uv_w.mul_pow, hw_kill, mul_zero, add_zero, one_pow, ← pow_mul, ← pow_mul, hpow_m]
  dsimp only [su, sv]
  rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow]

private lemma comm_pow_two_pow_eq_one_charTwo {G : Type*} [Group G] {u v w : G} {ℓ : ℕ}
    (hcl : Subgroup.closure ({u, v} : Set G) = ⊤) (hvu : paperComm v u = w)
    (hwu : paperComm w u = (w ^ 2)⁻¹) (hwv : paperComm w v = (w ^ 2)⁻¹)
    (hwℓ : w ^ (2 ^ ℓ) = 1) (y : (MonoidAlgebra (ZMod 2) G)ˣ)
    (hy_val : (y : MonoidAlgebra (ZMod 2) G) =
      1 + MonoidAlgebra.single u (1 : ZMod 2) + MonoidAlgebra.single v 1) :
    let xu : (MonoidAlgebra (ZMod 2) G)ˣ :=
      { val := MonoidAlgebra.single u 1
        inv := MonoidAlgebra.single u⁻¹ 1
        val_inv := by
          rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, MonoidAlgebra.one_def]
        inv_val := by
          rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, MonoidAlgebra.one_def] }
    paperComm y xu ^ (2 ^ ℓ) = 1 := by
  intro xu
  let A := MonoidAlgebra (ZMod 2) G
  have h2 : (2 : A) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) A) h2z
  let sw : A := MonoidAlgebra.single w 1
  let d : A := sw - 1
  have hconj : ∀ g : G, g⁻¹ * w * g = w ∨ g⁻¹ * w * g = w⁻¹ := by
    let T : Subgroup G :=
      { carrier := {g : G | g⁻¹ * w * g = w ∨ g⁻¹ * w * g = w⁻¹}
        one_mem' := Or.inl (by group)
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b)⁻¹ * w * (a * b) = w ∨ (a * b)⁻¹ * w * (a * b) = w⁻¹
          rw [show (a * b)⁻¹ * w * (a * b) = b⁻¹ * (a⁻¹ * w * a) * b by group]
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · left; rw [ha, hb]
          · right; rw [ha, hb]
          · right; rw [ha, show b⁻¹ * w⁻¹ * b = (b⁻¹ * w * b)⁻¹ by group, hb]
          · left; rw [ha, show b⁻¹ * w⁻¹ * b = (b⁻¹ * w * b)⁻¹ by group, hb, inv_inv]
        inv_mem' := fun {a} ha ↦ by
          change (a⁻¹)⁻¹ * w * a⁻¹ = w ∨ (a⁻¹)⁻¹ * w * a⁻¹ = w⁻¹
          rcases ha with ha | ha
          · left; calc (a⁻¹)⁻¹ * w * a⁻¹ = a * w * a⁻¹ := by rw [inv_inv]
              _ = a * (a⁻¹ * w * a) * a⁻¹ := by rw [ha]
              _ = w := by group
          · right; calc (a⁻¹)⁻¹ * w * a⁻¹ = a * w * a⁻¹ := by rw [inv_inv]
              _ = a * (a⁻¹ * w * a)⁻¹ * a⁻¹ := by rw [ha, inv_inv]
              _ = w⁻¹ := by group }
    have hT : T = ⊤ := by
      rw [eq_top_iff, ← hcl, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Or.inr (paperConj_eq_inv_of_paperComm_eq_inv_sq hwu)
      · exact Or.inr (paperConj_eq_inv_of_paperComm_eq_inv_sq hwv)
    intro g; exact eq_top_iff.mp hT (Subgroup.mem_top g)
  have hd_comm_single : ∀ g : G, ∃ t : A, d * MonoidAlgebra.single g 1 = t * d := by
    intro g
    rcases hconj g with hg | hg
    · refine ⟨MonoidAlgebra.single g 1, ?_⟩
      have hwg : w * g = g * w := by calc w * g = g * (g⁻¹ * w * g) := by group
        _ = g * w := by rw [hg]
      dsimp only [d, sw]
      rw [sub_mul, mul_sub, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, hwg]
    · refine ⟨MonoidAlgebra.single (g * w⁻¹) 1, ?_⟩
      have hwg : w * g = g * w⁻¹ := by calc w * g = g * (g⁻¹ * w * g) := by group
        _ = g * w⁻¹ := by rw [hg]
      dsimp only [d, sw]
      rw [sub_mul, mul_sub, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, hwg, mul_assoc, inv_mul_cancel, mul_one,
        charTwo_sub_eq_add h2, charTwo_sub_eq_add h2, add_comm]
  have hd_comm : ∀ x : A, ∃ t : A, d * x = t * d := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add p q hp hq =>
      obtain ⟨t₁, ht₁⟩ := hp; obtain ⟨t₂, ht₂⟩ := hq
      exact ⟨t₁ + t₂, by rw [mul_add, add_mul, ht₁, ht₂]⟩
    | single g r =>
      obtain ⟨t, ht⟩ := hd_comm_single g
      refine ⟨r • t, ?_⟩
      rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ZMod 2) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], Algebra.mul_smul_comm, ht,
        Algebra.smul_mul_assoc]
  have hd_pow_mem : ∀ k : ℕ, ∀ x : A, ∃ t : A, (x * d) ^ k = t * d ^ k := by
    intro k x
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := hd_comm t
      refine ⟨x * t', ?_⟩
      calc (x * d) ^ (k + 1) = (x * d) * (x * d) ^ k := pow_succ' _ _
        _ = x * (d * t) * d ^ k := by rw [ht]; noncomm_ring
        _ = x * (t' * d) * d ^ k := by rw [ht']
        _ = (x * t') * d ^ (k + 1) := by rw [pow_succ']; noncomm_ring
  have hcomm_sub : ((paperComm y xu : Aˣ) : A) - 1 =
      ((y⁻¹ : Aˣ) : A) * MonoidAlgebra.single v 1 * d := by
    have hba : MonoidAlgebra.single v (1 : ZMod 2) * MonoidAlgebra.single u 1 -
        MonoidAlgebra.single u 1 * MonoidAlgebra.single v 1 =
        MonoidAlgebra.single u 1 * MonoidAlgebra.single v 1 * d := by
      have hvu_mul : v * u = u * v * w := by rw [← hvu, paperComm_def]; group
      dsimp only [d, sw]
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, one_mul, hvu_mul]
    have hcomm_val : ((paperComm y xu : Aˣ) : A) - 1 =
        ((y⁻¹ : Aˣ) : A) * ((xu⁻¹ : Aˣ) : A) * ((y : A) * (xu : A) - (xu : A) * (y : A)) := by
      have hmul : ((y⁻¹ : Aˣ) : A) * ((xu⁻¹ : Aˣ) : A) * ((xu : A) * (y : A)) = 1 := by
        rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]; simp
      rw [mul_sub, hmul]; simp [paperComm_def, mul_assoc]
    have hyx : (y : A) * (xu : A) - (xu : A) * (y : A) =
        MonoidAlgebra.single v 1 * MonoidAlgebra.single u 1 -
          MonoidAlgebra.single u 1 * MonoidAlgebra.single v 1 := by
      rw [hy_val]; change (1 + MonoidAlgebra.single u 1 + MonoidAlgebra.single v 1) *
        MonoidAlgebra.single u 1 - MonoidAlgebra.single u 1 *
          (1 + MonoidAlgebra.single u 1 + MonoidAlgebra.single v 1) = _
      noncomm_ring
    rw [hcomm_val, hyx, hba]
    have hxinv_x : ((xu⁻¹ : Aˣ) : A) * MonoidAlgebra.single u 1 = 1 := by
      change ((xu⁻¹ : Aˣ) : A) * (xu : A) = 1; exact xu.inv_val
    calc ((y⁻¹ : Aˣ) : A) * ((xu⁻¹ : Aˣ) : A) *
            (MonoidAlgebra.single u 1 * MonoidAlgebra.single v 1 * d)
        = ((y⁻¹ : Aˣ) : A) * (((xu⁻¹ : Aˣ) : A) * MonoidAlgebra.single u 1) *
            MonoidAlgebra.single v 1 * d := by simp only [mul_assoc]
      _ = ((y⁻¹ : Aˣ) : A) * MonoidAlgebra.single v 1 * d := by rw [hxinv_x, mul_one]
  have hd_nilp : d ^ (2 ^ ℓ) = 0 := by
    dsimp only [d]
    rw [charTwo_sub_eq_add h2, charTwo_add_pow_two_pow h2 (Commute.one_right sw), one_pow]
    dsimp only [sw]
    rw [MonoidAlgebra.single_pow, one_pow, hwℓ, ← MonoidAlgebra.one_def, charTwo_add_self h2]
  apply Units.ext
  have hval : (((paperComm y xu) ^ (2 ^ ℓ) : Aˣ) : A) - 1 = 0 := by
    rw [Units.val_pow_eq_pow_val, charTwo_sub_eq_add h2]
    have hpow := charTwo_add_pow_two_pow h2 (Commute.one_right ((paperComm y xu : Aˣ) : A)) ℓ
    rw [one_pow] at hpow
    rw [← hpow, ← charTwo_sub_eq_add h2, hcomm_sub]
    obtain ⟨t, ht⟩ := hd_pow_mem (2 ^ ℓ) (((y⁻¹ : Aˣ) : A) * MonoidAlgebra.single v 1)
    rw [ht, hd_nilp, mul_zero]
  exact sub_eq_zero.mp hval

private noncomputable def unitSingle {G : Type*} [Group G] (g : G) :
    (MonoidAlgebra (ZMod 2) G)ˣ where
  val := MonoidAlgebra.single g 1
  inv := MonoidAlgebra.single g⁻¹ 1
  val_inv := by
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, MonoidAlgebra.one_def]
  inv_val := by
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, MonoidAlgebra.one_def]

private noncomputable def unitYImageH {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ := by
  let e : MonoidAlgebra (ZMod 2) (GroupH n m ℓ) :=
    1 + MonoidAlgebra.single (genA n m ℓ) 1 + MonoidAlgebra.single (genB n m ℓ) 1
  have h2 : (2 : MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))) h2z
  have hpow : e ^ (2 ^ m) = 1 := by
    have h := single_sum_pow_two_pow hℓ hℓm
      (a_sq_mem_center n m ℓ) (b_sq_mem_center n m ℓ) (paperComm_genB_genA n m ℓ)
      (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ) (genC_pow n m ℓ)
    change e ^ (2 ^ m) = _ at h
    rw [h, genB_pow, add_assoc, charTwo_add_self h2, add_zero]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact
    { val := e
      inv := e ^ (2 ^ m - 1)
      val_inv := by rw [← pow_succ', Nat.sub_add_cancel hpos, hpow]
      inv_val := by rw [← pow_succ, Nat.sub_add_cancel hpos, hpow] }

private noncomputable def unitBImageG {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ := by
  let e : MonoidAlgebra (ZMod 2) (GroupG n m ℓ) :=
    1 + MonoidAlgebra.single (genX n m ℓ) 1 + MonoidAlgebra.single (genY n m ℓ) 1
  have h2 : (2 : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))) h2z
  have hpow_m : e ^ (2 ^ m) = MonoidAlgebra.single (genX n m ℓ ^ (2 ^ m)) 1 := by
    have h := single_sum_pow_two_pow hℓ hℓm
      (x_sq_mem_center n m ℓ) (y_sq_mem_center n m ℓ) (paperComm_genY_genX n m ℓ)
      (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ) (genZ_pow n m ℓ)
    change e ^ (2 ^ m) = _ at h
    rw [h, genY_pow, ← MonoidAlgebra.one_def, add_right_comm, charTwo_add_self h2, zero_add]
  have hpow_nm : e ^ (2 ^ (m + n)) = 1 := by
    rw [pow_add, pow_mul, hpow_m, MonoidAlgebra.single_pow, one_pow, ← pow_mul,
      mul_comm (2 ^ m), pow_mul, genX_pow, one_pow, MonoidAlgebra.one_def]
  have hpos : 1 ≤ 2 ^ (m + n) := Nat.one_le_two_pow
  exact
    { val := e
      inv := e ^ (2 ^ (m + n) - 1)
      val_inv := by rw [← pow_succ', Nat.sub_add_cancel hpos, hpow_nm]
      inv_val := by rw [← pow_succ, Nat.sub_add_cancel hpos, hpow_nm] }

private lemma unit_mem_center_of_val_mem_center {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    {u : Aˣ} (hu : (u : A) ∈ Subalgebra.center (ZMod 2) A) : u ∈ Subgroup.center Aˣ := by
  rw [Subgroup.mem_center_iff]
  intro v; apply Units.ext
  exact Subalgebra.mem_center_iff.mp hu (v : A)

private noncomputable def genGToUnitsH {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    Fin 3 → (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ
  | 0 => unitSingle (genA n m ℓ)
  | 1 => unitYImageH hℓ hℓm
  | 2 => paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ))

private lemma genGToUnitsH_rels {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m)
    (r : FreeGroup (Fin 3)) (hr : r ∈ groupGRels n m ℓ) :
    FreeGroup.lift (genGToUnitsH (n := n) (m := m) (ℓ := ℓ) hℓ hℓm) r = 1 := by
  have hx2 : unitSingle (genA n m ℓ) ^ 2 ∈
      Subgroup.center (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ := by
    apply unit_mem_center_of_val_mem_center
    have hsub := single_sub_one_mem_center_of_mem_center (S := ZMod 2) (a_sq_mem_center n m ℓ)
    have heq : ((unitSingle (genA n m ℓ) ^ 2 : (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ) :
        MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) =
        (MonoidAlgebra.single (genA n m ℓ ^ 2) (1 : ZMod 2) - 1) + 1 := by
      simp [unitSingle, MonoidAlgebra.single_pow]
    rw [heq]; exact Subalgebra.add_mem _ hsub (Subalgebra.one_mem _)
  have hy2 : unitYImageH (n := n) (m := m) (ℓ := ℓ) hℓ hℓm ^ 2 ∈
      Subgroup.center (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ := by
    apply unit_mem_center_of_val_mem_center
    simpa [unitYImageH] using single_sum_sq_mem_center (closure_pair_groupH_eq_top n m ℓ)
      (a_sq_mem_center n m ℓ) (b_sq_mem_center n m ℓ)
  obtain ⟨hc1, hc2⟩ := group_comm_rel_of_sq_mem_center hy2 hx2
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, genGToUnitsH]
    apply Units.ext
    simp [unitSingle, MonoidAlgebra.single_pow, genA_pow, MonoidAlgebra.one_def]
  · simp only [map_pow, FreeGroup.lift_apply_of, genGToUnitsH]
    apply Units.ext
    have h2 : (2 : MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := rfl
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))) h2z
    have h := single_sum_pow_two_pow hℓ hℓm
      (a_sq_mem_center n m ℓ) (b_sq_mem_center n m ℓ) (paperComm_genB_genA n m ℓ)
      (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ) (genC_pow n m ℓ)
    simpa [unitYImageH, genB_pow, add_assoc, charTwo_add_self h2] using h
  · simp only [map_pow, FreeGroup.lift_apply_of, genGToUnitsH]
    exact comm_pow_two_pow_eq_one_charTwo (closure_pair_groupH_eq_top n m ℓ)
      (paperComm_genB_genA n m ℓ) (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)
      (genC_pow n m ℓ) (unitYImageH hℓ hℓm) rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genGToUnitsH]
    change paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ)) *
      (paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ)))⁻¹ = 1
    exact mul_inv_cancel _
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genGToUnitsH]
    change paperComm (paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ)))
      (unitSingle (genA n m ℓ)) *
      (paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ))) ^ 2 = 1
    rw [hc2, inv_mul_cancel]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genGToUnitsH]
    change paperComm (paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ)))
      (unitYImageH hℓ hℓm) *
      (paperComm (unitYImageH hℓ hℓm) (unitSingle (genA n m ℓ))) ^ 2 = 1
    rw [hc1, inv_mul_cancel]

private noncomputable def genHToUnitsG {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    Fin 3 → (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ
  | 0 => unitSingle (genX n m ℓ)
  | 1 => unitBImageG hℓ hℓm
  | 2 => paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ))

private lemma genHToUnitsG_rels {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m)
    (r : FreeGroup (Fin 3)) (hr : r ∈ groupHRels n m ℓ) :
    FreeGroup.lift (genHToUnitsG (n := n) (m := m) (ℓ := ℓ) hℓ hℓm) r = 1 := by
  have hx2 : unitSingle (genX n m ℓ) ^ 2 ∈
      Subgroup.center (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ := by
    apply unit_mem_center_of_val_mem_center
    have hsub := single_sub_one_mem_center_of_mem_center (S := ZMod 2) (x_sq_mem_center n m ℓ)
    have heq : ((unitSingle (genX n m ℓ) ^ 2 : (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ) :
        MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) =
        (MonoidAlgebra.single (genX n m ℓ ^ 2) (1 : ZMod 2) - 1) + 1 := by
      simp [unitSingle, MonoidAlgebra.single_pow]
    rw [heq]; exact Subalgebra.add_mem _ hsub (Subalgebra.one_mem _)
  have hb2 : unitBImageG (n := n) (m := m) (ℓ := ℓ) hℓ hℓm ^ 2 ∈
      Subgroup.center (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ := by
    apply unit_mem_center_of_val_mem_center
    simpa [unitBImageG] using single_sum_sq_mem_center (closure_pair_groupG_eq_top n m ℓ)
      (x_sq_mem_center n m ℓ) (y_sq_mem_center n m ℓ)
  obtain ⟨hc1, hc2⟩ := group_comm_rel_of_sq_mem_center hb2 hx2
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, genHToUnitsG]
    apply Units.ext
    simp [unitSingle, MonoidAlgebra.single_pow, genX_pow, MonoidAlgebra.one_def]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToUnitsG]
    have hpow_eq : unitBImageG (n := n) (m := m) (ℓ := ℓ) hℓ hℓm ^ (2 ^ m) =
        unitSingle (genX n m ℓ) ^ (2 ^ m) := by
      apply Units.ext
      have h2 : (2 : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) = 0 := by
        have h2z : (2 : ZMod 2) = 0 := rfl
        simpa only [map_ofNat, map_zero] using
          congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))) h2z
      have h := single_sum_pow_two_pow hℓ hℓm
        (x_sq_mem_center n m ℓ) (y_sq_mem_center n m ℓ) (paperComm_genY_genX n m ℓ)
        (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ) (genZ_pow n m ℓ)
      rw [genY_pow, ← MonoidAlgebra.one_def] at h
      have h1x1 : (1 : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) +
          MonoidAlgebra.single (genX n m ℓ ^ 2 ^ m) 1 + 1 =
          MonoidAlgebra.single (genX n m ℓ ^ 2 ^ m) 1 := by
        rw [add_right_comm, charTwo_add_self h2, zero_add]
      rw [h1x1] at h
      simpa [unitBImageG, unitSingle, MonoidAlgebra.single_pow, add_comm] using h
    rw [hpow_eq, mul_inv_cancel]
  · simp only [map_pow, FreeGroup.lift_apply_of, genHToUnitsG]
    exact comm_pow_two_pow_eq_one_charTwo (closure_pair_groupG_eq_top n m ℓ)
      (paperComm_genY_genX n m ℓ) (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)
      (genZ_pow n m ℓ) (unitBImageG hℓ hℓm) rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genHToUnitsG]
    change paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ)) *
      (paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ)))⁻¹ = 1
    exact mul_inv_cancel _
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToUnitsG]
    change paperComm (paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ)))
      (unitSingle (genX n m ℓ)) *
      (paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ))) ^ 2 = 1
    rw [hc2, inv_mul_cancel]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToUnitsG]
    change paperComm (paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ)))
      (unitBImageG hℓ hℓm) *
      (paperComm (unitBImageG hℓ hℓm) (unitSingle (genX n m ℓ))) ^ 2 = 1
    rw [hc1, inv_mul_cancel]

private lemma algHom_eq_id_of_closure_pair {G : Type*} [Group G] {u v : G}
    (hcl : Subgroup.closure ({u, v} : Set G) = ⊤)
    (Φ : MonoidAlgebra (ZMod 2) G →ₐ[ZMod 2] MonoidAlgebra (ZMod 2) G)
    (hu : Φ (MonoidAlgebra.single u 1) = MonoidAlgebra.single u 1)
    (hv : Φ (MonoidAlgebra.single v 1) = MonoidAlgebra.single v 1) :
    Φ = AlgHom.id (ZMod 2) (MonoidAlgebra (ZMod 2) G) := by
  let S : Subgroup G :=
    { carrier := {g : G | Φ (MonoidAlgebra.single g 1) = MonoidAlgebra.single g 1}
      one_mem' := by
        change Φ (MonoidAlgebra.single (1 : G) 1) = MonoidAlgebra.single (1 : G) 1
        rw [← MonoidAlgebra.one_def, map_one]
      mul_mem' := fun {a b} ha hb ↦ by
        change Φ (MonoidAlgebra.single (a * b) 1) = MonoidAlgebra.single (a * b) 1
        rw [show MonoidAlgebra.single (a * b) (1 : ZMod 2) =
            MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1 by
          rw [MonoidAlgebra.single_mul_single, one_mul], map_mul, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change Φ (MonoidAlgebra.single a⁻¹ 1) = MonoidAlgebra.single a⁻¹ 1
        have h1 : Φ (MonoidAlgebra.single a 1) * Φ (MonoidAlgebra.single a⁻¹ 1) = 1 := by
          rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
            ← MonoidAlgebra.one_def, map_one]
        rw [ha] at h1
        have hmul' : MonoidAlgebra.single a⁻¹ (1 : ZMod 2) * MonoidAlgebra.single a 1 = 1 := by
          rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, MonoidAlgebra.one_def]
        calc Φ (MonoidAlgebra.single a⁻¹ 1)
            = 1 * Φ (MonoidAlgebra.single a⁻¹ 1) := (one_mul _).symm
          _ = (MonoidAlgebra.single a⁻¹ 1 * MonoidAlgebra.single a 1) *
                Φ (MonoidAlgebra.single a⁻¹ 1) := by rw [hmul']
          _ = MonoidAlgebra.single a⁻¹ 1 *
                (MonoidAlgebra.single a 1 * Φ (MonoidAlgebra.single a⁻¹ 1)) := mul_assoc _ _ _
          _ = MonoidAlgebra.single a⁻¹ 1 := by rw [h1, mul_one] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hcl, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hu
    · exact hv
  apply MonoidAlgebra.algHom_ext
  · intro g; exact eq_top_iff.mp hS (Subgroup.mem_top g)
  · ext

/-- Explicit involutive $\mathbb{F}_2$-algebra isomorphism
$\mathbb{F}_2[G(n, m, \ell)] \simeq_{\mathrm{alg}} \mathbb{F}_2[H(n, m, \ell)]$ sending
$x \mapsto a$ and $y \mapsto 1 + a + b$ when $2 \le \ell < m$. -/
noncomputable def zmodTwoAlgEquiv {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    MonoidAlgebra (ZMod 2) (GroupG n m ℓ) ≃ₐ[ZMod 2] MonoidAlgebra (ZMod 2) (GroupH n m ℓ) := by
  let fG : GroupG n m ℓ →* MonoidAlgebra (ZMod 2) (GroupH n m ℓ) :=
    (Units.coeHom _).comp (PresentedGroup.toGroup (genGToUnitsH_rels hℓ hℓm))
  let fH : GroupH n m ℓ →* MonoidAlgebra (ZMod 2) (GroupG n m ℓ) :=
    (Units.coeHom _).comp (PresentedGroup.toGroup (genHToUnitsG_rels hℓ hℓm))
  let Φ : MonoidAlgebra (ZMod 2) (GroupG n m ℓ) →ₐ[ZMod 2]
      MonoidAlgebra (ZMod 2) (GroupH n m ℓ) := MonoidAlgebra.lift (ZMod 2) _ _ fG
  let Ψ : MonoidAlgebra (ZMod 2) (GroupH n m ℓ) →ₐ[ZMod 2]
      MonoidAlgebra (ZMod 2) (GroupG n m ℓ) := MonoidAlgebra.lift (ZMod 2) _ _ fH
  have hΦx : Φ (MonoidAlgebra.single (genX n m ℓ) 1) = MonoidAlgebra.single (genA n m ℓ) 1 := by
    rw [MonoidAlgebra.lift_single, one_smul]
    change (((PresentedGroup.toGroup (genGToUnitsH_rels hℓ hℓm)) (genX n m ℓ) :
      (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ) : MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) = _
    rw [show genX n m ℓ = PresentedGroup.of 0 from rfl, PresentedGroup.toGroup.of]
    rfl
  have hΦy : Φ (MonoidAlgebra.single (genY n m ℓ) 1) =
      1 + MonoidAlgebra.single (genA n m ℓ) 1 + MonoidAlgebra.single (genB n m ℓ) 1 := by
    rw [MonoidAlgebra.lift_single, one_smul]
    change (((PresentedGroup.toGroup (genGToUnitsH_rels hℓ hℓm)) (genY n m ℓ) :
      (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))ˣ) : MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) = _
    rw [show genY n m ℓ = PresentedGroup.of 1 from rfl, PresentedGroup.toGroup.of]
    rfl
  have hΨa : Ψ (MonoidAlgebra.single (genA n m ℓ) 1) = MonoidAlgebra.single (genX n m ℓ) 1 := by
    rw [MonoidAlgebra.lift_single, one_smul]
    change (((PresentedGroup.toGroup (genHToUnitsG_rels hℓ hℓm)) (genA n m ℓ) :
      (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ) : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) = _
    rw [show genA n m ℓ = PresentedGroup.of 0 from rfl, PresentedGroup.toGroup.of]
    rfl
  have hΨb : Ψ (MonoidAlgebra.single (genB n m ℓ) 1) =
      1 + MonoidAlgebra.single (genX n m ℓ) 1 + MonoidAlgebra.single (genY n m ℓ) 1 := by
    rw [MonoidAlgebra.lift_single, one_smul]
    change (((PresentedGroup.toGroup (genHToUnitsG_rels hℓ hℓm)) (genB n m ℓ) :
      (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))ˣ) : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) = _
    rw [show genB n m ℓ = PresentedGroup.of 1 from rfl, PresentedGroup.toGroup.of]
    rfl
  have h2G : (2 : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (GroupG n m ℓ))) h2z
  have h2H : (2 : MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := rfl
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (GroupH n m ℓ))) h2z
  have hleft : Ψ.comp Φ = AlgHom.id (ZMod 2) _ := by
    refine algHom_eq_id_of_closure_pair (closure_pair_groupG_eq_top n m ℓ) (Ψ.comp Φ) ?_ ?_
    · simp [hΦx, hΨa]
    · simp only [AlgHom.comp_apply, hΦy, map_add, map_one, hΨa, hΨb]
      have hrearr : ∀ (u v w : MonoidAlgebra (ZMod 2) (GroupG n m ℓ)),
          u + v + (u + v + w) = (u + u) + (v + v) + w := fun u v w ↦ by abel
      rw [hrearr, charTwo_add_self h2G, charTwo_add_self h2G, zero_add, zero_add]
  have hright : Φ.comp Ψ = AlgHom.id (ZMod 2) _ := by
    refine algHom_eq_id_of_closure_pair (closure_pair_groupH_eq_top n m ℓ) (Φ.comp Ψ) ?_ ?_
    · simp [hΨa, hΦx]
    · simp only [AlgHom.comp_apply, hΨb, map_add, map_one, hΦx, hΦy]
      have hrearr : ∀ (u v w : MonoidAlgebra (ZMod 2) (GroupH n m ℓ)),
          u + v + (u + v + w) = (u + u) + (v + v) + w := fun u v w ↦ by abel
      rw [hrearr, charTwo_add_self h2H, charTwo_add_self h2H, zero_add, zero_add]
  exact AlgEquiv.ofAlgHom Φ Ψ hright hleft

/-- Explicit $R$-algebra isomorphism $R[G(n, m, \ell)] \simeq_{\mathrm{alg}} R[H(n, m, \ell)]$
for every commutative ring $R$ of characteristic $2$ when $2 \le \ell < m$. -/
noncomputable def charTwoAlgEquiv {R : Type*} [CommRing R] [CharP R 2] {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    MonoidAlgebra R (GroupG n m ℓ) ≃ₐ[R] MonoidAlgebra R (GroupH n m ℓ) :=
  algEquivOfRingHom (ZMod.castHom dvd_rfl R) (zmodTwoAlgEquiv hℓ hℓm)

/-- Characteristic-$2$ isomorphism part of the main theorem: if $R$ is a commutative ring of
characteristic $2$ and $2 \le \ell < m$, then $R[G(n, m, \ell)] \cong R[H(n, m, \ell)]$. -/
theorem main_theorem_char2_algEquiv {R : Type*} [CommRing R] [CharP R 2] {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    Nonempty (MonoidAlgebra R (GroupG n m ℓ) ≃ₐ[R] MonoidAlgebra R (GroupH n m ℓ)) :=
  ⟨charTwoAlgEquiv hℓ hℓm⟩

end CharTwoIsomorphism

/-! ### 3. Main Theorem and Concrete Corollaries -/

section MainTheoremAndCorollaries

/-- Characteristic-$4$ quotient non-isomorphism part of the main theorem: if $R$ is a commutative
ring with ideal $\mathfrak{r}$ and maximal ideal $\mathfrak{m}$ satisfying
$\mathfrak{m}^2 \le \mathfrak{r} \le \mathfrak{m}$ and $\mathrm{char}(R/\mathfrak{r}) = 4$, then
$R[G(n, m, \ell)] \not\cong R[H(n, m, \ell)]$ for all $2 \le \ell < m < n$. -/
theorem main_theorem_char4_isEmpty_algEquiv {R : Type*} [CommRing R] (𝔯 𝔪 : Ideal R)
    [𝔪.IsMaximal] (h𝔪_sq : 𝔪 ^ 2 ≤ 𝔯) (h𝔯𝔪 : 𝔯 ≤ 𝔪) [CharP (R ⧸ 𝔯) 4] {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    IsEmpty (MonoidAlgebra R (GroupG n m ℓ) ≃ₐ[R] MonoidAlgebra R (GroupH n m ℓ)) := by
  let S := R ⧸ 𝔯
  let π : R →+* S := Ideal.Quotient.mk 𝔯
  let 𝔫 : Ideal S := 𝔪.map π
  have h𝔫_max : 𝔫.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hF : IsField (R ⧸ 𝔪) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪).mp inferInstance
    exact (DoubleQuot.quotQuotEquivQuotOfLE h𝔯𝔪).toMulEquiv.isField hF
  have h2_mem : (2 : S) ∈ 𝔫 := by
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have h4R : (4 : R) ∈ 𝔯 := Ideal.Quotient.eq_zero_iff_mem.mp (CharP.cast_eq_zero (R ⧸ 𝔯) 4)
    have h4m : (4 : R ⧸ 𝔪) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h𝔯𝔪 h4R)
    have h2m_sq : ((2 : R ⧸ 𝔪) ^ 2) = 0 := by
      calc (2 : R ⧸ 𝔪) ^ 2 = (4 : R ⧸ 𝔪) := by norm_num
        _ = 0 := h4m
    have h2m : (2 : R ⧸ 𝔪) = 0 := eq_zero_of_pow_eq_zero h2m_sq
    have h2_in_𝔪 : (2 : R) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp h2m
    simpa only [map_ofNat] using Ideal.mem_map_of_mem π h2_in_𝔪
  have h2_not_sq : (2 : S) ∉ 𝔫 ^ 2 := by
    have h𝔫_sq_bot : 𝔫 ^ 2 = ⊥ := by
      dsimp only [𝔫]
      rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact h𝔪_sq
    rw [h𝔫_sq_bot, Ideal.mem_bot]
    intro h2z
    have hdvd : 4 ∣ 2 := (CharP.cast_eq_zero_iff (R ⧸ 𝔯) 4 2).mp h2z
    omega
  refine ⟨fun φ ↦ ?_⟩
  have hS_ne : Nonempty (MonoidAlgebra S (GroupG n m ℓ) ≃ₐ[S] MonoidAlgebra S (GroupH n m ℓ)) :=
    nonempty_algEquiv_of_ringHom π ⟨φ⟩
  exact prop_char4_not_algEquiv hℓ hℓm hmn 𝔫 h2_mem h2_not_sq hS_ne

/-- Negated `Nonempty` form of the characteristic-$4$ quotient non-isomorphism part. -/
theorem main_theorem_char4_not_algEquiv {R : Type*} [CommRing R] (𝔯 𝔪 : Ideal R)
    [𝔪.IsMaximal] (h𝔪_sq : 𝔪 ^ 2 ≤ 𝔯) (h𝔯𝔪 : 𝔯 ≤ 𝔪) [CharP (R ⧸ 𝔯) 4] {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ¬ Nonempty (MonoidAlgebra R (GroupG n m ℓ) ≃ₐ[R] MonoidAlgebra R (GroupH n m ℓ)) :=
  not_nonempty_iff.mpr (main_theorem_char4_isEmpty_algEquiv 𝔯 𝔪 h𝔪_sq h𝔯𝔪 hℓ hℓm hmn)

/-- Combined main theorem: for $2 \le \ell < m < n$ and any commutative ring $R$ with ideal
$\mathfrak{r}$,
1. if $\mathrm{char}(R/\mathfrak{r}) = 4$ and $\mathfrak{m}^2 \le \mathfrak{r} \le \mathfrak{m}$
   for a maximal ideal $\mathfrak{m}$ of $R$, then $R[G] \not\cong R[H]$;
2. if $\mathrm{char}(R) = 2$, then $R[G] \cong R[H]$. -/
theorem main_theorem_A {R : Type*} [CommRing R] (𝔯 : Ideal R) {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ((∃ 𝔪 : Ideal R, 𝔪.IsMaximal ∧ 𝔪 ^ 2 ≤ 𝔯 ∧ 𝔯 ≤ 𝔪 ∧ CharP (R ⧸ 𝔯) 4) →
        ¬ Nonempty (MonoidAlgebra R (GroupG n m ℓ) ≃ₐ[R] MonoidAlgebra R (GroupH n m ℓ))) ∧
      (CharP R 2 →
        Nonempty (MonoidAlgebra R (GroupG n m ℓ) ≃ₐ[R] MonoidAlgebra R (GroupH n m ℓ))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝔪, hmax, hsq, hle, hchar4⟩
    exact main_theorem_char4_not_algEquiv 𝔯 𝔪 hsq hle hℓ hℓm hmn
  · intro hchar2
    exact main_theorem_char2_algEquiv hℓ hℓm

private lemma isMaximal_span_two_zmod_four :
    (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hker : RingHom.ker (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) =
      Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ by decide⟩
    · exact ⟨fun h ↦ absurd h (by decide), by rintro ⟨c, hc⟩; fin_cases c <;> cases hc⟩
    · exact ⟨fun _ ↦ ⟨1, by decide⟩, fun _ ↦ by decide⟩
    · exact ⟨fun h ↦ absurd h (by decide), by rintro ⟨c, hc⟩; fin_cases c <;> cases hc⟩
  have heq : (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective (by decide : 2 ∣ 4)))
  have hF2 : IsField (ZMod 2) :=
    { exists_pair_ne := ⟨0, 1, by decide⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ by
        have h1 : a = 1 := by
          fin_cases a
          · exact absurd rfl ha
          · rfl
        exact ⟨1, by simp [h1]⟩ }
  exact heq.toMulEquiv.isField hF2

/-- Corollary over $\mathbb{Z}/4\mathbb{Z}$: for $2 \le \ell < m < n$,
$(\mathbb{Z}/4\mathbb{Z})[G(n, m, \ell)] \not\cong (\mathbb{Z}/4\mathbb{Z})[H(n, m, \ell)]$. -/
theorem not_algEquiv_zmod_four {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ¬ Nonempty (MonoidAlgebra (ZMod 4) (GroupG n m ℓ) ≃ₐ[ZMod 4]
      MonoidAlgebra (ZMod 4) (GroupH n m ℓ)) := by
  have _ : (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).IsMaximal := isMaximal_span_two_zmod_four
  have h2_mem : (2 : ZMod 4) ∈ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) :=
    Ideal.subset_span rfl
  have h2_not_sq : (2 : ZMod 4) ∉ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) ^ 2 := by
    have hsq : Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, show (2 : ZMod 4) ^ 2 = 0 by decide,
        Ideal.span_singleton_eq_bot]
    rw [hsq, Ideal.mem_bot]; decide
  exact prop_char4_not_algEquiv hℓ hℓm hmn (Ideal.span {(2 : ZMod 4)}) h2_mem h2_not_sq

/-- Corollary over $\mathbb{Z}/2^k\mathbb{Z}$ ($k \ge 2$): for $2 \le \ell < m < n$,
$(\mathbb{Z}/2^k\mathbb{Z})[G(n, m, \ell)] \not\cong (\mathbb{Z}/2^k\mathbb{Z})[H(n, m, \ell)]$. -/
theorem not_algEquiv_zmod_two_pow {k n m ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m)
    (hmn : m < n) :
    ¬ Nonempty (MonoidAlgebra (ZMod (2 ^ k)) (GroupG n m ℓ) ≃ₐ[ZMod (2 ^ k)]
      MonoidAlgebra (ZMod (2 ^ k)) (GroupH n m ℓ)) := by
  have hdvd : 4 ∣ 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    exact Nat.pow_dvd_pow 2 hk
  intro hne
  exact not_algEquiv_zmod_four hℓ hℓm hmn
    (nonempty_algEquiv_of_ringHom (ZMod.castHom hdvd (ZMod 4)) hne)

/-- Corollary over $\mathbb{Z}$: for $2 \le \ell < m < n$,
$\mathbb{Z}[G(n, m, \ell)] \not\cong \mathbb{Z}[H(n, m, \ell)]$, proved by instantiating the
main theorem directly at $\mathfrak{r} = 4\mathbb{Z}$ and $\mathfrak{m} = 2\mathbb{Z}$. -/
theorem not_algEquiv_int {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ¬ Nonempty (MonoidAlgebra ℤ (GroupG n m ℓ) ≃ₐ[ℤ] MonoidAlgebra ℤ (GroupH n m ℓ)) := by
  let 𝔯 : Ideal ℤ := Ideal.span {(4 : ℤ)}
  let 𝔪 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have _ : 𝔪.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h2p.irreducible
  have h𝔪_sq : 𝔪 ^ 2 ≤ 𝔯 := by
    dsimp only [𝔪, 𝔯]; rw [Ideal.span_singleton_pow]; norm_num
  have h𝔯𝔪 : 𝔯 ≤ 𝔪 := by
    dsimp only [𝔪, 𝔯]
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨2, by norm_num⟩
  have _ : CharP (ℤ ⧸ 𝔯) 4 := by
    let heq : (ℤ ⧸ 𝔯) ≃+* ZMod 4 := Int.quotientSpanNatEquivZMod 4
    refine ⟨fun k ↦ ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod 4) 4 k, ← map_natCast heq]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ heq.injective (h.trans (map_zero heq).symm)⟩
  exact main_theorem_char4_not_algEquiv 𝔯 𝔪 h𝔪_sq h𝔯𝔪 hℓ hℓm hmn

/-- Corollary over $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$: for $2 \le \ell < m$,
$\mathbb{F}_2[G(n, m, \ell)] \cong \mathbb{F}_2[H(n, m, \ell)]$. -/
theorem nonempty_algEquiv_zmod_two {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) :
    Nonempty (MonoidAlgebra (ZMod 2) (GroupG n m ℓ) ≃ₐ[ZMod 2]
      MonoidAlgebra (ZMod 2) (GroupH n m ℓ)) :=
  main_theorem_char2_algEquiv hℓ hℓm

/-- Joint satisfiability witness at the minimal parameter triple $(n, m, \ell) = (4, 3, 2)$:
$\mathbb{F}_2[G(4, 3, 2)] \cong \mathbb{F}_2[H(4, 3, 2)]$, while
$(\mathbb{Z}/4\mathbb{Z})[G(4, 3, 2)] \not\cong (\mathbb{Z}/4\mathbb{Z})[H(4, 3, 2)]$ and
$G(4, 3, 2) \not\cong H(4, 3, 2)$. -/
theorem benchmark_four_three_two :
    Nonempty (MonoidAlgebra (ZMod 2) (GroupG 4 3 2) ≃ₐ[ZMod 2]
        MonoidAlgebra (ZMod 2) (GroupH 4 3 2)) ∧
      ¬ Nonempty (MonoidAlgebra (ZMod 4) (GroupG 4 3 2) ≃ₐ[ZMod 4]
        MonoidAlgebra (ZMod 4) (GroupH 4 3 2)) ∧
      ¬ Nonempty (GroupG 4 3 2 ≃* GroupH 4 3 2) := by
  refine ⟨nonempty_algEquiv_zmod_two (by decide) (by decide),
    not_algEquiv_zmod_four (by decide) (by decide) (by decide), ?_⟩
  rintro ⟨e⟩
  exact not_algEquiv_zmod_four (by decide) (by decide) (by decide)
    ⟨MonoidAlgebra.domCongr (ZMod 4) (ZMod 4) e⟩

end MainTheoremAndCorollaries

end Papers.arxiv_2508_14169
