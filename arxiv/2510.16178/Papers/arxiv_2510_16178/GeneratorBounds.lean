module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2510_16178.Metacyclic
public import Papers.arxiv_2510_16178.NuGroup

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generator Identities and Order Bounds in Rocco's Construction for Metacyclic Groups

This module formalizes the first half of Section 4 of `arXiv:2510.16178` in Lean with standard
axioms: the twelve universal conjugation and power expansion identities in $\nu(G)$ for
$G = g(a, b; m, n, r, s)$, the parity-dependent expansion of $[b, b^\varphi]^n$ in terms of $s$,
the diagonal subgroup relations in $\Delta(G)$ for odd $m$, and the sharp divisibility upper bounds
on the orders of the four generators $[a, a^\varphi]$, $[b, b^\varphi]$, $[a, b^\varphi]$, and
$[a, b^\varphi][b, a^\varphi]$ of $\Upsilon(G) = [G, G^\varphi]$.

## Main declarations

- `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_self_zpow_two_mul_sub_one`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_self_zpow_sub_one_eq`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_genB_mul_swap_zpow_sub_one_eq_one`.
- `Papers.arxiv_2510_16178.MetacyclicGroup.rconj_nuComm_genA_genB_genA_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_pow_genB`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.rconj_nuComm_genA_genB_genB_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_genB_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.rconj_nuComm_genA_pow_genB_genB_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_pow_genB_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.rconj_nuComm_genB_genA_genA_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genB_genA_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.rconj_nuComm_genB_genA_genB_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genB_pow_genA`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.rconj_nuComm_genB_genA_pow_genB_pow`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genB_pow_genA_pow`.
- `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genB_self_pow_n_of_not_two_dvd_or_four_dvd`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genB_self_pow_n_of_two_dvd_not_four_dvd`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genB_self_pow_n_ite`.
- `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_nuComm_genA_self_dvd`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_self_zpow_sub_one_eq_one`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_genB_pow_s_eq`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.nuComm_genA_genB_zpow_emFunc_n_eq`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_nuComm_genB_self_dvd`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_nuComm_genA_genB_dvd`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_nuComm_genA_genB_mul_swap_dvd`.

## Source correspondence

- Universal preliminary identities in $\nu(g(a, b; m, n, r, s))$:
  `MetacyclicGroup.nuComm_genA_self_pow_m`,
  `MetacyclicGroup.nuComm_genA_self_zpow_two_mul_sub_one`,
  `MetacyclicGroup.nuComm_genA_self_zpow_sub_one_eq`,
  `MetacyclicGroup.nuComm_genA_genB_mul_swap_zpow_sub_one_eq_one`.
-  /  (Section 4, lines 343–359):
  `MetacyclicGroup.rconj_nuComm_genA_genB_genA_pow`,
  `MetacyclicGroup.nuComm_genA_pow_genB`,
  `MetacyclicGroup.rconj_nuComm_genA_genB_genB_pow`,
  `MetacyclicGroup.nuComm_genA_genB_pow`,
  `MetacyclicGroup.rconj_nuComm_genA_pow_genB_genB_pow`,
  `MetacyclicGroup.nuComm_genA_pow_genB_pow`,
  `MetacyclicGroup.rconj_nuComm_genB_genA_genA_pow`,
  `MetacyclicGroup.nuComm_genB_genA_pow`,
  `MetacyclicGroup.rcomm_inlHom_genB_inrHom_genA_pow`,
  `MetacyclicGroup.rconj_nuComm_genB_genA_genB_pow`,
  `MetacyclicGroup.nuComm_genB_pow_genA`,
  `MetacyclicGroup.rconj_nuComm_genB_genA_pow_genB_pow`,
  `MetacyclicGroup.nuComm_genB_pow_genA_pow`.
-  (Section 4, lines 363–371):
  `MetacyclicGroup.nuComm_genB_self_pow_n_of_not_two_dvd_or_four_dvd`,
  `MetacyclicGroup.nuComm_genB_self_pow_n_of_two_dvd_not_four_dvd`,
  `MetacyclicGroup.nuComm_genB_self_pow_n_ite`.
-  &  (Section 4, lines 378–426):
  `MetacyclicGroup.orderOf_nuComm_genA_self_dvd`,
  `MetacyclicGroup.nuComm_genA_self_zpow_sub_one_eq_one`,
  `MetacyclicGroup.nuComm_genA_self_zpow_one_sub_eq_one`,
  `MetacyclicGroup.nuComm_genA_genB_pow_s_eq`,
  `MetacyclicGroup.nuComm_genA_genB_zpow_emFunc_n_eq`,
  `MetacyclicGroup.rconj_nuComm_genA_genB_genA_eq_self`,
  `MetacyclicGroup.rconj_nuComm_genA_genB_genB_eq_pow_r`,
  `MetacyclicGroup.orderOf_nuComm_genB_self_dvd`,
  `MetacyclicGroup.orderOf_nuComm_genA_genB_dvd`,
  `MetacyclicGroup.orderOf_nuComm_genA_genB_dvd_metacyclicOrderB`,
  `MetacyclicGroup.orderOf_nuComm_genA_genB_mul_swap_dvd`,
  `MetacyclicGroup.orderOf_nuComm_genA_genB_mul_swap_dvd_closed`,
  `MetacyclicGroup.orderOf_abelianization_genB_dvd_orderOf_genB`,
  `MetacyclicGroup.emFunc_orderOf_abelianization_genB_dvd_emFunc_orderOf_genB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16178

namespace MetacyclicGroup

/-! ### 1. Preliminary Universal Identities in $\nu(g(a, b; m, n, r, s))$ -/

private lemma rconj_eq_self_of_center {H : Type*} [Group H] {z : H}
    (hz : z ∈ Subgroup.center H) (w : H) : rconj z w = z := by
  rw [rconj_def, mul_assoc, ← Subgroup.mem_center_iff.mp hz w, inv_mul_cancel_left]

private lemma commute_of_center {H : Type*} [Group H] {z : H}
    (hz : z ∈ Subgroup.center H) (x : H) : Commute z x :=
  (Subgroup.mem_center_iff.mp hz x).symm

private lemma rconj_genA_genB_pow (m n r s β : ℕ) :
    rconj (genA : MetacyclicGroup m n r s) (genB ^ β) = genA ^ (r ^ β) := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [pow_succ, ← rconj_rconj, ih, rconj_pow_left, rconj_def, conj_genA_genB, ← pow_mul,
      ← pow_succ']

private lemma rconj_genA_pow_genB_pow (m n r s α β : ℕ) :
    rconj ((genA : MetacyclicGroup m n r s) ^ α) (genB ^ β) = genA ^ (α * r ^ β) := by
  rw [rconj_pow_left, rconj_genA_genB_pow, ← pow_mul, mul_comm]

private lemma rconj_self_pow {H : Type*} [Group H] (x : H) (k : ℕ) : rconj x (x ^ k) = x := by
  rw [rconj_def, mul_assoc, ← pow_succ', pow_succ, inv_mul_cancel_left]

/-- In $\nu(G)$ for $G = g(a, b; m, n, r, s)$, the diagonal generator $[a, a^\varphi]$ satisfies
$[a, a^\varphi]^m = 1$ unconditionally. -/
@[simp] theorem nuComm_genA_self_pow_m {m n r s : ℕ} :
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ m = 1 := by
  rw [← nuComm_pow_self_left, genA_pow_m, nuComm_one_left]

/-- In $\nu(G)$ for $G = g(a, b; m, n, r, s)$, the diagonal commutator $[a, a^\varphi]$ satisfies
$[a, a^\varphi]^{2(r - 1)} = 1$ for all parameters $m, n, r, s \in \mathbb{N}$. -/
theorem nuComm_genA_self_zpow_two_mul_sub_one {m n r s : ℕ} :
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ (2 * ((r : ℤ) - 1)) = 1 := by
  have hcomm : (genA : MetacyclicGroup m n r s) ^ ((r : ℤ) - 1) ∈
      _root_.commutator (MetacyclicGroup m n r s) := by
    rw [← rcomm_genA_genB, ← rcomm_def]
    exact rcomm_mem_commutator genA genB
  have hprod := nuComm_mul_nuComm_swap_eq_one_of_mem_commutator_left hcomm genA
  rw [nuComm_zpow_self_left, nuComm_zpow_self_right, ← zpow_add,
    show ((r : ℤ) - 1) + ((r : ℤ) - 1) = 2 * ((r : ℤ) - 1) by ring] at hprod
  exact hprod

/-- Unconditional exponent symmetry $[a, a^\varphi]^{r - 1} = [a, a^\varphi]^{1 - r}$ in $\nu(G)$
for $G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genA_self_zpow_sub_one_eq {m n r s : ℕ} :
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((r : ℤ) - 1) =
      (nuComm genA genA) ^ (1 - (r : ℤ)) := by
  calc
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((r : ℤ) - 1)
      = (nuComm genA genA) ^ ((1 - (r : ℤ)) + 2 * ((r : ℤ) - 1)) := congrArg _ (by ring)
    _ = (nuComm genA genA) ^ (1 - (r : ℤ)) * (nuComm genA genA) ^ (2 * ((r : ℤ) - 1)) :=
          zpow_add _ _ _
    _ = (nuComm genA genA) ^ (1 - (r : ℤ)) := by
          rw [nuComm_genA_self_zpow_two_mul_sub_one, mul_one]

/-- In $\nu(G)$ for $G = g(a, b; m, n, r, s)$, the central symmetrized generator
$[a, b^\varphi][b, a^\varphi]$ satisfies $([a, b^\varphi][b, a^\varphi])^{r - 1} = 1$
unconditionally. -/
theorem nuComm_genA_genB_mul_swap_zpow_sub_one_eq_one {m n r s : ℕ} :
    (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^ ((r : ℤ) - 1) = 1 := by
  rw [← symNuHom_apply genB genA, ← map_zpow, ← rcomm_genA_genB, ← rcomm_def]
  exact commutator_le_ker_symNuHom genB (rcomm_mem_commutator genA genB)

/-! ### 2. Conjugation and Power Expansion Identities on Generators in $\nu(G)$ -/

private lemma rconj_nuComm_genA_genB_genA_one (m n r s : ℕ) :
    rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom genA) =
      nuComm genA genB * (nuComm genA genA) ^ ((r : ℤ) - 1) := by
  have hba : rcomm (genB : MetacyclicGroup m n r s) genA = genA ^ (1 - (r : ℤ)) := by
    rw [← rcomm_inv genA genB, rcomm_def, rcomm_genA_genB, ← zpow_neg]
    exact congrArg _ (by ring)
  have hrconj_ab :
      rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (rcomm genB genA)) =
        nuComm genA genB := by
    rw [← rconj_nuComm_nuComm, rconj_def, mul_assoc, nuComm_mul_nuComm_swap_comm genA genB,
      inv_mul_cancel_left]
  have hcent : Commute ((nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((r : ℤ) - 1))
      (nuComm genA genB) :=
    commute_of_center (Subgroup.zpow_mem _ (nuComm_self_mem_center genA) _) (nuComm genA genB)
  calc
    rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom genA)
      = nuComm genA (genB * rcomm genB genA) := by rw [rconj_nuComm_inl, rconj_self, mul_rcomm]
    _ = nuComm genA (rcomm genB genA) *
          rconj (nuComm genA genB) (NuGroup.inlHom (rcomm genB genA)) := by
          rw [nuComm_mul_right, ← rconj_nuComm_inl]
    _ = (nuComm genA genA) ^ ((r : ℤ) - 1) * nuComm genA genB := by
          rw [hrconj_ab, hba, nuComm_zpow_self_right, ← nuComm_genA_self_zpow_sub_one_eq]
    _ = nuComm genA genB * (nuComm genA genA) ^ ((r : ℤ) - 1) := hcent.eq

/-- Conjugation expansion $[a, b^\varphi]^{a^\alpha} = [a, b^\varphi]
[a, a^\varphi]^{\alpha(r - 1)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$ and all
$\alpha \in \mathbb{N}$. -/
theorem rconj_nuComm_genA_genB_genA_pow {m n r s : ℕ} (α : ℕ) :
    rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (genA ^ α)) =
      nuComm genA genB * (nuComm genA genA) ^ ((α : ℤ) * ((r : ℤ) - 1)) := by
  induction α with
  | zero => simp
  | succ α ih =>
    have hcent := Subgroup.zpow_mem _
      (nuComm_self_mem_center (genA : MetacyclicGroup m n r s)) ((α : ℤ) * ((r : ℤ) - 1))
    rw [pow_succ, map_mul, ← rconj_rconj, ih, rconj_mul_left, rconj_nuComm_genA_genB_genA_one,
      rconj_eq_self_of_center hcent, mul_assoc, ← zpow_add]
    exact congrArg (fun k : ℤ ↦ nuComm genA genB * (nuComm genA genA) ^ k) (by push_cast; ring)

/-- Left-power expansion $[a^\alpha, b^\varphi] = [a, b^\varphi]^\alpha
[a, a^\varphi]^{\binom{\alpha}{2}(r - 1)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genA_pow_genB {m n r s : ℕ} (α : ℕ) :
    nuComm ((genA : MetacyclicGroup m n r s) ^ α) genB =
      (nuComm genA genB) ^ α * (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1)) := by
  induction α with
  | zero => simp
  | succ α ih =>
    have hcent0 := nuComm_self_mem_center (genA : MetacyclicGroup m n r s)
    have hcent1 := Subgroup.zpow_mem _ hcent0 ((r : ℤ) - 1)
    have hcent_ih := Subgroup.zpow_mem _ hcent0 ((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1))
    have hcomm_ab : Commute (nuComm (genA : MetacyclicGroup m n r s) genB)
        ((nuComm genA genA) ^ ((r : ℤ) - 1)) :=
      (commute_of_center hcent1 (nuComm genA genB)).symm
    have hcomm_tail : Commute
        ((nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((α : ℤ) * ((r : ℤ) - 1)) *
          (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1)))
        (nuComm genA genB) :=
      commute_of_center (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hcent0 _) hcent_ih) _
    have hchoose : (Nat.choose (α + 1) 2 : ℤ) = (α : ℤ) + (Nat.choose α 2 : ℤ) := by
      rw [Nat.choose_succ_succ α 1, Nat.choose_one_right, Nat.cast_add]
    calc
      nuComm ((genA : MetacyclicGroup m n r s) ^ (α + 1)) genB
        = rconj (nuComm (genA ^ α) genB) (NuGroup.inlHom genA) * nuComm genA genB := by
            rw [pow_succ, nuComm_mul_left, ← rconj_nuComm_inl]
      _ = (nuComm genA genB * (nuComm genA genA) ^ ((r : ℤ) - 1)) ^ α *
            (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1)) * nuComm genA genB := by
            rw [ih, rconj_mul_left, rconj_pow_left, rconj_nuComm_genA_genB_genA_one,
              rconj_eq_self_of_center hcent_ih]
      _ = (nuComm genA genB) ^ α * ((nuComm genA genA) ^ ((α : ℤ) * ((r : ℤ) - 1)) *
            (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1))) * nuComm genA genB := by
            rw [hcomm_ab.mul_pow, ← zpow_natCast ((nuComm genA genA) ^ ((r : ℤ) - 1)), ← zpow_mul,
              mul_comm ((r : ℤ) - 1) (α : ℤ), mul_assoc ((nuComm genA genB) ^ α)]
      _ = (nuComm genA genB) ^ (α + 1) *
            (nuComm genA genA) ^ ((Nat.choose (α + 1) 2 : ℤ) * ((r : ℤ) - 1)) := by
            rw [mul_assoc ((nuComm genA genB) ^ α), hcomm_tail.eq,
              ← mul_assoc ((nuComm genA genB) ^ α), ← pow_succ, ← zpow_add, hchoose, add_mul]

/-- Conjugation expansion $[a, b^\varphi]^{b^\beta} = [a, b^\varphi]^{r^\beta}
[a, a^\varphi]^{\binom{r^\beta}{2}(r - 1)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem rconj_nuComm_genA_genB_genB_pow {m n r s : ℕ} (β : ℕ) :
    rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (genB ^ β)) =
      (nuComm genA genB) ^ (r ^ β) *
        (nuComm genA genA) ^ ((Nat.choose (r ^ β) 2 : ℤ) * ((r : ℤ) - 1)) := by
  rw [rconj_nuComm_inl, rconj_genA_genB_pow, rconj_self_pow, nuComm_genA_pow_genB]

/-- Conjugation expansion $[a^\alpha, b^\varphi]^{b^\beta} = [a, b^\varphi]^{\alpha r^\beta}
[a, a^\varphi]^{(r - 1) \binom{\alpha r^\beta}{2}}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem rconj_nuComm_genA_pow_genB_genB_pow {m n r s : ℕ} (α β : ℕ) :
    rconj (nuComm ((genA : MetacyclicGroup m n r s) ^ α) genB) (NuGroup.inlHom (genB ^ β)) =
      (nuComm genA genB) ^ (α * r ^ β) *
        (nuComm genA genA) ^ (((r : ℤ) - 1) * (Nat.choose (α * r ^ β) 2 : ℤ)) := by
  rw [rconj_nuComm_inl, rconj_genA_pow_genB_pow, rconj_self_pow, nuComm_genA_pow_genB,
    mul_comm ((Nat.choose (α * r ^ β) 2 : ℤ)) ((r : ℤ) - 1)]

/-- Mixed-power expansion $[a^\alpha, (b^\beta)^\varphi] = [a, b^\varphi]^{\alpha E_m(r, \beta)}
[a, a^\varphi]^{(r - 1) \sum_{i = 0}^{\beta - 1} \binom{\alpha r^i}{2}}$ in $\nu(G)$ for
$G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genA_pow_genB_pow {m n r s : ℕ} (α β : ℕ) :
    nuComm ((genA : MetacyclicGroup m n r s) ^ α) (genB ^ β) =
      (nuComm genA genB) ^ ((α : ℤ) * emFunc m r β) *
        (nuComm genA genA) ^
          (((r : ℤ) - 1) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ)) := by
  induction β with
  | zero => simp
  | succ β ih =>
    have hcent := Subgroup.zpow_mem _
      (nuComm_self_mem_center (genA : MetacyclicGroup m n r s))
      (((r : ℤ) - 1) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ))
    have hcomm := commute_of_center hcent ((nuComm genA genB) ^ (α * r ^ β))
    have hexp_ab : (α : ℤ) * emFunc m r β + ((α * r ^ β : ℕ) : ℤ) =
        (α : ℤ) * emFunc m r ((β + 1 : ℕ) : ℤ) := by
      rw [show ((β + 1 : ℕ) : ℤ) = (β : ℤ) + 1 by push_cast; rfl, emFunc_natCast_add_one]
      push_cast; ring
    calc
      nuComm ((genA : MetacyclicGroup m n r s) ^ α) (genB ^ (β + 1))
        = nuComm (genA ^ α) (genB ^ β) *
            rconj (nuComm (genA ^ α) genB) (NuGroup.inlHom (genB ^ β)) := by
            rw [pow_succ', nuComm_mul_right, ← rconj_nuComm_inl]
      _ = (nuComm genA genB) ^ ((α : ℤ) * emFunc m r β) *
            ((nuComm genA genA) ^
              (((r : ℤ) - 1) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ)) *
              (nuComm genA genB) ^ (α * r ^ β)) *
            (nuComm genA genA) ^ (((r : ℤ) - 1) * (Nat.choose (α * r ^ β) 2 : ℤ)) := by
            rw [ih, rconj_nuComm_genA_pow_genB_genB_pow]; simp only [mul_assoc]
      _ = ((nuComm genA genB) ^ ((α : ℤ) * emFunc m r β) *
            (nuComm genA genB) ^ ((α * r ^ β : ℕ) : ℤ)) *
            ((nuComm genA genA) ^
              (((r : ℤ) - 1) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ)) *
              (nuComm genA genA) ^ (((r : ℤ) - 1) * (Nat.choose (α * r ^ β) 2 : ℤ))) := by
            rw [hcomm.eq, zpow_natCast]; simp only [mul_assoc]
      _ = (nuComm genA genB) ^ ((α : ℤ) * emFunc m r (β + 1 : ℕ)) *
            (nuComm genA genA) ^
              (((r : ℤ) - 1) * ∑ i ∈ Finset.range (β + 1), (Nat.choose (α * r ^ i) 2 : ℤ)) := by
            rw [← zpow_add, hexp_ab, ← zpow_add, ← mul_add, Finset.sum_range_succ]

private lemma sum_Ico_one_choose_pow_eq_sum_range (r β : ℕ) :
    (∑ i ∈ Finset.Ico 1 β, (Nat.choose (r ^ i) 2 : ℤ)) =
      ∑ i ∈ Finset.range β, (Nat.choose (r ^ i) 2 : ℤ) := by
  induction β with
  | zero => simp
  | succ β ih =>
    rcases Nat.eq_zero_or_pos β with rfl | hpos
    · simp
    · rw [Finset.sum_Ico_succ_top hpos, Finset.sum_range_succ, ih]

/-- Right-power expansion $[a, (b^\beta)^\varphi] = [a, b^\varphi]^{E_m(r, \beta)}
[a, a^\varphi]^{(r - 1) \sum_{i = 1}^{\beta - 1} \binom{r^i}{2}}$ in $\nu(G)$ for
$G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genA_genB_pow {m n r s : ℕ} (β : ℕ) :
    nuComm (genA : MetacyclicGroup m n r s) (genB ^ β) =
      (nuComm genA genB) ^ emFunc m r β *
        (nuComm genA genA) ^
          (((r : ℤ) - 1) * ∑ i ∈ Finset.Ico 1 β, (Nat.choose (r ^ i) 2 : ℤ)) := by
  have h := nuComm_genA_pow_genB_pow (m := m) (n := n) (r := r) (s := s) 1 β
  simpa [sum_Ico_one_choose_pow_eq_sum_range] using h

private lemma zpow_eq_of_sub_dvd {H : Type*} [Group H] {z : H} {d x y : ℤ}
    (hz : z ^ d = 1) (hdvd : d ∣ x - y) : z ^ x = z ^ y := by
  obtain ⟨c, hc⟩ := hdvd
  rw [show x = y + d * c by linarith, zpow_add, zpow_mul, hz, one_zpow, mul_one]

private lemma sub_one_dvd_pow_sub_one (q : ℤ) (β : ℕ) : (q - 1) ∣ q ^ β - 1 := by
  induction β with
  | zero => simp
  | succ β ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨q * c + 1, by rw [pow_succ']; linear_combination q * hc⟩

private lemma sub_one_dvd_emFunc_sub_natCast (m : ℕ) (q : ℤ) (β : ℕ) :
    (q - 1) ∣ emFunc m q β - (β : ℤ) := by
  rw [emFunc_natCast]
  induction β with
  | zero => simp
  | succ β ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      show (∑ i ∈ Finset.range β, q ^ i) + q ^ β - ((β : ℤ) + 1) =
        (∑ i ∈ Finset.range β, q ^ i - (β : ℤ)) + (q ^ β - 1) by ring]
    exact dvd_add ih (sub_one_dvd_pow_sub_one q β)

private lemma swap_cancel_nuComm_genA_self {m n r s : ℕ}
    {X Y : NuGroup (MetacyclicGroup m n r s)} {E K : ℤ}
    (hprod : X * Y = (nuComm genA genB * nuComm genB genA) ^ E)
    (hX : X = (nuComm genA genB) ^ E * (nuComm genA genA) ^ K) :
    Y = (nuComm genB genA) ^ E * (nuComm genA genA) ^ (-K) := by
  have hcomm_ab : Commute (nuComm (genA : MetacyclicGroup m n r s) genB) (nuComm genB genA) :=
    nuComm_mul_nuComm_swap_comm genA genB
  have hcent := commute_of_center
    (Subgroup.zpow_mem _ (nuComm_self_mem_center (genA : MetacyclicGroup m n r s)) (-K))
    ((nuComm genB genA) ^ E)
  rw [hX, hcomm_ab.mul_zpow, mul_assoc] at hprod
  have hY : (nuComm (genA : MetacyclicGroup m n r s) genA) ^ K * Y = (nuComm genB genA) ^ E :=
    mul_left_cancel hprod
  calc
    Y = ((nuComm genA genA) ^ K)⁻¹ * ((nuComm genA genA) ^ K * Y) := by group
    _ = (nuComm genA genA) ^ (-K) * (nuComm genB genA) ^ E := by rw [hY, ← zpow_neg]
    _ = (nuComm genB genA) ^ E * (nuComm genA genA) ^ (-K) := hcent.eq

/-- Conjugation expansion $[b, a^\varphi]^{a^\alpha} = [b, a^\varphi]
[a, a^\varphi]^{\alpha(1 - r)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem rconj_nuComm_genB_genA_genA_pow {m n r s : ℕ} (α : ℕ) :
    rconj (nuComm (genB : MetacyclicGroup m n r s) genA) (NuGroup.inlHom (genA ^ α)) =
      nuComm genB genA * (nuComm genA genA) ^ ((α : ℤ) * (1 - (r : ℤ))) := by
  have hprod : rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (genA ^ α)) *
      rconj (nuComm genB genA) (NuGroup.inlHom (genA ^ α)) =
        (nuComm genA genB * nuComm genB genA) ^ (1 : ℤ) := by
    rw [← rconj_mul_left, rconj_eq_self_of_center (nuComm_mul_nuComm_swap_mem_center genA genB),
      zpow_one]
  have hX : rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (genA ^ α)) =
      (nuComm genA genB) ^ (1 : ℤ) * (nuComm genA genA) ^ ((α : ℤ) * ((r : ℤ) - 1)) := by
    rw [zpow_one, rconj_nuComm_genA_genB_genA_pow]
  have h := swap_cancel_nuComm_genA_self hprod hX
  rw [zpow_one, show -((α : ℤ) * ((r : ℤ) - 1)) = (α : ℤ) * (1 - (r : ℤ)) by ring] at h
  exact h

/-- Right-power expansion $[b, (a^\alpha)^\varphi] = [b, a^\varphi]^\alpha
[a, a^\varphi]^{\binom{\alpha}{2}(1 - r)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genB_genA_pow {m n r s : ℕ} (α : ℕ) :
    nuComm (genB : MetacyclicGroup m n r s) (genA ^ α) =
      (nuComm genB genA) ^ α * (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * (1 - (r : ℤ))) := by
  have hprod : nuComm ((genA : MetacyclicGroup m n r s) ^ α) genB * nuComm genB (genA ^ α) =
      (nuComm genA genB * nuComm genB genA) ^ (α : ℤ) := by
    rw [← symNuHom_apply genB (genA ^ α), map_pow, symNuHom_apply, zpow_natCast]
  have hX : nuComm ((genA : MetacyclicGroup m n r s) ^ α) genB =
      (nuComm genA genB) ^ (α : ℤ) * (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1)) :=
    by rw [zpow_natCast, nuComm_genA_pow_genB]
  have h := swap_cancel_nuComm_genA_self hprod hX
  rw [zpow_natCast, show -((Nat.choose α 2 : ℤ) * ((r : ℤ) - 1)) =
    (Nat.choose α 2 : ℤ) * (1 - (r : ℤ)) by ring] at h
  exact h

/-- Equivalent right-commutator form $[b, (a^\varphi)^\alpha] = [b, a^\varphi]^\alpha
[a, a^\varphi]^{\binom{\alpha}{2}(1 - r)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem rcomm_inlHom_genB_inrHom_genA_pow {m n r s : ℕ} (α : ℕ) :
    rcomm (NuGroup.inlHom (genB : MetacyclicGroup m n r s)) ((NuGroup.inrHom genA) ^ α) =
      (nuComm genB genA) ^ α * (nuComm genA genA) ^ ((Nat.choose α 2 : ℤ) * (1 - (r : ℤ))) := by
  rw [← map_pow, ← nuComm_def, nuComm_genB_genA_pow]

/-- Conjugation expansion $[b, a^\varphi]^{b^\beta} = [b, a^\varphi]^{r^\beta}
[a, a^\varphi]^{\binom{r^\beta}{2}(1 - r)}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem rconj_nuComm_genB_genA_genB_pow {m n r s : ℕ} (β : ℕ) :
    rconj (nuComm (genB : MetacyclicGroup m n r s) genA) (NuGroup.inlHom (genB ^ β)) =
      (nuComm genB genA) ^ (r ^ β) *
        (nuComm genA genA) ^ ((Nat.choose (r ^ β) 2 : ℤ) * (1 - (r : ℤ))) := by
  have hpow : (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^
      ((r ^ β : ℕ) : ℤ) = nuComm genA genB * nuComm genB genA := by
    rw [← zpow_one (nuComm genA genB * nuComm genB genA)]
    exact zpow_eq_of_sub_dvd nuComm_genA_genB_mul_swap_zpow_sub_one_eq_one
      (by simpa using sub_one_dvd_pow_sub_one (r : ℤ) β)
  have hprod : rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (genB ^ β)) *
      rconj (nuComm genB genA) (NuGroup.inlHom (genB ^ β)) =
        (nuComm genA genB * nuComm genB genA) ^ ((r ^ β : ℕ) : ℤ) := by
    rw [← rconj_mul_left, rconj_eq_self_of_center (nuComm_mul_nuComm_swap_mem_center genA genB),
      hpow]
  have hX : rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom (genB ^ β)) =
      (nuComm genA genB) ^ ((r ^ β : ℕ) : ℤ) *
        (nuComm genA genA) ^ ((Nat.choose (r ^ β) 2 : ℤ) * ((r : ℤ) - 1)) := by
    rw [zpow_natCast, rconj_nuComm_genA_genB_genB_pow]
  have h := swap_cancel_nuComm_genA_self hprod hX
  rw [zpow_natCast, show -((Nat.choose (r ^ β) 2 : ℤ) * ((r : ℤ) - 1)) =
    (Nat.choose (r ^ β) 2 : ℤ) * (1 - (r : ℤ)) by ring] at h
  exact h

/-- Conjugation expansion $[b, (a^\alpha)^\varphi]^{b^\beta} = [b, a^\varphi]^{\alpha r^\beta}
[a, a^\varphi]^{(1 - r) \binom{\alpha r^\beta}{2}}$ in $\nu(G)$ for $G = g(a, b; m, n, r, s)$. -/
theorem rconj_nuComm_genB_genA_pow_genB_pow {m n r s : ℕ} (α β : ℕ) :
    rconj (nuComm (genB : MetacyclicGroup m n r s) (genA ^ α)) (NuGroup.inlHom (genB ^ β)) =
      (nuComm genB genA) ^ (α * r ^ β) *
        (nuComm genA genA) ^ ((1 - (r : ℤ)) * (Nat.choose (α * r ^ β) 2 : ℤ)) := by
  have hpow : (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^
      ((α * r ^ β : ℕ) : ℤ) = (nuComm genA genB * nuComm genB genA) ^ α := by
    rw [← zpow_natCast _ α]
    refine zpow_eq_of_sub_dvd nuComm_genA_genB_mul_swap_zpow_sub_one_eq_one ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      show (α : ℤ) * (r : ℤ) ^ β - (α : ℤ) = (α : ℤ) * ((r : ℤ) ^ β - 1) by ring]
    exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one (r : ℤ) β) (α : ℤ)
  have hprod :
      rconj (nuComm ((genA : MetacyclicGroup m n r s) ^ α) genB) (NuGroup.inlHom (genB ^ β)) *
        rconj (nuComm genB (genA ^ α)) (NuGroup.inlHom (genB ^ β)) =
          (nuComm genA genB * nuComm genB genA) ^ ((α * r ^ β : ℕ) : ℤ) := by
    rw [← rconj_mul_left, ← symNuHom_apply genB (genA ^ α), map_pow, symNuHom_apply,
      rconj_eq_self_of_center (Subgroup.pow_mem _ (nuComm_mul_nuComm_swap_mem_center genA genB) α),
      hpow]
  have hX :
      rconj (nuComm ((genA : MetacyclicGroup m n r s) ^ α) genB) (NuGroup.inlHom (genB ^ β)) =
        (nuComm genA genB) ^ ((α * r ^ β : ℕ) : ℤ) *
          (nuComm genA genA) ^ (((r : ℤ) - 1) * (Nat.choose (α * r ^ β) 2 : ℤ)) := by
    rw [zpow_natCast, rconj_nuComm_genA_pow_genB_genB_pow]
  have h := swap_cancel_nuComm_genA_self hprod hX
  rw [zpow_natCast, show -(((r : ℤ) - 1) * (Nat.choose (α * r ^ β) 2 : ℤ)) =
    (1 - (r : ℤ)) * (Nat.choose (α * r ^ β) 2 : ℤ) by ring] at h
  exact h

/-- Mixed-power expansion $[b^\beta, (a^\alpha)^\varphi] = [b, a^\varphi]^{\alpha E_m(r, \beta)}
[a, a^\varphi]^{(1 - r) \sum_{i = 0}^{\beta - 1} \binom{\alpha r^i}{2}}$ in $\nu(G)$ for
$G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genB_pow_genA_pow {m n r s : ℕ} (α β : ℕ) :
    nuComm ((genB : MetacyclicGroup m n r s) ^ β) (genA ^ α) =
      (nuComm genB genA) ^ ((α : ℤ) * emFunc m r β) *
        (nuComm genA genA) ^
          ((1 - (r : ℤ)) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ)) := by
  have hpow : (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^
      ((α : ℤ) * emFunc m r β) = (nuComm genA genB * nuComm genB genA) ^ (α * β) := by
    rw [← zpow_natCast _ (α * β)]
    refine zpow_eq_of_sub_dvd nuComm_genA_genB_mul_swap_zpow_sub_one_eq_one ?_
    rw [Nat.cast_mul, show (α : ℤ) * emFunc m r β - (α : ℤ) * (β : ℤ) =
      (α : ℤ) * (emFunc m r β - (β : ℤ)) by ring]
    exact dvd_mul_of_dvd_right (sub_one_dvd_emFunc_sub_natCast m r β) (α : ℤ)
  have hprod : nuComm ((genA : MetacyclicGroup m n r s) ^ α) (genB ^ β) *
      nuComm (genB ^ β) (genA ^ α) =
        (nuComm genA genB * nuComm genB genA) ^ ((α : ℤ) * emFunc m r β) := by
    rw [← symNuHom_apply (genB ^ β) (genA ^ α), map_pow, symNuHom_apply,
      nuComm_mul_nuComm_swap_comm genA (genB ^ β), ← symNuHom_apply genA (genB ^ β), map_pow,
      symNuHom_apply, nuComm_mul_nuComm_swap_comm genB genA, ← pow_mul, mul_comm β α, hpow]
  have h := swap_cancel_nuComm_genA_self hprod
    (nuComm_genA_pow_genB_pow (m := m) (n := n) (r := r) (s := s) α β)
  rw [show -(((r : ℤ) - 1) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ)) =
    (1 - (r : ℤ)) * ∑ i ∈ Finset.range β, (Nat.choose (α * r ^ i) 2 : ℤ) by ring] at h
  exact h

/-- Left-power expansion $[b^\beta, a^\varphi] = [b, a^\varphi]^{E_m(r, \beta)}
[a, a^\varphi]^{(1 - r) \sum_{i = 1}^{\beta - 1} \binom{r^i}{2}}$ in $\nu(G)$ for
$G = g(a, b; m, n, r, s)$. -/
theorem nuComm_genB_pow_genA {m n r s : ℕ} (β : ℕ) :
    nuComm ((genB : MetacyclicGroup m n r s) ^ β) genA =
      (nuComm genB genA) ^ emFunc m r β *
        (nuComm genA genA) ^
          ((1 - (r : ℤ)) * ∑ i ∈ Finset.Ico 1 β, (Nat.choose (r ^ i) 2 : ℤ)) := by
  have h := nuComm_genB_pow_genA_pow (m := m) (n := n) (r := r) (s := s) 1 β
  simpa [sum_Ico_one_choose_pow_eq_sum_range] using h

/-! ### 3. Parity Expansion of $[b, b^\varphi]^n$ Relative to $s$ -/

private lemma choose_two_mul_two (s : ℕ) : Nat.choose s 2 * 2 = s * (s - 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.choose_succ_succ s 1, Nat.choose_one_right, add_mul, ih]
    rcases s with _ | s
    · simp
    · simp; ring

private lemma dvd_choose_two_mul_of_not_two_dvd {m r s : ℕ}
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (hs : ¬ 2 ∣ s) :
    (m : ℤ) ∣ (Nat.choose s 2 : ℤ) * ((r : ℤ) - 1) := by
  let q := s / 2
  have hchoose : Nat.choose s 2 = s * q := Nat.mul_right_cancel zero_lt_two <| by
    rw [choose_two_mul_two, show s - 1 = 2 * q by omega]; ring
  rw [hchoose, Nat.cast_mul, show (s : ℤ) * (q : ℤ) * ((r : ℤ) - 1) =
    (q : ℤ) * ((s : ℤ) * ((r : ℤ) - 1)) by ring]
  exact dvd_mul_of_dvd_right hsr (q : ℤ)

private lemma even_choose_two_of_four_dvd {s : ℕ} (hs : 4 ∣ s) : 2 ∣ Nat.choose s 2 := by
  obtain ⟨q, rfl⟩ := hs
  rcases q with _ | q
  · simp
  · refine ⟨(q + 1) * (4 * q + 3), Nat.mul_right_cancel zero_lt_two ?_⟩
    rw [choose_two_mul_two, show 4 * (q + 1) - 1 = 4 * q + 3 by omega]; ring

private lemma odd_choose_two_of_two_dvd_not_four_dvd {s : ℕ} (hs2 : 2 ∣ s) (hs4 : ¬ 4 ∣ s) :
    ∃ c : ℕ, Nat.choose s 2 = 2 * c + 1 := by
  obtain ⟨t, rfl⟩ := hs2
  let q := t / 2
  have ht_eq : t = 2 * q + 1 := by omega
  refine ⟨4 * q * q + 3 * q, Nat.mul_right_cancel zero_lt_two ?_⟩
  rw [choose_two_mul_two, ht_eq, show 2 * (2 * q + 1) - 1 = 4 * q + 1 by omega]; ring

/-- When $m \mid s(r - 1)$ and either $2 \nmid s$ or $4 \mid s$, the generator $[b, b^\varphi]$ in
$\nu(G)$ satisfies $[b, b^\varphi]^n = [a, b^\varphi]^s = [b, a^\varphi]^s$. -/
theorem nuComm_genB_self_pow_n_of_not_two_dvd_or_four_dvd {m n r s : ℕ}
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (hs : ¬ 2 ∣ s ∨ 4 ∣ s) :
    (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n = (nuComm genA genB) ^ s ∧
      (nuComm (genA : MetacyclicGroup m n r s) genB) ^ s = (nuComm genB genA) ^ s := by
  have haa_zero :
      (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((Nat.choose s 2 : ℤ) * ((r : ℤ) - 1)) =
        1 := by
    rcases hs with hnot2 | h4
    · obtain ⟨c, hc⟩ := dvd_choose_two_mul_of_not_two_dvd hsr hnot2
      rw [hc, zpow_mul, zpow_natCast, nuComm_genA_self_pow_m, one_zpow]
    · obtain ⟨c, hc⟩ := even_choose_two_of_four_dvd h4
      rw [hc, show ((2 * c : ℕ) : ℤ) * ((r : ℤ) - 1) = (2 * ((r : ℤ) - 1)) * (c : ℤ) by
        push_cast; ring, zpow_mul, nuComm_genA_self_zpow_two_mul_sub_one, one_zpow]
  have haa_neg :
      (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((Nat.choose s 2 : ℤ) * (1 - (r : ℤ))) =
        1 := by
    rw [show (Nat.choose s 2 : ℤ) * (1 - (r : ℤ)) = -((Nat.choose s 2 : ℤ) * ((r : ℤ) - 1)) by
      ring, zpow_neg, haa_zero, inv_one]
  have h1 : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n = (nuComm genA genB) ^ s := by
    rw [← nuComm_pow_self_left, genB_pow_n, nuComm_genA_pow_genB, haa_zero, mul_one]
  have h2 : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n = (nuComm genB genA) ^ s := by
    rw [← nuComm_pow_self_right, genB_pow_n, nuComm_genB_genA_pow, haa_neg, mul_one]
  exact ⟨h1, h1.symm.trans h2⟩

/-- When $2 \parallel s$ (that is, $2 \mid s$ and $4 \nmid s$), the generator $[b, b^\varphi]$ in
$\nu(G)$ satisfies $[b, b^\varphi]^n = [a, b^\varphi]^s [a, a^\varphi]^{r - 1} =
[b, a^\varphi]^s [a, a^\varphi]^{1 - r}$ unconditionally. -/
theorem nuComm_genB_self_pow_n_of_two_dvd_not_four_dvd {m n r s : ℕ} (hs : 2 ∣ s ∧ ¬ 4 ∣ s) :
    (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n =
        (nuComm genA genB) ^ s * (nuComm genA genA) ^ ((r : ℤ) - 1) ∧
      (nuComm (genA : MetacyclicGroup m n r s) genB) ^ s * (nuComm genA genA) ^ ((r : ℤ) - 1) =
        (nuComm genB genA) ^ s * (nuComm genA genA) ^ (1 - (r : ℤ)) := by
  obtain ⟨c, hc⟩ := odd_choose_two_of_two_dvd_not_four_dvd hs.1 hs.2
  have haa_pos :
      (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((Nat.choose s 2 : ℤ) * ((r : ℤ) - 1)) =
        (nuComm genA genA) ^ ((r : ℤ) - 1) := by
    rw [hc, show ((2 * c + 1 : ℕ) : ℤ) * ((r : ℤ) - 1) =
      (2 * ((r : ℤ) - 1)) * (c : ℤ) + ((r : ℤ) - 1) by push_cast; ring,
      zpow_add, zpow_mul, nuComm_genA_self_zpow_two_mul_sub_one, one_zpow, one_mul]
  have haa_neg :
      (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((Nat.choose s 2 : ℤ) * (1 - (r : ℤ))) =
        (nuComm genA genA) ^ (1 - (r : ℤ)) := by
    rw [show (Nat.choose s 2 : ℤ) * (1 - (r : ℤ)) = -((Nat.choose s 2 : ℤ) * ((r : ℤ) - 1)) by
      ring, zpow_neg, haa_pos, ← zpow_neg, show -((r : ℤ) - 1) = 1 - (r : ℤ) by ring]
  have h1 : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n =
      (nuComm genA genB) ^ s * (nuComm genA genA) ^ ((r : ℤ) - 1) := by
    rw [← nuComm_pow_self_left, genB_pow_n, nuComm_genA_pow_genB, haa_pos]
  have h2 : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n =
      (nuComm genB genA) ^ s * (nuComm genA genA) ^ (1 - (r : ℤ)) := by
    rw [← nuComm_pow_self_right, genB_pow_n, nuComm_genB_genA_pow, haa_neg]
  exact ⟨h1, h1.symm.trans h2⟩

/-- Combined piecewise characterization of $[b, b^\varphi]^n$ in $\nu(G)$ across both $2$-adic
valuation cases on $s$ when $m \mid s(r - 1)$. -/
theorem nuComm_genB_self_pow_n_ite {m n r s : ℕ}
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n =
        (if 2 ∣ s ∧ ¬ 4 ∣ s then
          (nuComm genA genB) ^ s * (nuComm genA genA) ^ ((r : ℤ) - 1)
        else (nuComm genA genB) ^ s) ∧
      (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n =
        (if 2 ∣ s ∧ ¬ 4 ∣ s then
          (nuComm genB genA) ^ s * (nuComm genA genA) ^ (1 - (r : ℤ))
        else (nuComm genB genA) ^ s) := by
  by_cases hs : 2 ∣ s ∧ ¬ 4 ∣ s
  · obtain ⟨h1, h2⟩ := nuComm_genB_self_pow_n_of_two_dvd_not_four_dvd
      (m := m) (n := n) (r := r) hs
    simp only [hs, not_false_eq_true, and_self, ↓reduceIte]
    exact ⟨h1, h1.trans h2⟩
  · have hor : ¬ 2 ∣ s ∨ 4 ∣ s := by
      by_cases h2 : 2 ∣ s
      · exact Or.inr (Classical.not_not.mp fun h4 ↦ hs ⟨h2, h4⟩)
      · exact Or.inl h2
    obtain ⟨h1, h2⟩ := nuComm_genB_self_pow_n_of_not_two_dvd_or_four_dvd (n := n) hsr hor
    simp only [hs, ↓reduceIte]
    exact ⟨h1, h1.trans h2⟩

/-! ### 4. Diagonal Identities and Generator Order Bounds for Odd $m$ -/

private lemma zpow_eq_one_iff_pow_natAbs_eq_one {H : Type*} [Group H] (x : H) (z : ℤ) :
    x ^ z = 1 ↔ x ^ z.natAbs = 1 := by
  cases z <;> simp

private lemma div_dvd_div_of_dvd {d a b : ℕ} (hd : 0 < d) (hda : d ∣ a) (hdb : d ∣ b)
    (hab : a ∣ b) : (a / d) ∣ (b / d) := by
  have hmul : d * (a / d) ∣ d * (b / d) := by
    rwa [Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb]
  exact Nat.dvd_of_mul_dvd_mul_left hd hmul

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the diagonal generator
$[a, a^\varphi]$ has finite order in $\nu(G)$. -/
theorem isOfFinOrder_nuComm_genA_self {m n r s : ℕ} (hodd : Odd m) :
    IsOfFinOrder (nuComm (genA : MetacyclicGroup m n r s) genA) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hodd.pos, nuComm_genA_self_pow_m⟩

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the order of
$[a, a^\varphi]$ in $\nu(G)$ divides $\gcd(m, |r - 1|)$. -/
theorem orderOf_nuComm_genA_self_dvd {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (nuComm (genA : MetacyclicGroup m n r s) genA) ∣
      Nat.gcd m ((r : ℤ) - 1).natAbs := by
  have hord := orderOf_abelianization_genA hodd.pos hn hrn hsr
  have hodd_ab : Odd (orderOf (Group.Abelianization.of (genA : MetacyclicGroup m n r s))) := by
    rw [hord]; exact Odd.of_dvd_nat hodd (Nat.gcd_dvd_left m _)
  simpa [hord] using orderOf_nuComm_self_dvd_of_odd hodd_ab

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd,
$[a, a^\varphi]^{\gcd(m, |r - 1|)} = 1$. -/
theorem nuComm_genA_self_pow_gcd_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ Nat.gcd m ((r : ℤ) - 1).natAbs = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_nuComm_genA_self_dvd hodd hn hrn hsr)

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd,
$[a, a^\varphi]^{r - 1} = 1$. -/
theorem nuComm_genA_self_zpow_sub_one_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ ((r : ℤ) - 1) = 1 := by
  rw [zpow_eq_one_iff_pow_natAbs_eq_one, ← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_nuComm_genA_self_dvd hodd hn hrn hsr).trans (Nat.gcd_dvd_right m _)

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd,
$[a, a^\varphi]^{1 - r} = 1$. -/
theorem nuComm_genA_self_zpow_one_sub_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genA) ^ (1 - (r : ℤ)) = 1 := by
  rw [← nuComm_genA_self_zpow_sub_one_eq]
  exact nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr

/-- When $m$ is odd, both $a$ and $a^\varphi$ centralize $[a, b^\varphi]$ in $\nu(G)$:
$[a, b^\varphi]^a = [a, b^\varphi]$ and $[a, b^\varphi]^{a^\varphi} = [a, b^\varphi]$. -/
theorem rconj_nuComm_genA_genB_genA_eq_self {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom genA) =
        nuComm genA genB ∧
      rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inrHom genA) =
        nuComm genA genB := by
  have hinl : rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom genA) =
      nuComm genA genB := by
    simpa [nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr] using
      rconj_nuComm_genA_genB_genA_pow (m := m) (n := n) (r := r) (s := s) 1
  exact ⟨hinl, by rwa [rconj_nuComm_inr, ← rconj_nuComm_inl]⟩

/-- When $m$ is odd, right conjugation of $[a, b^\varphi]$ by either $b$ or $b^\varphi$ raises it
to the $r$-th power: $[a, b^\varphi]^b = [a, b^\varphi]^r = [a, b^\varphi]^{b^\varphi}$. -/
theorem rconj_nuComm_genA_genB_genB_eq_pow_r {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom genB) =
        (nuComm genA genB) ^ r ∧
      rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inrHom genB) =
        (nuComm genA genB) ^ r := by
  have haa1 := nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr
  have hinl : rconj (nuComm (genA : MetacyclicGroup m n r s) genB) (NuGroup.inlHom genB) =
      (nuComm genA genB) ^ r := by
    have h := rconj_nuComm_genA_genB_genB_pow (m := m) (n := n) (r := r) (s := s) 1
    simp only [pow_one] at h
    rw [mul_comm (Nat.choose r 2 : ℤ), zpow_mul, haa1, one_zpow, mul_one] at h
    exact h
  exact ⟨hinl, by rwa [rconj_nuComm_inr, ← rconj_nuComm_inl]⟩

/-- Diagonal subgroup relation $[a, b^\varphi]^s = [b, a^\varphi]^s = [b, b^\varphi]^n \in
\Delta(G)$ for a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd. -/
theorem nuComm_genA_genB_pow_s_eq {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB) ^ s = (nuComm genB genA) ^ s ∧
      (nuComm (genB : MetacyclicGroup m n r s) genA) ^ s = (nuComm genB genB) ^ n ∧
      (nuComm (genA : MetacyclicGroup m n r s) genB) ^ s ∈
        deltaSubgroup (MetacyclicGroup m n r s) := by
  have haa_pos := nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr
  have haa_neg := nuComm_genA_self_zpow_one_sub_eq_one hodd hn hrn hsr
  have hb_ab : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n = (nuComm genA genB) ^ s := by
    rw [← nuComm_pow_self_left, genB_pow_n, nuComm_genA_pow_genB, mul_comm (Nat.choose s 2 : ℤ),
      zpow_mul, haa_pos, one_zpow, mul_one]
  have hb_ba : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n = (nuComm genB genA) ^ s := by
    rw [← nuComm_pow_self_right, genB_pow_n, nuComm_genB_genA_pow, mul_comm (Nat.choose s 2 : ℤ),
      zpow_mul, haa_neg, one_zpow, mul_one]
  exact ⟨hb_ab.symm.trans hb_ba, hb_ba.symm,
    hb_ab ▸ Subgroup.pow_mem _ (nuComm_self_mem_deltaSubgroup genB) n⟩

/-- Diagonal subgroup relation $[a, b^\varphi]^{E_m(r, n)} = [b, a^\varphi]^{E_m(r, n)} =
[a, a^\varphi]^s \in \Delta(G)$ for a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$
odd. -/
theorem nuComm_genA_genB_zpow_emFunc_n_eq {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB) ^ emFunc m r n =
        (nuComm genB genA) ^ emFunc m r n ∧
      (nuComm (genB : MetacyclicGroup m n r s) genA) ^ emFunc m r n = (nuComm genA genA) ^ s ∧
      (nuComm (genA : MetacyclicGroup m n r s) genB) ^ emFunc m r n ∈
        deltaSubgroup (MetacyclicGroup m n r s) := by
  have haa_pos := nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr
  have haa_neg := nuComm_genA_self_zpow_one_sub_eq_one hodd hn hrn hsr
  have hab : (nuComm (genA : MetacyclicGroup m n r s) genB) ^ emFunc m r n =
      (nuComm genA genA) ^ s := by
    have h := nuComm_genA_genB_pow (m := m) (n := n) (r := r) (s := s) n
    rw [genB_pow_n, nuComm_pow_self_right, zpow_mul, haa_pos, one_zpow, mul_one] at h
    exact h.symm
  have hba : (nuComm (genB : MetacyclicGroup m n r s) genA) ^ emFunc m r n =
      (nuComm genA genA) ^ s := by
    have h := nuComm_genB_pow_genA (m := m) (n := n) (r := r) (s := s) n
    rw [genB_pow_n, nuComm_pow_self_left, zpow_mul, haa_neg, one_zpow, mul_one] at h
    exact h.symm
  exact ⟨hab.trans hba.symm, hba, hab ▸ Subgroup.pow_mem _ (nuComm_self_mem_deltaSubgroup genA) s⟩

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the generator
$[a, b^\varphi]$ satisfies $[a, b^\varphi]^m = 1$. -/
theorem nuComm_genA_genB_pow_m_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB) ^ m = 1 := by
  have haa_pos := nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr
  have h := nuComm_genA_pow_genB (m := m) (n := n) (r := r) (s := s) m
  rw [genA_pow_m, nuComm_one_left, mul_comm (Nat.choose m 2 : ℤ), zpow_mul, haa_pos, one_zpow,
    mul_one] at h
  exact h.symm

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the generator
$[a, b^\varphi]$ satisfies $[a, b^\varphi]^{E_m(r, o(b))} = 1$. -/
theorem nuComm_genA_genB_zpow_emFunc_orderOf_genB_eq_one {m n r s : ℕ} (hodd : Odd m)
    (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB) ^
      emFunc m r (orderOf (genB : MetacyclicGroup m n r s)) = 1 := by
  have haa_pos := nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr
  have h := nuComm_genA_genB_pow (m := m) (n := n) (r := r) (s := s)
    (orderOf (genB : MetacyclicGroup m n r s))
  rw [pow_orderOf_eq_one, nuComm_one_right, zpow_mul, haa_pos, one_zpow, mul_one] at h
  exact h.symm

private lemma orderOf_nuComm_genB_self_dvd_mul_metacyclicK {m n r s : ℕ} (hodd : Odd m)
    (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (nuComm (genB : MetacyclicGroup m n r s) genB) ∣ n * metacyclicK m n r s := by
  have hm : 0 < m := hodd.pos
  let d := Nat.gcd m s
  let l := Nat.lcm s ((r : ℤ) - 1).natAbs
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s hm
  have hq_dvd : (Nat.gcd m l / d) ∣ (l / d) :=
    div_dvd_div_of_dvd hd_pos
      (Nat.dvd_gcd (Nat.gcd_dvd_left m s) ((Nat.gcd_dvd_right m s).trans (Nat.dvd_lcm_left s _)))
      ((Nat.gcd_dvd_right m s).trans (Nat.dvd_lcm_left s _)) (Nat.gcd_dvd_right m l)
  have hob'_dvd : orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)) ∣ n * (l / d)
    := by
    rw [orderOf_abelianization_genB hm hn hrn hsr]
    exact Nat.mul_dvd_mul_left n hq_dvd
  have hdvd1 : orderOf (nuComm (genB : MetacyclicGroup m n r s) genB) ∣ n * (m / d) := by
    rw [← orderOf_genB hm hn hrn hsr, orderOf_dvd_iff_pow_eq_one, ← nuComm_pow_self_left,
      pow_orderOf_eq_one, nuComm_one_left]
  have hdvd2 : orderOf (nuComm (genB : MetacyclicGroup m n r s) genB) ∣ n * (2 * (l / d)) := by
    refine ((orderOf_nuComm_self_dvd_gcd genB).trans (Nat.gcd_dvd_right _ _)).trans ?_
    rw [show n * (2 * (l / d)) = 2 * (n * (l / d)) by ring]
    exact Nat.mul_dvd_mul_left 2 hob'_dvd
  have hdvd3 : orderOf (nuComm (genB : MetacyclicGroup m n r s) genB) ∣ n * (n * (l / d) ^ 2) := by
    refine ((orderOf_nuComm_self_dvd_gcd genB).trans (Nat.gcd_dvd_left _ _)).trans ?_
    rw [show n * (n * (l / d) ^ 2) = (n * (l / d)) ^ 2 by ring]
    exact pow_dvd_pow_of_dvd hob'_dvd 2
  have hdvd4 : orderOf (nuComm (genB : MetacyclicGroup m n r s) genB) ∣
      n * (emFunc m r (metacyclicOrderB m n s)).natAbs := by
    have hs_eq := nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← hs_eq.2.1, ← hs_eq.1]
    have hE1 : (nuComm (genA : MetacyclicGroup m n r s) genB) ^
        (emFunc m r (metacyclicOrderB m n s)).natAbs = 1 := by
      rw [← zpow_eq_one_iff_pow_natAbs_eq_one, ← orderOf_genB_eq_metacyclicOrderB hm hn hrn hsr]
      exact nuComm_genA_genB_zpow_emFunc_orderOf_genB_eq_one hodd hn hrn hsr
    rw [← pow_mul, mul_comm s, pow_mul, hE1, one_pow]
  rw [metacyclicK_def]; dsimp only
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  exact Nat.dvd_gcd hdvd1 (Nat.dvd_gcd hdvd2 (Nat.dvd_gcd hdvd3 hdvd4))

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the diagonal generator
$[b, b^\varphi]$ satisfies $[b, b^\varphi]^{n k} = 1$, where $k = \mathrm{metacyclicK}(m, n, r, s)$.
-/
theorem nuComm_genB_self_pow_mul_metacyclicK_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genB : MetacyclicGroup m n r s) genB) ^ (n * metacyclicK m n r s) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_nuComm_genB_self_dvd_mul_metacyclicK hodd hn hrn hsr)

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the diagonal generator
$[b, b^\varphi]$ has finite order in $\nu(G)$. -/
theorem isOfFinOrder_nuComm_genB_self {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    IsOfFinOrder (nuComm (genB : MetacyclicGroup m n r s) genB) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨n * metacyclicK m n r s,
    Nat.mul_pos hn (metacyclicK_pos hodd.pos),
    nuComm_genB_self_pow_mul_metacyclicK_eq_one hodd hn hrn hsr⟩

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the order of
$[b, b^\varphi]$ in $\nu(G)$ divides $n \gcd(k, |r - 1|)$, where
$k = \mathrm{metacyclicK}(m, n, r, s)$. -/
theorem orderOf_nuComm_genB_self_dvd {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (nuComm (genB : MetacyclicGroup m n r s) genB) ∣
      n * Nat.gcd (metacyclicK m n r s) ((r : ℤ) - 1).natAbs := by
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd (orderOf_nuComm_genB_self_dvd_mul_metacyclicK hodd hn hrn hsr) ?_
  rw [orderOf_dvd_iff_pow_eq_one]
  have hs_eq := nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
  have hbn : (nuComm (genB : MetacyclicGroup m n r s) genB) ^ n = (nuComm genA genB) ^ s :=
    hs_eq.2.1.symm.trans hs_eq.1.symm
  have ha_m := nuComm_genA_genB_pow_m_eq_one hodd hn hrn hsr
  obtain ⟨c, hc⟩ := hsr
  have hzpow : ((nuComm (genB : MetacyclicGroup m n r s) genB) ^ n) ^ ((r : ℤ) - 1) = 1 := by
    rw [hbn, ← zpow_natCast (nuComm genA genB) s, ← zpow_mul, hc, zpow_mul, zpow_natCast, ha_m,
      one_zpow]
  rwa [zpow_eq_one_iff_pow_natAbs_eq_one, ← pow_mul] at hzpow

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd,
$[b, b^\varphi]^{n \gcd(k, |r - 1|)} = 1$, where $k = \mathrm{metacyclicK}(m, n, r, s)$. -/
theorem nuComm_genB_self_pow_mul_gcd_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genB : MetacyclicGroup m n r s) genB) ^
      (n * Nat.gcd (metacyclicK m n r s) ((r : ℤ) - 1).natAbs) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_nuComm_genB_self_dvd hodd hn hrn hsr)

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the generator
$[a, b^\varphi]$ satisfies $[a, b^\varphi]^{s k} = 1$, where $k = \mathrm{metacyclicK}(m, n, r, s)$.
-/
theorem nuComm_genA_genB_pow_mul_metacyclicK_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB) ^ (s * metacyclicK m n r s) = 1 := by
  have h := nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
  rw [pow_mul, h.1, h.2.1, ← pow_mul]
  exact nuComm_genB_self_pow_mul_metacyclicK_eq_one hodd hn hrn hsr

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the generator
$[a, b^\varphi]$ has finite order in $\nu(G)$. -/
theorem isOfFinOrder_nuComm_genA_genB {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    IsOfFinOrder (nuComm (genA : MetacyclicGroup m n r s) genB) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hodd.pos, nuComm_genA_genB_pow_m_eq_one hodd hn hrn hsr⟩

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the order of
$[a, b^\varphi]$ in $\nu(G)$ divides $\gcd(m, |E_m(r, o(b))|, s k)$, where
$k = \mathrm{metacyclicK}(m, n, r, s)$. -/
theorem orderOf_nuComm_genA_genB_dvd {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (nuComm (genA : MetacyclicGroup m n r s) genB) ∣
      Nat.gcd m (Nat.gcd (emFunc m r (orderOf (genB : MetacyclicGroup m n r s))).natAbs
        (s * metacyclicK m n r s)) := by
  refine Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr
    (nuComm_genA_genB_pow_m_eq_one hodd hn hrn hsr)) (Nat.dvd_gcd ?_ ?_)
  · rw [orderOf_dvd_iff_pow_eq_one, ← zpow_eq_one_iff_pow_natAbs_eq_one]
    exact nuComm_genA_genB_zpow_emFunc_orderOf_genB_eq_one hodd hn hrn hsr
  · exact orderOf_dvd_iff_pow_eq_one.mpr (nuComm_genA_genB_pow_mul_metacyclicK_eq_one
      hodd hn hrn hsr)

/-- Closed-form equivalent of `orderOf_nuComm_genA_genB_dvd` substituting
$\mathrm{metacyclicOrderB}(m, n, s)$ for $o(b)$. -/
theorem orderOf_nuComm_genA_genB_dvd_metacyclicOrderB {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (nuComm (genA : MetacyclicGroup m n r s) genB) ∣
      Nat.gcd m (Nat.gcd (emFunc m r (metacyclicOrderB m n s)).natAbs
        (s * metacyclicK m n r s)) := by
  rw [← orderOf_genB_eq_metacyclicOrderB hodd.pos hn hrn hsr]
  exact orderOf_nuComm_genA_genB_dvd hodd hn hrn hsr

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd,
$[a, b^\varphi]^{\gcd(m, |E_m(r, o(b))|, s k)} = 1$. -/
theorem nuComm_genA_genB_pow_gcd_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB) ^
      Nat.gcd m (Nat.gcd (emFunc m r (orderOf (genB : MetacyclicGroup m n r s))).natAbs
        (s * metacyclicK m n r s)) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_nuComm_genA_genB_dvd hodd hn hrn hsr)

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the central symmetrized
generator $[a, b^\varphi][b, a^\varphi]$ satisfies
$([a, b^\varphi][b, a^\varphi])^{E_m(r, o'(b))} = 1$. -/
theorem nuComm_genA_genB_mul_swap_zpow_emFunc_orderOf_abelianization_genB_eq_one {m n r s : ℕ}
    (hodd : Odd m) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m])
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^
      emFunc m r (orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s))) = 1 := by
  let ob' := orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s))
  have hmem : (genB : MetacyclicGroup m n r s) ^ ob' ∈
      _root_.commutator (MetacyclicGroup m n r s) := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  have h1 := nuComm_mul_nuComm_swap_eq_one_of_mem_commutator_right hmem genA
  have haa_pos := nuComm_genA_self_zpow_sub_one_eq_one hodd hn hrn hsr
  have haa_neg := nuComm_genA_self_zpow_one_sub_eq_one hodd hn hrn hsr
  have hcomm : Commute (nuComm (genA : MetacyclicGroup m n r s) genB) (nuComm genB genA) :=
    nuComm_mul_nuComm_swap_comm genA genB
  rw [nuComm_genA_genB_pow, nuComm_genB_pow_genA, zpow_mul, haa_pos, one_zpow, mul_one,
    zpow_mul, haa_neg, one_zpow, mul_one, ← hcomm.mul_zpow] at h1
  exact h1

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the central symmetrized
generator $[a, b^\varphi][b, a^\varphi]$ satisfies $([a, b^\varphi][b, a^\varphi])^{s k} = 1$, where
$k = \mathrm{metacyclicK}(m, n, r, s)$. -/
theorem nuComm_genA_genB_mul_swap_pow_mul_metacyclicK_eq_one {m n r s : ℕ} (hodd : Odd m)
    (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^
      (s * metacyclicK m n r s) = 1 := by
  have hcomm : Commute (nuComm (genA : MetacyclicGroup m n r s) genB) (nuComm genB genA) :=
    nuComm_mul_nuComm_swap_comm genA genB
  have hba_sk : (nuComm (genB : MetacyclicGroup m n r s) genA) ^ (s * metacyclicK m n r s) = 1 :=
    by
      rw [pow_mul, ← (nuComm_genA_genB_pow_s_eq hodd hn hrn hsr).1, ← pow_mul]
      exact nuComm_genA_genB_pow_mul_metacyclicK_eq_one hodd hn hrn hsr
  rw [hcomm.mul_pow, nuComm_genA_genB_pow_mul_metacyclicK_eq_one hodd hn hrn hsr, hba_sk, one_mul]

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the central symmetrized
generator $[a, b^\varphi][b, a^\varphi]$ has finite order in $\nu(G)$. -/
theorem isOfFinOrder_nuComm_genA_genB_mul_swap {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    IsOfFinOrder (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) := by
  refine isOfFinOrder_nuComm_mul_nuComm_swap (Or.inl (orderOf_pos_iff.mp ?_))
  rw [orderOf_abelianization_genA hodd.pos hn hrn hsr]
  exact Nat.gcd_pos_of_pos_left _ hodd.pos

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the order of
$[a, b^\varphi][b, a^\varphi]$ in $\nu(G)$ divides $\gcd(o'(a), o'(b), |E_m(r, o'(b))|, s k)$, where
$k = \mathrm{metacyclicK}(m, n, r, s)$. -/
theorem orderOf_nuComm_genA_genB_mul_swap_dvd {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ∣
      Nat.gcd (orderOf (Group.Abelianization.of (genA : MetacyclicGroup m n r s)))
        (Nat.gcd (orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)))
          (Nat.gcd
            (emFunc m r (orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)))).natAbs
            (s * metacyclicK m n r s))) := by
  have hab := orderOf_nuComm_mul_nuComm_swap_dvd_gcd (genA : MetacyclicGroup m n r s) genB
  refine Nat.dvd_gcd (hab.trans (Nat.gcd_dvd_left _ _))
    (Nat.dvd_gcd (hab.trans (Nat.gcd_dvd_right _ _)) (Nat.dvd_gcd ?_ ?_))
  · rw [orderOf_dvd_iff_pow_eq_one, ← zpow_eq_one_iff_pow_natAbs_eq_one]
    exact nuComm_genA_genB_mul_swap_zpow_emFunc_orderOf_abelianization_genB_eq_one hodd hn hrn hsr
  · exact orderOf_dvd_iff_pow_eq_one.mpr
      (nuComm_genA_genB_mul_swap_pow_mul_metacyclicK_eq_one hodd hn hrn hsr)

/-- Closed-form arithmetic equivalent of `orderOf_nuComm_genA_genB_mul_swap_dvd` with explicit
expressions for $o'(a)$ and $o'(b)$. -/
theorem orderOf_nuComm_genA_genB_mul_swap_dvd_closed {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
    let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
    orderOf (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ∣
      Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (emFunc m r ob').natAbs (s * metacyclicK m n r s))) := by
  dsimp only
  rw [← orderOf_abelianization_genA hodd.pos hn hrn hsr,
    ← orderOf_abelianization_genB hodd.pos hn hrn hsr]
  exact orderOf_nuComm_genA_genB_mul_swap_dvd hodd hn hrn hsr

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd,
$([a, b^\varphi][b, a^\varphi])^{\gcd(o'(a), o'(b), |E_m(r, o'(b))|, s k)} = 1$. -/
theorem nuComm_genA_genB_mul_swap_pow_gcd_eq_one {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (nuComm (genA : MetacyclicGroup m n r s) genB * nuComm genB genA) ^
      Nat.gcd (orderOf (Group.Abelianization.of (genA : MetacyclicGroup m n r s)))
        (Nat.gcd (orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)))
          (Nat.gcd
            (emFunc m r (orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)))).natAbs
            (s * metacyclicK m n r s))) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_nuComm_genA_genB_mul_swap_dvd hodd hn hrn hsr)

/-- Under Hölder's consistency conditions, the order $o'(b)$ in $G^{\mathrm{ab}}$ divides the order
$o(b)$ in $G = g(a, b; m, n, r, s)$. -/
theorem orderOf_abelianization_genB_dvd_orderOf_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)) ∣
      orderOf (genB : MetacyclicGroup m n r s) := by
  rw [orderOf_abelianization_genB hm hn hrn hsr, orderOf_genB hm hn hrn hsr]
  refine Nat.mul_dvd_mul_left n (div_dvd_div_of_dvd (Nat.gcd_pos_of_pos_left s hm) ?_
    (Nat.gcd_dvd_left m s) (Nat.gcd_dvd_left m _))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left m s) ((Nat.gcd_dvd_right m s).trans (Nat.dvd_lcm_left s _))

/-- Under Hölder's consistency conditions, the exponential sum $E_m(r, o'(b))$ divides
$E_m(r, o(b))$ in $\mathbb{Z}$. -/
theorem emFunc_orderOf_abelianization_genB_dvd_emFunc_orderOf_genB {m n r s : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    emFunc m r (orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s))) ∣
      emFunc m r (orderOf (genB : MetacyclicGroup m n r s)) := by
  obtain ⟨θ, hθ⟩ := orderOf_abelianization_genB_dvd_orderOf_genB hm hn hrn hsr
  rw [hθ, emFunc_natCast_mul]
  exact dvd_mul_right _ _

end MetacyclicGroup

end Papers.arxiv_2510_16178
