module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2502_03345.Cycles

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Transition Graphs, Power-of-Two Vanishing, Divisor Reduction, and Basic-Sequence Reduction

This module formalizes Section 2 (`main.tex`, lines 103–269,
and lines 228, 248, 411): the integer/natural Ducci map $\bar{D}$, power-of-two vanishing,
component disjointness and divisor projection via `ZMod.castHom`, the $\mathbb{Z}_6^3$ and
$\mathbb{Z}_{10}^3$ transition graphs, Lemma 1, and the
$\mathbb{Z}_3^{12}$ weakly $H$-closed example.

## Main declarations

- `Papers.arxiv_2502_03345.intMap`, `Papers.arxiv_2502_03345.natMap`: integer and natural-number
  Ducci maps $\bar{D}$
  with `_def`, `_apply`, nonnegativity, and mod-$2$ reduction.
- `Papers.arxiv_2502_03345.exists_map_iterate_pow_two_eq`,
  `Papers.arxiv_2502_03345.map_iterate_pow_two_mul_eq_zero`,
  `Papers.arxiv_2502_03345.cycleSubgroup_pow_two`, `Papers.arxiv_2502_03345.maxPer_pow_two`,
  `Papers.arxiv_2502_03345.isHClosed_pow_two`: power-of-two vanishing and $H$-closedness.
- `Papers.arxiv_2502_03345.disjoint_transitionComp_shiftZPow_of_not_mem`,
  `Papers.arxiv_2502_03345.castTuple`,
  `Papers.arxiv_2502_03345.IsWeaklyHClosed.of_dvd`, `Papers.arxiv_2502_03345.IsHClosed.of_dvd`,
  `Papers.arxiv_2502_03345.not_isWeaklyHClosed_of_not_isWeaklyHClosedSeq_basicTuple_dvd`:
  component
  disjointness and divisor reduction $m_1 \mid m$.
- `Papers.arxiv_2502_03345.map_zmod6_001`..`Papers.arxiv_2502_03345.map_zmod6_334`,
  `Papers.arxiv_2502_03345.disjoint_transitionComp_shiftZPow_basicTuple_zmod6`,
  `Papers.arxiv_2502_03345.not_isHClosed_6_3`,
  `Papers.arxiv_2502_03345.not_isWeaklyHClosed_6_3`: $\mathbb{Z}_6^3$
  transition graph and non-weak-$H$-closedness.
- `Papers.arxiv_2502_03345.map_zmod10_011`..`Papers.arxiv_2502_03345.map_zmod10_878`,
  `Papers.arxiv_2502_03345.isHClosedSeq_basicTuple_zmod10`,
  `Papers.arxiv_2502_03345.isHClosed_10_3`, and
  `Papers.arxiv_2502_03345.map_zmod10_323_ne_323`,
  `Papers.arxiv_2502_03345.map_zmod10_323_ne_011`,
  `Papers.arxiv_2502_03345.map_zmod10_001_ne_556`: $\mathbb{Z}_{10}^3$ transition graph and
  erratum checks.
- `Papers.arxiv_2502_03345.map_iterate_add_eq_shiftZPow_of_cycle`,
  `Papers.arxiv_2502_03345.forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple`,
  `Papers.arxiv_2502_03345.forall_transitionComp_shiftZPow_eq_of_basicTuple`,
  `Papers.arxiv_2502_03345.isHClosed_iff_isHClosedSeq_basicTuple`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_iff_isWeaklyHClosedSeq_basicTuple`,
  `Papers.arxiv_2502_03345.isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime`:
  basic-sequence
  reductions.
- `Papers.arxiv_2502_03345.cycleSubgroup_map_iterate_6_zmod3_12`,
  `Papers.arxiv_2502_03345.forall_transitionComp_shiftZPow_zmod3_12_iff`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_3_12`, `Papers.arxiv_2502_03345.not_isHClosed_3_12`:
  $\mathbb{Z}_3^{12}$
  example.

## Source correspondence

- Section 2, lines 104–108: `Papers.arxiv_2502_03345.intMap`, `Papers.arxiv_2502_03345.natMap`,
  `Papers.arxiv_2502_03345.intMap_nonneg`, `Papers.arxiv_2502_03345.intCast_natMap`,
  `Papers.arxiv_2502_03345.intCast_intMap_zmod_two`,
  `Papers.arxiv_2502_03345.natCast_natMap_zmod_two`
- Section 2, Figure 1, lines 114–159:
  `Papers.arxiv_2502_03345.map_zmod6_001`..`Papers.arxiv_2502_03345.map_zmod6_334`,
  `Papers.arxiv_2502_03345.len_basicTuple_zmod6`,
  `Papers.arxiv_2502_03345.per_basicTuple_zmod6`,
  `Papers.arxiv_2502_03345.disjoint_transitionComp_shiftZPow_of_not_mem` (with `Defs.lean`'s
  `Papers.arxiv_2502_03345.transitionComp_shiftZPow`),
  `Papers.arxiv_2502_03345.disjoint_transitionComp_shiftZPow_basicTuple_zmod6`,
  `Papers.arxiv_2502_03345.not_isWeaklyHClosed_6_3`,
  `Papers.arxiv_2502_03345.not_isHClosed_6_3`,
  `Papers.arxiv_2502_03345.isHClosedSeq_123_zmod6`
- Section 2, Figure 2, lines 159–226:
  `Papers.arxiv_2502_03345.map_zmod10_011`..`Papers.arxiv_2502_03345.map_zmod10_878`,
  `Papers.arxiv_2502_03345.len_basicTuple_zmod10`,
  `Papers.arxiv_2502_03345.per_basicTuple_zmod10`,
  `Papers.arxiv_2502_03345.isHClosedSeq_basicTuple_zmod10`,
  `Papers.arxiv_2502_03345.isHClosed_10_3`,
  `Papers.arxiv_2502_03345.map_zmod10_323_ne_323`,
  `Papers.arxiv_2502_03345.map_zmod10_323_ne_011`,
  `Papers.arxiv_2502_03345.map_zmod10_001_ne_556`
- Section 2, lines 228, 248, 411 (`[Wong]` (I), `[Dular]`, `[Paper1]`):
  `Papers.arxiv_2502_03345.exists_map_iterate_pow_two_eq`,
  `Papers.arxiv_2502_03345.map_iterate_pow_two_mul_eq_zero`,
  `Papers.arxiv_2502_03345.cycleSubgroup_pow_two`, `Papers.arxiv_2502_03345.maxPer_pow_two`,
  `Papers.arxiv_2502_03345.isHClosed_pow_two`
- Section 2, line 231 ($\mathbb{Z}_3^{12}$ example):
  `Papers.arxiv_2502_03345.cycleSubgroup_map_iterate_6_zmod3_12`,
  `Papers.arxiv_2502_03345.transitionComp_shiftZPow_zmod3_12_of_dvd`,
  `Papers.arxiv_2502_03345.transitionComp_shiftZPow_basicTuple_zmod3_12_iff`,
  `Papers.arxiv_2502_03345.forall_transitionComp_shiftZPow_zmod3_12_iff`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_3_12`, `Papers.arxiv_2502_03345.not_isHClosed_3_12`
- Section 2, lines 236–267 (Lemma 1 `\label{Hclosed_basic}`):
  `Papers.arxiv_2502_03345.map_iterate_add_eq_shiftZPow_of_cycle`,
  `Papers.arxiv_2502_03345.forall_map_iterate_add_eq_shiftZPow_of_basicTuple`,
  `Papers.arxiv_2502_03345.forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple`,
  `Papers.arxiv_2502_03345.forall_transitionComp_shiftZPow_eq_of_basicTuple`,
  `Papers.arxiv_2502_03345.isHClosed_iff_isHClosedSeq_basicTuple`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_iff_isWeaklyHClosedSeq_basicTuple`,
  `Papers.arxiv_2502_03345.isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime`

## Formalization Notes

- **Figure 2 vertex-label discrepancies (`\label{transgraph_Hclosed}`, lines 178 and 192).**
  Node `(12)` (line 178) is printed as `(3,2,3)` instead of `(5,5,6)` (`map_zmod10_323`,
  `map_zmod10_556`; disproved by `map_zmod10_323_ne_323`, `map_zmod10_323_ne_011`). Node `(24)`
  (line 192) is printed as `(0,0,1)` instead of `(8,7,8)` (`map_zmod10_878`; disproved by
  `map_zmod10_001_ne_556`).
- **Variable slip on line 239 (`main.tex`).** Line 239 writes $H^\beta(D^\gamma(\mathbf{u}))$
  instead of $H^\beta(D^\gamma(\mathbf{v}))$; `map_iterate_add_eq_shiftZPow_of_cycle` proves the
  intended identity with $\mathbf{v}$.
- **Quantifier note for $\mathbb{Z}_3^{12}$ (line 231).** Since $\mathbf{u} = \vec{\mathbf{0}}$
  satisfies $S(H^\beta(\mathbf{u})) = S(\mathbf{u})$ for every $\beta \in \mathbb{Z}$, the
  biconditional with $3 \mid \beta$ holds with `∀ u` inside the equivalence
  (`forall_transitionComp_shiftZPow_zmod3_12_iff`) and at `basicTuple 3 12`
  (`transitionComp_shiftZPow_basicTuple_zmod3_12_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section IntAndNatMap

variable {n : ℕ}

/-- The integer Ducci map $\bar{D} : \mathbb{Z}^n \to \mathbb{Z}^n$, sending
$(x_0, x_1, \dots, x_{n-1})$ to $(|x_0 - x_1|, |x_1 - x_2|, \dots, |x_{n-1} - x_0|)$. -/
def intMap (u : Fin n → ℤ) (i : Fin n) : ℤ :=
  |u i - shift u i|

lemma intMap_def (u : Fin n → ℤ) : intMap u = fun i ↦ |u i - shift u i| := rfl

@[simp, grind =]
lemma intMap_apply (u : Fin n → ℤ) (i : Fin n) : intMap u i = |u i - shift u i| := rfl

/-- Every entry of `Papers.arxiv_2502_03345.intMap u` is nonnegative. -/
lemma intMap_nonneg (u : Fin n → ℤ) (i : Fin n) : 0 ≤ intMap u i :=
  abs_nonneg (u i - shift u i)

/-- The natural-number Ducci map $\bar{D} : \mathbb{N}^n \to \mathbb{N}^n$, sending
$(x_0, x_1, \dots, x_{n-1})$ to $(|x_0 - x_1|, |x_1 - x_2|, \dots, |x_{n-1} - x_0|)$. -/
def natMap (u : Fin n → ℕ) (i : Fin n) : ℕ :=
  Int.natAbs ((u i : ℤ) - shift u i)

lemma natMap_def (u : Fin n → ℕ) :
    natMap u = fun i ↦ Int.natAbs ((u i : ℤ) - shift u i) := rfl

@[simp, grind =]
lemma natMap_apply (u : Fin n → ℕ) (i : Fin n) :
    natMap u i = Int.natAbs ((u i : ℤ) - shift u i) := rfl

/-- Casting `Papers.arxiv_2502_03345.natMap u` to $\mathbb{Z}$ agrees entrywise with applying
`Papers.arxiv_2502_03345.intMap` to the cast tuple. -/
lemma intCast_natMap (u : Fin n → ℕ) (i : Fin n) :
    (natMap u i : ℤ) = intMap (fun j ↦ (u j : ℤ)) i := by
  rw [natMap_apply, intMap_apply, shift_apply_mk, shift_apply_mk, Int.natCast_natAbs]

private lemma neg_eq_self_zmod_two (x : ZMod 2) : -x = x := by
  revert x
  decide

private lemma intCast_abs_zmod_two (z : ℤ) : ((|z| : ℤ) : ZMod 2) = (z : ZMod 2) := by
  rcases abs_choice z with h | h
  · rw [h]
  · rw [h, Int.cast_neg, neg_eq_self_zmod_two]

/-- Reducing `Papers.arxiv_2502_03345.intMap u` modulo $2$ agrees entrywise with
`Papers.arxiv_2502_03345.map` on
`Fin n → ZMod 2`. -/
lemma intCast_intMap_zmod_two (u : Fin n → ℤ) (i : Fin n) :
    ((intMap u i : ℤ) : ZMod 2) = map (fun j ↦ (u j : ZMod 2)) i := by
  rw [intMap_apply, intCast_abs_zmod_two, Int.cast_sub, sub_eq_add_neg, neg_eq_self_zmod_two,
    map_apply_eq_add_shift, shift_apply_mk, shift_apply_mk]

/-- Reducing `Papers.arxiv_2502_03345.natMap u` modulo $2$ agrees entrywise with
`Papers.arxiv_2502_03345.map` on
`Fin n → ZMod 2`. -/
lemma natCast_natMap_zmod_two (u : Fin n → ℕ) (i : Fin n) :
    ((natMap u i : ℕ) : ZMod 2) = map (fun j ↦ (u j : ZMod 2)) i := by
  have hcast : ((natMap u i : ℕ) : ZMod 2) = (((natMap u i : ℤ) : ZMod 2)) :=
    (Int.cast_natCast (natMap u i)).symm
  rw [hcast, intCast_natMap, intCast_intMap_zmod_two]
  simp only [Int.cast_natCast]

end IntAndNatMap

section PowerOfTwoVanishing

variable {n : ℕ} {R : Type*}

private lemma map_iterate_shift_iterate [Add R] (a b : ℕ) (u : Fin n → R) :
    (map^[a]) ((shift^[b]) u) = (shift^[b]) ((map^[a]) u) := by
  rw [← shiftZPow_ofNat, map_iterate_shiftZPow, shiftZPow_ofNat]

/-- For any commutative additive monoid $R$, $k \in \mathbb{N}$, and $\mathbf{u} \in R^n$, there
exists $\mathbf{w} \in R^n$ with
$D^{2^k}(\mathbf{u}) = \mathbf{u} + H^{2^k}(\mathbf{u}) + 2 \cdot \mathbf{w}$. -/
lemma exists_map_iterate_pow_two_eq [AddCommMonoid R] (k : ℕ) (u : Fin n → R) :
    ∃ w : Fin n → R, (map^[2 ^ k]) u = u + (shift^[2 ^ k]) u + (2 : ℕ) • w := by
  induction k generalizing u with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [pow_zero, Function.iterate_one, smul_zero, add_zero, map_eq_add_shift]
  | succ k ih =>
    obtain ⟨w₁, hw₁⟩ := ih u
    refine ⟨(shift^[2 ^ k]) u + w₁ + (shift^[2 ^ k]) w₁ + (map^[2 ^ k]) w₁, ?_⟩
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [hpow, Function.iterate_add_apply, hw₁, map_iterate_add, map_iterate_add,
      map_iterate_shift_iterate, map_iterate_smul, hw₁, shift_iterate_add, shift_iterate_add,
      ← Function.iterate_add_apply, shift_iterate_smul]
    simp only [two_nsmul, smul_add]
    ac_rfl

private lemma exists_map_iterate_pow_two_eq_two_nsmul [AddCommMonoid R] (k : ℕ)
    (u : Fin (2 ^ k) → R) :
    ∃ v : Fin (2 ^ k) → R, (map^[2 ^ k]) u = (2 : ℕ) • v := by
  obtain ⟨w, hw⟩ := exists_map_iterate_pow_two_eq k u
  refine ⟨u + w, ?_⟩
  rw [hw, shift_iterate_self]
  simp only [two_nsmul, smul_add]

private lemma exists_map_iterate_pow_two_mul_eq_pow_two_nsmul [AddCommMonoid R] (k l : ℕ)
    (u : Fin (2 ^ k) → R) :
    ∃ v : Fin (2 ^ k) → R, (map^[2 ^ k * l]) u = (2 ^ l : ℕ) • v := by
  induction l with
  | zero =>
    exact ⟨u, by simp only [mul_zero, Function.iterate_zero, id_eq, pow_zero, one_smul]⟩
  | succ l ih =>
    obtain ⟨v₁, hv₁⟩ := ih
    obtain ⟨v₂, hv₂⟩ := exists_map_iterate_pow_two_eq_two_nsmul k v₁
    refine ⟨v₂, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hv₁, map_iterate_smul, hv₂,
      ← mul_nsmul, ← pow_succ']

/-- On $\mathbb{Z}_{2^l}^{2^k}$, the $(2^k \cdot l)$-th iterate of `Papers.arxiv_2502_03345.map`
annihilates every tuple. -/
@[simp]
lemma map_iterate_pow_two_mul_eq_zero (k l : ℕ) (u : Fin (2 ^ k) → ZMod (2 ^ l)) :
    (map^[2 ^ k * l]) u = 0 := by
  obtain ⟨v, hv⟩ := exists_map_iterate_pow_two_mul_eq_pow_two_nsmul k l u
  rw [hv]
  ext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- When $n = 2^k$ and $m = 2^l$, the maximum Ducci period is $P_{2^l}(2^k) = 1$. -/
@[simp]
lemma maxPer_pow_two (k l : ℕ) : maxPer (2 ^ l) (2 ^ k) = 1 := by
  rw [maxPer_def]
  refine le_antisymm (per_le_of_iterate_eq (α := 2 ^ k * l) Nat.one_pos ?_) (per_pos _)
  rw [add_comm, Function.iterate_add_apply, map_iterate_pow_two_mul_eq_zero, map_iterate_zero]

/-- When $n = 2^k$ and $m = 2^l$, the cycle subgroup $K(\mathbb{Z}_{2^l}^{2^k})$ is trivial. -/
lemma cycleSubgroup_pow_two (k l : ℕ) : cycleSubgroup (2 ^ l) (2 ^ k) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [AddSubgroup.mem_bot]
  have h1 := (mem_cycleSubgroup_iff_iterate_maxPer_eq u).mp hu
  rw [maxPer_pow_two, Function.iterate_one] at h1
  have hfix : ∀ r : ℕ, (map^[r]) u = u := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, h1]
  rw [← hfix (2 ^ k * l), map_iterate_pow_two_mul_eq_zero]

/-- When $n = 2^k$ and $m = 2^l$, $\mathbb{Z}_m^n$ is $H$-closed. -/
theorem isHClosed_pow_two (k l : ℕ) : IsHClosed (2 ^ l) (2 ^ k) := by
  rw [isHClosed_def]
  intro u
  rw [isHClosedSeq_def]
  intro v hv β _ _
  have hvK : v ∈ cycleSubgroup (2 ^ l) (2 ^ k) :=
    (mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩
  rw [cycleSubgroup_pow_two, AddSubgroup.mem_bot] at hvK
  subst hvK
  simpa only [shiftZPow_zero_vec] using hv

end PowerOfTwoVanishing

section ComponentAndQuotientEquivariance

variable {n : ℕ} {R : Type*}

/-- If $H^\beta(\mathbf{u}) \notin S(\mathbf{u})$, then the connected components
$S(H^\beta(\mathbf{u}))$ and $S(\mathbf{u})$ are disjoint. -/
lemma disjoint_transitionComp_shiftZPow_of_not_mem [Add R] {u : Fin n → R} {β : ℤ}
    (hnot : shiftZPow β u ∉ transitionComp u) :
    Disjoint (transitionComp (shiftZPow β u)) (transitionComp u) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have heq : transitionComp (shiftZPow β u) = transitionComp u :=
    ((transitionComp_eq_iff_mem _ _).mpr hw1).symm.trans ((transitionComp_eq_iff_mem _ _).mpr hw2)
  exact hnot ((transitionComp_eq_iff_mem _ _).mp heq)

/-- Coordinatewise quotient homomorphism `(Fin n → ZMod m) →+ (Fin n → ZMod m₁)` induced by
`ZMod.castHom` when $m_1 \mid m$. -/
def castTuple {m₁ m : ℕ} (hdvd : m₁ ∣ m) : (Fin n → ZMod m) →+ (Fin n → ZMod m₁) where
  toFun u i := ZMod.castHom hdvd (ZMod m₁) (u i)
  map_zero' := by ext i; simp only [Pi.zero_apply, _root_.map_zero]
  map_add' u v := by ext i; simp only [Pi.add_apply, _root_.map_add]

lemma castTuple_def {m₁ m : ℕ} (hdvd : m₁ ∣ m) (u : Fin n → ZMod m) :
    castTuple hdvd u = fun i ↦ ZMod.castHom hdvd (ZMod m₁) (u i) := rfl

@[simp, grind =]
lemma castTuple_apply {m₁ m : ℕ} (hdvd : m₁ ∣ m) (u : Fin n → ZMod m) (i : Fin n) :
    castTuple hdvd u i = ZMod.castHom hdvd (ZMod m₁) (u i) := rfl

lemma castTuple_eq_comp {m₁ m : ℕ} (hdvd : m₁ ∣ m) (u : Fin n → ZMod m) :
    castTuple hdvd u = ZMod.castHom hdvd (ZMod m₁) ∘ u := rfl

/-- The coordinatewise projection `Papers.arxiv_2502_03345.castTuple` is surjective whenever $m_1
\mid m$. -/
lemma castTuple_surjective {m₁ m : ℕ} (hdvd : m₁ ∣ m) :
    Function.Surjective (castTuple (n := n) hdvd) := by
  classical
  intro v
  refine ⟨fun i ↦ (ZMod.castHom_surjective hdvd (v i)).choose, ?_⟩
  ext i
  exact (ZMod.castHom_surjective hdvd (v i)).choose_spec

lemma map_castTuple {m₁ m : ℕ} (hdvd : m₁ ∣ m) (u : Fin n → ZMod m) :
    map (castTuple hdvd u) = castTuple hdvd (map u) := by
  rw [castTuple_eq_comp hdvd, castTuple_eq_comp hdvd, ← comp_map]

lemma map_iterate_castTuple {m₁ m : ℕ} (hdvd : m₁ ∣ m) (r : ℕ) (u : Fin n → ZMod m) :
    (map^[r]) (castTuple hdvd u) = castTuple hdvd ((map^[r]) u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_castTuple, Function.iterate_succ_apply']

lemma shiftZPow_castTuple {m₁ m : ℕ} (hdvd : m₁ ∣ m) (β : ℤ) (u : Fin n → ZMod m) :
    shiftZPow β (castTuple hdvd u) = castTuple hdvd (shiftZPow β u) := by
  rw [castTuple_eq_comp hdvd, castTuple_eq_comp hdvd, ← comp_shiftZPow]

@[simp]
lemma castTuple_basicTuple {m₁ m n : ℕ} (hdvd : m₁ ∣ m) :
    castTuple hdvd (basicTuple m n) = basicTuple m₁ n := by
  ext i
  rw [castTuple_apply, basicTuple_apply, basicTuple_apply]
  split_ifs <;> simp only [_root_.map_one, _root_.map_zero]

lemma mem_transitionComp_castTuple {m₁ m : ℕ} (hdvd : m₁ ∣ m) {u v : Fin n → ZMod m}
    (hv : v ∈ transitionComp u) :
    castTuple hdvd v ∈ transitionComp (castTuple hdvd u) := by
  rw [mem_transitionComp_iff_exists_iterate_eq] at hv ⊢
  rcases hv with ⟨a, b, hab⟩
  exact ⟨a, b, by rw [map_iterate_castTuple, map_iterate_castTuple, hab]⟩

lemma transitionComp_castTuple_eq_of_eq {m₁ m : ℕ} (hdvd : m₁ ∣ m) {u v : Fin n → ZMod m}
    (heq : transitionComp v = transitionComp u) :
    transitionComp (castTuple hdvd v) = transitionComp (castTuple hdvd u) :=
  (transitionComp_eq_iff_mem _ _).mpr
    (mem_transitionComp_castTuple hdvd ((transitionComp_eq_iff_mem _ _).mp heq))

/-- If $m_1 \mid m$ and $\mathbb{Z}_m^n$ is weakly $H$-closed, then $\mathbb{Z}_{m_1}^n$ is
weakly $H$-closed. -/
theorem IsWeaklyHClosed.of_dvd {m₁ m n : ℕ} (hdvd : m₁ ∣ m) (h : IsWeaklyHClosed m n) :
    IsWeaklyHClosed m₁ n := by
  rw [isWeaklyHClosed_def] at h ⊢
  intro u₁
  obtain ⟨u, rfl⟩ := castTuple_surjective (n := n) hdvd u₁
  obtain ⟨β, hlo, hhi, hne, htc⟩ := (isWeaklyHClosedSeq_def u).mp (h u)
  refine (isWeaklyHClosedSeq_def _).mpr ⟨β, hlo, hhi, hne, ?_⟩
  rw [shiftZPow_castTuple]
  exact transitionComp_castTuple_eq_of_eq hdvd htc

/-- If $m_1 \mid m$ and $\mathbb{Z}_{m_1}^n$ is not weakly $H$-closed, then $\mathbb{Z}_m^n$ is
not weakly $H$-closed. -/
theorem not_isWeaklyHClosed_of_dvd {m₁ m n : ℕ} (hdvd : m₁ ∣ m) (h : ¬ IsWeaklyHClosed m₁ n) :
    ¬ IsWeaklyHClosed m n :=
  fun hm ↦ h (hm.of_dvd hdvd)

/-- If $m_1 \mid m$ with $m_1, m > 0$ and $\mathbb{Z}_m^n$ is $H$-closed, then $\mathbb{Z}_{m_1}^n$
is $H$-closed. -/
theorem IsHClosed.of_dvd {m₁ m n : ℕ} [NeZero m₁] [NeZero m] (hdvd : m₁ ∣ m)
    (h : IsHClosed m n) : IsHClosed m₁ n := by
  rw [isHClosed_def] at h ⊢
  intro u₁
  obtain ⟨u, rfl⟩ := castTuple_surjective (n := n) hdvd u₁
  rw [isHClosedSeq_iff_transitionComp_eq]
  intro β hlo hhi
  rw [shiftZPow_castTuple]
  exact transitionComp_castTuple_eq_of_eq hdvd
    ((isHClosedSeq_iff_transitionComp_eq u).mp (h u) β hlo hhi)

/-- If $m_1 \mid m$ with $m_1, m > 0$ and $\mathbb{Z}_{m_1}^n$ is not $H$-closed, then
$\mathbb{Z}_m^n$ is not $H$-closed. -/
theorem not_isHClosed_of_dvd {m₁ m n : ℕ} [NeZero m₁] [NeZero m] (hdvd : m₁ ∣ m)
    (h : ¬ IsHClosed m₁ n) : ¬ IsHClosed m n :=
  fun hm ↦ h (hm.of_dvd hdvd)

/-- If $m_1 \mid m$ and the basic Ducci sequence of $\mathbb{Z}_{m_1}^n$ is not weakly
$H$-closed, then $\mathbb{Z}_m^n$ is not weakly $H$-closed. -/
theorem not_isWeaklyHClosed_of_not_isWeaklyHClosedSeq_basicTuple_dvd {m₁ m n : ℕ}
    (hdvd : m₁ ∣ m) (h : ¬ IsWeaklyHClosedSeq (basicTuple m₁ n)) :
    ¬ IsWeaklyHClosed m n :=
  fun hm ↦ h (hm.of_dvd hdvd (basicTuple m₁ n))

end ComponentAndQuotientEquivariance

section IteratePeriodHelpers

private lemma per_eq_of_dvd {n : ℕ} {R : Type*} [Add R] [Finite R] {u : Fin n → R} {α p : ℕ}
    (hp : 0 < p) (hcyc : (map^[α + p]) u = (map^[α]) u)
    (hmin : ∀ d, 0 < d → d ∣ p → d < p → (map^[α + d]) u ≠ (map^[α]) u) :
    per u = p := by
  have hdvd : per u ∣ p := per_dvd_of_iterate_eq hcyc
  have hlen : len u ≤ α := len_le_of_iterate_eq hp hcyc
  by_contra hne
  have hlt : per u < p := lt_of_le_of_ne (Nat.le_of_dvd hp hdvd) hne
  exact hmin (per u) (per_pos u) hdvd hlt (map_iterate_add_per_of_ge hlen)

private lemma len_eq_one_of_iterate_eq {n : ℕ} {R : Type*} [Add R] [Finite R] {u : Fin n → R}
    {p : ℕ} (hp : 0 < p) (hcyc : (map^[1 + p]) u = (map^[1]) u) (hper : per u = p)
    (hne0 : (map^[p]) u ≠ u) :
    len u = 1 := by
  have hlen : len u ≤ 1 := len_le_of_iterate_eq hp hcyc
  have hne : len u ≠ 0 := by
    intro h0
    have heq := map_iterate_len_add_per u
    rw [h0, zero_add, hper] at heq
    exact hne0 heq
  omega

end IteratePeriodHelpers

section TransitionGraphZMod6

/-- Edge `(0, 0, 1) → (0, 1, 1)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_001 : map (![0, 0, 1] : Fin 3 → ZMod 6) = ![0, 1, 1] := by decide
/-- Edge `(0, 1, 1) → (1, 2, 1)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_011 : map (![0, 1, 1] : Fin 3 → ZMod 6) = ![1, 2, 1] := by decide
/-- Edge `(3, 4, 4) → (1, 2, 1)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_344 : map (![3, 4, 4] : Fin 3 → ZMod 6) = ![1, 2, 1] := by decide
/-- Edge `(1, 2, 1) → (3, 3, 2)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_121 : map (![1, 2, 1] : Fin 3 → ZMod 6) = ![3, 3, 2] := by decide
/-- Edge `(4, 5, 4) → (3, 3, 2)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_454 : map (![4, 5, 4] : Fin 3 → ZMod 6) = ![3, 3, 2] := by decide
/-- Edge `(3, 3, 2) → (0, 5, 5)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_332 : map (![3, 3, 2] : Fin 3 → ZMod 6) = ![0, 5, 5] := by decide
/-- Edge `(0, 0, 5) → (0, 5, 5)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_005 : map (![0, 0, 5] : Fin 3 → ZMod 6) = ![0, 5, 5] := by decide
/-- Edge `(0, 5, 5) → (5, 4, 5)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_055 : map (![0, 5, 5] : Fin 3 → ZMod 6) = ![5, 4, 5] := by decide
/-- Edge `(3, 2, 2) → (5, 4, 5)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_322 : map (![3, 2, 2] : Fin 3 → ZMod 6) = ![5, 4, 5] := by decide
/-- Edge `(5, 4, 5) → (3, 3, 4)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_545 : map (![5, 4, 5] : Fin 3 → ZMod 6) = ![3, 3, 4] := by decide
/-- Edge `(2, 1, 2) → (3, 3, 4)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_212 : map (![2, 1, 2] : Fin 3 → ZMod 6) = ![3, 3, 4] := by decide
/-- Edge `(3, 3, 4) → (0, 1, 1)` of the basic transition component on $\mathbb{Z}_6^3$. -/
lemma map_zmod6_334 : map (![3, 3, 4] : Fin 3 → ZMod 6) = ![0, 1, 1] := by decide

/-- The Ducci period of `basicTuple 6 3` is $6$. -/
lemma per_basicTuple_zmod6 : per (basicTuple 6 3) = 6 := by
  refine per_eq_of_dvd (α := 1) (by decide) (by decide) (fun d hd0 hdvd hlt ↦ ?_)
  interval_cases d <;> decide

/-- The Ducci length of `basicTuple 6 3` is $1$. -/
lemma len_basicTuple_zmod6 : len (basicTuple 6 3) = 1 :=
  len_eq_one_of_iterate_eq (by decide) (by decide) per_basicTuple_zmod6 (by decide)

private lemma shiftZPow_basicTuple_zmod6_not_mem_transitionComp {β : ℤ}
    (hlo : -(3 : ℤ) < β) (hhi : β < 3) (hne : β ≠ 0) :
    shiftZPow β (basicTuple 6 3) ∉ transitionComp (basicTuple 6 3) := by
  intro hmem
  have hcyc := (mem_transitionComp_iff_cycle_eq _ _).mp hmem
  have h1 : (map^[1]) (basicTuple 6 3) ∈ cycle (basicTuple 6 3) :=
    (mem_cycle_iff_exists_ge_len _ _).mpr ⟨1, by rw [len_basicTuple_zmod6], rfl⟩
  have hsh : shiftZPow β ((map^[1]) (basicTuple 6 3)) ∈ cycle (basicTuple 6 3) := by
    rw [← hcyc, cycle_shiftZPow]
    exact Set.mem_image_of_mem _ h1
  rw [mem_cycle_iff_exists_lt_per, len_basicTuple_zmod6, per_basicTuple_zmod6] at hsh
  rcases hsh with ⟨k, hk, heq⟩
  have hβ : β = -2 ∨ β = -1 ∨ β = 1 ∨ β = 2 := by omega
  rcases hβ with rfl | rfl | rfl | rfl
  · have hmod : (-2 : ℤ) ≡ (1 : ℕ) [ZMOD 3] := by decide
    rw [shiftZPow_eq_of_modEq hmod, shiftZPow_ofNat] at heq
    interval_cases k <;> exact absurd heq (by decide)
  · have hmod : (-1 : ℤ) ≡ (2 : ℕ) [ZMOD 3] := by decide
    rw [shiftZPow_eq_of_modEq hmod, shiftZPow_ofNat] at heq
    interval_cases k <;> exact absurd heq (by decide)
  · rw [shiftZPow_one] at heq
    interval_cases k <;> exact absurd heq (by decide)
  · rw [show (2 : ℤ) = (2 : ℕ) from rfl, shiftZPow_ofNat] at heq
    interval_cases k <;> exact absurd heq (by decide)

/-- For every $-3 < \beta < 3$ with $\beta \neq 0$, the connected components of
$H^\beta(0, 0, 1)$ and $(0, 0, 1)$ in $\mathbb{Z}_6^3$ are disjoint. -/
lemma disjoint_transitionComp_shiftZPow_basicTuple_zmod6 {β : ℤ}
    (hlo : -(3 : ℤ) < β) (hhi : β < 3) (hne : β ≠ 0) :
    Disjoint (transitionComp (shiftZPow β (basicTuple 6 3)))
      (transitionComp (basicTuple 6 3)) :=
  disjoint_transitionComp_shiftZPow_of_not_mem
    (shiftZPow_basicTuple_zmod6_not_mem_transitionComp hlo hhi hne)

/-- The basic Ducci sequence of $\mathbb{Z}_6^3$ is not weakly $H$-closed. -/
lemma not_isWeaklyHClosedSeq_basicTuple_zmod6 : ¬ IsWeaklyHClosedSeq (basicTuple 6 3) := by
  rintro ⟨β, hlo, hhi, hne, htc⟩
  exact shiftZPow_basicTuple_zmod6_not_mem_transitionComp hlo hhi hne
    ((transitionComp_eq_iff_mem _ _).mp htc)

/-- $\mathbb{Z}_6^3$ is not weakly $H$-closed. -/
theorem not_isWeaklyHClosed_6_3 : ¬ IsWeaklyHClosed 6 3 :=
  fun h ↦ not_isWeaklyHClosedSeq_basicTuple_zmod6 (h (basicTuple 6 3))

/-- $\mathbb{Z}_6^3$ is not $H$-closed. -/
theorem not_isHClosed_6_3 : ¬ IsHClosed 6 3 :=
  fun h ↦ not_isWeaklyHClosed_6_3 (h.isWeaklyHClosed (by decide))

/-- The Ducci sequence of $(1, 2, 3) \in \mathbb{Z}_6^3$ is $H$-closed because
$D^2(1, 2, 3) = (2, 3, 1) = H(1, 2, 3)$. -/
lemma isHClosedSeq_123_zmod6 : IsHClosedSeq (![1, 2, 3] : Fin 3 → ZMod 6) := by
  rw [isHClosedSeq_iff_exists_iterate_eq_shift]
  refine ⟨2, by decide, fun v hv ↦ ?_⟩
  have hcyc : (map^[6]) (![1, 2, 3] : Fin 3 → ZMod 6) = ![1, 2, 3] := by decide
  have h0 : len (![1, 2, 3] : Fin 3 → ZMod 6) = 0 :=
    (mem_cycle_self_iff_len_eq_zero _).mp
      ((mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ⟨6, by decide, hcyc⟩)
  obtain ⟨k, _, rfl⟩ := (mem_cycle_iff_exists_lt_per _ v).mp hv
  rw [h0, zero_add]
  have h2 : (map^[2]) (![1, 2, 3] : Fin 3 → ZMod 6) = shift ![1, 2, 3] := by decide
  rw [← Function.iterate_add_apply, add_comm 2 k, Function.iterate_add_apply, h2, map_iterate_shift]

end TransitionGraphZMod6

section TransitionGraphZMod10

/-- Cycle edge `(0, 1, 1) → (1, 2, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_011 : map (![0, 1, 1] : Fin 3 → ZMod 10) = ![1, 2, 1] := by decide
/-- Cycle edge `(1, 2, 1) → (3, 3, 2)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_121 : map (![1, 2, 1] : Fin 3 → ZMod 10) = ![3, 3, 2] := by decide
/-- Cycle edge `(3, 3, 2) → (6, 5, 5)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_332 : map (![3, 3, 2] : Fin 3 → ZMod 10) = ![6, 5, 5] := by decide
/-- Cycle edge `(6, 5, 5) → (1, 0, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_655 : map (![6, 5, 5] : Fin 3 → ZMod 10) = ![1, 0, 1] := by decide
/-- Cycle edge `(1, 0, 1) → (1, 1, 2)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_101 : map (![1, 0, 1] : Fin 3 → ZMod 10) = ![1, 1, 2] := by decide
/-- Cycle edge `(1, 1, 2) → (2, 3, 3)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_112 : map (![1, 1, 2] : Fin 3 → ZMod 10) = ![2, 3, 3] := by decide
/-- Cycle edge `(2, 3, 3) → (5, 6, 5)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_233 : map (![2, 3, 3] : Fin 3 → ZMod 10) = ![5, 6, 5] := by decide
/-- Cycle edge `(5, 6, 5) → (1, 1, 0)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_565 : map (![5, 6, 5] : Fin 3 → ZMod 10) = ![1, 1, 0] := by decide
/-- Cycle edge `(1, 1, 0) → (2, 1, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_110 : map (![1, 1, 0] : Fin 3 → ZMod 10) = ![2, 1, 1] := by decide
/-- Cycle edge `(2, 1, 1) → (3, 2, 3)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_211 : map (![2, 1, 1] : Fin 3 → ZMod 10) = ![3, 2, 3] := by decide
/-- Cycle edge `(3, 2, 3) → (5, 5, 6)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_323 : map (![3, 2, 3] : Fin 3 → ZMod 10) = ![5, 5, 6] := by decide
/-- Cycle edge `(5, 5, 6) → (0, 1, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_556 : map (![5, 5, 6] : Fin 3 → ZMod 10) = ![0, 1, 1] := by decide
/-- Off-cycle edge `(0, 0, 1) → (0, 1, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_001 : map (![0, 0, 1] : Fin 3 → ZMod 10) = ![0, 1, 1] := by decide
/-- Off-cycle edge `(5, 6, 6) → (1, 2, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_566 : map (![5, 6, 6] : Fin 3 → ZMod 10) = ![1, 2, 1] := by decide
/-- Off-cycle edge `(6, 7, 6) → (3, 3, 2)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_676 : map (![6, 7, 6] : Fin 3 → ZMod 10) = ![3, 3, 2] := by decide
/-- Off-cycle edge `(8, 8, 7) → (6, 5, 5)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_887 : map (![8, 8, 7] : Fin 3 → ZMod 10) = ![6, 5, 5] := by decide
/-- Off-cycle edge `(1, 0, 0) → (1, 0, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_100 : map (![1, 0, 0] : Fin 3 → ZMod 10) = ![1, 0, 1] := by decide
/-- Off-cycle edge `(6, 5, 6) → (1, 1, 2)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_656 : map (![6, 5, 6] : Fin 3 → ZMod 10) = ![1, 1, 2] := by decide
/-- Off-cycle edge `(6, 6, 7) → (2, 3, 3)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_667 : map (![6, 6, 7] : Fin 3 → ZMod 10) = ![2, 3, 3] := by decide
/-- Off-cycle edge `(7, 8, 8) → (5, 6, 5)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_788 : map (![7, 8, 8] : Fin 3 → ZMod 10) = ![5, 6, 5] := by decide
/-- Off-cycle edge `(0, 1, 0) → (1, 1, 0)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_010 : map (![0, 1, 0] : Fin 3 → ZMod 10) = ![1, 1, 0] := by decide
/-- Off-cycle edge `(6, 6, 5) → (2, 1, 1)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_665 : map (![6, 6, 5] : Fin 3 → ZMod 10) = ![2, 1, 1] := by decide
/-- Off-cycle edge `(7, 6, 6) → (3, 2, 3)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_766 : map (![7, 6, 6] : Fin 3 → ZMod 10) = ![3, 2, 3] := by decide
/-- Off-cycle edge `(8, 7, 8) → (5, 5, 6)` on $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_878 : map (![8, 7, 8] : Fin 3 → ZMod 10) = ![5, 5, 6] := by decide

/-- Disproof of the self-loop vertex discrepancy on `(3, 2, 3)` in $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_323_ne_323 : map (![3, 2, 3] : Fin 3 → ZMod 10) ≠ ![3, 2, 3] := by decide

/-- Disproof of `(3, 2, 3) → (0, 1, 1)` in $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_323_ne_011 : map (![3, 2, 3] : Fin 3 → ZMod 10) ≠ ![0, 1, 1] := by decide

/-- Disproof of `(0, 0, 1) → (5, 5, 6)` in $\mathbb{Z}_{10}^3$. -/
lemma map_zmod10_001_ne_556 : map (![0, 0, 1] : Fin 3 → ZMod 10) ≠ ![5, 5, 6] := by decide

/-- The Ducci period of `basicTuple 10 3` is $12$. -/
lemma per_basicTuple_zmod10 : per (basicTuple 10 3) = 12 := by
  refine per_eq_of_dvd (α := 1) (by decide) (by decide) (fun d hd0 hdvd hlt ↦ ?_)
  interval_cases d <;> decide

/-- The Ducci length of `basicTuple 10 3` is $1$. -/
lemma len_basicTuple_zmod10 : len (basicTuple 10 3) = 1 :=
  len_eq_one_of_iterate_eq (by decide) (by decide) per_basicTuple_zmod10 (by decide)

/-- The basic Ducci sequence of $\mathbb{Z}_{10}^3$ is $H$-closed. -/
lemma isHClosedSeq_basicTuple_zmod10 : IsHClosedSeq (basicTuple 10 3) := by
  rw [isHClosedSeq_iff_exists_iterate_eq_shift]
  refine ⟨8, by decide, fun v hv ↦ ?_⟩
  rw [mem_cycle_iff_exists_lt_per, len_basicTuple_zmod10, per_basicTuple_zmod10] at hv
  rcases hv with ⟨k, _, rfl⟩
  have h8 : (map^[8]) ((map^[1]) (basicTuple 10 3)) = shift ((map^[1]) (basicTuple 10 3)) := by
    decide
  rw [← Function.iterate_add_apply, show 8 + (1 + k) = k + (8 + 1) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply map 8 1, h8, map_iterate_shift,
    ← Function.iterate_add_apply, add_comm k 1]

end TransitionGraphZMod10

section BasicSequenceReduction

variable {n : ℕ} {R : Type*}

/-- Because `Papers.arxiv_2502_03345.map` and `Papers.arxiv_2502_03345.shiftZPow` commute,
$D^\alpha(\mathbf{v}) = H^\beta(\mathbf{v})$ implies
$D^{\gamma + \alpha}(\mathbf{v}) = H^\beta(D^\gamma(\mathbf{v}))$ for $\gamma \in \mathbb{N}$. -/
lemma map_iterate_add_eq_shiftZPow_of_cycle [Add R] {v : Fin n → R} {α : ℕ} {β : ℤ}
    (h : (map^[α]) v = shiftZPow β v) (γ : ℕ) :
    (map^[γ + α]) v = shiftZPow β ((map^[γ]) v) := by
  rw [Function.iterate_add_apply, h, map_iterate_shiftZPow]

private lemma shiftZPow_sum [AddCommMonoid R] {ι : Type*} (β : ℤ) (s : Finset ι)
    (f : ι → Fin n → R) :
    shiftZPow β (∑ a ∈ s, f a) = ∑ a ∈ s, shiftZPow β (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, shiftZPow_zero_vec]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, shiftZPow_add_vec, ih]

/-- Linearity transfer from `basicTuple m n`: if
$D^{L + \alpha}(0, \dots, 0, 1) = H^\beta(D^L(0, \dots, 0, 1))$, then
$D^{L + \alpha}(\mathbf{u}) = H^\beta(D^L(\mathbf{u}))$ for all $\mathbf{u} \in \mathbb{Z}_m^n$. -/
lemma forall_map_iterate_add_eq_shiftZPow_of_basicTuple {m n L α : ℕ} {β : ℤ}
    (h : (map^[L + α]) (basicTuple m n) = shiftZPow β ((map^[L]) (basicTuple m n)))
    (u : Fin n → ZMod m) :
    (map^[L + α]) u = shiftZPow β ((map^[L]) u) := by
  rw [map_iterate_eq_sum_smul_basicTuple (L + α) u, h, map_iterate_eq_sum_smul_basicTuple L u,
    shiftZPow_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [shiftZPow_smul, shiftZPow_comm]

/-- If $D^{L + \alpha}(0, \dots, 0, 1) = H^\beta(D^L(0, \dots, 0, 1))$, then
$D^\alpha(\mathbf{v}) = H^\beta(\mathbf{v})$ for every $\mathbf{v} \in K(\mathbb{Z}_m^n)$. -/
lemma forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple {m n L α : ℕ} [NeZero m]
    {β : ℤ} (h : (map^[L + α]) (basicTuple m n) = shiftZPow β ((map^[L]) (basicTuple m n))) :
    ∀ v ∈ cycleSubgroup m n, (map^[α]) v = shiftZPow β v := by
  intro v hv
  have hper : (map^[maxPer m n]) v = v := (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv
  have hmul : ∀ t : ℕ, (map^[t * maxPer m n]) v = v := by
    intro t
    induction t with
    | zero => simp only [zero_mul, Function.iterate_zero, id_eq]
    | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  have hle : L ≤ L * maxPer m n := Nat.le_mul_of_pos_right L (maxPer_pos m n)
  let r := L * maxPer m n - L
  have hr : α + L * maxPer m n = (L + α) + r := by omega
  calc
    (map^[α]) v = (map^[α]) ((map^[L * maxPer m n]) v) := by rw [hmul L]
    _ = (map^[L + α]) ((map^[r]) v) := by
      rw [← Function.iterate_add_apply, hr, Function.iterate_add_apply]
    _ = shiftZPow β ((map^[L]) ((map^[r]) v)) :=
      forall_map_iterate_add_eq_shiftZPow_of_basicTuple h ((map^[r]) v)
    _ = shiftZPow β ((map^[L * maxPer m n]) v) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
    _ = shiftZPow β v := by rw [hmul L]

/-- If $D^{L + \alpha}(0, \dots, 0, 1) = H^\beta(D^L(0, \dots, 0, 1))$, then
$S(H^\beta(\mathbf{u})) = S(\mathbf{u})$ for every $\mathbf{u} \in \mathbb{Z}_m^n$. -/
lemma forall_transitionComp_shiftZPow_eq_of_basicTuple {m n L α : ℕ} {β : ℤ}
    (h : (map^[L + α]) (basicTuple m n) = shiftZPow β ((map^[L]) (basicTuple m n))) :
    ∀ u : Fin n → ZMod m, transitionComp (shiftZPow β u) = transitionComp u := by
  intro u
  rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_exists_iterate_eq]
  refine ⟨L + α, L, ?_⟩
  rw [map_iterate_shiftZPow, forall_map_iterate_add_eq_shiftZPow_of_basicTuple h u]

/-- $\mathbb{Z}_m^n$ is $H$-closed if and only if its basic Ducci sequence is $H$-closed. -/
theorem isHClosed_iff_isHClosedSeq_basicTuple (m n : ℕ) [NeZero m] :
    IsHClosed m n ↔ IsHClosedSeq (basicTuple m n) := by
  constructor
  · intro h
    exact h (basicTuple m n)
  · intro hbasic u
    obtain ⟨α, hα, hstep⟩ := (isHClosedSeq_iff_exists_iterate_eq_shift (basicTuple m n)).mp hbasic
    have hmem : (map^[maxLen m n]) (basicTuple m n) ∈ cycle (basicTuple m n) := by
      rw [mem_cycle_iff_exists_ge_len]
      exact ⟨maxLen m n, le_rfl, rfl⟩
    have heq : (map^[maxLen m n + α]) (basicTuple m n) =
        shiftZPow 1 ((map^[maxLen m n]) (basicTuple m n)) := by
      rw [add_comm, Function.iterate_add_apply, hstep _ hmem, shiftZPow_one]
    have hcyc := forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple heq
    rw [isHClosedSeq_iff_exists_iterate_eq_shift]
    refine ⟨α, hα, fun v hv ↦ ?_⟩
    have hvK : v ∈ cycleSubgroup m n := (mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩
    simpa only [shiftZPow_one] using hcyc v hvK

/-- $\mathbb{Z}_m^n$ is weakly $H$-closed if and only if its basic Ducci sequence is weakly
$H$-closed. -/
theorem isWeaklyHClosed_iff_isWeaklyHClosedSeq_basicTuple (m n : ℕ) [NeZero m] :
    IsWeaklyHClosed m n ↔ IsWeaklyHClosedSeq (basicTuple m n) := by
  constructor
  · intro h
    exact h (basicTuple m n)
  · intro hbasic u
    obtain ⟨α, _, β, hlo, hhi, hne, hstep⟩ :=
      (isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow (basicTuple m n)).mp hbasic
    have hmem : (map^[maxLen m n]) (basicTuple m n) ∈ cycle (basicTuple m n) := by
      rw [mem_cycle_iff_exists_ge_len]
      exact ⟨maxLen m n, le_rfl, rfl⟩
    have heq : (map^[maxLen m n + α]) (basicTuple m n) =
        shiftZPow β ((map^[maxLen m n]) (basicTuple m n)) := by
      rw [add_comm, Function.iterate_add_apply, hstep _ hmem]
    exact (isWeaklyHClosedSeq_def u).mpr
      ⟨β, hlo, hhi, hne, forall_transitionComp_shiftZPow_eq_of_basicTuple heq u⟩

/-- If $n \ge 2$ and $D^{L + \alpha}(0, \dots, 0, 1) = H^\beta(D^L(0, \dots, 0, 1))$ with
$\gcd(|\beta|, n) = 1$, then $\mathbb{Z}_m^n$ is $H$-closed. -/
theorem isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime {m n L α : ℕ} [NeZero m]
    (hn : 2 ≤ n) {β : ℤ}
    (h : (map^[L + α]) (basicTuple m n) = shiftZPow β ((map^[L]) (basicTuple m n)))
    (hcop : Nat.Coprime β.natAbs n) :
    IsHClosed m n := by
  have hcyc := forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple h
  let α' : ℕ := if α = 0 then maxPer m n else α
  have hα' : 0 < α' := by
    by_cases h0 : α = 0
    · simp only [α', h0, ↓reduceIte, maxPer_pos]
    · simp only [α', h0, ↓reduceIte]
      exact Nat.pos_of_ne_zero h0
  have hstep' : ∀ v ∈ cycleSubgroup m n, (map^[α']) v = shiftZPow β v := by
    intro v hv
    by_cases h0 : α = 0
    · simp only [α', h0, ↓reduceIte, (mem_cycleSubgroup_iff_iterate_maxPer_eq v).mp hv]
      simpa only [h0, Function.iterate_zero, id_eq] using hcyc v hv
    · simp only [α', h0, ↓reduceIte]
      exact hcyc v hv
  have hn_pos : (0 : ℤ) < n := by omega
  let β' : ℤ := β % (n : ℤ)
  have hlo : -(n : ℤ) < β' := lt_of_lt_of_le (by omega) (Int.emod_nonneg β hn_pos.ne')
  have hhi : β' < n := Int.emod_lt_of_pos β hn_pos
  have hmod : β' ≡ β [ZMOD n] := Int.mod_modEq β n
  have hcop' : Nat.Coprime β'.natAbs n := by
    rw [Nat.Coprime]
    have hg1 : Int.gcd β' (n : ℤ) = Int.gcd β (n : ℤ) := Int.gcd_emod β n
    have hg2 : Int.gcd β (n : ℤ) = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast] using hcop
    simpa only [Int.gcd, Int.natAbs_natCast] using hg1.trans hg2
  rw [isHClosed_def]
  intro u
  rw [isHClosedSeq_iff_exists_iterate_eq_shiftZPow_coprime hn]
  refine ⟨α', hα', β', hlo, hhi, hcop', fun v hv ↦ ?_⟩
  rw [shiftZPow_eq_of_modEq hmod]
  exact hstep' v ((mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩)

/-- Every Ducci sequence on $\mathbb{Z}_{10}^3$ is $H$-closed. -/
theorem isHClosed_10_3 : IsHClosed 10 3 :=
  (isHClosed_iff_isHClosedSeq_basicTuple 10 3).mpr isHClosedSeq_basicTuple_zmod10

end BasicSequenceReduction

section WeaklyHClosedZMod3Pow12

private lemma map_three_zmod3 {n : ℕ} (u : Fin n → ZMod 3) :
    (map^[3]) u = u + (shift^[3]) u := by
  have h2 : (map^[2]) u = u + shift u + shift u + (shift^[2]) u := by
    rw [Function.iterate_succ_apply', Function.iterate_one, map_eq_add_shift u, map_add,
      map_eq_add_shift u, map_eq_add_shift (shift u),
      show shift (shift u) = (shift^[2]) u from rfl]
    ext i; simp only [Pi.add_apply]; ring
  rw [Function.iterate_succ_apply', h2, map_add, map_add, map_add, map_eq_add_shift u,
    map_eq_add_shift (shift u), map_eq_add_shift ((shift^[2]) u),
    show shift (shift u) = (shift^[2]) u from rfl,
    show shift ((shift^[2]) u) = (shift^[3]) u from rfl]
  ext i; simp only [Pi.add_apply]
  calc
    u i + shift u i + (shift u i + shift^[2] u i) + (shift u i + shift^[2] u i) +
        (shift^[2] u i + shift^[3] u i)
      = u i + 3 * shift u i + 3 * shift^[2] u i + shift^[3] u i := by ring
    _ = u i + (0 : ZMod 3) * shift u i + (0 : ZMod 3) * shift^[2] u i + shift^[3] u i := by
        rw [show (3 : ZMod 3) = 0 from rfl]
    _ = u i + shift^[3] u i := by ring

private lemma map_iterate_6_basicTuple_zmod3_12 :
    (map^[3 + 6]) (basicTuple 3 12) = shiftZPow (-3) ((map^[3]) (basicTuple 3 12)) := by
  have hmod : (-3 : ℤ) ≡ (9 : ℕ) [ZMOD 12] := by decide
  rw [shiftZPow_eq_of_modEq hmod, shiftZPow_ofNat]
  let u := basicTuple 3 12
  change (map^[3 + 6]) u = (shift^[9]) ((map^[3]) u)
  have h6 : (map^[6]) u = u + (shift^[3]) u + (shift^[3]) u + (shift^[6]) u := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, Function.iterate_add_apply, map_three_zmod3,
      map_three_zmod3, shift_iterate_add, ← Function.iterate_add_apply,
      show 3 + 3 = 6 from rfl]
    ext i; simp only [Pi.add_apply]; ring
  have h9 : (map^[3 + 6]) u = u + (shift^[9]) u := by
    rw [Function.iterate_add_apply, h6, map_three_zmod3, shift_iterate_add, shift_iterate_add,
      shift_iterate_add, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show 3 + 3 = 6 from rfl, show 3 + 6 = 9 from rfl]
    ext i; simp only [Pi.add_apply]
    calc
      u i + shift^[3] u i + shift^[3] u i + shift^[6] u i +
          (shift^[3] u i + shift^[6] u i + shift^[6] u i + shift^[9] u i)
        = u i + 3 * shift^[3] u i + 3 * shift^[6] u i + shift^[9] u i := by ring
      _ = u i + (0 : ZMod 3) * shift^[3] u i + (0 : ZMod 3) * shift^[6] u i +
            shift^[9] u i := by rw [show (3 : ZMod 3) = 0 from rfl]
      _ = u i + shift^[9] u i := by ring
  rw [h9, map_three_zmod3, shift_iterate_add, ← Function.iterate_add_apply,
    show 9 + 3 = 12 from rfl, shift_iterate_self, add_comm]

/-- Every $\mathbf{v} \in K(\mathbb{Z}_3^{12})$ satisfies $D^6(\mathbf{v}) = H^{-3}(\mathbf{v})$. -/
lemma cycleSubgroup_map_iterate_6_zmod3_12 :
    ∀ v ∈ cycleSubgroup 3 12, (map^[6]) v = shiftZPow (-3) v :=
  forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple map_iterate_6_basicTuple_zmod3_12

/-- For every $\mathbf{u} \in \mathbb{Z}_3^{12}$ and every integer $\beta$ with $3 \mid \beta$,
$S(H^\beta(\mathbf{u})) = S(\mathbf{u})$. -/
lemma transitionComp_shiftZPow_zmod3_12_of_dvd (u : Fin 12 → ZMod 3) {β : ℤ}
    (hdvd : (3 : ℤ) ∣ β) :
    transitionComp (shiftZPow β u) = transitionComp u := by
  have h3 : ∀ w : Fin 12 → ZMod 3, transitionComp (shiftZPow (-3) w) = transitionComp w :=
    forall_transitionComp_shiftZPow_eq_of_basicTuple map_iterate_6_basicTuple_zmod3_12
  have h3pos : ∀ w : Fin 12 → ZMod 3, transitionComp (shiftZPow 3 w) = transitionComp w := by
    intro w
    have heq := (h3 (shiftZPow 3 w)).symm
    rwa [← shiftZPow_add, neg_add_cancel, shiftZPow_zero] at heq
  have hmul : ∀ (k : ℕ) (w : Fin 12 → ZMod 3),
      transitionComp (shiftZPow (3 * (k : ℤ)) w) = transitionComp w := by
    intro k
    induction k with
    | zero => intro w; simp only [Nat.cast_zero, mul_zero, shiftZPow_zero]
    | succ k ih =>
      intro w
      rw [Nat.cast_succ, mul_add, mul_one, shiftZPow_add, ih, h3pos]
  rcases hdvd with ⟨k, rfl⟩
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact hmul m u
  · have heq := (hmul m (shiftZPow (3 * -(m : ℤ)) u)).symm
    rwa [← shiftZPow_add, ← mul_add, add_neg_cancel, mul_zero, shiftZPow_zero] at heq

private def foldMod3 (u : Fin 12 → ZMod 3) (j : Fin 3) : ZMod 3 :=
  u ⟨j.val, by omega⟩ + u ⟨j.val + 3, by omega⟩ +
    u ⟨j.val + 6, by omega⟩ + u ⟨j.val + 9, by omega⟩

private lemma foldMod3_add (u v : Fin 12 → ZMod 3) :
    foldMod3 (u + v) = foldMod3 u + foldMod3 v := by
  ext j; simp only [foldMod3, Pi.add_apply]; ring

private lemma foldMod3_shift (u : Fin 12 → ZMod 3) :
    foldMod3 (shift u) = shift (foldMod3 u) := by
  ext j; fin_cases j <;> simp only [foldMod3, shift_apply_mk]; ring

private lemma foldMod3_map (u : Fin 12 → ZMod 3) :
    foldMod3 (map u) = map (foldMod3 u) := by
  rw [map_eq_add_shift, foldMod3_add, foldMod3_shift, map_eq_add_shift]

private lemma foldMod3_map_iterate (r : ℕ) (u : Fin 12 → ZMod 3) :
    foldMod3 ((map^[r]) u) = (map^[r]) (foldMod3 u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', foldMod3_map, ih]

private lemma foldMod3_shift_iterate (r : ℕ) (u : Fin 12 → ZMod 3) :
    foldMod3 ((shift^[r]) u) = (shift^[r]) (foldMod3 u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', foldMod3_shift, ih]

private lemma foldMod3_shiftZPow (β : ℤ) (u : Fin 12 → ZMod 3) :
    foldMod3 (shiftZPow β u) = shiftZPow β (foldMod3 u) := by
  have h12 : (12 : ℤ) ≠ 0 := by decide
  let r : ℕ := (β % 12).toNat
  have hr : (r : ℤ) = β % 12 := Int.toNat_of_nonneg (Int.emod_nonneg β h12)
  have hmod12 : β ≡ (r : ℤ) [ZMOD 12] := by
    rw [hr]
    exact (Int.mod_modEq β 12).symm
  have hmod3 : β ≡ (r : ℤ) [ZMOD 3] := hmod12.of_dvd (by decide)
  rw [shiftZPow_eq_of_modEq hmod12, shiftZPow_eq_of_modEq hmod3,
    shiftZPow_ofNat, shiftZPow_ofNat, foldMod3_shift_iterate]

private lemma foldMod3_basicTuple : foldMod3 (basicTuple 3 12) = basicTuple 3 3 := by
  decide

/-- For $\beta \in \mathbb{Z}$, $S(H^\beta(0, \dots, 0, 1)) = S(0, \dots, 0, 1)$ in
$\mathbb{Z}_3^{12}$ if and only if $3 \mid \beta$. -/
lemma transitionComp_shiftZPow_basicTuple_zmod3_12_iff (β : ℤ) :
    transitionComp (shiftZPow β (basicTuple 3 12)) = transitionComp (basicTuple 3 12) ↔
      (3 : ℤ) ∣ β := by
  refine ⟨fun htc ↦ ?_, fun hdvd ↦ transitionComp_shiftZPow_zmod3_12_of_dvd _ hdvd⟩
  have hmem : shiftZPow β (basicTuple 3 12) ∈ transitionComp (basicTuple 3 12) :=
    (transitionComp_eq_iff_mem _ _).mp htc
  rw [mem_transitionComp_iff_exists_iterate_eq] at hmem
  rcases hmem with ⟨a, b, hab⟩
  have hfold : (map^[a]) (basicTuple 3 3) = shiftZPow β ((map^[b]) (basicTuple 3 3)) := by
    have := congrArg foldMod3 hab
    rwa [foldMod3_map_iterate, foldMod3_map_iterate, foldMod3_shiftZPow,
      foldMod3_basicTuple, map_iterate_shiftZPow] at this
  have h6 : (map^[6]) (basicTuple 3 3) = basicTuple 3 3 := by decide
  have h6mul : ∀ m : ℕ, (map^[6 * m]) (basicTuple 3 3) = basicTuple 3 3 := by
    intro m
    induction m with
    | zero => simp only [mul_zero, Function.iterate_zero, id_eq]
    | succ m ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, h6]
  have hstep : (map^[a + 5 * b]) (basicTuple 3 3) = shiftZPow β (basicTuple 3 3) := by
    have := congrArg (map^[5 * b]) hfold
    rw [← Function.iterate_add_apply, add_comm (5 * b) a, map_iterate_shiftZPow,
      ← Function.iterate_add_apply, show 5 * b + b = 6 * b by omega, h6mul b] at this
    exact this
  have hred : (map^[(a + 5 * b) % 6]) (basicTuple 3 3) = (map^[a + 5 * b]) (basicTuple 3 3) := by
    have hdiv := Nat.div_add_mod (a + 5 * b) 6
    conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, h6mul]
  let k := (a + 5 * b) % 6
  have hk : k < 6 := Nat.mod_lt _ (by decide)
  have heq : (map^[k]) (basicTuple 3 3) = shiftZPow (β % 3) (basicTuple 3 3) := by
    rw [hred, hstep]
    exact shiftZPow_eq_of_modEq (Int.mod_modEq β 3).symm _
  by_contra hndvd
  have hmod_ne : β % 3 ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
  have hnn : 0 ≤ β % 3 := Int.emod_nonneg β (by decide)
  have hlt : β % 3 < 3 := Int.emod_lt_of_pos β (by decide)
  have hr : β % 3 = 1 ∨ β % 3 = 2 := by omega
  rcases hr with hr1 | hr2
  · rw [hr1, shiftZPow_one] at heq
    interval_cases k <;> exact absurd heq (by decide)
  · rw [hr2, show (2 : ℤ) = (2 : ℕ) from rfl, shiftZPow_ofNat] at heq
    interval_cases k <;> exact absurd heq (by decide)

/-- Every tuple $\mathbf{u} \in \mathbb{Z}_3^{12}$ satisfies
$S(H^\beta(\mathbf{u})) = S(\mathbf{u})$ if and only if $3 \mid \beta$. -/
lemma forall_transitionComp_shiftZPow_zmod3_12_iff (β : ℤ) :
    (∀ u : Fin 12 → ZMod 3, transitionComp (shiftZPow β u) = transitionComp u) ↔
      (3 : ℤ) ∣ β :=
  ⟨fun h ↦ (transitionComp_shiftZPow_basicTuple_zmod3_12_iff β).mp (h (basicTuple 3 12)),
    fun hdvd u ↦ transitionComp_shiftZPow_zmod3_12_of_dvd u hdvd⟩

/-- $\mathbb{Z}_3^{12}$ is weakly $H$-closed. -/
theorem isWeaklyHClosed_3_12 : IsWeaklyHClosed 3 12 := by
  rw [isWeaklyHClosed_def]
  intro u
  exact (isWeaklyHClosedSeq_def u).mpr
    ⟨-3, by decide, by decide, by decide,
      transitionComp_shiftZPow_zmod3_12_of_dvd u (by decide)⟩

/-- $\mathbb{Z}_3^{12}$ is not $H$-closed. -/
theorem not_isHClosed_3_12 : ¬ IsHClosed 3 12 := by
  intro h
  have h1 := (isHClosedSeq_iff_transitionComp_eq (basicTuple 3 12)).mp
    (h (basicTuple 3 12)) 1 (by decide) (by decide)
  rw [transitionComp_shiftZPow_basicTuple_zmod3_12_iff] at h1
  exact absurd h1 (by decide)

end WeaklyHClosedZMod3Pow12

end Papers.arxiv_2502_03345
