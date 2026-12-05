module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Advanced
   MST3 Encryption scheme based on generalized Suzuki 2-groups", arXiv:2504.11804,
   https://arxiv.org/abs/2504.11804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Group.Center
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Suzuki 2-Groups $A_l(n, \theta)$

This module formalizes the generalized Suzuki 2-groups $A_l(n, \theta)$ introduced by Hanaki (1996)
and used as the algebraic platform in Gennady Khalimov and Yevgen Kotukh, *Advanced MST3 Encryption
scheme based on generalized Suzuki 2-groups* (`arXiv:2504.11804`, Section *BASIC APPROACH* and
Section *COMPUTATIONAL VALIDATION OF PROPOSED APPROACH*).

## Main definitions

* `Papers.arxiv_2504_11804.GenSuzuki`: the carrier type of tuples $S(a_1, \dots, a_l)$ over a
  commutative ring `R` equipped with a ring endomorphism `θ : R →+* R`, together with its `Group`
  instance via truncated skew-polynomial multiplication in $R[t; \theta]/(t^{l+1})$.
* `Papers.arxiv_2504_11804.GenSuzuki.coordEmbed`: embedding $c \mapsto S(0, \dots, c, \dots, 0)$
  into a single coordinate $k \in \mathrm{Fin}\, l$.
* `Papers.arxiv_2504_11804.GenSuzuki.filtrationSubgroup`: the canonical normal filtration
  subgroup of elements whose first `k` coordinates vanish.
* `Papers.arxiv_2504_11804.GenSuzuki.lastCoordSubgroup`: the subgroup $\{S(0, \dots, 0, c)\}$.

## Main results

* `Papers.arxiv_2504_11804.GenSuzuki.card_eq`: $|A_l(R, \theta)| = |R|^l$, specializing to
  $|A_l(\mathbb{F}_{2^n}, \theta)| = 2^{nl}$ and `IsPGroup 2`.
* `Papers.arxiv_2504_11804.GenSuzuki.inv_coords_charTwo`: the sign-free characteristic-2
  recursive inverse formula from the source paper, plus explicit $l = 2$ and $l = 4$ Frobenius
  multiplication and inverse identities.
* `Papers.arxiv_2504_11804.GenSuzuki.center_eq_lastCoordSubgroup_iff` and
  `Papers.arxiv_2504_11804.GenSuzuki.center_galoisField_frobenius_iff`: exact characterization
  $Z(A_l(F, \theta)) = \{S(0, \dots, 0, c)\} \iff \forall m \in \{1, \dots, l-1\},\, \theta^m \ne
  \mathrm{id}$ (for Frobenius on $\mathbb{F}_{2^n}$, equivalently $l \le n$), with concrete
  counterexamples `abelian_genSuzuki_f2` ($n = 1, l = 2$) and `center_strictly_larger_f4_l3`
  ($n = 2, l = 3$).
* `Papers.arxiv_2504_11804.GenSuzuki.right_cancel_prod_coords` and
  `Papers.arxiv_2504_11804.GenSuzuki.left_cancel_prod_coords`: the filtration cancellation
  invariants powering iterative decryption in the proposed MST3 scheme.
-/

public section

namespace Papers.arxiv_2504_11804

/-- Elements $S(a_1, \dots, a_l)$ of the generalized Suzuki group $A_l(R, \theta)$ over a ring `R`
with twisting endomorphism `θ : R →+* R`. Coordinates are 0-indexed (`Fin l`), where `coords 0`
corresponds to $a_1$ and `coords ⟨l - 1, _⟩` to $a_l$. -/
@[ext]
public structure GenSuzuki (R : Type*) [Semiring R] (l : ℕ) (θ : R →+* R) where
  /-- The coordinate tuple `(a₁, ..., aₗ)` of `S(a₁, ..., aₗ)`. -/
  coords : Fin l → R

namespace GenSuzuki

section IterateHelpers

variable {R : Type*} [CommRing R] (θ : R →+* R)

private theorem iterate_map_zero (r : ℕ) : θ^[r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_map_one (r : ℕ) : θ^[r] 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_one]

private theorem iterate_map_add (r : ℕ) (x y : R) : θ^[r] (x + y) = θ^[r] x + θ^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem iterate_map_mul (r : ℕ) (x y : R) : θ^[r] (x * y) = θ^[r] x * θ^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_mul]

private theorem iterate_map_sum {ι : Type*} (s : Finset ι) (f : ι → R) (r : ℕ) :
    θ^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, θ^[r] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_map_add, ih]

end IterateHelpers

section SkewModel

variable {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}

/-- Embed `GenSuzuki R l θ` into truncated skew polynomials `Fin (l + 1) → R` with constant
term `1` and degree-`k` coefficient `a.coords (k - 1)` for `1 ≤ k ≤ l`. -/
private def toSkew (a : GenSuzuki R l θ) : Fin (l + 1) → R
  | ⟨0, _⟩ => 1
  | ⟨k + 1, hk⟩ => a.coords ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem toSkew_zero (a : GenSuzuki R l θ) : toSkew a ⟨0, Nat.succ_pos l⟩ = 1 := rfl

private theorem toSkew_succ (a : GenSuzuki R l θ) (k : ℕ) (hk : k < l) :
    toSkew a ⟨k + 1, Nat.succ_lt_succ hk⟩ = a.coords ⟨k, hk⟩ := rfl

/-- Constant-1 skew polynomial `1 + 0·t + ... + 0·t^l`. -/
private def skewOne : Fin (l + 1) → R
  | ⟨0, _⟩ => 1
  | ⟨_ + 1, _⟩ => 0

/-- Multiplication in the truncated skew-polynomial ring `R[t; θ]/(t^{l+1})` where
`a * t = t * θ a`. -/
private def skewMul (θ : R →+* R) (f g : Fin (l + 1) → R) (k : Fin (l + 1)) : R :=
  ∑ p ∈ Finset.antidiagonal k.1,
    if hp : p.1 < l + 1 ∧ p.2 < l + 1 then
      θ^[p.2] (f ⟨p.1, hp.1⟩) * g ⟨p.2, hp.2⟩
    else 0

private theorem skewMul_zero (f g : Fin (l + 1) → R) :
    skewMul θ f g ⟨0, Nat.succ_pos l⟩ = f ⟨0, Nat.succ_pos l⟩ * g ⟨0, Nat.succ_pos l⟩ := by
  simp [skewMul]

private theorem skewMul_one_right (f : Fin (l + 1) → R) :
    skewMul θ f skewOne = f := by
  funext ⟨k, hk⟩
  unfold skewMul
  rw [Finset.sum_eq_single (k, 0)]
  · simp [skewOne, hk]
  · intro ⟨a, b⟩ hab hne
    have hsum : a + b = k := Finset.mem_antidiagonal.mp hab
    have hb : b ≠ 0 := by
      intro hb0
      apply hne
      ext
      · omega
      · exact hb0
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    have h1 : a < l + 1 := by omega
    have h2 : b' + 1 < l + 1 := by omega
    simp [skewOne, h1, h2]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr (Nat.add_zero k))

private theorem skewMul_one_left (f : Fin (l + 1) → R) :
    skewMul θ skewOne f = f := by
  funext ⟨k, hk⟩
  unfold skewMul
  rw [Finset.sum_eq_single (0, k)]
  · simp [skewOne, hk]
  · intro ⟨a, b⟩ hab hne
    have hsum : a + b = k := Finset.mem_antidiagonal.mp hab
    have ha : a ≠ 0 := by
      intro ha0
      apply hne
      ext
      · exact ha0
      · omega
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have h1 : a' + 1 < l + 1 := by omega
    have h2 : b < l + 1 := by omega
    simp [skewOne, h1, h2]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr (Nat.zero_add k))

private theorem skewMul_assoc (f g h : Fin (l + 1) → R) :
    skewMul θ (skewMul θ f g) h = skewMul θ f (skewMul θ g h) := by
  funext ⟨k, hk⟩
  let S := ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
    (fun t : (ℕ × ℕ) × ℕ => t.1.1 + t.1.2 + t.2 = k)
  have hLHS : skewMul θ (skewMul θ f g) h ⟨k, hk⟩ =
      ∑ t ∈ S, if ht : t.1.1 < l + 1 ∧ t.1.2 < l + 1 ∧ t.2 < l + 1 then
        θ^[t.1.2 + t.2] (f ⟨t.1.1, ht.1⟩) * θ^[t.2] (g ⟨t.1.2, ht.2.1⟩) * h ⟨t.2, ht.2.2⟩
      else 0 := by
    unfold skewMul
    have h1 : ∀ p ∈ Finset.antidiagonal k,
        (if hp : p.1 < l + 1 ∧ p.2 < l + 1 then
          θ^[p.2] (∑ q ∈ Finset.antidiagonal p.1,
            if hq : q.1 < l + 1 ∧ q.2 < l + 1 then
              θ^[q.2] (f ⟨q.1, hq.1⟩) * g ⟨q.2, hq.2⟩
            else 0) * h ⟨p.2, hp.2⟩
        else 0) =
        ∑ q ∈ Finset.antidiagonal p.1,
          if hqt : q.1 < l + 1 ∧ q.2 < l + 1 ∧ p.2 < l + 1 then
            θ^[q.2 + p.2] (f ⟨q.1, hqt.1⟩) * θ^[p.2] (g ⟨q.2, hqt.2.1⟩) * h ⟨p.2, hqt.2.2⟩
          else 0 := by
      intro ⟨m, r⟩ hmr
      have hm_r : m + r = k := Finset.mem_antidiagonal.mp hmr
      have hm_lt : m < l + 1 := by omega
      have hr_lt : r < l + 1 := by omega
      simp only [hm_lt, hr_lt, and_self, ↓reduceDIte, iterate_map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
      have ha_lt : a < l + 1 := by omega
      have hb_lt : b < l + 1 := by omega
      simp only [ha_lt, hb_lt, and_self, ↓reduceDIte, iterate_map_mul]
      rw [← Function.iterate_add_apply, Nat.add_comm r b]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ((x.2.1, x.2.2), x.1.2)) ?_ ?_ ?_ ?_
    · intro ⟨⟨m, r⟩, ⟨a, b⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro ⟨⟨m₁, r₁⟩, ⟨a₁, b₁⟩⟩ hx₁ ⟨⟨m₂, r₂⟩, ⟨a₂, b₂⟩⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      have hm : m₁ = m₂ := by omega
      subst hm
      rfl
    · intro ⟨⟨a, b⟩, r⟩ ht
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨(a + b, r), (a, b)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨ht.2, trivial⟩
    · intro ⟨⟨m, r⟩, ⟨a, b⟩⟩ _
      rfl
  have hRHS : skewMul θ f (skewMul θ g h) ⟨k, hk⟩ =
      ∑ t ∈ S, if ht : t.1.1 < l + 1 ∧ t.1.2 < l + 1 ∧ t.2 < l + 1 then
        θ^[t.1.2 + t.2] (f ⟨t.1.1, ht.1⟩) * θ^[t.2] (g ⟨t.1.2, ht.2.1⟩) * h ⟨t.2, ht.2.2⟩
      else 0 := by
    unfold skewMul
    have h1 : ∀ p ∈ Finset.antidiagonal k,
        (if hp : p.1 < l + 1 ∧ p.2 < l + 1 then
          θ^[p.2] (f ⟨p.1, hp.1⟩) * (∑ q ∈ Finset.antidiagonal p.2,
            if hq : q.1 < l + 1 ∧ q.2 < l + 1 then
              θ^[q.2] (g ⟨q.1, hq.1⟩) * h ⟨q.2, hq.2⟩
            else 0)
        else 0) =
        ∑ q ∈ Finset.antidiagonal p.2,
          if hqt : p.1 < l + 1 ∧ q.1 < l + 1 ∧ q.2 < l + 1 then
            θ^[q.1 + q.2] (f ⟨p.1, hqt.1⟩) * θ^[q.2] (g ⟨q.1, hqt.2.1⟩) * h ⟨q.2, hqt.2.2⟩
          else 0 := by
      intro ⟨a, s⟩ has
      have has_eq : a + s = k := Finset.mem_antidiagonal.mp has
      have ha_lt : a < l + 1 := by omega
      have hs_lt : s < l + 1 := by omega
      simp only [ha_lt, hs_lt, and_self, ↓reduceDIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨b, r⟩ hbr => ?_
      have hbr_eq : b + r = s := Finset.mem_antidiagonal.mp hbr
      have hb_lt : b < l + 1 := by omega
      have hr_lt : r < l + 1 := by omega
      simp only [hb_lt, hr_lt, and_self, ↓reduceDIte]
      rw [hbr_eq, mul_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ((x.1.1, x.2.1), x.2.2)) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, s⟩, ⟨b, r⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro ⟨⟨a₁, s₁⟩, ⟨b₁, r₁⟩⟩ hx₁ ⟨⟨a₂, s₂⟩, ⟨b₂, r₂⟩⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      have hs : s₁ = s₂ := by omega
      subst hs
      rfl
    · intro ⟨⟨a, b⟩, r⟩ ht
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨(a, b + r), (b, r)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro ⟨⟨a, s⟩, ⟨b, r⟩⟩ _
      rfl
  rw [hLHS, hRHS]

/-- Core filtration congruence in `R[t; θ]/(t^{l+1})`: if `f, g` agree below degree `k` and differ
by `c` at degree `k` (with `1 ≤ k` and constant term `1`), and `f', g'` agree below degree `k` and
differ by `d` at degree `k` (with constant term `1`), then `f * f'` and `g * g'` agree below
degree `k` and differ by `c + d` at degree `k`. -/
private theorem skewMul_shift (f g f' g' : Fin (l + 1) → R) {k : ℕ} (hk : 1 ≤ k) (c d : R)
    (hf0 : f ⟨0, Nat.succ_pos l⟩ = 1) (hg0 : g ⟨0, Nat.succ_pos l⟩ = 1)
    (hf'0 : f' ⟨0, Nat.succ_pos l⟩ = 1) (hg'0 : g' ⟨0, Nat.succ_pos l⟩ = 1)
    (hfg_lt : ∀ j : Fin (l + 1), j.1 < k → f j = g j)
    (hfg_eq : ∀ hkl : k < l + 1, f ⟨k, hkl⟩ = g ⟨k, hkl⟩ + c)
    (hf'g'_lt : ∀ j : Fin (l + 1), j.1 < k → f' j = g' j)
    (hf'g'_eq : ∀ hkl : k < l + 1, f' ⟨k, hkl⟩ = g' ⟨k, hkl⟩ + d) :
    (∀ j : Fin (l + 1), j.1 < k → skewMul θ f f' j = skewMul θ g g' j) ∧
    (∀ hkl : k < l + 1, skewMul θ f f' ⟨k, hkl⟩ = skewMul θ g g' ⟨k, hkl⟩ + (c + d)) := by
  constructor
  · intro ⟨j, hj⟩ hjk
    unfold skewMul
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    have hsum : a + b = j := Finset.mem_antidiagonal.mp hab
    have ha : a < l + 1 := by omega
    have hb : b < l + 1 := by omega
    simp only [ha, hb, and_self, ↓reduceDIte]
    dsimp only at hjk
    rw [hfg_lt ⟨a, ha⟩ (by dsimp only; omega), hf'g'_lt ⟨b, hb⟩ (by dsimp only; omega)]
  · intro hkl
    unfold skewMul
    have hk_ne : (k, 0) ≠ (0, k) := by
      intro h
      have := (Prod.mk.inj h).1
      omega
    have hmem1 : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (Nat.add_zero k)
    have hmem2 : (0, k) ∈ (Finset.antidiagonal k).erase (k, 0) :=
      Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_antidiagonal.mpr (Nat.zero_add k)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    rw [← Finset.add_sum_erase (Finset.antidiagonal k)
      (fun p => if hp : p.1 < l + 1 ∧ p.2 < l + 1 then
        θ^[p.2] (g ⟨p.1, hp.1⟩) * g' ⟨p.2, hp.2⟩ else 0) hmem1]
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest :
        ∑ p ∈ ((Finset.antidiagonal k).erase (k, 0)).erase (0, k),
          (if hp : p.1 < l + 1 ∧ p.2 < l + 1 then
            θ^[p.2] (f ⟨p.1, hp.1⟩) * f' ⟨p.2, hp.2⟩ else 0) =
        ∑ p ∈ ((Finset.antidiagonal k).erase (k, 0)).erase (0, k),
          (if hp : p.1 < l + 1 ∧ p.2 < l + 1 then
            θ^[p.2] (g ⟨p.1, hp.1⟩) * g' ⟨p.2, hp.2⟩ else 0) := by
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hab
      rcases hab with ⟨hne0k, hnek0, hsum⟩
      have ha_lt_k : a < k := by
        by_contra h
        exact hnek0 (Prod.ext (by omega) (by omega))
      have hb_lt_k : b < k := by
        by_contra h
        exact hne0k (Prod.ext (by omega) (by omega))
      have ha : a < l + 1 := by omega
      have hb : b < l + 1 := by omega
      simp only [ha, hb, and_self, ↓reduceDIte]
      rw [hfg_lt ⟨a, ha⟩ ha_lt_k, hf'g'_lt ⟨b, hb⟩ hb_lt_k]
    rw [hrest]
    simp only [hkl, Nat.succ_pos l, and_self, ↓reduceDIte, Function.iterate_zero, id_eq,
      hf0, hg0, hf'0, hg'0, iterate_map_one, mul_one, one_mul, hfg_eq hkl, hf'g'_eq hkl]
    ring

end SkewModel

section GroupStructure

/-- Identity element `S(0, ..., 0)` of `GenSuzuki R l θ`. -/
@[expose]
public def one (R : Type*) [CommRing R] (l : ℕ) (θ : R →+* R) : GenSuzuki R l θ :=
  ⟨fun _ => 0⟩

variable {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}

/-- Group multiplication on `GenSuzuki R l θ`:
`(a * b)_i = a_i + b_i + ∑_{u < i} θ^{u+1}(a_{i - 1 - u}) * b_u` (0-indexed). -/
@[expose]
public def mul (a b : GenSuzuki R l θ) : GenSuzuki R l θ :=
  ⟨fun i => a.coords i + b.coords i +
    ∑ u : Fin i.1, θ^[u.1 + 1] (a.coords ⟨i.1 - 1 - u.1, by omega⟩) *
      b.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩⟩

/-- Recursive helper defining the `i`-th coordinate of the inverse of `a : GenSuzuki R l θ`. -/
@[expose]
public def invCoord (a : Fin l → R) : ℕ → R :=
  fun i =>
    if hi : i < l then
      -(a ⟨i, hi⟩) -
        ∑ u : Fin i, θ^[u.1 + 1] (a ⟨i - 1 - u.1, by omega⟩) * invCoord a u.1
    else 0
termination_by i => i
decreasing_by exact u.2

/-- Group inverse on `GenSuzuki R l θ`. -/
@[expose]
public def inv (a : GenSuzuki R l θ) : GenSuzuki R l θ :=
  ⟨fun i => invCoord (θ := θ) a.coords i.1⟩

private theorem toSkew_one : toSkew (one R l θ) = skewOne := by
  funext ⟨k, hk⟩
  cases k <;> rfl

private theorem toSkew_mul (a b : GenSuzuki R l θ) :
    toSkew (mul a b) = skewMul θ (toSkew a) (toSkew b) := by
  funext ⟨k, hk⟩
  cases k with
  | zero =>
    rw [toSkew_zero, skewMul_zero, toSkew_zero, toSkew_zero, mul_one]
  | succ i =>
    have hi : i < l := Nat.lt_of_succ_lt_succ hk
    rw [toSkew_succ (mul a b) i hi]
    dsimp only [mul, skewMul]
    have hne : (i + 1, 0) ≠ (0, i + 1) := by
      intro h
      have := (Prod.mk.inj h).1
      omega
    have hmem1 : (i + 1, 0) ∈ Finset.antidiagonal (i + 1) :=
      Finset.mem_antidiagonal.mpr (Nat.add_zero _)
    have hmem2 : (0, i + 1) ∈ (Finset.antidiagonal (i + 1)).erase (i + 1, 0) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_antidiagonal.mpr (Nat.zero_add _)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    have hterm1 : (if hp : i + 1 < l + 1 ∧ 0 < l + 1 then
        θ^[0] (toSkew a ⟨i + 1, hp.1⟩) * toSkew b ⟨0, hp.2⟩ else 0) = a.coords ⟨i, hi⟩ := by
      simp only [hk, Nat.succ_pos l, and_self, ↓reduceDIte, Function.iterate_zero, id_eq]
      rw [toSkew_succ a i hi, toSkew_zero, mul_one]
    have hterm2 : (if hp : 0 < l + 1 ∧ i + 1 < l + 1 then
        θ^[i + 1] (toSkew a ⟨0, hp.1⟩) * toSkew b ⟨i + 1, hp.2⟩ else 0) = b.coords ⟨i, hi⟩ := by
      simp only [hk, Nat.succ_pos l, and_self, ↓reduceDIte]
      rw [toSkew_zero, iterate_map_one, one_mul, toSkew_succ b i hi]
    rw [hterm1, hterm2, ← add_assoc]
    congr 1
    symm
    refine Finset.sum_bij (fun (p : ℕ × ℕ) hp =>
        (⟨p.2 - 1, by
          simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hp
          rcases hp with ⟨h1, h2, hsum⟩
          have hp2_pos : 0 < p.2 := by
            by_contra h
            exact h2 (Prod.ext (by omega) (by omega))
          have hp1_pos : 0 < p.1 := by
            by_contra h
            exact h1 (Prod.ext (by omega) (by omega))
          omega⟩ : Fin i)) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hp₁ hp₂
      have hb1_pos : 0 < b₁ := by
        by_contra h
        exact hp₁.2.1 (Prod.ext (by omega) (by omega))
      have hb2_pos : 0 < b₂ := by
        by_contra h
        exact hp₂.2.1 (Prod.ext (by omega) (by omega))
      have hb_eq : b₁ - 1 = b₂ - 1 := congrArg Fin.val heq
      exact Prod.ext (by omega) (by omega)
    · intro u _
      refine ⟨(i - u.1, u.1 + 1), ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by omega⟩
        · intro h
          have := (Prod.mk.inj h).1
          omega
        · intro h
          have := (Prod.mk.inj h).2
          omega
      · ext
        simp
    · intro ⟨p1, p2⟩ hp
      simp only [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hp2_pos : 0 < p2 := by
        by_contra h
        exact hp.2.1 (Prod.ext (by omega) (by omega))
      have hp1_pos : 0 < p1 := by
        by_contra h
        exact hp.1 (Prod.ext (by omega) (by omega))
      have h1 : p1 < l + 1 := by omega
      have h2 : p2 < l + 1 := by omega
      simp only [h1, h2, and_self, ↓reduceDIte]
      have hp2_eq : p2 - 1 + 1 = p2 := by omega
      have hp1_eq : (i - 1 - (p2 - 1)) + 1 = p1 := by omega
      have ha_eq : toSkew a ⟨p1, h1⟩ = a.coords ⟨i - 1 - (p2 - 1), by omega⟩ := by
        have hfin : (⟨p1, h1⟩ : Fin (l + 1)) = ⟨(i - 1 - (p2 - 1)) + 1, by omega⟩ := by
          ext; exact hp1_eq.symm
        rw [hfin, toSkew_succ a (i - 1 - (p2 - 1)) (by omega)]
      have hb_eq : toSkew b ⟨p2, h2⟩ = b.coords ⟨p2 - 1, by omega⟩ := by
        have hfin : (⟨p2, h2⟩ : Fin (l + 1)) = ⟨(p2 - 1) + 1, by omega⟩ := by
          ext; exact hp2_eq.symm
        rw [hfin, toSkew_succ b (p2 - 1) (by omega)]
      rw [ha_eq, hb_eq, hp2_eq]

private theorem toSkew_injective : Function.Injective (toSkew (R := R) (l := l) (θ := θ)) := by
  intro a b h
  ext i
  have hi := congrFun h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  simpa [toSkew_succ a i.1 i.2, toSkew_succ b i.1 i.2] using hi

private theorem mul_assoc_aux (a b c : GenSuzuki R l θ) :
    mul (mul a b) c = mul a (mul b c) := by
  apply toSkew_injective
  rw [toSkew_mul, toSkew_mul, toSkew_mul, toSkew_mul, skewMul_assoc]

private theorem one_mul_aux (a : GenSuzuki R l θ) : mul (one R l θ) a = a := by
  apply toSkew_injective
  rw [toSkew_mul, toSkew_one, skewMul_one_left]

private theorem mul_one_aux (a : GenSuzuki R l θ) : mul a (one R l θ) = a := by
  apply toSkew_injective
  rw [toSkew_mul, toSkew_one, skewMul_one_right]

private theorem mul_inv_aux (a : GenSuzuki R l θ) : mul a (inv a) = one R l θ := by
  ext ⟨i, hi⟩
  unfold mul inv one
  simp only
  conv_lhs => arg 1; arg 2; rw [invCoord]
  simp only [hi, ↓reduceDIte]
  ring

private theorem inv_mul_aux (a : GenSuzuki R l θ) : mul (inv a) a = one R l θ := by
  let b := inv a
  let c := inv b
  have hab : mul a b = one R l θ := mul_inv_aux a
  have hbc : mul b c = one R l θ := mul_inv_aux b
  calc
    mul b a = mul (mul b a) (one R l θ) := (mul_one_aux _).symm
    _ = mul (mul b a) (mul b c) := by rw [hbc]
    _ = mul b (mul (mul a b) c) := by rw [mul_assoc_aux, ← mul_assoc_aux a b c]
    _ = mul b (mul (one R l θ) c) := by rw [hab]
    _ = mul b c := by rw [one_mul_aux]
    _ = one R l θ := hbc

/-- The group structure on `GenSuzuki R l θ`. -/
public instance instGroup : Group (GenSuzuki R l θ) where
  mul := mul
  one := one R l θ
  inv := inv
  mul_assoc := by intro a b c; exact mul_assoc_aux a b c
  one_mul := by intro a; exact one_mul_aux a
  mul_one := by intro a; exact mul_one_aux a
  inv_mul_cancel := by intro a; exact inv_mul_aux a

/-- Equivalence between `GenSuzuki R l θ` and the coordinate space `Fin l → R`. -/
@[expose]
public def equivPi : GenSuzuki R l θ ≃ (Fin l → R) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `GenSuzuki R l θ` inherited from `R`. -/
public instance instDecidableEq [DecidableEq R] : DecidableEq (GenSuzuki R l θ) :=
  fun a b => decidable_of_iff (a.coords = b.coords) ⟨fun h => GenSuzuki.ext h,
    fun h => congrArg coords h⟩

/-- Finite instance on `GenSuzuki R l θ` inherited from `Fintype R`. -/
public instance instFintype [Fintype R] : Fintype (GenSuzuki R l θ) :=
  Fintype.ofEquiv (Fin l → R) equivPi.symm

/-- `Finite` instance on `GenSuzuki R l θ` inherited from `Finite R`. -/
public instance instFinite [Finite R] : Finite (GenSuzuki R l θ) :=
  Finite.of_equiv (Fin l → R) equivPi.symm

/-- The identity element has all coordinates equal to zero. -/
@[simp]
public theorem one_coords (i : Fin l) : (1 : GenSuzuki R l θ).coords i = 0 := rfl

/-- Coordinate formula for group multiplication in `GenSuzuki R l θ`. -/
public theorem mul_coords (a b : GenSuzuki R l θ) (i : Fin l) :
    (a * b).coords i = a.coords i + b.coords i +
      ∑ u : Fin i.1, θ^[u.1 + 1] (a.coords ⟨i.1 - 1 - u.1, by omega⟩) *
        b.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ := rfl

/-- The first coordinate (0-indexed `0`) of a product is purely additive. -/
@[simp]
public theorem mul_coords_zero {l : ℕ} [NeZero l] (a b : GenSuzuki R l θ) :
    (a * b).coords 0 = a.coords 0 + b.coords 0 := by
  rw [mul_coords, Finset.sum_eq_zero, add_zero]
  intro u _
  have hu := u.2
  simp at hu

/-- Recursive coordinate formula for the inverse in `GenSuzuki R l θ`. -/
public theorem inv_coords (a : GenSuzuki R l θ) (i : Fin l) :
    (a⁻¹).coords i = -(a.coords i) -
      ∑ u : Fin i.1, θ^[u.1 + 1] (a.coords ⟨i.1 - 1 - u.1, by omega⟩) *
        (a⁻¹).coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ := by
  change invCoord (θ := θ) a.coords i.1 = _
  rw [invCoord]
  simp only [i.2, ↓reduceDIte]
  rfl

/-- Characteristic-2 sign-free recursive coordinate formula for the inverse (source paper,
*BASIC APPROACH*, inverse formula). -/
public theorem inv_coords_charTwo [CharP R 2] (a : GenSuzuki R l θ) (i : Fin l) :
    (a⁻¹).coords i = a.coords i +
      ∑ u : Fin i.1, θ^[u.1 + 1] (a.coords ⟨i.1 - 1 - u.1, by omega⟩) *
        (a⁻¹).coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ := by
  rw [inv_coords, CharTwo.neg_eq, sub_eq_add_neg, CharTwo.neg_eq]

/-- Cardinality of `GenSuzuki R l θ`: `|A_l(R, θ)| = |R|^l`. -/
public theorem card_eq [Fintype R] :
    Fintype.card (GenSuzuki R l θ) = (Fintype.card R) ^ l := by
  rw [Fintype.card_congr equivPi, Fintype.card_fun, Fintype.card_fin]

/-- `Nat.card` of `GenSuzuki R l θ`: `Nat.card (GenSuzuki R l θ) = (Nat.card R)^l`. -/
public theorem natCard_eq [Finite R] :
    Nat.card (GenSuzuki R l θ) = (Nat.card R) ^ l := by
  classical
  have : Fintype R := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_eq]

/-- Over `GaloisField 2 n` ($q = 2^n$, $n > 0$), `|A_l(n, θ)| = 2^{n l}`. -/
public theorem card_galoisField_two (n : ℕ) [NeZero n] (l : ℕ)
    (θ : GaloisField 2 n →+* GaloisField 2 n) :
    Nat.card (GenSuzuki (GaloisField 2 n) l θ) = 2 ^ (n * l) := by
  rw [natCard_eq, GaloisField.card 2 n (NeZero.ne n), ← pow_mul]

/-- Over `GaloisField 2 n`, `GenSuzuki (GaloisField 2 n) l θ` is a finite 2-group. -/
public theorem isPGroup_two_galoisField (n : ℕ) [NeZero n] (l : ℕ)
    (θ : GaloisField 2 n →+* GaloisField 2 n) :
    IsPGroup 2 (GenSuzuki (GaloisField 2 n) l θ) := by
  rw [IsPGroup.iff_card]
  exact ⟨n * l, card_galoisField_two n l θ⟩

end GroupStructure

section EmbeddingsAndFiltration

variable {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}

/-- Embedding of a single scalar `c : R` into coordinate `k : Fin l` of `GenSuzuki R l θ`,
yielding `S(0, ..., 0, c, 0, ..., 0)`. -/
@[expose]
public def coordEmbed [DecidableEq (Fin l)] (k : Fin l) (c : R) : GenSuzuki R l θ :=
  ⟨fun i => if i = k then c else 0⟩

/-- Coordinate evaluation of `coordEmbed`. -/
@[simp]
public theorem coordEmbed_coords [DecidableEq (Fin l)] (k i : Fin l) (c : R) :
    (coordEmbed (θ := θ) k c).coords i = if i = k then c else 0 := rfl

/-- `coordEmbed k 0 = 1`. -/
@[simp]
public theorem coordEmbed_zero [DecidableEq (Fin l)] (k : Fin l) :
    coordEmbed (θ := θ) k (0 : R) = 1 := by
  ext i
  simp [coordEmbed]

/-- `coordEmbed k` is injective. -/
public theorem coordEmbed_injective [DecidableEq (Fin l)] (k : Fin l) :
    Function.Injective (coordEmbed (R := R) (l := l) (θ := θ) k) := by
  intro c₁ c₂ h
  have hk := congrArg (fun g => g.coords k) h
  simpa using hk

private theorem toSkew_hmul (a b : GenSuzuki R l θ) :
    toSkew (a * b) = skewMul θ (toSkew a) (toSkew b) := toSkew_mul a b

/-- For `a ∈ GenSuzuki R l θ` and `b` vanishing in all coordinates `< k`, the product `a * b`
agrees with `a` in all coordinates `< k` and shifts coordinate `k` by `b.coords k`. -/
public theorem mul_coords_of_vanish_below {a b : GenSuzuki R l θ} {k : ℕ}
    (hb : ∀ j : Fin l, j.1 < k → b.coords j = 0) :
    (∀ j : Fin l, j.1 < k → (a * b).coords j = a.coords j) ∧
    (∀ hkl : k < l, (a * b).coords ⟨k, hkl⟩ = a.coords ⟨k, hkl⟩ + b.coords ⟨k, hkl⟩) := by
  have hshift := skewMul_shift (θ := θ) (toSkew a) (toSkew a) (toSkew b) skewOne
    (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k)) 0 (if hkl : k < l then b.coords ⟨k, hkl⟩ else 0)
    (toSkew_zero a) (toSkew_zero a) (toSkew_zero b) rfl
    (fun _ _ => rfl) (fun _ => by simp)
    (fun ⟨j, hj⟩ hjk => by
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < l := Nat.lt_of_succ_lt_succ hj
        rw [toSkew_succ b j' hj']
        exact hb ⟨j', hj'⟩ (Nat.lt_of_succ_lt_succ hjk))
    (fun hkl' => by
      have hkl : k < l := Nat.lt_of_succ_lt_succ hkl'
      rw [toSkew_succ b k hkl]
      simp [skewOne, hkl])
  constructor
  · intro j hjk
    have := hshift.1 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hjk)
    rw [← toSkew_hmul, toSkew_succ (a * b) j.1 j.2, skewMul_one_right,
      toSkew_succ a j.1 j.2] at this
    exact this
  · intro hkl
    have := hshift.2 (Nat.succ_lt_succ hkl)
    rw [← toSkew_hmul, toSkew_succ (a * b) k hkl, skewMul_one_right,
      toSkew_succ a k hkl] at this
    simpa [hkl] using this

/-- Core inductive filtration invariant for a list of pairs `(aᵢ, bᵢ)`: if every `bᵢ` vanishes in
all coordinates `< k`, then `∏ (aᵢ * bᵢ)` agrees with `∏ aᵢ` in all coordinates `< k` and shifts
coordinate `k` by `∑ bᵢ.coords k`. -/
public theorem list_prod_mul_coords_of_vanish_below {k : ℕ}
    (L : List (GenSuzuki R l θ × GenSuzuki R l θ))
    (hb : ∀ p ∈ L, ∀ j : Fin l, j.1 < k → p.2.coords j = 0) :
    (∀ j : Fin l, j.1 < k →
      (L.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod.coords j =
        (L.map Prod.fst).prod.coords j) ∧
    (∀ hkl : k < l,
      (L.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod.coords ⟨k, hkl⟩ =
        (L.map Prod.fst).prod.coords ⟨k, hkl⟩ + (L.map (fun p => p.2.coords ⟨k, hkl⟩)).sum) := by
  induction L with
  | nil =>
    exact ⟨fun _ _ => rfl, fun _ => by simp⟩
  | cons hd tl ih =>
    have hhd := mul_coords_of_vanish_below (a := hd.1) (b := hd.2) (k := k)
      (hb hd (List.mem_cons_self ..))
    have htl := ih (fun p hp => hb p (List.mem_cons_of_mem hd hp))
    have hshift := skewMul_shift (θ := θ)
      (toSkew (hd.1 * hd.2)) (toSkew hd.1)
      (toSkew (tl.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod)
      (toSkew (tl.map Prod.fst).prod)
      (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      (if hkl : k < l then hd.2.coords ⟨k, hkl⟩ else 0)
      (if hkl : k < l then (tl.map (fun p => p.2.coords ⟨k, hkl⟩)).sum else 0)
      (toSkew_zero _) (toSkew_zero _) (toSkew_zero _) (toSkew_zero _)
      (fun ⟨j, hj⟩ hjk => by
        cases j with
        | zero => rfl
        | succ j' =>
          have hj' : j' < l := Nat.lt_of_succ_lt_succ hj
          rw [toSkew_succ (hd.1 * hd.2) j' hj', toSkew_succ hd.1 j' hj']
          exact hhd.1 ⟨j', hj'⟩ (Nat.lt_of_succ_lt_succ hjk))
      (fun hkl' => by
        have hkl : k < l := Nat.lt_of_succ_lt_succ hkl'
        rw [toSkew_succ (hd.1 * hd.2) k hkl, toSkew_succ hd.1 k hkl]
        simpa [hkl] using hhd.2 hkl)
      (fun ⟨j, hj⟩ hjk => by
        cases j with
        | zero => rfl
        | succ j' =>
          have hj' : j' < l := Nat.lt_of_succ_lt_succ hj
          rw [toSkew_succ _ j' hj', toSkew_succ _ j' hj']
          exact htl.1 ⟨j', hj'⟩ (Nat.lt_of_succ_lt_succ hjk))
      (fun hkl' => by
        have hkl : k < l := Nat.lt_of_succ_lt_succ hkl'
        rw [toSkew_succ _ k hkl, toSkew_succ _ k hkl]
        simpa [hkl] using htl.2 hkl)
    constructor
    · intro j hjk
      have := hshift.1 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hjk)
      rw [← toSkew_hmul, ← toSkew_hmul, toSkew_succ _ j.1 j.2, toSkew_succ _ j.1 j.2] at this
      simpa [List.map_cons, List.prod_cons] using this
    · intro hkl
      have := hshift.2 (Nat.succ_lt_succ hkl)
      rw [← toSkew_hmul, ← toSkew_hmul, toSkew_succ _ k hkl, toSkew_succ _ k hkl] at this
      simpa [List.map_cons, List.prod_cons, List.sum_cons, hkl, add_assoc] using this

/-- Right-cancellation invariant (`D * y⁻¹`, matching *DECRYPTION STAGE* Steps 8–9): if `D` agrees
with `y` in all coordinates `< k` and shifts coordinate `k` by `c`, then `D * y⁻¹` vanishes in all
coordinates `< k` and equals `c` in coordinate `k`. -/
public theorem right_cancel_coords {D y : GenSuzuki R l θ} {k : ℕ} {c : R}
    (hlt : ∀ j : Fin l, j.1 < k → D.coords j = y.coords j)
    (heq : ∀ hkl : k < l, D.coords ⟨k, hkl⟩ = y.coords ⟨k, hkl⟩ + c) :
    (∀ j : Fin l, j.1 < k → (D * y⁻¹).coords j = 0) ∧
    (∀ hkl : k < l, (D * y⁻¹).coords ⟨k, hkl⟩ = c) := by
  have hshift := skewMul_shift (θ := θ) (toSkew D) (toSkew y) (toSkew y⁻¹) (toSkew y⁻¹)
    (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k)) c 0
    (toSkew_zero _) (toSkew_zero _) (toSkew_zero _) (toSkew_zero _)
    (fun ⟨j, hj⟩ hjk => by
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < l := Nat.lt_of_succ_lt_succ hj
        rw [toSkew_succ D j' hj', toSkew_succ y j' hj']
        exact hlt ⟨j', hj'⟩ (Nat.lt_of_succ_lt_succ hjk))
    (fun hkl' => by
      have hkl : k < l := Nat.lt_of_succ_lt_succ hkl'
      rw [toSkew_succ D k hkl, toSkew_succ y k hkl]
      exact heq hkl)
    (fun _ _ => rfl) (fun _ => by simp)
  constructor
  · intro j hjk
    have := hshift.1 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hjk)
    rw [← toSkew_hmul, ← toSkew_hmul, mul_inv_cancel, toSkew_succ _ j.1 j.2,
      toSkew_succ _ j.1 j.2, one_coords] at this
    exact this
  · intro hkl
    have := hshift.2 (Nat.succ_lt_succ hkl)
    rw [← toSkew_hmul, ← toSkew_hmul, mul_inv_cancel, toSkew_succ _ k hkl,
      toSkew_succ _ k hkl, one_coords] at this
    simpa using this

/-- Left-cancellation invariant (`y⁻¹ * D`, matching *COMPUTATIONAL VALIDATION* Steps 9, 11, 13,
15): if `D` agrees with `y` in all coordinates `< k` and shifts coordinate `k` by `c`, then
`y⁻¹ * D` vanishes in all coordinates `< k` and equals `c` in coordinate `k`. -/
public theorem left_cancel_coords {D y : GenSuzuki R l θ} {k : ℕ} {c : R}
    (hlt : ∀ j : Fin l, j.1 < k → D.coords j = y.coords j)
    (heq : ∀ hkl : k < l, D.coords ⟨k, hkl⟩ = y.coords ⟨k, hkl⟩ + c) :
    (∀ j : Fin l, j.1 < k → (y⁻¹ * D).coords j = 0) ∧
    (∀ hkl : k < l, (y⁻¹ * D).coords ⟨k, hkl⟩ = c) := by
  have hshift := skewMul_shift (θ := θ) (toSkew y⁻¹) (toSkew y⁻¹) (toSkew D) (toSkew y)
    (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k)) 0 c
    (toSkew_zero _) (toSkew_zero _) (toSkew_zero _) (toSkew_zero _)
    (fun _ _ => rfl) (fun _ => by simp)
    (fun ⟨j, hj⟩ hjk => by
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < l := Nat.lt_of_succ_lt_succ hj
        rw [toSkew_succ D j' hj', toSkew_succ y j' hj']
        exact hlt ⟨j', hj'⟩ (Nat.lt_of_succ_lt_succ hjk))
    (fun hkl' => by
      have hkl : k < l := Nat.lt_of_succ_lt_succ hkl'
      rw [toSkew_succ D k hkl, toSkew_succ y k hkl]
      exact heq hkl)
  constructor
  · intro j hjk
    have := hshift.1 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_lt_succ hjk)
    rw [← toSkew_hmul, ← toSkew_hmul, inv_mul_cancel, toSkew_succ _ j.1 j.2,
      toSkew_succ _ j.1 j.2, one_coords] at this
    exact this
  · intro hkl
    have := hshift.2 (Nat.succ_lt_succ hkl)
    rw [← toSkew_hmul, ← toSkew_hmul, inv_mul_cancel, toSkew_succ _ k hkl,
      toSkew_succ _ k hkl, one_coords] at this
    simpa using this

/-- Combined right-cancellation invariant for a list of pairs `(aᵢ, bᵢ)`. -/
public theorem right_cancel_prod_coords {k : ℕ}
    (L : List (GenSuzuki R l θ × GenSuzuki R l θ))
    (hb : ∀ p ∈ L, ∀ j : Fin l, j.1 < k → p.2.coords j = 0) :
    (∀ j : Fin l, j.1 < k →
      ((L.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod *
        (L.map Prod.fst).prod⁻¹).coords j = 0) ∧
    (∀ hkl : k < l,
      ((L.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod *
        (L.map Prod.fst).prod⁻¹).coords ⟨k, hkl⟩ =
        (L.map (fun p => p.2.coords ⟨k, hkl⟩)).sum) := by
  have hprod := list_prod_mul_coords_of_vanish_below L hb
  by_cases hkl : k < l
  · exact right_cancel_coords (c := (L.map (fun p => p.2.coords ⟨k, hkl⟩)).sum)
      hprod.1 (fun h => hprod.2 h)
  · constructor
    · intro j hjk
      exact (right_cancel_coords (c := 0) hprod.1 (fun h => absurd h hkl)).1 j hjk
    · intro h
      exact absurd h hkl

/-- Combined left-cancellation invariant for a list of pairs `(aᵢ, bᵢ)`. -/
public theorem left_cancel_prod_coords {k : ℕ}
    (L : List (GenSuzuki R l θ × GenSuzuki R l θ))
    (hb : ∀ p ∈ L, ∀ j : Fin l, j.1 < k → p.2.coords j = 0) :
    (∀ j : Fin l, j.1 < k →
      ((L.map Prod.fst).prod⁻¹ *
        (L.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod).coords j = 0) ∧
    (∀ hkl : k < l,
      ((L.map Prod.fst).prod⁻¹ *
        (L.map (fun p : GenSuzuki R l θ × GenSuzuki R l θ => p.1 * p.2)).prod).coords ⟨k, hkl⟩ =
        (L.map (fun p => p.2.coords ⟨k, hkl⟩)).sum) := by
  have hprod := list_prod_mul_coords_of_vanish_below L hb
  by_cases hkl : k < l
  · exact left_cancel_coords (c := (L.map (fun p => p.2.coords ⟨k, hkl⟩)).sum)
      hprod.1 (fun h => hprod.2 h)
  · constructor
    · intro j hjk
      exact (left_cancel_coords (c := 0) hprod.1 (fun h => absurd h hkl)).1 j hjk
    · intro h
      exact absurd h hkl

/-- The `k`-th filtration subgroup `G_{k+1} = { S(0, ..., 0, a_{k+1}, ..., a_l) }` of elements
whose first `k` coordinates (0-indexed `0, ..., k - 1`) vanish. -/
public def filtrationSubgroup (k : ℕ) : Subgroup (GenSuzuki R l θ) where
  carrier := { g | ∀ j : Fin l, j.1 < k → g.coords j = 0 }
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb j hj := by
    rw [mul_coords, ha j hj, hb j hj, zero_add, zero_add]
    exact Finset.sum_eq_zero fun u _ => by
      rw [hb ⟨u.1, Nat.lt_trans u.2 j.2⟩ (Nat.lt_trans u.2 hj), mul_zero]
  inv_mem' {a} ha := by
    have hvan : ∀ n (hn : n < l), n < k → (a⁻¹).coords ⟨n, hn⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hnk
        rw [inv_coords, ha ⟨n, hn⟩ hnk, neg_zero, zero_sub]
        have hsum : ∑ u : Fin n, θ^[u.1 + 1] (a.coords ⟨n - 1 - u.1, by omega⟩) *
            (a⁻¹).coords ⟨u.1, Nat.lt_trans u.2 hn⟩ = 0 :=
          Finset.sum_eq_zero fun u _ => by
            rw [ih u.1 u.2 (Nat.lt_trans u.2 hn) (Nat.lt_trans u.2 hnk), mul_zero]
        rw [hsum, neg_zero]
    intro j hj
    exact hvan j.1 j.2 hj

/-- Membership characterization for `filtrationSubgroup`. -/
public theorem mem_filtrationSubgroup_iff {k : ℕ} {g : GenSuzuki R l θ} :
    g ∈ filtrationSubgroup (θ := θ) k ↔ ∀ j : Fin l, j.1 < k → g.coords j = 0 := Iff.rfl

/-- Every filtration subgroup `G_{k+1}` is normal in `GenSuzuki R l θ`. -/
public theorem filtrationSubgroup_normal (k : ℕ) :
    (filtrationSubgroup (R := R) (l := l) (θ := θ) k).Normal where
  conj_mem g hg h := by
    have h1 := mul_coords_of_vanish_below (a := h) (b := g) (k := k) hg
    by_cases hkl : k < l
    · exact (right_cancel_coords (D := h * g) (y := h) (k := k) (c := g.coords ⟨k, hkl⟩)
        h1.1 (fun h' => h1.2 h')).1
    · exact (right_cancel_coords (D := h * g) (y := h) (k := k) (c := 0)
        h1.1 (fun h' => absurd h' hkl)).1

/-- On the lower half `filtrationSubgroup m` with `l ≤ 2 * m` (in particular `G_{m+1}` for
`l = 2 * m` in the basic MST3 scheme), multiplication is purely coordinatewise addition. -/
public theorem mul_coords_of_mem_filtration_half {m : ℕ} (hlm : l ≤ 2 * m)
    {a b : GenSuzuki R l θ}
    (ha : a ∈ filtrationSubgroup (θ := θ) m)
    (hb : b ∈ filtrationSubgroup (θ := θ) m) (i : Fin l) :
    (a * b).coords i = a.coords i + b.coords i := by
  rw [mul_coords]
  have hsum : ∑ u : Fin i.1, θ^[u.1 + 1] (a.coords ⟨i.1 - 1 - u.1, by omega⟩) *
      b.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u.1 < m
    · rw [hb ⟨u.1, Nat.lt_trans u.2 i.2⟩ hu, mul_zero]
    · have ha0 : i.1 - 1 - u.1 < m := by omega
      rw [ha ⟨i.1 - 1 - u.1, by omega⟩ ha0, iterate_map_zero, zero_mul]
  rw [hsum, add_zero]

/-- Elements of `filtrationSubgroup m` commute whenever `l ≤ 2 * m`. -/
public theorem commute_of_mem_filtration_half {m : ℕ} (hlm : l ≤ 2 * m)
    {a b : GenSuzuki R l θ}
    (ha : a ∈ filtrationSubgroup (θ := θ) m)
    (hb : b ∈ filtrationSubgroup (θ := θ) m) :
    a * b = b * a := by
  ext i
  rw [mul_coords_of_mem_filtration_half hlm ha hb,
      mul_coords_of_mem_filtration_half hlm hb ha, add_comm]

/-- Cardinality of `filtrationSubgroup k`: `|G_{k+1}| = |R|^(l - k)` for `k ≤ l`. -/
public theorem card_filtrationSubgroup [Fintype R] {k : ℕ} (hkl : k ≤ l) :
    Nat.card (filtrationSubgroup (R := R) (l := l) (θ := θ) k) = (Fintype.card R) ^ (l - k) := by
  classical
  let e : filtrationSubgroup (R := R) (l := l) (θ := θ) k ≃ (Fin (l - k) → R) :=
    { toFun := fun g j => g.1.coords ⟨k + j.1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun i => if hi : k ≤ i.1 then f ⟨i.1 - k, by omega⟩ else 0⟩,
          fun j hj => by
            have hnk : ¬ k ≤ j.1 := by omega
            simp [hnk]⟩
      left_inv := fun ⟨g, hg⟩ => by
        ext i
        by_cases hi : k ≤ i.1
        · simp only [hi, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
        · simp only [hi, ↓reduceDIte]
          exact (hg i (by omega)).symm
      right_inv := fun f => by
        funext j
        have hk : k ≤ k + j.1 := Nat.le_add_right k j.1
        simp only [hk, ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end EmbeddingsAndFiltration

/-- The last-coordinate subgroup `{ S(0, ..., 0, c) | c ∈ R }` (`filtrationSubgroup (l - 1)`). -/
public def lastCoordSubgroup (R : Type*) [CommRing R] (l : ℕ) (θ : R →+* R) :
    Subgroup (GenSuzuki R l θ) :=
  filtrationSubgroup (R := R) (l := l) (θ := θ) (l - 1)

section LastCoordSubgroup

variable {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}

/-- Membership in `lastCoordSubgroup` holds iff all coordinates `< l - 1` vanish. -/
public theorem mem_lastCoordSubgroup_iff {g : GenSuzuki R l θ} :
    g ∈ lastCoordSubgroup R l θ ↔ ∀ j : Fin l, j.1 < l - 1 → g.coords j = 0 := Iff.rfl

/-- Cardinality of `lastCoordSubgroup` is `|R|` whenever `1 ≤ l`. -/
public theorem card_lastCoordSubgroup [Fintype R] {l : ℕ} (hl : 1 ≤ l) :
    Nat.card (lastCoordSubgroup R l θ) = Fintype.card R := by
  unfold lastCoordSubgroup
  rw [card_filtrationSubgroup (Nat.sub_le l 1)]
  have hsub : l - (l - 1) = 1 := by omega
  rw [hsub, pow_one]

/-- Every element `S(0, ..., 0, c)` lies in the center `Subgroup.center (GenSuzuki R l θ)`. -/
public theorem lastCoordSubgroup_le_center :
    lastCoordSubgroup R l θ ≤ Subgroup.center (GenSuzuki R l θ) := by
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro h
  ext i
  rw [mul_coords, mul_coords]
  have hsum1 : ∑ u : Fin i.1, θ^[u.1 + 1] (h.coords ⟨i.1 - 1 - u.1, by omega⟩) *
      g.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hu : u.1 < l - 1 := by omega
      rw [hg ⟨u.1, Nat.lt_trans u.2 i.2⟩ hu, mul_zero]
  have hsum2 : ∑ u : Fin i.1, θ^[u.1 + 1] (g.coords ⟨i.1 - 1 - u.1, by omega⟩) *
      h.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hu : i.1 - 1 - u.1 < l - 1 := by omega
      rw [hg ⟨i.1 - 1 - u.1, by omega⟩ hu, iterate_map_zero, zero_mul]
  rw [hsum1, hsum2, add_zero, add_zero, add_comm]

end LastCoordSubgroup

section CenterAndNonAbelian

variable {F : Type*} [Field F] {l : ℕ} {θ : F →+* F}

/-- If `l ≥ 2` and `θ ≠ id`, then `GenSuzuki F l θ` is non-abelian. -/
public theorem exists_not_comm_of_ne_id (hl : 2 ≤ l) (hθ : ∃ x : F, θ x ≠ x) :
    ∃ a b : GenSuzuki F l θ, a * b ≠ b * a := by
  classical
  rcases hθ with ⟨x, hx⟩
  refine ⟨coordEmbed ⟨0, by omega⟩ x, coordEmbed ⟨0, by omega⟩ 1, ?_⟩
  intro hcomm
  have h2 := congrArg (fun g => g.coords ⟨1, by omega⟩) hcomm
  have h2' : θ x = x := by simpa [mul_coords, coordEmbed] using h2
  exact hx h2'

/-- If `θ = id`, then `GenSuzuki R l θ` is abelian for every `l`. -/
public theorem comm_of_eq_id {R : Type*} [CommRing R] {l : ℕ} {θ : R →+* R}
    (hθ : ∀ x : R, θ x = x) (a b : GenSuzuki R l θ) : a * b = b * a := by
  have hiter : ∀ r (x : R), θ^[r] x = x := by
    intro r
    induction r with
    | zero => intro x; rfl
    | succ r ih => intro x; rw [Function.iterate_succ_apply', ih, hθ]
  ext i
  rw [mul_coords, mul_coords, add_comm (a.coords i)]
  congr 1
  refine Finset.sum_bij (fun u _ => ⟨i.1 - 1 - u.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ _ u₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    ext
    omega
  · intro v _
    refine ⟨⟨i.1 - 1 - v.1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    omega
  · intro u _
    rw [hiter, hiter, mul_comm]
    congr 2
    ext
    dsimp only
    omega

/-- Exact center characterization over a field `F`:
`Z(A_l(F, θ)) = { S(0, ..., 0, c) | c ∈ F }` if and only if `θ^m ≠ id` for all `1 ≤ m < l`. -/
public theorem center_eq_lastCoordSubgroup_iff (hl : 1 ≤ l) :
    Subgroup.center (GenSuzuki F l θ) = lastCoordSubgroup F l θ ↔
      ∀ m : ℕ, 1 ≤ m → m < l → ∃ x : F, θ^[m] x ≠ x := by
  classical
  constructor
  · intro hcenter m hm1 hml
    by_contra hno
    push Not at hno
    let g : GenSuzuki F l θ := coordEmbed ⟨m - 1, by omega⟩ 1
    have hg_center : g ∈ Subgroup.center (GenSuzuki F l θ) := by
      rw [Subgroup.mem_center_iff]
      intro h
      ext i
      rw [mul_coords, mul_coords, add_comm (h.coords i)]
      congr 1
      by_cases him : m ≤ i.1
      · have hL : ∑ u : Fin i.1, θ^[u.1 + 1] (h.coords ⟨i.1 - 1 - u.1, by omega⟩) *
            g.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ =
            θ^[m] (h.coords ⟨i.1 - m, by omega⟩) := by
          rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · have hm_eq : m - 1 + 1 = m := by omega
            have hidx : i.1 - 1 - (m - 1) = i.1 - m := by omega
            simp only [g, coordEmbed_coords, ↓reduceIte, mul_one, hm_eq]
            congr 2
            ext
            exact hidx
          · intro u _ hune
            have hne : (⟨u.1, Nat.lt_trans u.2 i.2⟩ : Fin l) ≠ ⟨m - 1, by omega⟩ := by
              intro hfin
              have hv : u.1 = m - 1 := congrArg Fin.val hfin
              apply hune
              ext
              exact hv
            simp [g, coordEmbed_coords, hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hR : ∑ u : Fin i.1, θ^[u.1 + 1] (g.coords ⟨i.1 - 1 - u.1, by omega⟩) *
            h.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ =
            h.coords ⟨i.1 - m, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨i.1 - m, by omega⟩]
          · have hidx : (⟨i.1 - 1 - (i.1 - m), by omega⟩ : Fin l) = ⟨m - 1, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx]
            simp only [g, coordEmbed_coords, ↓reduceIte, iterate_map_one, one_mul]
          · intro u _ hune
            have hne : (⟨i.1 - 1 - u.1, by omega⟩ : Fin l) ≠ ⟨m - 1, by omega⟩ := by
              intro hfin
              have hval : i.1 - 1 - u.1 = m - 1 := congrArg Fin.val hfin
              apply hune
              ext
              dsimp only
              omega
            simp [g, coordEmbed_coords, hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hL, hR, hno]
      · have hL : ∑ u : Fin i.1, θ^[u.1 + 1] (h.coords ⟨i.1 - 1 - u.1, by omega⟩) *
            g.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hne : (⟨u.1, Nat.lt_trans u.2 i.2⟩ : Fin l) ≠ ⟨m - 1, by omega⟩ := by
              intro hfin
              have hv : u.1 = m - 1 := congrArg Fin.val hfin
              omega
            simp [g, coordEmbed_coords, hne]
        have hR : ∑ u : Fin i.1, θ^[u.1 + 1] (g.coords ⟨i.1 - 1 - u.1, by omega⟩) *
            h.coords ⟨u.1, Nat.lt_trans u.2 i.2⟩ = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hne : (⟨i.1 - 1 - u.1, by omega⟩ : Fin l) ≠ ⟨m - 1, by omega⟩ := by
              intro hfin
              have hv : i.1 - 1 - u.1 = m - 1 := congrArg Fin.val hfin
              omega
            simp [g, coordEmbed_coords, hne]
        rw [hL, hR]
    rw [hcenter, mem_lastCoordSubgroup_iff] at hg_center
    have hzero := hg_center ⟨m - 1, by omega⟩ (by dsimp only; omega)
    simp [g, coordEmbed_coords] at hzero
  · intro hne
    apply le_antisymm _ lastCoordSubgroup_le_center
    intro g hg
    rw [mem_lastCoordSubgroup_iff]
    by_contra hnot
    push Not at hnot
    have hex : ∃ n : ℕ, ∃ hn : n < l - 1, g.coords ⟨n, by omega⟩ ≠ 0 := by
      rcases hnot with ⟨j, hjl, hjne⟩
      exact ⟨j.1, hjl, hjne⟩
    let n₀ := Nat.find hex
    have hn₀ : ∃ hn : n₀ < l - 1, g.coords ⟨n₀, by omega⟩ ≠ 0 := Nat.find_spec hex
    rcases hn₀ with ⟨hn₀_lt, hgn₀_ne⟩
    have hcomm_b : ∀ b₁ : F,
        θ (g.coords ⟨n₀, by omega⟩) * b₁ = θ^[n₀ + 1] b₁ * g.coords ⟨n₀, by omega⟩ := by
      intro b₁
      have hcomm := (Subgroup.mem_center_iff.mp hg) (coordEmbed ⟨0, by omega⟩ b₁)
      have hcoord := congrArg (fun x => x.coords ⟨n₀ + 1, by omega⟩) hcomm
      rw [mul_coords, mul_coords] at hcoord
      have hL : ∑ u : Fin (n₀ + 1),
          θ^[u.1 + 1] ((coordEmbed (θ := θ) (⟨0, by omega⟩ : Fin l) b₁).coords
            ⟨n₀ + 1 - 1 - u.1, by omega⟩) *
          g.coords ⟨u.1, by omega⟩ =
          θ^[n₀ + 1] b₁ * g.coords ⟨n₀, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨n₀, Nat.lt_succ_self n₀⟩]
        · have h0 : (⟨n₀ + 1 - 1 - n₀, by omega⟩ : Fin l) = ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [h0, coordEmbed_coords]
          simp
        · intro u _ hune
          have hne0 : (⟨n₀ + 1 - 1 - u.1, by omega⟩ : Fin l) ≠ ⟨0, by omega⟩ := by
            intro hfin
            have hv : n₀ + 1 - 1 - u.1 = 0 := congrArg Fin.val hfin
            apply hune
            ext
            dsimp only
            omega
          simp only [coordEmbed_coords, hne0, ↓reduceIte, iterate_map_zero, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hR : ∑ u : Fin (n₀ + 1),
          θ^[u.1 + 1] (g.coords ⟨n₀ + 1 - 1 - u.1, by omega⟩) *
          (coordEmbed (θ := θ) (⟨0, by omega⟩ : Fin l) b₁).coords ⟨u.1, by omega⟩ =
          θ (g.coords ⟨n₀, by omega⟩) * b₁ := by
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n₀⟩]
        · have hidx : (⟨n₀ + 1 - 1 - 0, by omega⟩ : Fin l) = ⟨n₀, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx, coordEmbed_coords]
          simp
        · intro u _ hune
          have hne0 : (⟨u.1, by omega⟩ : Fin l) ≠ ⟨0, by omega⟩ := by
            intro hfin
            have hv : u.1 = 0 := congrArg Fin.val hfin
            apply hune
            ext
            exact hv
          simp only [coordEmbed_coords, hne0, ↓reduceIte, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      dsimp only at hcoord
      rw [hL, hR] at hcoord
      have hcancel :
          θ^[n₀ + 1] b₁ * g.coords ⟨n₀, by omega⟩ = θ (g.coords ⟨n₀, by omega⟩) * b₁ := by
        have hadd := hcoord
        rw [add_comm ((coordEmbed (θ := θ) ⟨0, by omega⟩ b₁).coords ⟨n₀ + 1, by omega⟩)] at hadd
        exact add_left_cancel hadd
      exact hcancel.symm
    have hfix : θ (g.coords ⟨n₀, by omega⟩) = g.coords ⟨n₀, by omega⟩ := by
      have h1 := hcomm_b 1
      rw [mul_one, iterate_map_one, one_mul] at h1
      exact h1
    rcases hne (n₀ + 1) (Nat.succ_le_succ (Nat.zero_le n₀)) (by omega) with ⟨x, hx⟩
    have hx_eq := hcomm_b x
    rw [hfix, mul_comm (g.coords ⟨n₀, by omega⟩) x] at hx_eq
    have : x = θ^[n₀ + 1] x := mul_right_cancel₀ hgn₀_ne hx_eq
    exact hx this.symm

/-- Iteration of the Frobenius endomorphism in characteristic 2: `(frobenius F 2)^[m] x = x^(2^m)`.
-/
public theorem frobenius_two_iterate {R : Type*} [CommRing R] [CharP R 2] (m : ℕ) (x : R) :
    (frobenius R 2)^[m] x = x ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]

/-- Over `GaloisField 2 n` ($n \ge 1$) with Frobenius $\theta(x) = x^2$, the center of
$A_l(n, \theta)$ equals $\{S(0, \dots, 0, c)\}$ if and only if $l \le n$. -/
public theorem center_galoisField_frobenius_iff {n l : ℕ} [NeZero n] (hl : 1 ≤ l) :
    Subgroup.center (GenSuzuki (GaloisField 2 n) l (frobenius (GaloisField 2 n) 2)) =
      lastCoordSubgroup (GaloisField 2 n) l (frobenius (GaloisField 2 n) 2) ↔ l ≤ n := by
  classical
  have : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  rw [center_eq_lastCoordSubgroup_iff hl]
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcard_eq : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n (NeZero.ne n)
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases h n hn_pos hlt with ⟨x, hx⟩
    rw [frobenius_two_iterate] at hx
    rw [← hcard_eq, FiniteField.pow_card] at hx
    exact hx rfl
  · intro hln m hm1 hml
    by_contra hall
    push Not at hall
    let P : Polynomial (GaloisField 2 n) := Polynomial.X ^ (2 ^ m) - Polynomial.X
    have h2m_gt : 1 < 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
      omega
    have hP_deg : P.natDegree = 2 ^ m := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (2 ^ m)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact h2m_gt
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      omega
    have hroots : ∀ x : GaloisField 2 n, x ∈ P.roots := by
      intro x
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have hx := hall x
      rw [frobenius_two_iterate] at hx
      exact hx
    have hcard_le : Fintype.card (GaloisField 2 n) ≤ P.roots.card := by
      have hsub : (Finset.univ : Finset (GaloisField 2 n)).val ⊆ P.roots := by
        intro x _
        exact hroots x
      calc
        Fintype.card (GaloisField 2 n) = (Finset.univ : Finset (GaloisField 2 n)).val.card := rfl
        _ ≤ P.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
    have hroots_le : P.roots.card ≤ 2 ^ m := by
      calc
        P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
        _ = 2 ^ m := hP_deg
    have hpow_lt : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

/-- Formalization Note counterexample (`arXiv:2504.11804`, *BASIC APPROACH*): for $n = 1$
($\mathbb{F}_2$) and $l = 2$, the Frobenius automorphism is the identity, so $A_2(1, \mathrm{Frob})$
is abelian and its center strictly contains $\{S(0, c)\}$. -/
public theorem abelian_genSuzuki_f2 :
    (∀ a b : GenSuzuki (GaloisField 2 1) 2 (frobenius (GaloisField 2 1) 2), a * b = b * a) ∧
    Subgroup.center (GenSuzuki (GaloisField 2 1) 2 (frobenius (GaloisField 2 1) 2)) ≠
      lastCoordSubgroup (GaloisField 2 1) 2 (frobenius (GaloisField 2 1) 2) := by
  classical
  have : Fintype (GaloisField 2 1) := Fintype.ofFinite (GaloisField 2 1)
  constructor
  · apply comm_of_eq_id
    intro x
    rw [frobenius_def]
    have hcard : Fintype.card (GaloisField 2 1) = 2 := by
      rw [← Nat.card_eq_fintype_card]
      simpa using GaloisField.card 2 1 (by decide)
    have hx := FiniteField.pow_card x
    rw [hcard] at hx
    exact hx
  · intro heq
    have hle := (center_galoisField_frobenius_iff (n := 1) (l := 2) (by omega)).mp heq
    omega

/-- Formalization Note counterexample (`arXiv:2504.11804`, *BASIC APPROACH*): for $n = 2$
($\mathbb{F}_4$) and $l = 3$, the group $A_3(2, \mathrm{Frob})$ is non-abelian, yet its center
strictly contains $\{S(0, 0, c)\}$ (for example $S(0, 1, 0)$ is central because $\theta^2 =
\mathrm{id}$ on $\mathbb{F}_4$). -/
public theorem center_strictly_larger_f4_l3 :
    (∃ a b : GenSuzuki (GaloisField 2 2) 3 (frobenius (GaloisField 2 2) 2), a * b ≠ b * a) ∧
    Subgroup.center (GenSuzuki (GaloisField 2 2) 3 (frobenius (GaloisField 2 2) 2)) ≠
      lastCoordSubgroup (GaloisField 2 2) 3 (frobenius (GaloisField 2 2) 2) := by
  constructor
  · apply exists_not_comm_of_ne_id (by omega)
    by_contra hall
    push Not at hall
    have hiff := (center_galoisField_frobenius_iff (n := 2) (l := 2) (by omega)).mpr (le_refl 2)
    have h1 := (center_eq_lastCoordSubgroup_iff (F := GaloisField 2 2) (l := 2)
      (θ := frobenius (GaloisField 2 2) 2) (by omega)).mp hiff 1 (le_refl 1) (by omega)
    rcases h1 with ⟨x, hx⟩
    exact hx (hall x)
  · intro heq
    have hle := (center_galoisField_frobenius_iff (n := 2) (l := 3) (by omega)).mp heq
    omega

end CenterAndNonAbelian

section ExplicitLowDimensions

variable {R : Type*} [CommRing R]

/-- Explicit multiplication formula for the classical Suzuki 2-group $l = 2$
(`arXiv:2504.11804`, *BASIC APPROACH*):
`S(a₁, a₂) * S(b₁, b₂) = S(a₁ + b₁, a₂ + θ(a₁) b₁ + b₂)`. -/
public theorem mul_coords_two {θ : R →+* R} (a b : GenSuzuki R 2 θ) :
    (a * b).coords 0 = a.coords 0 + b.coords 0 ∧
    (a * b).coords 1 = a.coords 1 + θ (a.coords 0) * b.coords 0 + b.coords 1 := by
  constructor
  · simp [mul_coords]
  · simp [mul_coords]
    ring

/-- Explicit Frobenius multiplication formula for $l = 4$
(`arXiv:2504.11804`, *COMPUTATIONAL VALIDATION OF PROPOSED APPROACH*):
`S(a₁, a₂, a₃, a₄) * S(b₁, b₂, b₃, b₄) =
 S(a₁ + b₁, a₂ + a₁² b₁ + b₂, a₃ + a₂² b₁ + a₁⁴ b₂ + b₃, a₄ + a₃² b₁ + a₂⁴ b₂ + a₁⁸ b₃ + b₄)`. -/
public theorem mul_coords_four_frobenius [CharP R 2]
    (a b : GenSuzuki R 4 (frobenius R 2)) :
    (a * b).coords 0 = a.coords 0 + b.coords 0 ∧
    (a * b).coords 1 = a.coords 1 + (a.coords 0) ^ 2 * b.coords 0 + b.coords 1 ∧
    (a * b).coords 2 = a.coords 2 + (a.coords 1) ^ 2 * b.coords 0 +
      (a.coords 0) ^ 4 * b.coords 1 + b.coords 2 ∧
    (a * b).coords 3 = a.coords 3 + (a.coords 2) ^ 2 * b.coords 0 +
      (a.coords 1) ^ 4 * b.coords 1 + (a.coords 0) ^ 8 * b.coords 2 + b.coords 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mul_coords]
  · rw [mul_coords]
    change a.coords 1 + b.coords 1 +
      ∑ u : Fin 1, (frobenius R 2)^[u.1 + 1] (a.coords ⟨1 - 1 - u.1, by omega⟩) *
        b.coords ⟨u.1, by omega⟩ = _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, Nat.sub_self, frobenius_two_iterate, pow_one]
    change a.coords 1 + b.coords 1 + (a.coords 0) ^ 2 * b.coords 0 = _
    ring
  · rw [mul_coords]
    change a.coords 2 + b.coords 2 +
      ∑ u : Fin 2, (frobenius R 2)^[u.1 + 1] (a.coords ⟨2 - 1 - u.1, by omega⟩) *
        b.coords ⟨u.1, by omega⟩ = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, frobenius_two_iterate]
    change a.coords 2 + b.coords 2 +
      ((a.coords 1) ^ (2 ^ (0 + 1)) * b.coords 0 + (a.coords 0) ^ (2 ^ (1 + 1)) * b.coords 1) = _
    norm_num
    ring
  · rw [mul_coords]
    change a.coords 3 + b.coords 3 +
      ∑ u : Fin 3, (frobenius R 2)^[u.1 + 1] (a.coords ⟨3 - 1 - u.1, by omega⟩) *
        b.coords ⟨u.1, by omega⟩ = _
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, frobenius_two_iterate]
    change a.coords 3 + b.coords 3 +
      ((a.coords 2) ^ (2 ^ (0 + 1)) * b.coords 0 +
       (a.coords 1) ^ (2 ^ (1 + 1)) * b.coords 1 +
       (a.coords 0) ^ (2 ^ (2 + 1)) * b.coords 2) = _
    norm_num
    ring

/-- Explicit characteristic-2 Frobenius inverse formula for $l = 4$
(`arXiv:2504.11804`, *COMPUTATIONAL VALIDATION OF PROPOSED APPROACH*):
`S(a₁, a₂, a₃, a₄)⁻¹ =
 S(a₁, a₂ + a₁³, a₃ + a₂² a₁ + a₁⁴ a₂', a₄ + a₃² a₁ + a₂⁴ a₂' + a₁⁸ a₃')`
where `a₂' = a₂ + a₁³` and `a₃' = a₃ + a₂² a₁ + a₁⁴ a₂'`. -/
public theorem inv_coords_four_frobenius [CharP R 2]
    (a : GenSuzuki R 4 (frobenius R 2)) :
    let a₂' := a.coords 1 + (a.coords 0) ^ 3
    let a₃' := a.coords 2 + (a.coords 1) ^ 2 * a.coords 0 + (a.coords 0) ^ 4 * a₂'
    (a⁻¹).coords 0 = a.coords 0 ∧
    (a⁻¹).coords 1 = a₂' ∧
    (a⁻¹).coords 2 = a₃' ∧
    (a⁻¹).coords 3 = a.coords 3 + (a.coords 2) ^ 2 * a.coords 0 +
      (a.coords 1) ^ 4 * a₂' + (a.coords 0) ^ 8 * a₃' := by
  intro a₂' a₃'
  have h0 : (a⁻¹).coords 0 = a.coords 0 := by
    rw [inv_coords_charTwo]
    simp
  have h1 : (a⁻¹).coords 1 = a₂' := by
    rw [inv_coords_charTwo]
    change a.coords 1 +
      ∑ u : Fin 1, (frobenius R 2)^[u.1 + 1] (a.coords ⟨1 - 1 - u.1, by omega⟩) *
        (a⁻¹).coords ⟨u.1, by omega⟩ = a₂'
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, Nat.sub_self, frobenius_two_iterate, pow_one]
    change a.coords 1 + (a.coords 0) ^ 2 * (a⁻¹).coords 0 = a₂'
    rw [h0]
    dsimp [a₂']
    ring
  have h2 : (a⁻¹).coords 2 = a₃' := by
    rw [inv_coords_charTwo]
    change a.coords 2 +
      ∑ u : Fin 2, (frobenius R 2)^[u.1 + 1] (a.coords ⟨2 - 1 - u.1, by omega⟩) *
        (a⁻¹).coords ⟨u.1, by omega⟩ = a₃'
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, frobenius_two_iterate]
    change a.coords 2 +
      ((a.coords 1) ^ (2 ^ (0 + 1)) * (a⁻¹).coords 0 +
       (a.coords 0) ^ (2 ^ (1 + 1)) * (a⁻¹).coords 1) = a₃'
    rw [h0, h1]
    dsimp [a₃']
    ring
  have h3 : (a⁻¹).coords 3 = a.coords 3 + (a.coords 2) ^ 2 * a.coords 0 +
      (a.coords 1) ^ 4 * a₂' + (a.coords 0) ^ 8 * a₃' := by
    rw [inv_coords_charTwo]
    change a.coords 3 +
      ∑ u : Fin 3, (frobenius R 2)^[u.1 + 1] (a.coords ⟨3 - 1 - u.1, by omega⟩) *
        (a⁻¹).coords ⟨u.1, by omega⟩ = _
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, frobenius_two_iterate]
    change a.coords 3 +
      ((a.coords 2) ^ (2 ^ (0 + 1)) * (a⁻¹).coords 0 +
       (a.coords 1) ^ (2 ^ (1 + 1)) * (a⁻¹).coords 1 +
       (a.coords 0) ^ (2 ^ (2 + 1)) * (a⁻¹).coords 2) = _
    rw [h0, h1, h2]
    norm_num
    ring
  exact ⟨h0, h1, h2, h3⟩

end ExplicitLowDimensions

end GenSuzuki

end Papers.arxiv_2504_11804
