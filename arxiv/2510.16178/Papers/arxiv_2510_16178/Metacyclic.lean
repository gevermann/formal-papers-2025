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

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Metacyclic Groups and Arithmetic Invariants

This module formalizes Section 2 of `arXiv:2510.16178` on finite metacyclic groups
$G = g(a, b; m, n, r, s)$ in Lean with standard axioms. Under $0 < m$, $0 < n$,
$r^n \equiv 1 \pmod m$, and $s(r - 1) \equiv 0 \pmod m$, we construct
$G = \langle a, b \mid a^m = 1,\, b^n = a^s,\, a^b = a^r \rangle$ (`PresentedGroup`), establish the
Hölder normal form bijection $(β, α) \mapsto b^β a^α$, $|G| = m n$, metacyclicity
(`Group.IsMetacyclic`), generator orders in $G$ and $G^{\mathrm{ab}}$, $G'$, $Z(G)$, the
piecewise Beuerle–Kappe function $E_m(r, x)$ on $\mathbb{Z}$ with $\mathbb{Z}$-power laws, and the
four-term greatest-common-divisor parameter
$k = \gcd(m / (m, s),\, 2 [s, |r - 1|] / (m, s),\, n ([s, |r - 1|] / (m, s))^2,\, |E_m(r, o(b))|)$.

## Main declarations

- `Papers.arxiv_2510_16178.unitsModSet`, `Papers.arxiv_2510_16178.modInv`,
  `Papers.arxiv_2510_16178.modZPow`, `Papers.arxiv_2510_16178.emFunc`.
- `Papers.arxiv_2510_16178.MetacyclicGroup`, `Papers.arxiv_2510_16178.MetacyclicGroup.genA`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.genB`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.lift`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.normalFormEquiv`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.natCard_eq`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.instIsMetacyclic`.
- `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_genA`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_genB`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.commutator_eq_zpowers`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.commutatorMulEquivZMod`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.center_eq_closure`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_abelianization_genA`,
  `Papers.arxiv_2510_16178.MetacyclicGroup.orderOf_abelianization_genB`.
- `Papers.arxiv_2510_16178.metacyclicOrderB`, `Papers.arxiv_2510_16178.metacyclicK`,
  `Papers.arxiv_2510_16178.metacyclicK_eq_gcd_sq_div`,
  `Papers.arxiv_2510_16178.odd_metacyclicK`.

## Source correspondence

- Section 2 (, lines 178–179): `unitsModSet`, `modInv`,
  `existsUnique_mul_modEq_one_mem_unitsModSet`.
- Definition 2.1 & Remark 2.2:
  `MetacyclicGroup`, `MetacyclicGroup.normalFormEquiv`, `MetacyclicGroup.natCard_eq`,
  `MetacyclicGroup.instIsMetacyclic`, `MetacyclicGroup.not_isCyclic_of_not_comm`,
  `MetacyclicGroup.gcd_ne_one_of_not_comm`, `MetacyclicGroup.mem_unitsModSet_of_not_comm`,
  `MetacyclicGroup.two_lt_and_even_of_eq_sub_one`, `MetacyclicGroup.mulEquivZeroOfOddSubOne`.
- Lemma 2.3: `MetacyclicGroup.orderOf_genA`,
  `MetacyclicGroup.orderOf_genB`, `MetacyclicGroup.commutator_eq_zpowers`,
  `MetacyclicGroup.commutatorMulEquivZMod`, `MetacyclicGroup.center_eq_closure`,
  `MetacyclicGroup.orderOf_abelianization_genA`, `MetacyclicGroup.orderOf_abelianization_genB`.
- Definition 2.4, Lemma 2.5,
  Definition 2.6, & Remark 2.7: `modZPow`, `emFunc`, `emFunc_of_eq_one`,
  `emFunc_neg_of_ne_one`, `emFunc_natCast`, `MetacyclicGroup.conj_genA_zpow_genB_zpow`,
  `MetacyclicGroup.conj_genB_zpow_genA_zpow`, `MetacyclicGroup.zpow_mul_zpow`,
  `MetacyclicGroup.conj_word_word`, `MetacyclicGroup.word_zpow`, `metacyclicOrderB`,
  `metacyclicK`, `metacyclicK_eq_gcd_sq_div`, `odd_metacyclicK`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16178

/-! ### Units representative set $\mathcal{U}_m$ and modular inverse -/

/-- Representative set $\mathcal{U}_m \subseteq \mathbb{Z}$ of units modulo $m$: equal to
$\{-1, 1\}$ when $m = 0$, and $\{r \in \mathbb{Z} \mid 1 \le r \le m - 1 \wedge \gcd(r, m) = 1\}$
for $m \ge 1$ (empty when $m = 1$). -/
def unitsModSet (m : ℕ) : Set ℤ :=
  if m = 0 then {-1, 1} else {r : ℤ | 1 ≤ r ∧ r ≤ (m : ℤ) - 1 ∧ Int.gcd r m = 1}
/-- Explicit unfolding of `unitsModSet`. -/
theorem unitsModSet_def (m : ℕ) : unitsModSet m =
    if m = 0 then {-1, 1} else {r : ℤ | 1 ≤ r ∧ r ≤ (m : ℤ) - 1 ∧ Int.gcd r m = 1} := by rfl
@[simp] theorem mem_unitsModSet_zero {r : ℤ} : r ∈ unitsModSet 0 ↔ r = -1 ∨ r = 1 := by
  simp [unitsModSet]
@[simp] theorem unitsModSet_one : unitsModSet 1 = ∅ := by
  ext r; simp only [unitsModSet, Nat.one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Nat.cast_one,
    sub_self, Set.mem_empty_iff_false, iff_false, not_and]; omega
/-- Membership characterization for `unitsModSet m` when $m > 1$. -/
theorem mem_unitsModSet_of_one_lt {m : ℕ} (hm : 1 < m) {r : ℤ} :
    r ∈ unitsModSet m ↔ 1 ≤ r ∧ r ≤ (m : ℤ) - 1 ∧ Int.gcd r m = 1 := by
  simp [unitsModSet, show m ≠ 0 by omega]
/-- Canonical modular inverse representative of $q \in \mathbb{Z}$ in $\{1, \dots, m - 1\}$ when
$1 < m$ and $\gcd(q, m) = 1$, defaulting to $1$ otherwise. -/
def modInv (m : ℕ) (q : ℤ) : ℤ :=
  if 1 < m ∧ Int.gcd q m = 1 then Int.gcdA q m % (m : ℤ) else 1
/-- Explicit unfolding of `modInv`. -/
theorem modInv_def (m : ℕ) (q : ℤ) :
    modInv m q = if 1 < m ∧ Int.gcd q m = 1 then Int.gcdA q m % (m : ℤ) else 1 := by rfl
private lemma bezout_modInv {m : ℕ} {q : ℤ} (hm : 1 < m) (hq : Int.gcd q m = 1) :
    q * modInv m q ≡ 1 [ZMOD m] := by
  rw [modInv, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hq⟩ h, Int.modEq_iff_dvd]
  have hbez : (1 : ℤ) = q * Int.gcdA q m + (m : ℤ) * Int.gcdB q m := by
    simpa [hq] using Int.gcd_eq_gcd_ab q (m : ℤ)
  exact ⟨Int.gcdB q m + q * (Int.gcdA q m / (m : ℤ)),
    by linear_combination hbez - q * Int.emod_add_mul_ediv (Int.gcdA q m) (m : ℤ)⟩
/-- For $1 < m$ and $\gcd(q, m) = 1$, the modular inverse `modInv m q` satisfies
$1 \le \mathrm{modInv}(m, q)$. -/
theorem one_le_modInv {m : ℕ} {q : ℤ} (hm : 1 < m) (hq : Int.gcd q m = 1) : 1 ≤ modInv m q := by
  have hmod := bezout_modInv hm hq
  rw [modInv, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hq⟩ h] at hmod ⊢
  have hnonneg : 0 ≤ Int.gcdA q m % (m : ℤ) := Int.emod_nonneg _ (by omega)
  by_contra hlt
  rw [show Int.gcdA q m % (m : ℤ) = 0 by omega, mul_zero] at hmod
  have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one (by simpa using hmod.dvd)
  omega
/-- For $1 < m$ and $\gcd(q, m) = 1$, the modular inverse `modInv m q` is strictly less than $m$. -/
theorem modInv_lt {m : ℕ} {q : ℤ} (hm : 1 < m) (hq : Int.gcd q m = 1) : modInv m q < m := by
  rw [modInv, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hq⟩ h]
  exact Int.emod_lt_of_pos _ (by omega)
/-- Right modular inverse congruence $q \cdot \mathrm{modInv}(m, q) \equiv 1 \pmod{m}$ for $1 < m$
and $\gcd(q, m) = 1$. -/
theorem mul_modInv_modEq_one {m : ℕ} {q : ℤ} (hm : 1 < m) (hq : Int.gcd q m = 1) :
    q * modInv m q ≡ 1 [ZMOD m] := bezout_modInv hm hq
/-- Left modular inverse congruence $\mathrm{modInv}(m, q) \cdot q \equiv 1 \pmod{m}$ for $1 < m$
and $\gcd(q, m) = 1$. -/
theorem modInv_mul_modEq_one {m : ℕ} {q : ℤ} (hm : 1 < m) (hq : Int.gcd q m = 1) :
    modInv m q * q ≡ 1 [ZMOD m] := by rw [mul_comm]; exact mul_modInv_modEq_one hm hq
/-- For $1 < m$ and $\gcd(q, m) = 1$, `modInv m q` belongs to `unitsModSet m`. -/
theorem modInv_mem_unitsModSet {m : ℕ} {q : ℤ} (hm : 1 < m) (hq : Int.gcd q m = 1) :
    modInv m q ∈ unitsModSet m := by
  rw [mem_unitsModSet_of_one_lt hm]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (modInv_mul_modEq_one hm hq).symm
  have hlt := modInv_lt hm hq
  exact ⟨one_le_modInv hm hq, by omega,
    Int.isCoprime_iff_gcd_eq_one.mp ⟨q, -k, by linear_combination hk⟩⟩
/-- For $1 < m$ and $r \in \mathcal{U}_m$, there exists a unique $t \in \mathcal{U}_m$ satisfying
$r t \equiv 1 \pmod{m}$, namely `modInv m r`. -/
theorem existsUnique_mul_modEq_one_mem_unitsModSet {m : ℕ} (hm : 1 < m) {r : ℤ}
    (hr : r ∈ unitsModSet m) : ∃! t : ℤ, t ∈ unitsModSet m ∧ r * t ≡ 1 [ZMOD m] := by
  obtain ⟨-, -, hgcd⟩ := (mem_unitsModSet_of_one_lt hm).mp hr
  refine ⟨modInv m r, ⟨modInv_mem_unitsModSet hm hgcd, mul_modInv_modEq_one hm hgcd⟩, ?_⟩
  rintro t ⟨ht_mem, hrt⟩
  obtain ⟨ht1, htm, -⟩ := (mem_unitsModSet_of_one_lt hm).mp ht_mem
  have h1 := one_le_modInv hm hgcd; have h2 := modInv_lt hm hgcd
  have hcongr : t ≡ modInv m r [ZMOD m] := calc
    t = 1 * t := (one_mul t).symm
    _ ≡ (modInv m r * r) * t [ZMOD m] := (modInv_mul_modEq_one hm hgcd).symm.mul_right t
    _ = modInv m r * (r * t) := mul_assoc _ _ _
    _ ≡ modInv m r * 1 [ZMOD m] := hrt.mul_left (modInv m r)
    _ = modInv m r := mul_one _
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
  rw [show k = 0 by nlinarith, mul_zero] at hk; omega

/-! ### Arithmetic helpers for Hölder consistency parameters -/

/-- Guarded simplification of $|r - 1|$ when $r > 0$. -/
@[simp] theorem natAbs_r_sub_one_of_pos {r : ℕ} (hr : 0 < r) : ((r : ℤ) - 1).natAbs = r - 1 := by
  omega
/-- If $1 < m$, $0 < n$, and $r^n \equiv 1 \pmod{m}$, then $0 < r$. -/
theorem pos_of_one_lt_of_pow_modEq_one {m n r : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [zero_pow hn.ne'] at hrn
    have hmod : (0 : ℤ) ≡ 1 [ZMOD m] := by exact_mod_cast hrn
    have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one (by simpa using hmod.dvd)
    omega
  · exact hr
/-- If $r^n \equiv 1 \pmod{m}$ with $0 < n$, then $\gcd(r, m) = 1$. -/
theorem coprime_of_pow_modEq_one {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.Coprime r m := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hmod : (r : ℤ) ^ (n' + 1) ≡ 1 [ZMOD m] := by exact_mod_cast hrn
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hcop : IsCoprime (r : ℤ) (m : ℤ) := ⟨(r : ℤ) ^ n', k, by linarith [pow_succ (r : ℤ) n']⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop
/-- Equivalence between integer divisibility $m \mid s(r - 1)$ and modular congruence
$s r \equiv s \pmod{m}$. -/
theorem dvd_mul_sub_one_iff_mul_modEq {m r s : ℕ} :
    (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1) ↔ s * r ≡ s [MOD m] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]; push_cast
  rw [show (s : ℤ) - (s : ℤ) * (r : ℤ) = -((s : ℤ) * ((r : ℤ) - 1)) by ring, dvd_neg]

/-! ### Power-conjugate presentation of $G = g(a, b; m, n, r, s)$ -/

/-- Relator set in `FreeGroup (Fin 2)` for the power-conjugate presentation
$\langle a, b \mid a^m = 1,\, b^n = a^s,\, b^{-1} a b = a^r \rangle$, with generator `0`
representing $a$ and generator `1` representing $b$. -/
def metacyclicRelSet (m n r s : ℕ) : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0) ^ m,
   (FreeGroup.of 1) ^ n * ((FreeGroup.of 0) ^ s)⁻¹,
   (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ r)⁻¹}
/-- The presented metacyclic group $G = g(a, b; m, n, r, s)$ defined by
$\langle a, b \mid a^m = 1,\, b^n = a^s,\, a^b = a^r \rangle$. -/
def MetacyclicGroup (m n r s : ℕ) : Type :=
  PresentedGroup (metacyclicRelSet m n r s)
deriving Group, Inhabited

namespace MetacyclicGroup

/-- First generator $a$ of `MetacyclicGroup m n r s`. -/
def genA {m n r s : ℕ} : MetacyclicGroup m n r s := PresentedGroup.of 0
/-- Second generator $b$ of `MetacyclicGroup m n r s`. -/
def genB {m n r s : ℕ} : MetacyclicGroup m n r s := PresentedGroup.of 1
/-- Defining power relation $a^m = 1$ in `MetacyclicGroup m n r s`. -/
@[simp] theorem genA_pow_m {m n r s : ℕ} : (genA : MetacyclicGroup m n r s) ^ m = 1 :=
  PresentedGroup.one_of_mem (by simp [metacyclicRelSet])
/-- Defining power relation $b^n = a^s$ in `MetacyclicGroup m n r s`. -/
theorem genB_pow_n {m n r s : ℕ} :
    (genB : MetacyclicGroup m n r s) ^ n = (genA : MetacyclicGroup m n r s) ^ s :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (by simp [metacyclicRelSet])
/-- Defining right-conjugation relation $b^{-1} a b = a^r$ in `MetacyclicGroup m n r s`. -/
theorem conj_genA_genB {m n r s : ℕ} :
    (genB : MetacyclicGroup m n r s)⁻¹ * genA * genB = genA ^ r :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (by simp [metacyclicRelSet])
/-- Reordering identity $a b = b a^r$ in `MetacyclicGroup m n r s`. -/
theorem genA_mul_genB {m n r s : ℕ} :
    (genA : MetacyclicGroup m n r s) * genB = genB * genA ^ r := by rw [← conj_genA_genB]; group
/-- Right-normed commutator identity $a^{-1} b^{-1} a b = a^{r - 1}$ in `MetacyclicGroup`. -/
theorem rcomm_genA_genB {m n r s : ℕ} :
    (genA : MetacyclicGroup m n r s)⁻¹ * genB⁻¹ * genA * genB = genA ^ ((r : ℤ) - 1) := calc
  (genA : MetacyclicGroup m n r s)⁻¹ * genB⁻¹ * genA * genB
    = genA ^ (-1 : ℤ) * (genB⁻¹ * genA * genB) := by simp [mul_assoc]
  _ = genA ^ ((r : ℤ) - 1) := by rw [conj_genA_genB, ← zpow_natCast, ← zpow_add]; ring_nf
private lemma lift_rels {m n r s : ℕ} {H : Type*} [Group H] {x y : H}
    (hx : x ^ m = 1) (hy : y ^ n = x ^ s) (hconj : y⁻¹ * x * y = x ^ r) :
    ∀ w ∈ metacyclicRelSet m n r s, FreeGroup.lift (![x, y]) w = 1 := by
  rintro w (rfl | rfl | rfl)
  · simp [hx]
  · simp [hy]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [hconj, mul_inv_cancel]
/-- Universal homomorphism out of `MetacyclicGroup m n r s` into any group `H` given elements
`x, y : H` satisfying $x^m = 1$, $y^n = x^s$, and $y^{-1} x y = x^r$. -/
def lift {m n r s : ℕ} {H : Type*} [Group H] (x y : H)
    (hx : x ^ m = 1) (hy : y ^ n = x ^ s) (hconj : y⁻¹ * x * y = x ^ r) :
    MetacyclicGroup m n r s →* H :=
  PresentedGroup.toGroup (f := ![x, y]) (lift_rels hx hy hconj)
@[simp] theorem lift_genA {m n r s : ℕ} {H : Type*} [Group H] (x y : H)
    (hx : x ^ m = 1) (hy : y ^ n = x ^ s) (hconj : y⁻¹ * x * y = x ^ r) :
    lift (m := m) (n := n) (r := r) (s := s) x y hx hy hconj genA = x :=
  PresentedGroup.toGroup.of (lift_rels hx hy hconj)
@[simp] theorem lift_genB {m n r s : ℕ} {H : Type*} [Group H] (x y : H)
    (hx : x ^ m = 1) (hy : y ^ n = x ^ s) (hconj : y⁻¹ * x * y = x ^ r) :
    lift (m := m) (n := n) (r := r) (s := s) x y hx hy hconj genB = y :=
  PresentedGroup.toGroup.of (lift_rels hx hy hconj)
/-- Group homomorphisms out of `MetacyclicGroup m n r s` are uniquely determined by their values on
`genA` and `genB`. -/
@[ext] theorem hom_ext {m n r s : ℕ} {H : Type*} [Group H]
    {f g : MetacyclicGroup m n r s →* H} (hA : f genA = g genA) (hB : f genB = g genB) : f = g :=
  PresentedGroup.ext fun i ↦ by fin_cases i <;> first | exact hA | exact hB
/-- Subgroup generated by `genA` and `genB` is the whole group `MetacyclicGroup m n r s`. -/
theorem closure_genA_genB (m n r s : ℕ) :
    Subgroup.closure ({genA, genB} : Set (MetacyclicGroup m n r s)) = ⊤ := by
  have hrange : (Set.range (PresentedGroup.of : Fin 2 → MetacyclicGroup m n r s)) =
      ({genA, genB} : Set (MetacyclicGroup m n r s)) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    · rintro (rfl | rfl) <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  rw [← hrange]; exact PresentedGroup.closure_range_of (metacyclicRelSet m n r s)

/-! ### Normal cyclic subgroup $\langle a \rangle$ and metacyclicity -/

private lemma conj_genA_genB_pow (m n r s : ℕ) (k : ℕ) :
    ((genB : MetacyclicGroup m n r s) ^ k)⁻¹ * genA * genB ^ k = genA ^ (r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => calc
      ((genB : MetacyclicGroup m n r s) ^ (k + 1))⁻¹ * genA * genB ^ (k + 1)
        = genB⁻¹ * ((genB ^ k)⁻¹ * genA * genB ^ k) * genB := by rw [pow_succ]; group
      _ = (genB⁻¹ * genA * genB) ^ (r ^ k) := by
          rw [ih]; simpa using map_pow (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹) genA (r ^ k)
      _ = genA ^ (r ^ (k + 1)) := by rw [conj_genA_genB, ← pow_mul, ← pow_succ']
/-- For $n > 0$, left conjugation by $b$ maps $a$ to $a^{r^{n - 1}}$ since $b^n = a^s$ centralizes
$a$. -/
theorem genB_mul_genA_mul_inv {m n r s : ℕ} (hn : 0 < n) :
    (genB : MetacyclicGroup m n r s) * genA * genB⁻¹ = genA ^ (r ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hcomm : (genB : MetacyclicGroup m (k + 1) r s) ^ (k + 1) * genA = genA * genB ^ (k + 1) := by
    rw [genB_pow_n, ← pow_succ, ← pow_succ']
  have hstep : (genB : MetacyclicGroup m (k + 1) r s) * genA * genB⁻¹ =
      (genB ^ k)⁻¹ * genA * genB ^ k := calc
    (genB : MetacyclicGroup m (k + 1) r s) * genA * genB⁻¹
      = (genB ^ k)⁻¹ * (genB ^ (k + 1) * genA) * genB⁻¹ := by rw [pow_succ']; group
    _ = (genB ^ k)⁻¹ * genA * genB ^ k := by rw [hcomm, pow_succ]; group
  simpa using hstep.trans (conj_genA_genB_pow m (k + 1) r s k)
private lemma normal_zpowers_genA_zpow {m n r s : ℕ} (hn : 0 < n) (w : ℤ) :
    (Subgroup.zpowers ((genA : MetacyclicGroup m n r s) ^ w)).Normal := by
  let N := Subgroup.zpowers ((genA : MetacyclicGroup m n r s) ^ w)
  have hB_inv : ∀ x ∈ N, genB⁻¹ * x * genB ∈ N := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine Subgroup.mem_zpowers_iff.mpr ⟨z * (r : ℤ), ?_⟩
    have h1 : (genB : MetacyclicGroup m n r s)⁻¹ * (genA ^ w) ^ z * genB =
        (genB⁻¹ * genA * genB) ^ (w * z) := by
      rw [← zpow_mul]; simpa using map_zpow (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹) genA _
    rw [h1, conj_genA_genB, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; exact congrArg _ (by ring)
  have hB_fwd : ∀ x ∈ N, genB * x * genB⁻¹ ∈ N := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine Subgroup.mem_zpowers_iff.mpr ⟨z * (r ^ (n - 1) : ℕ), ?_⟩
    have h1 : (genB : MetacyclicGroup m n r s) * (genA ^ w) ^ z * genB⁻¹ =
        (genB * genA * genB⁻¹) ^ (w * z) := by rw [← zpow_mul]; simp
    rw [h1, genB_mul_genA_mul_inv hn, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    exact congrArg _ (by ring)
  let S : Subgroup (MetacyclicGroup m n r s) :=
    { carrier := {g | ∀ x ∈ N, g * x * g⁻¹ ∈ N ∧ g⁻¹ * x * g ∈ N}
      one_mem' := fun x hx ↦ by simp [hx]
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ x hx ↦
        ⟨by simpa [mul_assoc] using (hg₁ _ (hg₂ x hx).1).1,
         by simpa [mul_assoc] using (hg₂ _ (hg₁ x hx).2).2⟩
      inv_mem' := fun {g} hg x hx ↦ ⟨by simpa using (hg x hx).2, by simpa using (hg x hx).1⟩ }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← closure_genA_genB m n r s, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · intro x hx; obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨Subgroup.mem_zpowers_iff.mpr ⟨z, by group⟩,
        Subgroup.mem_zpowers_iff.mpr ⟨z, by group⟩⟩
    · exact fun x hx ↦ ⟨hB_fwd x hx, hB_inv x hx⟩
  exact ⟨fun x hx g ↦ ((htop ▸ Subgroup.mem_top g : g ∈ S) x hx).1⟩
/-- Whenever $n > 0$, the cyclic subgroup $\langle a \rangle$ is normal in `MetacyclicGroup`. -/
theorem normal_zpowers_genA {m n r s : ℕ} (hn : 0 < n) :
    (Subgroup.zpowers (genA : MetacyclicGroup m n r s)).Normal := by
  simpa using normal_zpowers_genA_zpow (m := m) (r := r) (s := s) hn 1
/-- For any positive $n$, `MetacyclicGroup m n r s` is metacyclic (`Group.IsMetacyclic`), as an
extension of the cyclic quotient generated by $b \langle a \rangle$ by the normal cyclic subgroup
$\langle a \rangle$. -/
theorem isMetacyclic_of_pos {m n r s : ℕ} (hn : 0 < n) :
    Group.IsMetacyclic (MetacyclicGroup m n r s) := by
  let N := Subgroup.zpowers (genA : MetacyclicGroup m n r s)
  have hN_norm : N.Normal := normal_zpowers_genA hn
  have hle : (⊤ : Subgroup (MetacyclicGroup m n r s)) ≤
      (Subgroup.zpowers (QuotientGroup.mk (s := N) genB)).comap (QuotientGroup.mk' N) := by
    rw [← closure_genA_genB m n r s, Subgroup.closure_le]; rintro g (rfl | rfl)
    · change QuotientGroup.mk (s := N) genA ∈ Subgroup.zpowers (QuotientGroup.mk (s := N) genB)
      rw [(QuotientGroup.eq_one_iff genA).mpr (Subgroup.mem_zpowers genA)]; exact one_mem _
    · exact Subgroup.mem_zpowers _
  exact ⟨⟨N, hN_norm, inferInstance, ⟨QuotientGroup.mk genB,
    fun q ↦ QuotientGroup.induction_on q fun g ↦ hle (Subgroup.mem_top g)⟩⟩⟩
/-- Every `MetacyclicGroup m n r s` with `[NeZero n]` is an instance of `Group.IsMetacyclic`. -/
instance instIsMetacyclic (m n r s : ℕ) [NeZero n] :
    Group.IsMetacyclic (MetacyclicGroup m n r s) :=
  isMetacyclic_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))

/-! ### Hölder's concrete model and normal form theorem -/

private structure HolderModel (m n r s : ℕ) where
  expB : Fin n
  expA : ZMod m
deriving DecidableEq
@[ext] private lemma HolderModel.ext {m n r s : ℕ} {x y : HolderModel m n r s}
    (hB : x.expB = y.expB) (hA : x.expA = y.expA) : x = y := by
  cases x; cases y; cases hB; cases hA; rfl
private lemma zmod_pow_n_eq_one {m n r : ℕ} (hrn : r ^ n ≡ 1 [MOD m]) :
    (r : ZMod m) ^ n = 1 := by simpa using (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hrn
private lemma zmod_s_mul_r_pow {m r s : ℕ} (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (k : ℕ) :
    (s : ZMod m) * (r : ZMod m) ^ k = (s : ZMod m) := by
  have hsr' : (s : ZMod m) * (r : ZMod m) = (s : ZMod m) := by
    simpa using (ZMod.natCast_eq_natCast_iff (s * r) s m).mpr (dvd_mul_sub_one_iff_mul_modEq.mp hsr)
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mul_assoc, hsr', ih]
private def holderMul {m n r s : ℕ} (hn : 0 < n) (x y : HolderModel m n r s) :
    HolderModel m n r s :=
  ⟨⟨(x.expB.val + y.expB.val) % n, Nat.mod_lt _ hn⟩,
   (((x.expB.val + y.expB.val) / n : ℕ) : ZMod m) * (s : ZMod m) +
     x.expA * (r : ZMod m) ^ y.expB.val + y.expA⟩
private def holderOne {m n r s : ℕ} (hn : 0 < n) : HolderModel m n r s := ⟨⟨0, hn⟩, 0⟩
private def holderInv {m n r s : ℕ} (hn : 0 < n) (x : HolderModel m n r s) :
    HolderModel m n r s :=
  if h0 : x.expB.val = 0 then ⟨⟨0, hn⟩, -x.expA⟩
  else ⟨⟨n - x.expB.val, by have := x.expB.isLt; omega⟩,
    -(((s : ZMod m) + x.expA) * (r : ZMod m) ^ (n - x.expB.val))⟩
@[instance_reducible]
private def holderGroup {m n r s : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m])
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) : Group (HolderModel m n r s) where
  mul := holderMul hn
  one := holderOne hn
  inv := holderInv hn
  mul_assoc := fun ⟨β, α⟩ ⟨δ, γ⟩ ⟨ε, ζ⟩ ↦ by
    change holderMul hn (holderMul hn _ _) _ = holderMul hn _ (holderMul hn _ _)
    have hrem_eq : ((β.val + δ.val) % n + ε.val) % n = (β.val + (δ.val + ε.val) % n) % n := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
    have hdiv_eq : (β.val + δ.val) / n + ((β.val + δ.val) % n + ε.val) / n =
        (δ.val + ε.val) / n + (β.val + (δ.val + ε.val) % n) / n :=
      Nat.eq_of_mul_eq_mul_left hn (by
        linarith [Nat.div_add_mod (β.val + δ.val) n,
          Nat.div_add_mod ((β.val + δ.val) % n + ε.val) n, Nat.div_add_mod (δ.val + ε.val) n,
          Nat.div_add_mod (β.val + (δ.val + ε.val) % n) n])
    have hr_pow : (r : ZMod m) ^ (δ.val + ε.val) = (r : ZMod m) ^ ((δ.val + ε.val) % n) := by
      conv_lhs => rw [← Nat.div_add_mod (δ.val + ε.val) n]
      rw [pow_add, pow_mul, zmod_pow_n_eq_one hrn, one_pow, one_mul]
    have hs_pow : (((β.val + δ.val) / n : ℕ) : ZMod m) * (s : ZMod m) * (r : ZMod m) ^ ε.val =
        (((β.val + δ.val) / n : ℕ) : ZMod m) * (s : ZMod m) := by
      rw [mul_assoc, zmod_s_mul_r_pow hsr]
    refine HolderModel.ext (Fin.ext hrem_eq) ?_; dsimp [holderMul]
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod m) * (s : ZMod m)) hdiv_eq; push_cast at hcast
    linear_combination hcast + hs_pow + α * hr_pow +
      (by rw [pow_add]; ring : (((β.val + δ.val) / n : ℕ) : ZMod m) * (s : ZMod m) *
        (r : ZMod m) ^ ε.val - (((β.val + δ.val) / n : ℕ) : ZMod m) * (s : ZMod m) *
        (r : ZMod m) ^ ε.val + (α * (r : ZMod m) ^ δ.val * (r : ZMod m) ^ ε.val -
        α * (r : ZMod m) ^ (δ.val + ε.val)) = 0)
  one_mul := fun ⟨β, α⟩ ↦ by
    change holderMul hn (holderOne hn) _ = _
    exact HolderModel.ext (Fin.ext (by simp [holderMul, holderOne, Nat.mod_eq_of_lt β.isLt]))
      (by simp [holderMul, holderOne, Nat.div_eq_of_lt β.isLt])
  mul_one := fun ⟨β, α⟩ ↦ by
    change holderMul hn _ (holderOne hn) = _
    exact HolderModel.ext (Fin.ext (by simp [holderMul, holderOne, Nat.mod_eq_of_lt β.isLt]))
      (by simp [holderMul, holderOne, Nat.div_eq_of_lt β.isLt])
  inv_mul_cancel := fun ⟨β, α⟩ ↦ by
    change holderMul hn (holderInv hn _) _ = holderOne hn; dsimp [holderInv]
    split_ifs with h0
    · exact HolderModel.ext (Fin.ext (by simp [holderMul, holderOne, h0]))
        (by simp [holderMul, holderOne, h0])
    · have hadd : n - β.val + β.val = n := Nat.sub_add_cancel (Nat.le_of_lt β.isLt)
      refine HolderModel.ext (Fin.ext (by simp [holderMul, holderOne, hadd])) ?_
      have hr1 : (r : ZMod m) ^ (n - β.val) * (r : ZMod m) ^ β.val = 1 := by
        rw [← pow_add, hadd, zmod_pow_n_eq_one hrn]
      dsimp [holderMul, holderOne]; rw [hadd, Nat.div_self hn]; push_cast
      linear_combination -((s : ZMod m) + α) * hr1
/-- Normal form map $(β, α) \mapsto b^β a^α$ from `Fin n × Fin m` into `MetacyclicGroup m n r s`. -/
def normalForm {m n r s : ℕ} (p : Fin n × Fin m) : MetacyclicGroup m n r s :=
  genB ^ p.1.val * genA ^ p.2.val
@[simp] theorem normalForm_apply {m n r s : ℕ} (p : Fin n × Fin m) :
    (normalForm p : MetacyclicGroup m n r s) = genB ^ p.1.val * genA ^ p.2.val := by rfl
private lemma genA_mul_genB_pow (m n r s : ℕ) (k : ℕ) :
    (genA : MetacyclicGroup m n r s) * genB ^ k = genB ^ k * genA ^ (r ^ k) := by
  rw [← conj_genA_genB_pow]; group
/-- Every element of `MetacyclicGroup m n r s` ($m, n > 0$) lies in the image of `normalForm`. -/
theorem normalForm_surjective {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Surjective (normalForm (m := m) (n := n) (r := r) (s := s)) := by
  let S : Set (MetacyclicGroup m n r s) := Set.range normalForm
  have h1S : (1 : MetacyclicGroup m n r s) ∈ S := ⟨(⟨0, hn⟩, ⟨0, hm⟩), by simp [normalForm]⟩
  have hA_mod : ∀ k : ℕ, (genA : MetacyclicGroup m n r s) ^ k = genA ^ (k % m) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k m]
    rw [pow_add, pow_mul, genA_pow_m, one_pow, one_mul]
  have hA_left : ∀ x ∈ S, genA * x ∈ S := by
    rintro _ ⟨⟨β, α⟩, rfl⟩; refine ⟨(β, ⟨(r ^ β.val + α.val) % m, Nat.mod_lt _ hm⟩), ?_⟩
    simp only [normalForm]; rw [← mul_assoc, genA_mul_genB_pow, mul_assoc, ← pow_add, ← hA_mod]
  have hB_left : ∀ x ∈ S, genB * x ∈ S := by
    rintro _ ⟨⟨β, α⟩, rfl⟩
    by_cases hlt : β.val + 1 < n
    · exact ⟨(⟨β.val + 1, hlt⟩, α), by simp [normalForm, pow_succ', mul_assoc]⟩
    · refine ⟨(⟨0, hn⟩, ⟨(s + α.val) % m, Nat.mod_lt _ hm⟩), ?_⟩
      simp only [normalForm, pow_zero, one_mul]
      rw [← hA_mod, pow_add, ← genB_pow_n,
        show (genB : MetacyclicGroup m n r s) ^ n = genB ^ (β.val + 1) from congrArg _ (by omega),
        pow_succ', mul_assoc]
  let M : Submonoid (MetacyclicGroup m n r s) :=
    { carrier := {g | ∀ x ∈ S, g * x ∈ S}
      one_mem' := fun x hx ↦ by simpa using hx
      mul_mem' := fun hg₁ hg₂ x hx ↦ by rw [mul_assoc]; exact hg₁ _ (hg₂ x hx) }
  have hA_inv : (genA : MetacyclicGroup m n r s)⁻¹ ∈ M := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ', genA_pow_m])]; exact M.pow_mem hA_left m'
  have hB_inv : (genB : MetacyclicGroup m n r s)⁻¹ ∈ M := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hm).ne'
    have hBnm : (genB : MetacyclicGroup m n r s) ^ (n * m) = 1 := by
      rw [pow_mul, genB_pow_n, ← pow_mul, mul_comm s m, pow_mul, genA_pow_m, one_pow]
    rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ', show k + 1 = n * m from hk.symm, hBnm])]
    exact M.pow_mem hB_left k
  intro g
  have hgM : g ∈ M := PresentedGroup.induction_on g fun w ↦
    FreeGroup.induction_on w M.one_mem
      (fun i ↦ by fin_cases i <;> first | exact hA_left | exact hB_left)
      (fun i _ ↦ by
        change (PresentedGroup.of i)⁻¹ ∈ M; fin_cases i <;> first | exact hA_inv | exact hB_inv)
      fun _ _ hx hy ↦ by rw [map_mul]; exact M.mul_mem hx hy
  have hgS : g ∈ S := by simpa using hgM 1 h1S
  exact hgS
/-- Under Hölder's consistency conditions ($0 < m$, $0 < n$, $r^n \equiv 1 \pmod{m}$, and
$m \mid s(r - 1)$), `normalForm` is injective. -/
theorem normalForm_injective {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Function.Injective (normalForm (m := m) (n := n) (r := r) (s := s)) := by
  let _ : Group (HolderModel m n r s) := holderGroup hn hrn hsr
  have : NeZero m := ⟨hm.ne'⟩
  let xA : HolderModel m n r s := ⟨⟨0, hn⟩, 1⟩
  let xB : HolderModel m n r s :=
    ⟨⟨1 % n, Nat.mod_lt _ hn⟩, (((1 / n : ℕ) : ZMod m) * (s : ZMod m))⟩
  have hxA_pow : ∀ k : ℕ, xA ^ k = ⟨⟨0, hn⟩, (k : ZMod m)⟩ := fun k ↦ by
    induction k with
    | zero => change holderOne hn = _; simp [holderOne]
    | succ k ih =>
      rw [pow_succ, ih]; change holderMul hn _ xA = _
      exact HolderModel.ext (Fin.ext (by simp [holderMul, xA]))
        (by simp [holderMul, xA, Nat.zero_div])
  have hxB_pow : ∀ k : ℕ,
      xB ^ k = ⟨⟨k % n, Nat.mod_lt _ hn⟩, (((k / n : ℕ) : ZMod m) * (s : ZMod m))⟩ := fun k ↦ by
    induction k with
    | zero => change holderOne hn = _; simp [holderOne]
    | succ k ih =>
      rw [pow_succ, ih]; change holderMul hn _ xB = _
      have hrem : (k % n + 1 % n) % n = (k + 1) % n := by simp [Nat.add_mod]
      have hdiv : (k % n + 1 % n) / n + k / n + 1 / n = (k + 1) / n := by
        have := Nat.div_add_mod k n; have := Nat.div_add_mod 1 n
        have := Nat.div_add_mod (k % n + 1 % n) n; have := Nat.div_add_mod (k + 1) n
        exact Nat.eq_of_mul_eq_mul_left hn (by linarith)
      refine HolderModel.ext (Fin.ext hrem) ?_; dsimp [holderMul, xB]
      rw [mul_assoc (((k / n : ℕ) : ZMod m)), zmod_s_mul_r_pow hsr, ← hdiv]; push_cast; ring
  have hxA_m : xA ^ m = 1 := by rw [hxA_pow]; change _ = holderOne hn; simp [holderOne]
  have hxB_n : xB ^ n = xA ^ s := by rw [hxB_pow, hxA_pow]; simp [Nat.div_self hn]
  have hxAB : xA * xB = xB * xA ^ r := by
    rw [hxA_pow]; change holderMul hn xA xB = holderMul hn xB _
    have hr1 : (r : ZMod m) ^ (1 % n) = (r : ZMod m) := by
      conv_rhs => rw [← pow_one (r : ZMod m), ← Nat.div_add_mod 1 n]
      rw [pow_add, pow_mul, zmod_pow_n_eq_one hrn, one_pow, one_mul]
    refine HolderModel.ext (Fin.ext (by simp [holderMul, xA, xB])) ?_; dsimp [holderMul, xA, xB]
    simp [Nat.div_eq_of_lt (Nat.mod_lt 1 hn), hr1, add_comm]
  have hx_conj : xB⁻¹ * xA * xB = xA ^ r := by rw [mul_assoc, hxAB]; group
  let φ := lift (m := m) (n := n) (r := r) (s := s) xA xB hxA_m hxB_n hx_conj
  have hφ_nf : ∀ p : Fin n × Fin m, φ (normalForm p) = ⟨p.1, (p.2.val : ZMod m)⟩ := fun ⟨β, α⟩ ↦ by
    rw [normalForm_apply, map_mul, map_pow, map_pow, lift_genB, lift_genA, hxB_pow, hxA_pow]
    change holderMul hn _ _ = _
    exact HolderModel.ext (Fin.ext (by simp [holderMul, Nat.mod_eq_of_lt β.isLt]))
      (by simp [holderMul, Nat.mod_eq_of_lt β.isLt, Nat.div_eq_of_lt β.isLt])
  intro p₁ p₂ hp
  have hφ_eq : (⟨p₁.1, (p₁.2.val : ZMod m)⟩ : HolderModel m n r s) =
      ⟨p₂.1, (p₂.2.val : ZMod m)⟩ := by rw [← hφ_nf p₁, ← hφ_nf p₂, hp]
  injection hφ_eq with h1 h2; refine Prod.ext h1 (Fin.ext ?_)
  have hv := congrArg ZMod.val h2
  rwa [ZMod.val_natCast_of_lt p₁.2.isLt, ZMod.val_natCast_of_lt p₂.2.isLt] at hv
/-- **Hölder's Normal Form Equivalence**: under $0 < m$, $0 < n$, $r^n \equiv 1 \pmod{m}$, and
$m \mid s(r - 1)$, the map $(β, α) \mapsto b^β a^α$ is a bijection
`Fin n × Fin m ≃ MetacyclicGroup m n r s`. -/
noncomputable def normalFormEquiv {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Fin n × Fin m ≃ MetacyclicGroup m n r s :=
  Equiv.ofBijective normalForm ⟨normalForm_injective hm hn hrn hsr, normalForm_surjective hm hn⟩
@[simp] theorem normalFormEquiv_apply {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (p : Fin n × Fin m) :
    normalFormEquiv hm hn hrn hsr p = genB ^ p.1.val * genA ^ p.2.val := by rfl
/-- Every element $g \in G = g(a, b; m, n, r, s)$ admits a unique normal form $g = b^β a^α$ with
$0 \le β < n$ and $0 \le α < m$. -/
theorem existsUnique_normalForm {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (g : MetacyclicGroup m n r s) : ∃! p : Fin n × Fin m, g = genB ^ p.1.val * genA ^ p.2.val := by
  let e := normalFormEquiv hm hn hrn hsr
  exact ⟨e.symm g, (e.apply_symm_apply g).symm, fun p hp ↦ e.injective (by simpa [e] using hp.symm)⟩
/-- Under Hölder's consistency conditions, `MetacyclicGroup m n r s` is finite. -/
theorem finite {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Finite (MetacyclicGroup m n r s) :=
  Finite.of_equiv (Fin n × Fin m) (normalFormEquiv hm hn hrn hsr)
/-- **Hölder's Order Theorem**: under $0 < m$, $0 < n$, $r^n \equiv 1 \pmod{m}$, and
$m \mid s(r - 1)$, the group $G = g(a, b; m, n, r, s)$ has cardinality $m n$. -/
theorem natCard_eq {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Nat.card (MetacyclicGroup m n r s) = m * n := by
  rw [← Nat.card_congr (normalFormEquiv hm hn hrn hsr), Nat.card_prod, Nat.card_fin, Nat.card_fin,
    mul_comm]

/-! ### Modular exponent congruence on `genA` and non-abelian consequences -/

private lemma isMulCommutative_of_closure_pair {G : Type*} [Group G] {a b : G}
    (htop : Subgroup.closure ({a, b} : Set G) = ⊤) (hab : a * b = b * a) :
    IsMulCommutative G := by
  have mem_cent : ∀ {x : G}, a * x = x * a → b * x = x * b → ∀ y : G, y * x = x * y :=
      fun {x} ha hb y ↦ by
    have h : Subgroup.centralizer ({x} : Set G) = ⊤ := by
      rw [eq_top_iff, ← htop, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by cases hz; exact ha.symm
      · exact Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by cases hz; exact hb.symm
    exact (Subgroup.mem_centralizer_iff.mp (h ▸ Subgroup.mem_top y) x rfl).symm
  exact ⟨⟨fun x y ↦ (mem_cent (mem_cent rfl hab.symm x).symm (mem_cent hab rfl x).symm y).symm⟩⟩
private lemma div_gcd_dvd_of_dvd_mul {m c k : ℕ} (hm : 0 < m) (hdvd : m ∣ c * k) :
    m / Nat.gcd m c ∣ k := by
  let d := Nat.gcd m c
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left c hm
  have hd_mul : d * (m / d) ∣ d * ((c / d) * k) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m c), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m c)]
  exact (Nat.coprime_div_gcd_div_gcd hd_pos).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hd_pos hd_mul)
/-- Integer powers of `genA` depend only on the exponent modulo $m$. -/
theorem genA_zpow_eq_of_modEq {m n r s : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD m]) :
    (genA : MetacyclicGroup m n r s) ^ x = genA ^ y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  rw [show x = y + (m : ℤ) * k by linarith, zpow_add, zpow_mul, zpow_natCast, genA_pow_m,
    one_zpow, mul_one]
/-- Natural-number powers of `genA` depend only on the exponent modulo $m$. -/
theorem genA_pow_eq_of_modEq {m n r s : ℕ} {x y : ℕ} (h : x ≡ y [MOD m]) :
    (genA : MetacyclicGroup m n r s) ^ x = genA ^ y := by
  simpa using genA_zpow_eq_of_modEq (m := m) (n := n) (r := r) (s := s)
    (Int.natCast_modEq_iff.mpr h)
/-- If $r \equiv 1 \pmod{m}$, then `MetacyclicGroup m n r s` is commutative. -/
theorem isMulCommutative_of_modEq_one {m n r s : ℕ} (hr1 : r ≡ 1 [MOD m]) :
    IsMulCommutative (MetacyclicGroup m n r s) :=
  isMulCommutative_of_closure_pair (closure_genA_genB m n r s)
    (by rw [genA_mul_genB, genA_pow_eq_of_modEq hr1, pow_one])
/-- Any non-abelian `MetacyclicGroup m n r s` is non-cyclic. -/
theorem not_isCyclic_of_not_comm {m n r s : ℕ}
    (hnc : ¬ IsMulCommutative (MetacyclicGroup m n r s)) :
    ¬ IsCyclic (MetacyclicGroup m n r s) := fun hcyc ↦ hnc hcyc.isMulCommutative
/-- If `MetacyclicGroup m n r s` is non-abelian with $0 < m$, $0 < n$, and $r^n \equiv 1 \pmod{m}$,
then $2 < m$. -/
theorem two_lt_of_not_comm {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hnc : ¬ IsMulCommutative (MetacyclicGroup m n r s)) : 2 < m := by
  by_contra hle; rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · exact hnc (isMulCommutative_of_modEq_one Nat.modEq_one)
  · have hcop : Nat.Coprime r 2 := coprime_of_pow_modEq_one hn hrn
    have hr1 : r ≡ 1 [MOD 2] := by
      change r % 2 = 1 % 2
      have hne0 : r % 2 ≠ 0 := fun h0 ↦ by
        have hd1 : 2 ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (by simpa using Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    exact hnc (isMulCommutative_of_modEq_one hr1)
/-- If `MetacyclicGroup m n r s` is non-abelian and $m \mid s(r - 1)$, then $\gcd(m, s) \ne 1$. -/
theorem gcd_ne_one_of_not_comm {m n r s : ℕ} (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (hnc : ¬ IsMulCommutative (MetacyclicGroup m n r s)) : Nat.gcd m s ≠ 1 := by
  intro hgcd
  have hcop : IsCoprime (m : ℤ) (s : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hgcd)
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hsr
  have hmod : (r : ℤ) ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩
  exact hnc (isMulCommutative_of_modEq_one (Int.natCast_modEq_iff.mp hmod))
/-- If `MetacyclicGroup m n r s` is non-abelian with $0 < m$, $0 < n$, $r^n \equiv 1 \pmod{m}$,
and $r < m$, then $1 < r$ and $r \in \mathcal{U}_m$. -/
theorem mem_unitsModSet_of_not_comm {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hr_lt : r < m)
    (hnc : ¬ IsMulCommutative (MetacyclicGroup m n r s)) :
    1 < r ∧ (r : ℤ) ∈ unitsModSet m := by
  have hm2 : 2 < m := two_lt_of_not_comm hm hn hrn hnc
  have hr0 : 0 < r := pos_of_one_lt_of_pow_modEq_one (by omega) hn hrn
  have hr_ne1 : r ≠ 1 := fun h1 ↦ hnc (isMulCommutative_of_modEq_one (by rw [h1]))
  rw [mem_unitsModSet_of_one_lt (by omega)]
  exact ⟨by omega, by omega, by omega, coprime_of_pow_modEq_one hn hrn⟩
/-- If $r = m - 1$ (written $(r : \mathbb{Z}) = m - 1$) on a non-abelian metacyclic group with
$0 < m$, $0 < n$, and $r^n \equiv 1 \pmod{m}$, then $2 < m$ and $n$ is even. -/
theorem two_lt_and_even_of_eq_sub_one {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hr : (r : ℤ) = (m : ℤ) - 1)
    (hnc : ¬ IsMulCommutative (MetacyclicGroup m n r s)) : 2 < m ∧ Even n := by
  have hm2 : 2 < m := two_lt_of_not_comm hm hn hrn hnc
  refine ⟨hm2, Nat.not_odd_iff_even.mp fun hodd ↦ ?_⟩
  have hpow1 : (r : ℤ) ^ n ≡ (-1 : ℤ) ^ n [ZMOD m] :=
    (Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩ : (r : ℤ) ≡ -1 [ZMOD m]).pow n
  rw [hodd.neg_one_pow] at hpow1
  have hpow2 : (r : ℤ) ^ n ≡ 1 [ZMOD m] := by exact_mod_cast hrn
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hpow1.symm.trans hpow2)
  have hle : (m : ℤ) ≤ 2 := Int.le_of_dvd (by omega) ⟨k, by linarith⟩
  omega
/-- If $m$ is odd, $(r : \mathbb{Z}) = m - 1$, and $m \mid s(r - 1)$, then $m \mid s$. -/
theorem dvd_of_odd_of_eq_sub_one {m r s : ℕ} (hm : Odd m) (hr : (r : ℤ) = (m : ℤ) - 1)
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) : m ∣ s := by
  obtain ⟨k, rfl⟩ := hm
  have hcop : IsCoprime ((2 * k + 1 : ℕ) : ℤ) ((r : ℤ) - 1) :=
    ⟨1 - (k : ℤ), (k : ℤ), by push_cast at hr ⊢; rw [hr]; ring⟩
  exact Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_right hsr)
/-- Whenever $m \mid s$, the relation $b^n = a^s$ reduces to $b^n = 1$, yielding a canonical
isomorphism `MetacyclicGroup m n r s ≃* MetacyclicGroup m n r 0`. -/
def mulEquivZeroOfDvd {m n r s : ℕ} (hdvd : m ∣ s) :
    MetacyclicGroup m n r s ≃* MetacyclicGroup m n r 0 := by
  have hAs0 : (genA : MetacyclicGroup m n r 0) ^ s = 1 := by
    obtain ⟨q, rfl⟩ := hdvd; rw [pow_mul, genA_pow_m, one_pow]
  have hAs : (genA : MetacyclicGroup m n r s) ^ s = 1 := by
    obtain ⟨q, rfl⟩ := hdvd; rw [pow_mul, genA_pow_m, one_pow]
  let toZero : MetacyclicGroup m n r s →* MetacyclicGroup m n r 0 :=
    lift genA genB genA_pow_m (by rw [genB_pow_n, pow_zero, hAs0]) conj_genA_genB
  let fromZero : MetacyclicGroup m n r 0 →* MetacyclicGroup m n r s :=
    lift genA genB genA_pow_m (by rw [genB_pow_n, pow_zero, hAs.symm]) conj_genA_genB
  exact MonoidHom.toMulEquiv toZero fromZero (by ext <;> simp [toZero, fromZero])
    (by ext <;> simp [toZero, fromZero])
/-- When $m$ is odd, $(r : \mathbb{Z}) = m - 1$, and $m \mid s(r - 1)$, $G = g(a, b; m, n, r, s)$
is canonically isomorphic to the split metacyclic group $g(a, b; m, n, r, 0)$. -/
def mulEquivZeroOfOddSubOne {m n r s : ℕ} (hm : Odd m) (hr : (r : ℤ) = (m : ℤ) - 1)
    (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicGroup m n r s ≃* MetacyclicGroup m n r 0 :=
  mulEquivZeroOfDvd (dvd_of_odd_of_eq_sub_one hm hr hsr)

/-! ### Generator orders, commutator subgroup, center, and abelianization -/

private def zmodPowHom {H : Type*} [Group H] {t : ℕ} (ht : 0 < t) (g : H) (hg : g ^ t = 1) :
    Multiplicative (ZMod t) →* H where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by have : NeZero t := ⟨ht.ne'⟩; simp
  map_mul' x y := by
    have : NeZero t := ⟨ht.ne'⟩
    change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd x).val +
      (Multiplicative.toAdd y).val) t]
    rw [pow_add, pow_mul, hg, one_pow, one_mul]
/-- Canonical quotient homomorphism from `MetacyclicGroup m n r s` onto `Multiplicative (ZMod n)`
sending $a \mapsto 1$ and $b \mapsto 1 \bmod n$. -/
def toZModN (m n r s : ℕ) : MetacyclicGroup m n r s →* Multiplicative (ZMod n) :=
  lift 1 (Multiplicative.ofAdd (1 : ZMod n)) (one_pow m)
    (by rw [one_pow]; change Multiplicative.ofAdd (n • (1 : ZMod n)) = Multiplicative.ofAdd 0; simp)
    (by simp)
@[simp] theorem toZModN_genA (m n r s : ℕ) : toZModN m n r s genA = 1 := lift_genA _ _ _ _ _
@[simp] theorem toZModN_genB (m n r s : ℕ) :
    toZModN m n r s genB = Multiplicative.ofAdd (1 : ZMod n) := lift_genB _ _ _ _ _
/-- Right-splitting homomorphism `Multiplicative (ZMod n) →* MetacyclicGroup m n r s` when
$0 < n$ and $m \mid s$, witnessing that the extension is split (in particular when $m$ is odd and
$r = m - 1$). -/
def sectionZModNOfDvd {m n r s : ℕ} (hn : 0 < n) (hdvd : m ∣ s) :
    Multiplicative (ZMod n) →* MetacyclicGroup m n r s :=
  zmodPowHom hn genB (by obtain ⟨q, rfl⟩ := hdvd; rw [genB_pow_n, pow_mul, genA_pow_m, one_pow])
/-- The homomorphism `sectionZModNOfDvd` is a right inverse to `toZModN`. -/
@[simp] theorem toZModN_sectionZModNOfDvd {m n r s : ℕ} (hn : 0 < n) (hdvd : m ∣ s)
    (x : Multiplicative (ZMod n)) : toZModN m n r s (sectionZModNOfDvd hn hdvd x) = x := by
  have : NeZero n := ⟨hn.ne'⟩
  simp only [sectionZModNOfDvd, zmodPowHom, MonoidHom.coe_mk, OneHom.coe_mk, map_pow, toZModN_genB]
  change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod n)) = x; simp
/-- Under Hölder's consistency conditions, the generator $a$ has exact order $m$. -/
theorem orderOf_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (genA : MetacyclicGroup m n r s) = m := by
  rw [orderOf_eq_iff hm]; refine ⟨genA_pow_m, fun k hkm hk0 hpow ↦ ?_⟩
  have heq : normalForm (m := m) (n := n) (r := r) (s := s) (⟨0, hn⟩, ⟨k, hkm⟩) =
      normalForm (⟨0, hn⟩, ⟨0, hm⟩) := by simp [normalForm, hpow]
  have hk_eq : k = 0 := congrArg (fun p ↦ p.2.val) (normalForm_injective hm hn hrn hsr heq)
  omega
private lemma gcd_dvd_m (m s : ℕ) : Nat.gcd m s ∣ m := Nat.gcd_dvd_left m s
private lemma dvd_of_genB_pow_mem_zpowers_genA {m n r s k : ℕ} (hn : 0 < n)
    (hmem : (genB : MetacyclicGroup m n r s) ^ k ∈ Subgroup.zpowers genA) : n ∣ k := by
  have : NeZero n := ⟨hn.ne'⟩; obtain ⟨z, hz⟩ := hmem
  have hmap := congrArg (toZModN m n r s) hz
  rw [map_zpow, toZModN_genA, one_zpow, map_pow, toZModN_genB] at hmap
  exact (ZMod.natCast_eq_zero_iff k n).mp
    (by simpa using (Multiplicative.ofAdd.injective hmap).symm)
/-- Under Hölder's consistency conditions, the generator $b$ has exact order
$n \cdot (m / \gcd(m, s))$. -/
theorem orderOf_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (genB : MetacyclicGroup m n r s) = n * (m / Nat.gcd m s) := by
  let d := Nat.gcd m s
  have hpow_eq : (genB : MetacyclicGroup m n r s) ^ (n * (m / d)) = 1 := by
    rw [pow_mul, genB_pow_n, ← pow_mul]
    have hmul : s * (m / d) = m * (s / d) := calc
      s * (m / d) = (s / d * d) * (m / d) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m s)]
      _ = (m / d * d) * (s / d) := by ring
      _ = m * (s / d) := by rw [Nat.div_mul_cancel (gcd_dvd_m m s)]
    rw [hmul, pow_mul, genA_pow_m, one_pow]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow_eq)
  let k := orderOf (genB : MetacyclicGroup m n r s)
  have hBk : (genB : MetacyclicGroup m n r s) ^ k = 1 := pow_orderOf_eq_one genB
  obtain ⟨t, hkt⟩ := dvd_of_genB_pow_mem_zpowers_genA hn (hBk ▸ one_mem _)
  have hAst : (genA : MetacyclicGroup m n r s) ^ (s * t) = 1 := by
    rw [pow_mul, ← genB_pow_n, ← pow_mul, ← hkt, hBk]
  have hm_st : m ∣ s * t := orderOf_genA hm hn hrn hsr ▸ orderOf_dvd_of_pow_eq_one hAst
  change n * (m / d) ∣ k; rw [hkt]
  exact Nat.mul_dvd_mul_left n (div_gcd_dvd_of_dvd_mul hm hm_st)
/-- For positive $n$, the derived subgroup $G' = [G, G]$ of `MetacyclicGroup m n r s` is the
cyclic subgroup generated by $a^{r - 1}$. -/
theorem commutator_eq_zpowers {m n r s : ℕ} (hn : 0 < n) :
    _root_.commutator (MetacyclicGroup m n r s) =
      Subgroup.zpowers ((genA : MetacyclicGroup m n r s) ^ ((r : ℤ) - 1)) := by
  open scoped commutatorElement in
  let K := Subgroup.zpowers ((genA : MetacyclicGroup m n r s) ^ ((r : ℤ) - 1))
  have hK_norm : K.Normal := normal_zpowers_genA_zpow hn ((r : ℤ) - 1)
  apply le_antisymm
  · let qA : MetacyclicGroup m n r s ⧸ K := QuotientGroup.mk genA
    let qB : MetacyclicGroup m n r s ⧸ K := QuotientGroup.mk genB
    have hqAB : qA * qB = qB * qA := by
      have h1 : QuotientGroup.mk (s := K) (genA⁻¹ * genB⁻¹ * genA * genB) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (rcomm_genA_genB ▸ Subgroup.mem_zpowers _)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
      change qA⁻¹ * qB⁻¹ * qA * qB = 1 at h1
      calc qA * qB = qB * qA * (qA⁻¹ * qB⁻¹ * qA * qB) := by group
        _ = qB * qA := by rw [h1, mul_one]
    have htop_gen : Subgroup.closure ({qA, qB} : Set (MetacyclicGroup m n r s ⧸ K)) = ⊤ := by
      rw [eq_top_iff]; intro y _; refine QuotientGroup.induction_on y fun g ↦ ?_
      have hle : (⊤ : Subgroup (MetacyclicGroup m n r s)) ≤
          (Subgroup.closure {qA, qB}).comap (QuotientGroup.mk' K) := by
        rw [← closure_genA_genB m n r s, Subgroup.closure_le]
        rintro x (rfl | rfl) <;>
          first | exact Subgroup.subset_closure (Or.inl rfl)
                | exact Subgroup.subset_closure (Or.inr rfl)
      exact hle (Subgroup.mem_top g)
    have : IsMulCommutative (MetacyclicGroup m n r s ⧸ K) :=
      isMulCommutative_of_closure_pair htop_gen hqAB
    change _root_.commutator (MetacyclicGroup m n r s) ≤ K
    rw [← QuotientGroup.ker_mk' K]
    exact Group.Abelianization.commutator_le_ker (QuotientGroup.mk' K)
  · rw [Subgroup.zpowers_le]
    have hcomm_el : ⁅(genA : MetacyclicGroup m n r s)⁻¹,
        (genB : MetacyclicGroup m n r s)⁻¹⁆ = genA ^ ((r : ℤ) - 1) := by
      rw [commutatorElement_def, inv_inv, inv_inv, rcomm_genA_genB]
    exact hcomm_el ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
/-- Under Hölder's consistency conditions, any integer power $a^w$ has exact order
$m / \gcd(m, |w|)$. -/
theorem orderOf_genA_zpow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (w : ℤ) :
    orderOf ((genA : MetacyclicGroup m n r s) ^ w) = m / Nat.gcd m w.natAbs := by
  let d := Nat.gcd m w.natAbs
  have hpow1 : ((genA : MetacyclicGroup m n r s) ^ w) ^ (m / d) = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    obtain ⟨c, hwc⟩ : (d : ℤ) ∣ w := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m w.natAbs)
    have hm_eq : (d : ℤ) * ((m / d : ℕ) : ℤ) = (m : ℤ) :=
      by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m w.natAbs)
    rw [show w * ((m / d : ℕ) : ℤ) = (m : ℤ) * c by linear_combination ((m / d : ℕ) : ℤ) * hwc +
      c * hm_eq, zpow_mul, zpow_natCast, genA_pow_m, one_zpow]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow1)
  let k := orderOf ((genA : MetacyclicGroup m n r s) ^ w)
  have hk1 : (genA : MetacyclicGroup m n r s) ^ (w * (k : ℤ)) = 1 := by
    rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one]
  have hmk : (m : ℤ) ∣ w * (k : ℤ) :=
    orderOf_genA hm hn hrn hsr ▸ orderOf_dvd_iff_zpow_eq_one.mpr hk1
  exact div_gcd_dvd_of_dvd_mul hm (Int.natCast_dvd_natCast.mp
    (by simpa [Int.natCast_mul] using Int.dvd_natAbs.mpr hmk))
/-- Under Hölder's consistency conditions, the derived subgroup $G'$ has cardinality
$m / \gcd(m, |r - 1|)$. -/
theorem natCard_commutator {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Nat.card (_root_.commutator (MetacyclicGroup m n r s)) =
      m / Nat.gcd m ((r : ℤ) - 1).natAbs := by
  rw [commutator_eq_zpowers hn, Nat.card_zpowers, orderOf_genA_zpow hm hn hrn hsr]
/-- Under Hölder's consistency conditions, the derived subgroup $G'$ is isomorphic to the cyclic
group `Multiplicative (ZMod (m / Nat.gcd m ((r : ℤ) - 1).natAbs))`. -/
noncomputable def commutatorMulEquivZMod {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    _root_.commutator (MetacyclicGroup m n r s) ≃*
      Multiplicative (ZMod (m / Nat.gcd m ((r : ℤ) - 1).natAbs)) := by
  let t := m / Nat.gcd m ((r : ℤ) - 1).natAbs
  let g := (genA : MetacyclicGroup m n r s) ^ ((r : ℤ) - 1)
  have ht_pos : 0 < t := Nat.div_pos
    (Nat.le_of_dvd hm (Nat.gcd_dvd_left m _)) (Nat.gcd_pos_of_pos_left _ hm)
  have : NeZero t := ⟨ht_pos.ne'⟩
  have hg_ord : orderOf g = t := orderOf_genA_zpow hm hn hrn hsr ((r : ℤ) - 1)
  let gSub : _root_.commutator (MetacyclicGroup m n r s) :=
    ⟨g, commutator_eq_zpowers hn ▸ Subgroup.mem_zpowers g⟩
  let φ := zmodPowHom ht_pos gSub
    (Subtype.ext (by change g ^ t = 1; rw [← hg_ord, pow_orderOf_eq_one]))
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
    have hog := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hx : g ^ _ = 1)
    rw [hg_ord] at hog
    have hval0 := Nat.eq_zero_of_dvd_of_lt hog (ZMod.val_lt _)
    have hx0 : Multiplicative.toAdd x = 0 := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hval0, Nat.cast_zero]
    exact Multiplicative.toAdd.injective (by simpa using hx0)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩; rw [commutator_eq_zpowers hn] at hy
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    let rNat := (z % (t : ℤ)).toNat
    have hr_lt : rNat < t := by have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < t); omega
    refine ⟨Multiplicative.ofAdd (rNat : ZMod t), Subtype.ext ?_⟩
    change g ^ ((rNat : ZMod t).val) = g ^ z
    rw [ZMod.val_natCast_of_lt hr_lt, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
    conv_rhs => rw [(Int.emod_add_mul_ediv z (t : ℤ)).symm]
    rw [zpow_add, zpow_mul, zpow_natCast, ← hg_ord, pow_orderOf_eq_one, one_zpow, mul_one]
  exact (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
private lemma mem_center_iff_comm_gen {m n r s : ℕ} {z : MetacyclicGroup m n r s} :
    z ∈ Subgroup.center (MetacyclicGroup m n r s) ↔ genA * z = z * genA ∧ genB * z = z * genB := by
  rw [Subgroup.mem_center_iff]; refine ⟨fun h ↦ ⟨h genA, h genB⟩, fun ⟨hA, hB⟩ g ↦ ?_⟩
  have htop : Subgroup.centralizer ({z} : Set (MetacyclicGroup m n r s)) = ⊤ := by
    rw [eq_top_iff, ← closure_genA_genB m n r s, Subgroup.closure_le]; rintro x (rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by cases hy; exact hA.symm
    · exact Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by cases hy; exact hB.symm
  exact (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top g) z rfl).symm
/-- Under Hölder's consistency conditions, the center $Z(G)$ is generated by $a^t$ and $b^l$,
where $t = m / \gcd(m, |r - 1|)$ and $l$ is the multiplicative order of $r \bmod m$. -/
theorem center_eq_closure {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Subgroup.center (MetacyclicGroup m n r s) =
      Subgroup.closure
        {(genA : MetacyclicGroup m n r s) ^ (m / Nat.gcd m ((r : ℤ) - 1).natAbs),
         genB ^ orderOf (r : ZMod m)} := by
  have : NeZero m := ⟨hm.ne'⟩
  let d := Nat.gcd m ((r : ℤ) - 1).natAbs; let t := m / d; let l := orderOf (r : ZMod m)
  have hAt_center : (genA : MetacyclicGroup m n r s) ^ t ∈
      Subgroup.center (MetacyclicGroup m n r s) := by
    rw [mem_center_iff_comm_gen]; refine ⟨by rw [← pow_succ', ← pow_succ], ?_⟩
    have hconj : (genB : MetacyclicGroup m n r s)⁻¹ * genA ^ t * genB = genA ^ (r * t) := by
      simpa [conj_genA_genB, pow_mul] using
        map_pow (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹) genA t
    obtain ⟨c, hc⟩ : (d : ℤ) ∣ (r : ℤ) - 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right m ((r : ℤ) - 1).natAbs)
    have hmt : (d : ℤ) * (t : ℤ) = (m : ℤ) :=
      by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m _)
    have hmod : (r * t : ℕ) ≡ t [MOD m] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
      ⟨-c, by push_cast; linear_combination -(t : ℤ) * hc - c * hmt⟩)
    have heq := hconj.trans (genA_pow_eq_of_modEq hmod)
    calc genB * genA ^ t = genB * (genB⁻¹ * genA ^ t * genB) := by rw [heq]
      _ = genA ^ t * genB := by group
  have hBl_center : (genB : MetacyclicGroup m n r s) ^ l ∈
      Subgroup.center (MetacyclicGroup m n r s) := by
    rw [mem_center_iff_comm_gen]; refine ⟨?_, by rw [← pow_succ', ← pow_succ]⟩
    have hrl : ((r ^ l : ℕ) : ZMod m) = (1 : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_one]; exact pow_orderOf_eq_one (r : ZMod m)
    rw [genA_mul_genB_pow, genA_pow_eq_of_modEq ((ZMod.natCast_eq_natCast_iff _ 1 m).mp hrl),
      pow_one]
  apply le_antisymm
  · intro g hg; obtain ⟨⟨β, α⟩, hnf⟩ := normalForm_surjective hm hn g
    dsimp [normalForm] at hnf; rw [← hnf] at hg ⊢
    have hcommA := (mem_center_iff_comm_gen.mp hg).1
    have hArβ : (genA : MetacyclicGroup m n r s) ^ (r ^ β.val) = genA := by
      have h1 : (genB : MetacyclicGroup m n r s) ^ β.val * (genA ^ (r ^ β.val) * genA ^ α.val) =
          genB ^ β.val * (genA * genA ^ α.val) := by
        rw [← mul_assoc, ← genA_mul_genB_pow, mul_assoc, hcommA, mul_assoc, ← pow_succ, ← pow_succ']
      exact mul_right_cancel (mul_left_cancel h1)
    have hpow0 : (genA : MetacyclicGroup m n r s) ^ (1 - ((r ^ β.val : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub, zpow_one, zpow_natCast, hArβ, mul_inv_cancel]
    have hd := orderOf_dvd_iff_zpow_eq_one.mpr hpow0; rw [orderOf_genA hm hn hrn hsr] at hd
    have hzr : (r : ZMod m) ^ β.val = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff (r ^ β.val) 1 m).mpr
        (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd))
    obtain ⟨q₁, hβ⟩ := orderOf_dvd_of_pow_eq_one hzr
    have hb_mem : (genB : MetacyclicGroup m n r s) ^ β.val ∈
        Subgroup.center (MetacyclicGroup m n r s) := by
      rw [hβ, pow_mul]; exact Subgroup.pow_mem _ hBl_center q₁
    have hcommB := (mem_center_iff_comm_gen.mp
      (by simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.inv_mem _ hb_mem) hg)).2
    have hAαr : (genA : MetacyclicGroup m n r s) ^ (α.val * r) = genA ^ α.val := by
      have h1 := (map_pow (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹) genA α.val).symm
      calc (genA : MetacyclicGroup m n r s) ^ (α.val * r)
          = genB⁻¹ * genA ^ α.val * genB := by
            simpa [mul_comm α.val r, pow_mul, conj_genA_genB] using h1
        _ = genA ^ α.val := by rw [mul_assoc, ← hcommB]; group
    have hpowα : (genA : MetacyclicGroup m n r s) ^ ((α.val : ℤ) * ((r : ℤ) - 1)) = 1 := by
      rw [show (α.val : ℤ) * ((r : ℤ) - 1) = ((α.val * r : ℕ) : ℤ) - (α.val : ℤ) by
        push_cast; ring, zpow_sub, zpow_natCast, zpow_natCast, hAαr, mul_inv_cancel]
    have hm_dvd := orderOf_dvd_iff_zpow_eq_one.mpr hpowα; rw [orderOf_genA hm hn hrn hsr] at hm_dvd
    have hm_abs : m ∣ ((r : ℤ) - 1).natAbs * α.val := by
      rw [mul_comm, ← Int.natCast_dvd_natCast]
      simpa [Int.natCast_mul] using Int.dvd_natAbs.mpr hm_dvd
    obtain ⟨q₂, hα⟩ := div_gcd_dvd_of_dvd_mul hm hm_abs
    rw [hβ, hα, pow_mul, pow_mul]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inr rfl)) q₁)
      (pow_mem (Subgroup.subset_closure (Or.inl rfl)) q₂)
  · rw [Subgroup.closure_le]; rintro x (rfl | rfl) <;> assumption
private lemma genA_pow_mem_commutator_iff {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (j : ℕ) :
    (genA : MetacyclicGroup m n r s) ^ j ∈ _root_.commutator (MetacyclicGroup m n r s) ↔
      Nat.gcd m ((r : ℤ) - 1).natAbs ∣ j := by
  rw [commutator_eq_zpowers hn, Subgroup.mem_zpowers_iff]
  let d := Nat.gcd m ((r : ℤ) - 1).natAbs; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hpow0 : (genA : MetacyclicGroup m n r s) ^ ((j : ℤ) - ((r : ℤ) - 1) * z) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_mul, hz, mul_inv_cancel]
    obtain ⟨c₁, hc₁⟩ : (m : ℤ) ∣ (j : ℤ) - ((r : ℤ) - 1) * z := by
      have h := orderOf_dvd_iff_zpow_eq_one.mpr hpow0; rwa [orderOf_genA hm hn hrn hsr] at h
    obtain ⟨c₂, hc₂⟩ : (d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m _)
    obtain ⟨c₃, hc₃⟩ : (d : ℤ) ∣ (r : ℤ) - 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right m ((r : ℤ) - 1).natAbs)
    exact Int.ofNat_dvd.mp ⟨c₂ * c₁ + c₃ * z, by linear_combination hc₁ + c₁ * hc₂ + z * hc₃⟩
  · rintro ⟨q, rfl⟩
    have hbez : (d : ℤ) = (m : ℤ) * Int.gcdA (m : ℤ) ((r : ℤ) - 1) +
        ((r : ℤ) - 1) * Int.gcdB (m : ℤ) ((r : ℤ) - 1) := by
      have hg : Int.gcd (m : ℤ) ((r : ℤ) - 1) = d := by simp [d, Int.gcd]
      simpa [hg] using Int.gcd_eq_gcd_ab (m : ℤ) ((r : ℤ) - 1)
    refine ⟨Int.gcdB (m : ℤ) ((r : ℤ) - 1) * (q : ℤ), ?_⟩; rw [← zpow_mul, ← zpow_natCast]
    exact (genA_zpow_eq_of_modEq (Int.modEq_iff_dvd.mpr
      ⟨-Int.gcdA (m : ℤ) ((r : ℤ) - 1) * (q : ℤ), by
        push_cast; linear_combination -(q : ℤ) * hbez⟩)).symm
/-- Under Hölder's consistency conditions, the image of $a$ in the abelianization $G^{\mathrm{ab}}$
has exact order $\gcd(m, |r - 1|)$. -/
theorem orderOf_abelianization_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (Group.Abelianization.of (genA : MetacyclicGroup m n r s)) =
      Nat.gcd m ((r : ℤ) - 1).natAbs := by
  let d := Nat.gcd m ((r : ℤ) - 1).natAbs; rw [orderOf_eq_iff (Nat.gcd_pos_of_pos_left _ hm)]
  have hiff : ∀ k : ℕ, (Group.Abelianization.of (genA : MetacyclicGroup m n r s)) ^ k = 1 ↔ d ∣ k :=
    fun k ↦ by
      rw [← map_pow, ← MonoidHom.mem_ker, Group.Abelianization.ker_of,
        genA_pow_mem_commutator_iff hm hn hrn hsr]
  exact ⟨(hiff d).mpr (dvd_refl d), fun k hkd hk0 hk1 ↦
    absurd (Nat.le_of_dvd hk0 ((hiff k).mp hk1)) (by omega)⟩
private lemma gcd_dvd_gcd_lcm (m r s : ℕ) :
    Nat.gcd m s ∣ Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) :=
  Nat.dvd_gcd (Nat.gcd_dvd_left m s)
    ((Nat.gcd_dvd_right m s).trans (Nat.dvd_lcm_left s ((r : ℤ) - 1).natAbs))
private lemma gcd_dvd_mul_iff_div_dvd (m s a q : ℕ) (hm : 0 < m) :
    Nat.gcd m a ∣ s * q ↔ (Nat.gcd m (Nat.lcm s a) / Nat.gcd m s) ∣ q := by
  have hd_pos : 0 < Nat.gcd m s := Nat.gcd_pos_of_pos_left s hm
  have hd_dvd : Nat.gcd m s ∣ Nat.gcd m (Nat.lcm s a) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left m s) ((Nat.gcd_dvd_right m s).trans (Nat.dvd_lcm_left s a))
  rw [Nat.div_dvd_iff_dvd_mul hd_dvd hd_pos, ← Nat.gcd_mul_right m q s, Nat.dvd_gcd_iff]
  refine ⟨fun h ↦ ⟨(Nat.gcd_dvd_left m _).trans (Nat.dvd_mul_right m q), ?_⟩, fun ⟨_, h⟩ ↦
    (Nat.dvd_gcd (Nat.gcd_dvd_left m a) ((Nat.gcd_dvd_right m a).trans
      (Nat.dvd_lcm_right s a))).trans h⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left a hs)
    rw [← Nat.gcd_mul_left, Nat.gcd_mul_lcm, ← Nat.gcd_mul_right s m a,
      ← Nat.gcd_mul_right s (s * q) a]
    refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right _ _).trans ⟨q, by ring⟩)
    have h2 : Nat.gcd (Nat.gcd (s * m) (a * m)) (s * a) ∣ Nat.gcd (s * m) (s * a) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    exact h2.trans (by rw [Nat.gcd_mul_left]; exact Nat.mul_dvd_mul_left s h)
/-- Under Hölder's consistency conditions, the image of $b$ in the abelianization $G^{\mathrm{ab}}$
has exact order $n \cdot (\gcd(m, \mathrm{lcm}(s, |r - 1|)) / \gcd(m, s))$. -/
theorem orderOf_abelianization_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (Group.Abelianization.of (genB : MetacyclicGroup m n r s)) =
      n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s) := by
  let a := ((r : ℤ) - 1).natAbs; let q₀ := Nat.gcd m (Nat.lcm s a) / Nat.gcd m s
  have hq₀_pos : 0 < q₀ := Nat.div_pos
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (gcd_dvd_gcd_lcm m r s))
    (Nat.gcd_pos_of_pos_left s hm)
  have hiff : ∀ k : ℕ,
      (Group.Abelianization.of (genB : MetacyclicGroup m n r s)) ^ k = 1 ↔ n * q₀ ∣ k := fun k ↦ by
    rw [← map_pow, ← MonoidHom.mem_ker, Group.Abelianization.ker_of]; refine ⟨?_, ?_⟩
    · intro hk; have hk' := hk
      rw [commutator_eq_zpowers hn, Subgroup.mem_zpowers_iff] at hk'; obtain ⟨z, hz⟩ := hk'
      obtain ⟨q, rfl⟩ := dvd_of_genB_pow_mem_zpowers_genA hn
        (Subgroup.mem_zpowers_iff.mpr ⟨((r : ℤ) - 1) * z, by rw [zpow_mul, hz]⟩)
      have hAsq : (genA : MetacyclicGroup m n r s) ^ (s * q) ∈
          _root_.commutator (MetacyclicGroup m n r s) := by rwa [pow_mul, ← genB_pow_n, ← pow_mul]
      exact Nat.mul_dvd_mul_left n ((gcd_dvd_mul_iff_div_dvd m s a q hm).mp
        ((genA_pow_mem_commutator_iff hm hn hrn hsr (s * q)).mp hAsq))
    · rintro ⟨c, rfl⟩
      have hdvd_sq := (gcd_dvd_mul_iff_div_dvd m s a (q₀ * c) hm).mpr (Nat.dvd_mul_right q₀ c)
      rw [mul_assoc, pow_mul, genB_pow_n, ← pow_mul]
      exact (genA_pow_mem_commutator_iff hm hn hrn hsr (s * (q₀ * c))).mpr hdvd_sq
  rw [orderOf_eq_iff (Nat.mul_pos hn hq₀_pos)]
  exact ⟨(hiff (n * q₀)).mpr (dvd_refl _), fun k hlt hk0 hk1 ↦
    absurd (Nat.le_of_dvd hk0 ((hiff k).mp hk1)) (by omega)⟩

end MetacyclicGroup

/-! ### Modular integer powers and the Beuerle–Kappe exponential sum $E_m(q, x)$ -/

@[elab_as_elim]
private lemma int_induct {P : ℤ → Prop} (x : ℤ) (h0 : P 0) (hstep : ∀ z : ℤ, P z ↔ P (z + 1)) :
    P x := by
  induction x using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact (hstep i).mp ih
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h; exact h.mpr ih
/-- Modular integer power representative: equals $q^y$ for $y \ge 0$ and
$(\mathrm{modInv}(m, q))^{-y}$ for $y < 0$. -/
def modZPow (m : ℕ) (q y : ℤ) : ℤ :=
  if 0 ≤ y then q ^ y.toNat else (modInv m q) ^ (-y).toNat
/-- Explicit unfolding of `modZPow`. -/
theorem modZPow_def (m : ℕ) (q y : ℤ) :
    modZPow m q y = if 0 ≤ y then q ^ y.toNat else (modInv m q) ^ (-y).toNat := by rfl
@[simp, grind =] theorem modZPow_zero (m : ℕ) (q : ℤ) : modZPow m q 0 = 1 := by simp [modZPow]
@[simp, grind =] theorem modZPow_one (m : ℕ) (q : ℤ) : modZPow m q 1 = q := by simp [modZPow]
@[simp, grind =] theorem modZPow_natCast (m : ℕ) (q : ℤ) (k : ℕ) : modZPow m q k = q ^ k := by
  simp [modZPow]
@[simp, grind =] theorem modZPow_neg_one (m : ℕ) (q : ℤ) : modZPow m q (-1) = modInv m q := by
  simp [modZPow]
private lemma mul_modInv_modEq_one_of_pos {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) :
    q * modInv m q ≡ 1 [ZMOD m] :=
  (by omega : m = 1 ∨ 1 < m).elim (fun h ↦ h ▸ Int.modEq_one) fun h ↦ mul_modInv_modEq_one h hq
private lemma modEq_mul_right_iff_of_coprime {m : ℕ} {q a b : ℤ} (hm : 0 < m)
    (hq : Int.gcd q m = 1) : a * q ≡ b * q [ZMOD m] ↔ a ≡ b [ZMOD m] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_right q⟩
  have hqt := mul_modInv_modEq_one_of_pos hm hq
  have hm1 := h.mul_right (modInv m q); rw [mul_assoc, mul_assoc] at hm1
  calc a = a * 1 := (mul_one a).symm
    _ ≡ a * (q * modInv m q) [ZMOD m] := hqt.symm.mul_left a
    _ ≡ b * (q * modInv m q) [ZMOD m] := hm1
    _ ≡ b * 1 [ZMOD m] := hqt.mul_left b
    _ = b := mul_one b
/-- Step congruence $\mathrm{modZPow}(m, q, y + 1) \equiv \mathrm{modZPow}(m, q, y) \cdot q
\pmod{m}$ for $0 < m$ and $\gcd(q, m) = 1$. -/
theorem modZPow_add_one_modEq {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (y : ℤ) :
    modZPow m q (y + 1) ≡ modZPow m q y * q [ZMOD m] := by
  by_cases hy0 : 0 ≤ y
  · rw [modZPow, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ y + 1) h,
      modZPow, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h,
      show (y + 1).toNat = y.toNat + 1 by omega, pow_succ]
  · by_cases hy1 : y = -1
    · subst hy1; simp only [neg_add_cancel, modZPow_zero, modZPow_neg_one]
      rw [mul_comm]; exact (mul_modInv_modEq_one_of_pos hm hq).symm
    · rw [modZPow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (0 ≤ y + 1)),
        modZPow, ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
        show (-y).toNat = (-(y + 1)).toNat + 1 by omega, pow_succ, mul_assoc,
        mul_comm (modInv m q) q]
      simpa using (mul_modInv_modEq_one_of_pos hm hq).symm.mul_left
        ((modInv m q) ^ (-(y + 1)).toNat)
/-- Addition congruence $\mathrm{modZPow}(m, q, y + w) \equiv \mathrm{modZPow}(m, q, y) \cdot
\mathrm{modZPow}(m, q, w) \pmod{m}$ for $0 < m$ and $\gcd(q, m) = 1$. -/
theorem modZPow_add_modEq {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (y w : ℤ) :
    modZPow m q (y + w) ≡ modZPow m q y * modZPow m q w [ZMOD m] := by
  induction w using int_induct with
  | h0 => simp
  | hstep z =>
    rw [← modEq_mul_right_iff_of_coprime hm hq, mul_assoc, ← add_assoc]
    have h1 := modZPow_add_one_modEq hm hq (y + z)
    have h2 := (modZPow_add_one_modEq hm hq z).mul_left (modZPow m q y)
    exact ⟨fun h ↦ h1.trans (h.trans h2.symm), fun h ↦ h1.symm.trans (h.trans h2)⟩
/-- Coprimality $\gcd(\mathrm{modZPow}(m, q, y), m) = 1$ when $0 < m$ and $\gcd(q, m) = 1$. -/
theorem gcd_modZPow_eq_one {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (y : ℤ) :
    Int.gcd (modZPow m q y) m = 1 := by
  have h1 := (modZPow_add_modEq hm hq y (-y)).symm; rw [add_neg_cancel, modZPow_zero] at h1
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1.symm
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨modZPow m q (-y), -k, by linear_combination hk⟩
/-- The Beuerle–Kappe exponential sum $E_m(q, x)$ for $m \in \mathbb{N}$ and $q, x \in \mathbb{Z}$:
equals $x$ when $q = 1$ or $x = 0$, $\sum_{i = 0}^{x - 1} q^i$ when $q \ne 1$ and $x > 0$, and
$-q^x E_m(q, -x)$ (with $q^x = \mathrm{modZPow}(m, q, x)$) when $q \ne 1$ and $x < 0$. -/
def emFunc (m : ℕ) (q x : ℤ) : ℤ :=
  if q = 1 ∨ x = 0 then x
  else if 0 < x then ∑ i ∈ Finset.range x.toNat, q ^ i
  else -modZPow m q x * ∑ i ∈ Finset.range (-x).toNat, q ^ i
/-- Explicit unfolding of `emFunc`. -/
theorem emFunc_def (m : ℕ) (q x : ℤ) : emFunc m q x =
    if q = 1 ∨ x = 0 then x else if 0 < x then ∑ i ∈ Finset.range x.toNat, q ^ i
    else -modZPow m q x * ∑ i ∈ Finset.range (-x).toNat, q ^ i := by rfl
@[simp, grind =] theorem emFunc_zero (m : ℕ) (q : ℤ) : emFunc m q 0 = 0 := by simp [emFunc]
@[simp, grind =] theorem emFunc_one (m : ℕ) (q : ℤ) : emFunc m q 1 = 1 := by
  by_cases hq : q = 1 <;> simp [emFunc, hq]
/-- Evaluation $E_m(1, x) = x$ at $q = 1$ for all $x \in \mathbb{Z}$. -/
@[simp, grind =] theorem emFunc_of_eq_one (m : ℕ) (x : ℤ) : emFunc m 1 x = x := by simp [emFunc]
/-- Negative-exponent branch $E_m(q, x) = -\mathrm{modZPow}(m, q, x) \cdot E_m(q, -x)$ when
$q \ne 1$ and $x < 0$. -/
theorem emFunc_neg_of_ne_one (m : ℕ) {q x : ℤ} (hq : q ≠ 1) (hx : x < 0) :
    emFunc m q x = -modZPow m q x * emFunc m q (-x) := by
  simp [emFunc, hq, hx.ne, hx, not_lt.mpr hx.le]
/-- Evaluation of `emFunc` on a natural number $k$: $E_m(q, k) = \sum_{i = 0}^{k - 1} q^i$ for all
$q \in \mathbb{Z}$. -/
theorem emFunc_natCast (m : ℕ) (q : ℤ) (k : ℕ) :
    emFunc m q k = ∑ i ∈ Finset.range k, q ^ i := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp [emFunc]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [emFunc]
    · simp [emFunc, hq, hk.ne', hk]
/-- Exact forward step identity $E_m(q, k + 1) = E_m(q, k) + q^k$ on natural numbers $k$. -/
theorem emFunc_natCast_add_one (m : ℕ) (q : ℤ) (k : ℕ) :
    emFunc m q ((k : ℤ) + 1) = emFunc m q k + q ^ k := by
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, emFunc_natCast, emFunc_natCast,
    Finset.sum_range_succ]
private lemma sum_range_pow_add_sub_one (q : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ i) + q ^ k - 1 = q * ∑ i ∈ Finset.range k, q ^ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linear_combination ih
private lemma modZPow_modEq_one_of_modEq_one {m : ℕ} {q : ℤ} (hq1 : q ≡ 1 [ZMOD m]) (z : ℤ) :
    modZPow m q z ≡ 1 [ZMOD m] := by
  have ht1 : modInv m q ≡ 1 [ZMOD m] := by
    by_cases h : 1 < m ∧ Int.gcd q m = 1
    · calc modInv m q = 1 * modInv m q := (one_mul _).symm
        _ ≡ q * modInv m q [ZMOD m] := hq1.symm.mul_right _
        _ ≡ 1 [ZMOD m] := mul_modInv_modEq_one h.1 h.2
    · rw [modInv, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  by_cases hz : 0 ≤ z
  · rw [modZPow, ite_eq_left_iff.mpr fun hc ↦ absurd hz hc]; simpa using hq1.pow z.toNat
  · rw [modZPow, ite_eq_right_iff.mpr fun hc ↦ absurd hc hz]; simpa using ht1.pow (-z).toNat
/-- Forward step congruence $E_m(q, x + 1) \equiv E_m(q, x) + \mathrm{modZPow}(m, q, x) \pmod{m}$
for $0 < m$ and $\gcd(q, m) = 1$. -/
theorem emFunc_add_one {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (x : ℤ) :
    emFunc m q (x + 1) ≡ emFunc m q x + modZPow m q x [ZMOD m] := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simp only [emFunc_of_eq_one]
    exact (modZPow_modEq_one_of_modEq_one Int.ModEq.rfl x).symm.add_left x
  · by_cases hx0 : 0 ≤ x
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx0; rw [emFunc_natCast_add_one, modZPow_natCast]
    · by_cases hx1 : x = -1
      · subst hx1; simp [emFunc, hq1]
      · let k := (-(x + 1)).toNat
        have he1 : emFunc m q (x + 1) = -modZPow m q (x + 1) * ∑ i ∈ Finset.range k, q ^ i := by
          simp [emFunc, hq1, show x + 1 ≠ 0 by omega, show ¬ 0 < x + 1 by omega, k]
        have he0 : emFunc m q x = -modZPow m q x * ∑ i ∈ Finset.range (k + 1), q ^ i := by
          simp [emFunc, hq1, show x ≠ 0 by omega, show ¬ 0 < x by omega,
            show (-x).toNat = k + 1 by omega]
        rw [he1, he0, Finset.sum_range_succ,
          show -modZPow m q x * ((∑ i ∈ Finset.range k, q ^ i) + q ^ k) + modZPow m q x =
            -modZPow m q x * ((∑ i ∈ Finset.range k, q ^ i) + q ^ k - 1) by ring,
          sum_range_pow_add_sub_one,
          show -modZPow m q x * (q * ∑ i ∈ Finset.range k, q ^ i) =
            -(modZPow m q x * q) * ∑ i ∈ Finset.range k, q ^ i by ring]
        exact (modZPow_add_one_modEq hm hq x).neg.mul_right _
private lemma modEq_add_right_iff {m : ℕ} (a b c : ℤ) :
    a + c ≡ b + c [ZMOD m] ↔ a ≡ b [ZMOD m] :=
  ⟨fun h ↦ by simpa using h.add_right (-c), fun h ↦ h.add_right c⟩
/-- Telescoping congruence $(q - 1) E_m(q, x) \equiv \mathrm{modZPow}(m, q, x) - 1 \pmod{m}$ for
$0 < m$ and $\gcd(q, m) = 1$. -/
theorem mul_emFunc_modEq {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (x : ℤ) :
    (q - 1) * emFunc m q x ≡ modZPow m q x - 1 [ZMOD m] := by
  induction x using int_induct with
  | h0 => simp
  | hstep z =>
    rw [← modEq_add_right_iff _ _ ((q - 1) * modZPow m q z),
      show modZPow m q z - 1 + (q - 1) * modZPow m q z = modZPow m q z * q - 1 by ring]
    have hl : (q - 1) * emFunc m q z + (q - 1) * modZPow m q z ≡
        (q - 1) * emFunc m q (z + 1) [ZMOD m] := by
      rw [← mul_add]; exact (emFunc_add_one hm hq z).symm.mul_left (q - 1)
    have hr := (modZPow_add_one_modEq hm hq z).sub_right 1
    exact ⟨fun h0 ↦ hl.symm.trans (h0.trans hr.symm), fun h0 ↦ hl.trans (h0.trans hr)⟩
/-- Shifted one-cocycle congruence $E_m(q, x + 1) \equiv 1 + q \cdot E_m(q, x) \pmod{m}$ for
$0 < m$ and $\gcd(q, m) = 1$. -/
theorem emFunc_add_one_modEq {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (x : ℤ) :
    emFunc m q (x + 1) ≡ 1 + q * emFunc m q x [ZMOD m] := calc
  emFunc m q (x + 1) ≡ emFunc m q x + modZPow m q x [ZMOD m] := emFunc_add_one hm hq x
  _ = modZPow m q x - 1 + (emFunc m q x + 1) := by ring
  _ ≡ (q - 1) * emFunc m q x + (emFunc m q x + 1) [ZMOD m] :=
    (mul_emFunc_modEq hm hq x).symm.add_right _
  _ = 1 + q * emFunc m q x := by ring
/-- Addition cocycle congruence $E_m(q, x + y) \equiv E_m(q, x) + \mathrm{modZPow}(m, q, x)
E_m(q, y) \pmod{m}$ for $0 < m$ and $\gcd(q, m) = 1$. -/
theorem emFunc_add_modEq {m : ℕ} {q : ℤ} (hm : 0 < m) (hq : Int.gcd q m = 1) (x y : ℤ) :
    emFunc m q (x + y) ≡ emFunc m q x + modZPow m q x * emFunc m q y [ZMOD m] := by
  induction y using int_induct with
  | h0 => simp
  | hstep z =>
    rw [← modEq_add_right_iff _ _ (modZPow m q (x + z)), ← add_assoc x z 1]
    have hl := emFunc_add_one hm hq (x + z)
    have hr : emFunc m q x + modZPow m q x * emFunc m q z + modZPow m q (x + z) ≡
        emFunc m q x + modZPow m q x * emFunc m q (z + 1) [ZMOD m] := calc
      emFunc m q x + modZPow m q x * emFunc m q z + modZPow m q (x + z)
        ≡ emFunc m q x + modZPow m q x * emFunc m q z +
            modZPow m q x * modZPow m q z [ZMOD m] := (modZPow_add_modEq hm hq x z).add_left _
      _ = emFunc m q x + modZPow m q x * (emFunc m q z + modZPow m q z) := by ring
      _ ≡ emFunc m q x + modZPow m q x * emFunc m q (z + 1) [ZMOD m] :=
        ((emFunc_add_one hm hq z).symm.mul_left _).add_left _
    exact ⟨fun h ↦ hl.trans (h.trans hr), fun h ↦ hl.symm.trans (h.trans hr.symm)⟩
/-- Multiplicative composition identity $E_m(q, a b) = E_m(q, a) \cdot E_m(q^a, b)$ on natural
exponents $a, b \in \mathbb{N}$. -/
theorem emFunc_natCast_mul (m : ℕ) (q : ℤ) (a b : ℕ) :
    emFunc m q ((a * b : ℕ) : ℤ) = emFunc m q a * emFunc m (q ^ a) b := by
  simp only [emFunc_natCast]; induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_mul, mul_comm]
private lemma sum_range_pow_modEq_of_modEq_one {m : ℕ} {q : ℤ} (hq1 : q ≡ 1 [ZMOD m]) (k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ i) ≡ k [ZMOD m] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; exact ih.add (by simpa using hq1.pow k)
/-- Congruence $E_m(q, x) \equiv x \pmod{m}$ whenever $q \equiv 1 \pmod{m}$. -/
theorem emFunc_modEq_self_of_modEq_one {m : ℕ} {q : ℤ} (hq1 : q ≡ 1 [ZMOD m]) (x : ℤ) :
    emFunc m q x ≡ x [ZMOD m] := by
  by_cases h : q = 1 ∨ x = 0
  · rw [emFunc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · by_cases hx : 0 < x
    · simp only [emFunc, h, hx, ↓reduceIte]
      simpa [Int.toNat_of_nonneg hx.le] using sum_range_pow_modEq_of_modEq_one hq1 x.toNat
    · simp only [emFunc, h, hx, ↓reduceIte]
      have h1 := (modZPow_modEq_one_of_modEq_one hq1 x).neg.mul
        (sum_range_pow_modEq_of_modEq_one hq1 (-x).toNat)
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -x)] using h1

namespace MetacyclicGroup

/-! ### Power-conjugate identities on integer exponents in `MetacyclicGroup` -/

private lemma conj_genA_genB_zpow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (y : ℤ) :
    ((genB : MetacyclicGroup m n r s) ^ y)⁻¹ * genA * genB ^ y = genA ^ modZPow m r y := by
  have hgcd : Int.gcd (r : ℤ) m = 1 := coprime_of_pow_modEq_one hn hrn
  induction y using int_induct with
  | h0 => simp
  | hstep z =>
    rw [← (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹).injective.eq_iff]
    have hlhs : (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹)
        (((genB : MetacyclicGroup m n r s) ^ z)⁻¹ * genA * genB ^ z) =
          (genB ^ (z + 1))⁻¹ * genA * genB ^ (z + 1) := by
      simp only [MulAut.conj_apply, inv_inv]; rw [zpow_add_one]; group
    have hrhs : (MulAut.conj (genB : MetacyclicGroup m n r s)⁻¹)
        ((genA : MetacyclicGroup m n r s) ^ modZPow m r z) = genA ^ modZPow m r (z + 1) := by
      rw [map_zpow]
      simp only [MulAut.conj_apply, inv_inv, conj_genA_genB, ← zpow_natCast, ← zpow_mul]
      have hmod := modZPow_add_one_modEq hm hgcd z; rw [mul_comm] at hmod
      exact genA_zpow_eq_of_modEq hmod.symm
    rw [hlhs, hrhs]
/-- Right conjugation $(a^x)^{b^y} = a^{x r^y}$ for all $x, y \in \mathbb{Z}$. -/
theorem conj_genA_zpow_genB_zpow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (x y : ℤ) :
    ((genB : MetacyclicGroup m n r s) ^ y)⁻¹ * genA ^ x * genB ^ y =
      genA ^ (x * modZPow m r y) := by
  have h1 := map_zpow (MulAut.conj ((genB : MetacyclicGroup m n r s) ^ y)⁻¹) genA x
  simp only [MulAut.conj_apply, inv_inv] at h1; rw [h1, conj_genA_genB_zpow hm hn hrn y, ← zpow_mul,
    mul_comm]
/-- Right conjugation $(b^y)^{a^x} = b^y a^{x(1 - r^y)}$ for all $x, y \in \mathbb{Z}$. -/
theorem conj_genB_zpow_genA_zpow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (x y : ℤ) :
    ((genA : MetacyclicGroup m n r s) ^ x)⁻¹ * genB ^ y * genA ^ x =
      genB ^ y * genA ^ (x * (1 - modZPow m r y)) := by
  have hmove : ((genA : MetacyclicGroup m n r s) ^ x)⁻¹ * genB ^ y =
      genB ^ y * genA ^ ((-x) * modZPow m r y) := by
    rw [← zpow_neg, ← conj_genA_zpow_genB_zpow hm hn hrn (-x) y]; group
  rw [hmove, mul_assoc, ← zpow_add]; exact congrArg (fun k : ℤ ↦ genB ^ y * genA ^ k) (by ring)
/-- Word multiplication $(b^y a^x)(b^w a^z) = b^{y + w} a^{z + x r^w}$ for all
$x, y, z, w \in \mathbb{Z}$. -/
theorem zpow_mul_zpow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (x y z w : ℤ) :
    ((genB : MetacyclicGroup m n r s) ^ y * genA ^ x) * (genB ^ w * genA ^ z) =
      genB ^ (y + w) * genA ^ (z + x * modZPow m r w) := by
  have hmove : (genA : MetacyclicGroup m n r s) ^ x * genB ^ w =
      genB ^ w * genA ^ (x * modZPow m r w) := by
    rw [← conj_genA_zpow_genB_zpow hm hn hrn x w]; group
  calc ((genB : MetacyclicGroup m n r s) ^ y * genA ^ x) * (genB ^ w * genA ^ z)
      = (genB ^ y * genB ^ w) * (genA ^ (x * modZPow m r w) * genA ^ z) := by
        rw [mul_assoc (genB ^ y), ← mul_assoc (genA ^ x), hmove]; group
    _ = genB ^ (y + w) * genA ^ (z + x * modZPow m r w) := by
      rw [← zpow_add, ← zpow_add, add_comm z]
/-- Word conjugation $(b^y a^x)^{(b^w a^z)} = b^y a^{x r^w + z(1 - r^y)}$ for all
$x, y, z, w \in \mathbb{Z}$. -/
theorem conj_word_word {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (x y z w : ℤ) :
    ((genB : MetacyclicGroup m n r s) ^ w * genA ^ z)⁻¹ * (genB ^ y * genA ^ x) *
        (genB ^ w * genA ^ z) =
      genB ^ y * genA ^ (x * modZPow m r w + z * (1 - modZPow m r y)) := by
  have hcommB : (genB : MetacyclicGroup m n r s) ^ (-w) * genB ^ y = genB ^ y * genB ^ (-w) := by
    rw [← zpow_add, ← zpow_add, add_comm]
  have hb : ((genB : MetacyclicGroup m n r s) ^ w)⁻¹ * (genB ^ y * genA ^ x) * genB ^ w =
      genB ^ y * genA ^ (x * modZPow m r w) := calc
    ((genB : MetacyclicGroup m n r s) ^ w)⁻¹ * (genB ^ y * genA ^ x) * genB ^ w
      = (genB ^ (-w) * genB ^ y) * genA ^ x * genB ^ w := by rw [← zpow_neg]; group
    _ = genB ^ y * ((genB ^ w)⁻¹ * genA ^ x * genB ^ w) := by rw [hcommB, zpow_neg]; group
    _ = genB ^ y * genA ^ (x * modZPow m r w) := by rw [conj_genA_zpow_genB_zpow hm hn hrn]
  have hcommA : (genA : MetacyclicGroup m n r s) ^ (x * modZPow m r w) * genA ^ z =
      genA ^ z * genA ^ (x * modZPow m r w) := by rw [← zpow_add, ← zpow_add, add_comm]
  calc ((genB : MetacyclicGroup m n r s) ^ w * genA ^ z)⁻¹ * (genB ^ y * genA ^ x) *
        (genB ^ w * genA ^ z)
      = (genA ^ z)⁻¹ * ((genB ^ w)⁻¹ * (genB ^ y * genA ^ x) * genB ^ w) * genA ^ z := by group
    _ = ((genA ^ z)⁻¹ * genB ^ y * genA ^ z) * genA ^ (x * modZPow m r w) := by
        rw [hb, mul_assoc (genA ^ z)⁻¹, mul_assoc (genB ^ y), hcommA]; group
    _ = genB ^ y * genA ^ (x * modZPow m r w + z * (1 - modZPow m r y)) := by
        rw [conj_genB_zpow_genA_zpow hm hn hrn, mul_assoc, ← zpow_add, add_comm]
/-- Integer power law $(b^y a^x)^z = b^{y z} a^{x E_m(r^y, z)}$ for all $x, y, z \in \mathbb{Z}$. -/
theorem word_zpow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (x y z : ℤ) :
    ((genB : MetacyclicGroup m n r s) ^ y * genA ^ x) ^ z =
      genB ^ (y * z) * genA ^ (x * emFunc m (modZPow m r y) z) := by
  have hgcd_r : Int.gcd (r : ℤ) m = 1 := coprime_of_pow_modEq_one hn hrn
  have hgcd_y : Int.gcd (modZPow m r y) m = 1 := gcd_modZPow_eq_one hm hgcd_r y
  induction z using int_induct with
  | h0 => simp
  | hstep w =>
    rw [← mul_left_inj (genB ^ y * genA ^ x), ← zpow_add_one, zpow_mul_zpow hm hn hrn,
      show y * w + y = y * (w + 1) by ring]
    have h := (emFunc_add_one_modEq hm hgcd_y w).mul_left x
    rw [show x * (1 + modZPow m r y * emFunc m (modZPow m r y) w) =
        x + x * emFunc m (modZPow m r y) w * modZPow m r y by ring] at h
    rw [genA_zpow_eq_of_modEq h.symm]

end MetacyclicGroup

/-! ### Arithmetic bound parameter $k$ and oddness -/

/-- Closed-form expression $o(b) = n \cdot (m / \gcd(m, s))$ for the order of $b$ in
$G = g(a, b; m, n, r, s)$. -/
def metacyclicOrderB (m n s : ℕ) : ℕ := n * (m / Nat.gcd m s)
/-- Explicit unfolding of `metacyclicOrderB`. -/
theorem metacyclicOrderB_def (m n s : ℕ) : metacyclicOrderB m n s = n * (m / Nat.gcd m s) := by rfl
/-- Under Hölder's consistency conditions, `orderOf genB = metacyclicOrderB m n s`. -/
theorem orderOf_genB_eq_metacyclicOrderB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    orderOf (MetacyclicGroup.genB : MetacyclicGroup m n r s) = metacyclicOrderB m n s :=
  MetacyclicGroup.orderOf_genB hm hn hrn hsr
/-- Four-term greatest-common-divisor parameter
$k = \gcd(m / (m, s),\, 2 [s, |r - 1|] / (m, s),\, n ([s, |r - 1|] / (m, s))^2,\, |E_m(r, o(b))|)$
for $G = g(a, b; m, n, r, s)$. -/
def metacyclicK (m n r s : ℕ) : ℕ :=
  let d := Nat.gcd m s; let l := Nat.lcm s ((r : ℤ) - 1).natAbs
  Nat.gcd (m / d) (Nat.gcd (2 * (l / d))
    (Nat.gcd (n * (l / d) ^ 2) (emFunc m r (metacyclicOrderB m n s)).natAbs))
/-- Explicit unfolding of `metacyclicK`. -/
theorem metacyclicK_def (m n r s : ℕ) : metacyclicK m n r s =
    let d := Nat.gcd m s; let l := Nat.lcm s ((r : ℤ) - 1).natAbs
    Nat.gcd (m / d) (Nat.gcd (2 * (l / d))
      (Nat.gcd (n * (l / d) ^ 2) (emFunc m r (metacyclicOrderB m n s)).natAbs)) := by rfl
private lemma gcd_dvd_lcm_sub_one (m r s : ℕ) :
    Nat.gcd m s ∣ Nat.lcm s ((r : ℤ) - 1).natAbs :=
  (Nat.gcd_dvd_right m s).trans (Nat.dvd_lcm_left s ((r : ℤ) - 1).natAbs)
private lemma sq_gcd_dvd_sq_lcm_sub_one (m r s : ℕ) :
    (Nat.gcd m s) ^ 2 ∣ (Nat.lcm s ((r : ℤ) - 1).natAbs) ^ 2 :=
  pow_dvd_pow_of_dvd (gcd_dvd_lcm_sub_one m r s) 2
private lemma sq_lcm_div_gcd_eq (m r s : ℕ) :
    (Nat.lcm s ((r : ℤ) - 1).natAbs / Nat.gcd m s) ^ 2 =
      (Nat.lcm s ((r : ℤ) - 1).natAbs) ^ 2 / (Nat.gcd m s) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Nat.gcd m s) with hd0 | hd
  · simp [(Nat.gcd_eq_zero_iff.mp hd0).2]
  · conv_rhs => rw [← Nat.div_mul_cancel (gcd_dvd_lcm_sub_one m r s), mul_pow]
    exact (Nat.mul_div_cancel _ (pow_pos hd 2)).symm
/-- Exact denominator divisibility guards and equivalence of `metacyclicK` with the unfactored
squared quotient $[s, |r - 1|]^2 / (m, s)^2$. -/
theorem metacyclicK_eq_gcd_sq_div (m n r s : ℕ) :
    let d := Nat.gcd m s; let l := Nat.lcm s ((r : ℤ) - 1).natAbs
    (d ∣ m ∧ d ∣ l ∧ d ^ 2 ∣ l ^ 2) ∧ metacyclicK m n r s =
      Nat.gcd (m / d) (Nat.gcd (2 * (l / d))
        (Nat.gcd (n * (l ^ 2 / d ^ 2)) (emFunc m r (metacyclicOrderB m n s)).natAbs)) :=
  ⟨⟨Nat.gcd_dvd_left m s, gcd_dvd_lcm_sub_one m r s, sq_gcd_dvd_sq_lcm_sub_one m r s⟩,
    by simp only [metacyclicK, sq_lcm_div_gcd_eq]⟩
/-- Divisibility `metacyclicK m n r s ∣ m / Nat.gcd m s`. -/
theorem metacyclicK_dvd_div_gcd (m n r s : ℕ) : metacyclicK m n r s ∣ m / Nat.gcd m s :=
  Nat.gcd_dvd_left _ _
/-- Divisibility `metacyclicK m n r s ∣ m`. -/
theorem metacyclicK_dvd_m (m n r s : ℕ) : metacyclicK m n r s ∣ m :=
  (metacyclicK_dvd_div_gcd m n r s).trans
    ⟨Nat.gcd m s, (Nat.div_mul_cancel (Nat.gcd_dvd_left m s)).symm⟩
/-- Divisibility `metacyclicK m n r s ∣ 2 * (Nat.lcm s ((r : ℤ) - 1).natAbs / Nat.gcd m s)`. -/
theorem metacyclicK_dvd_two_mul_lcm_div (m n r s : ℕ) :
    metacyclicK m n r s ∣ 2 * (Nat.lcm s ((r : ℤ) - 1).natAbs / Nat.gcd m s) :=
  (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
/-- Divisibility
`metacyclicK m n r s ∣ n * (Nat.lcm s ((r : ℤ) - 1).natAbs / Nat.gcd m s) ^ 2`. -/
theorem metacyclicK_dvd_mul_sq_lcm_div (m n r s : ℕ) :
    metacyclicK m n r s ∣ n * (Nat.lcm s ((r : ℤ) - 1).natAbs / Nat.gcd m s) ^ 2 :=
  (Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
/-- Divisibility of $n ([s, |r - 1|]^2 / \gcd(m, s)^2)$ by `metacyclicK m n r s`. -/
theorem metacyclicK_dvd_mul_lcm_sq_div (m n r s : ℕ) : metacyclicK m n r s ∣
    n * ((Nat.lcm s ((r : ℤ) - 1).natAbs) ^ 2 / (Nat.gcd m s) ^ 2) := by
  rw [← sq_lcm_div_gcd_eq]; exact metacyclicK_dvd_mul_sq_lcm_div m n r s
/-- Integer divisibility `(metacyclicK m n r s : ℤ) ∣ emFunc m r (metacyclicOrderB m n s)`. -/
theorem metacyclicK_dvd_emFunc_orderB (m n r s : ℕ) :
    (metacyclicK m n r s : ℤ) ∣ emFunc m r (metacyclicOrderB m n s) :=
  Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
/-- Whenever $0 < m$, the parameter $k = \mathrm{metacyclicK}(m, n, r, s)$ is strictly positive. -/
theorem metacyclicK_pos {m n r s : ℕ} (hm : 0 < m) : 0 < metacyclicK m n r s :=
  Nat.gcd_pos_of_pos_left _
    (Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m s)) (Nat.gcd_pos_of_pos_left s hm))
/-- When $m$ is odd, the parameter $k = \mathrm{metacyclicK}(m, n, r, s)$ is odd. -/
theorem odd_metacyclicK {m n r s : ℕ} (hm : Odd m) : Odd (metacyclicK m n r s) :=
  Odd.of_dvd_nat hm (metacyclicK_dvd_m m n r s)

end Papers.arxiv_2510_16178
