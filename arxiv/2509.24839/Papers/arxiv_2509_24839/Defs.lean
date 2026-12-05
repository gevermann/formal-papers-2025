module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Composition Closure for `arXiv:2509.24839v1`

Defines the cyclic left shift $S$ on $\mathbb{F}_2^n$, the family of shift-invariant nonlinear
maps $\gamma_{2k}$ and $\chi = \gamma_0 + \gamma_2$, the linear span $\Gamma_n$, the affine
coset $G_n = \gamma_0 + \mathrm{span}\{\gamma_2, \gamma_4, \dots\}$, the residue ring
$\mathcal{R}_n = \mathbb{F}_2[X]/(X^n + X^{n/2})$, and the multiplicative submonoid
$\mathcal{M}_n \subseteq \mathcal{R}_n$, and proves the fundamental composition closure identity
for $\gamma_m \circ f$ (`key_lem:first_closure_property`).

## Main declarations

- `Papers.«arxiv-2509.24839».shiftLeft`: cyclic left shift $S$ on `Fin n → ZMod 2`.
- `Papers.«arxiv-2509.24839».gamma`: the shift-invariant map $\gamma_m$ on `Fin n → ZMod 2`.
- `Papers.«arxiv-2509.24839».chi`: the cryptographic $\chi$ map $\gamma_0 + \gamma_2$.
- `Papers.«arxiv-2509.24839».evalGammas`: $\mathbb{F}_2$-linear evaluation sending
  $F(X) = \sum a_i X^i \in \mathbb{F}_2[X]$ to $\sum a_i \gamma_{2i}$.
- `Papers.«arxiv-2509.24839».GammaSubspace`: the $\mathbb{F}_2$-subspace $\Gamma_n$.
- `Papers.«arxiv-2509.24839».GSet`, `Papers.«arxiv-2509.24839».GMonoid`: the affine coset $G_n$
  and its commutative monoid structure under composition.
- `Papers.«arxiv-2509.24839».RQuot`, `Papers.«arxiv-2509.24839».MSubmonoid`: the quotient ring
  $\mathcal{R}_n = \mathbb{F}_2[X]/(X^n + X^{n/2})$ and its submonoid $\mathcal{M}_n$.
- `Papers.«arxiv-2509.24839».gamma_comp_sum`,
  `Papers.«arxiv-2509.24839».gamma_comp_mem_gammaSubspace`: left-composition closure
  $\gamma_{2r} \circ f = \sum_{i=0}^t a_i \gamma_{2i + 2r} \in \Gamma_n$ for $r \ge 1$ and
  $f \in G_n$ (`key_lem:first_closure_property`).

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`):
  - Section 1: `shiftLeft`, `gamma`, `chi`, `chi_eq_gamma_zero_add_gamma_two`.
  - Section 2: `GammaSubspace`, `GSet`, `RQuot`, `MSubmonoid`, and
    `\label{key_lem:first_closure_property}` (`gamma_comp_sum`, `gamma_comp_mem_gammaSubspace`).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open Polynomial

/-! ### Bit Arithmetic Helpers over `ZMod 2` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_mul_one_add_self (a : ZMod 2) : a * (1 + a) = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_pi_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

private lemma zmod2_pi_mul_self {n : ℕ} (x : Fin n → ZMod 2) : x * x = x := by
  ext i; exact zmod2_mul_self (x i)

private lemma zmod2_pi_mul_one_add_self {n : ℕ} (x : Fin n → ZMod 2) : x * (1 + x) = 0 := by
  ext i; exact zmod2_mul_one_add_self (x i)

/-! ### Cyclic Left Shift `shiftLeft` -/

section ShiftLeft

/-- Cyclic left shift $S : \mathbb{F}_2^n \to \mathbb{F}_2^n$, sending $x$ to
$(x_1, \dots, x_{n-1}, x_0)$. -/
def shiftLeft (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x i := x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `shiftLeft`. -/
lemma shiftLeft_def (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    shiftLeft n x i = x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Coordinate evaluation of `shiftLeft`. -/
@[simp, grind =] lemma shiftLeft_apply (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    shiftLeft n x i = x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Coordinate evaluation of the `k`-th iterate `(shiftLeft n)^[k]`. -/
@[simp, grind =] lemma shiftLeft_iterate_apply (n k : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    (shiftLeft n)^[k] x i = x ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftLeft_apply, ih]
    congr 1
    ext
    simp only [Nat.mod_add_mod, add_assoc, add_comm 1 k]

/-- Shifting the all-ones vector `1` gives `1`. -/
@[simp, grind =] lemma shiftLeft_one (n : ℕ) : shiftLeft n 1 = 1 := rfl

/-- Iterated shifting of the all-ones vector `1` gives `1`. -/
@[simp, grind =] lemma shiftLeft_iterate_one (n k : ℕ) : (shiftLeft n)^[k] 1 = 1 := by
  ext i; simp

/-- `shiftLeft` distributes over componentwise multiplication. -/
@[simp, grind =] lemma shiftLeft_mul (n : ℕ) (x y : Fin n → ZMod 2) :
    shiftLeft n (x * y) = shiftLeft n x * shiftLeft n y := rfl

/-- Iterated `shiftLeft` distributes over componentwise multiplication. -/
@[simp, grind =] lemma shiftLeft_iterate_mul (n k : ℕ) (x y : Fin n → ZMod 2) :
    (shiftLeft n)^[k] (x * y) = (shiftLeft n)^[k] x * (shiftLeft n)^[k] y := by
  ext i; simp

/-- Iterated `shiftLeft` distributes over addition. -/
@[grind =] lemma shiftLeft_iterate_add (n k : ℕ) (x y : Fin n → ZMod 2) :
    (shiftLeft n)^[k] (x + y) = (shiftLeft n)^[k] x + (shiftLeft n)^[k] y := by
  ext i; simp

/-- Iterated `shiftLeft` distributes over finite sums. -/
@[simp, grind =] lemma shiftLeft_iterate_sum {ι : Type*} (n k : ℕ) (s : Finset ι)
    (f : ι → Fin n → ZMod 2) :
    (shiftLeft n)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (shiftLeft n)^[k] (f i) := by
  ext i; simp

/-- Iterated `shiftLeft` commutes with scalar multiplication. -/
@[simp, grind =] lemma shiftLeft_iterate_smul (n k : ℕ) (c : ZMod 2) (x : Fin n → ZMod 2) :
    (shiftLeft n)^[k] (c • x) = c • (shiftLeft n)^[k] x := by
  ext i; simp

/-- Shifting `n` times recovers the identity on `Fin n → ZMod 2`. -/
lemma shiftLeft_iterate_self (n : ℕ) (x : Fin n → ZMod 2) :
    (shiftLeft n)^[n] x = x := by
  ext i
  rw [shiftLeft_iterate_apply]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt i.isLt]

/-- `(shiftLeft n)^[k]` depends only on `k % n`. -/
lemma shiftLeft_iterate_mod (n k : ℕ) (x : Fin n → ZMod 2) :
    (shiftLeft n)^[k] x = (shiftLeft n)^[k % n] x := by
  ext i
  simp only [shiftLeft_iterate_apply]
  congr 1
  ext
  simp [Nat.add_mod_mod]

end ShiftLeft

/-! ### The Functions `γ_{2k}` and `χ` -/

section GammaAndChi

/-- The shift-invariant map $\gamma_{2k} : \mathbb{F}_2^n \to \mathbb{F}_2^n$ (indexed by even
subscript $m = 2k$), defined by $S^{2k} \odot \prod_{j=0}^{k-1} (\mathbf{1} + S^{2j+1})$. -/
def gamma (n m : ℕ) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  (shiftLeft n)^[m] x * ∏ j ∈ Finset.range (m / 2), (1 + (shiftLeft n)^[2 * j + 1] x)

/-- Definitional unfolding of `gamma`. -/
lemma gamma_def (n m : ℕ) (x : Fin n → ZMod 2) :
    gamma n m x =
      (shiftLeft n)^[m] x * ∏ j ∈ Finset.range (m / 2), (1 + (shiftLeft n)^[2 * j + 1] x) :=
  rfl

/-- Coordinate evaluation of `gamma n (2 * k)`. -/
@[simp, grind =] lemma gamma_two_mul_apply (n k : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    gamma n (2 * k) x i =
      x ⟨(i.val + 2 * k) % n, Nat.mod_lt _ i.pos⟩ *
        ∏ j ∈ Finset.range k, (1 + x ⟨(i.val + (2 * j + 1)) % n, Nat.mod_lt _ i.pos⟩) := by
  rw [gamma_def, Nat.mul_div_right k (by decide : 0 < 2)]
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.add_apply, Pi.one_apply, shiftLeft_iterate_apply]

/-- `gamma n 0` is the identity map on `Fin n → ZMod 2`. -/
@[simp, grind =] lemma gamma_zero (n : ℕ) : gamma n 0 = id := by
  ext x i
  rw [show (0 : ℕ) = 2 * 0 from rfl, gamma_two_mul_apply]
  simp [Nat.mod_eq_of_lt i.isLt]

/-- Explicit product formula for `gamma n 2`. -/
lemma gamma_two (n : ℕ) (x : Fin n → ZMod 2) :
    gamma n 2 x = (shiftLeft n)^[2] x * (1 + shiftLeft n x) := by
  rw [gamma_def, show (2 : ℕ) / 2 = 1 from rfl, Finset.prod_range_one]
  rfl

/-- Shift-invariance of `gamma`: `shiftLeft n (gamma n m x) = gamma n m (shiftLeft n x)`. -/
lemma shiftLeft_gamma (n m : ℕ) (x : Fin n → ZMod 2) :
    shiftLeft n (gamma n m x) = gamma n m (shiftLeft n x) := by
  ext i
  simp only [gamma_def, Pi.mul_apply, Finset.prod_apply, Pi.add_apply, Pi.one_apply,
    shiftLeft_apply, shiftLeft_iterate_apply]
  congr 1
  · congr 1; ext; simp [Nat.add_right_comm]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2; ext; simp [Nat.add_right_comm]

/-- Iterated shift-invariance of `gamma`. -/
lemma shiftLeft_iterate_gamma (n r m : ℕ) (x : Fin n → ZMod 2) :
    (shiftLeft n)^[r] (gamma n m x) = gamma n m ((shiftLeft n)^[r] x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply' (shiftLeft n) r (gamma n m x), ih, shiftLeft_gamma,
      ← Function.iterate_succ_apply' (shiftLeft n) r x]

/-- Step recurrence $\gamma_{2k+2}(x) = \gamma_{2k}(S^2 x) \odot (\mathbf{1} + S x)$. -/
lemma gamma_two_mul_add_two (n k : ℕ) (x : Fin n → ZMod 2) :
    gamma n (2 * k + 2) x =
      gamma n (2 * k) ((shiftLeft n)^[2] x) * (1 + shiftLeft n x) := by
  rw [gamma_def, gamma_def, show (2 * k + 2) / 2 = k + 1 by omega,
    Nat.mul_div_right k (by decide : 0 < 2), Finset.prod_range_succ']
  have hhead : (shiftLeft n)^[2 * k + 2] x = (shiftLeft n)^[2 * k] ((shiftLeft n)^[2] x) := by
    rw [← Function.iterate_add_apply]
  have hprod :
      (∏ j ∈ Finset.range k, (1 + (shiftLeft n)^[2 * (j + 1) + 1] x)) =
        ∏ j ∈ Finset.range k, (1 + (shiftLeft n)^[2 * j + 1] ((shiftLeft n)^[2] x)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, ← Function.iterate_add_apply]
  rw [hhead, hprod, mul_assoc]
  rfl

/-- The cryptographic $\chi$ map on $\mathbb{F}_2^n$, defined coordinatewise by
$\chi(x)_i = x_i + x_{i+2}(1 + x_{i+1})$. -/
def chi (n : ℕ) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ x i + x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩ *
    (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩)

/-- Definitional unfolding of `chi`. -/
lemma chi_def (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    chi n x i = x i + x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩ *
      (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- Coordinate evaluation of `chi`. -/
@[simp, grind =] lemma chi_apply (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    chi n x i = x i + x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩ *
      (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- Identity $\chi = \gamma_0 + \gamma_2$ on $\mathbb{F}_2^n$. -/
theorem chi_eq_gamma_zero_add_gamma_two (n : ℕ) :
    chi n = gamma n 0 + gamma n 2 := by
  ext x i
  change chi n x i = gamma n 0 x i + gamma n 2 x i
  rw [chi_apply, gamma_zero, id_eq]
  congr 1
  conv_rhs => rw [show (2 : ℕ) = 2 * 1 from rfl, gamma_two_mul_apply, Finset.prod_range_one]

/-- Shift-invariance of `chi`: `shiftLeft n (chi n x) = chi n (shiftLeft n x)`. -/
lemma shiftLeft_chi (n : ℕ) (x : Fin n → ZMod 2) :
    shiftLeft n (chi n x) = chi n (shiftLeft n x) := by
  rw [chi_eq_gamma_zero_add_gamma_two]
  ext i
  simp only [Pi.add_apply, shiftLeft_apply, ← shiftLeft_gamma]

/-- Every `gamma n (2 * k)` maps the all-zeros vector `0` to `0`. -/
@[simp] lemma gamma_two_mul_map_zero (n k : ℕ) : gamma n (2 * k) 0 = 0 := by
  ext i
  rw [gamma_two_mul_apply]
  simp

/-- Every `gamma n (2 * k)` with `k ≥ 1` maps the all-ones vector `1` to `0`. -/
@[simp] lemma gamma_two_mul_map_one (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    gamma n (2 * k) 1 = 0 := by
  ext i
  rw [gamma_two_mul_apply]
  have hmem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  rw [← Finset.mul_prod_erase (Finset.range k) _ hmem]
  have hz : (1 : ZMod 2) + (1 : ZMod 2) = 0 := rfl
  simp [hz]

end GammaAndChi

/-! ### Left-Composition Closure (`key_lem:first_closure_property`) -/

section CompositionClosure

private lemma prod_eq_zero_of_mem_mul_eq_zero {ι : Type*} {M : Type*} [CommMonoidWithZero M]
    (s : Finset ι) (f : ι → M) {i₀ : ι} (hi₀ : i₀ ∈ s) (z : M) (hz : z * f i₀ = 0) :
    z * ∏ i ∈ s, f i = 0 := by
  classical
  rw [← Finset.mul_prod_erase s f hi₀, ← mul_assoc, hz, zero_mul]

private lemma gamma_shift_mul_gamma_shift_eq_zero {n s l : ℕ} (hl : 1 ≤ l)
    (x : Fin n → ZMod 2) :
    gamma n (2 * s) ((shiftLeft n)^[2] x) * gamma n (2 * l) (shiftLeft n x) = 0 := by
  rw [gamma_def, gamma_def, Nat.mul_div_right s (by decide), Nat.mul_div_right l (by decide)]
  by_cases hsl : s < l
  · have hmem : s ∈ Finset.range l := Finset.mem_range.mpr hsl
    have hlead : (shiftLeft n)^[2 * s] ((shiftLeft n)^[2] x) = (shiftLeft n)^[2 * s + 2] x := by
      rw [← Function.iterate_add_apply]
    have hkill : (shiftLeft n)^[2 * s + 2] x *
        (1 + (shiftLeft n)^[2 * s + 1] (shiftLeft n x)) = 0 := by
      rw [← Function.iterate_succ_apply, show 2 * s + 1 + 1 = 2 * s + 2 by omega]
      exact zmod2_pi_mul_one_add_self _
    calc ((shiftLeft n)^[2 * s] ((shiftLeft n)^[2] x) *
            ∏ j ∈ Finset.range s, (1 + (shiftLeft n)^[2 * j + 1] ((shiftLeft n)^[2] x))) *
          ((shiftLeft n)^[2 * l] (shiftLeft n x) *
            ∏ j ∈ Finset.range l, (1 + (shiftLeft n)^[2 * j + 1] (shiftLeft n x)))
        = ((shiftLeft n)^[2 * s + 2] x *
            ∏ j ∈ Finset.range l, (1 + (shiftLeft n)^[2 * j + 1] (shiftLeft n x))) *
          ((∏ j ∈ Finset.range s, (1 + (shiftLeft n)^[2 * j + 1] ((shiftLeft n)^[2] x))) *
            (shiftLeft n)^[2 * l] (shiftLeft n x)) := by rw [hlead]; ring
      _ = 0 := by
          rw [prod_eq_zero_of_mem_mul_eq_zero (Finset.range l) _ hmem _ hkill, zero_mul]
  · have hls : l ≤ s := Nat.le_of_not_gt hsl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hmem : m ∈ Finset.range s := Finset.mem_range.mpr (by omega)
    have hlead : (shiftLeft n)^[2 * (m + 1)] (shiftLeft n x) =
        (shiftLeft n)^[2 * m + 3] x := by
      rw [← Function.iterate_succ_apply]
      congr 1
    have hkill : (shiftLeft n)^[2 * m + 3] x *
        (1 + (shiftLeft n)^[2 * m + 1] ((shiftLeft n)^[2] x)) = 0 := by
      rw [← Function.iterate_add_apply, show 2 * m + 1 + 2 = 2 * m + 3 by omega]
      exact zmod2_pi_mul_one_add_self _
    calc ((shiftLeft n)^[2 * s] ((shiftLeft n)^[2] x) *
            ∏ j ∈ Finset.range s, (1 + (shiftLeft n)^[2 * j + 1] ((shiftLeft n)^[2] x))) *
          ((shiftLeft n)^[2 * (m + 1)] (shiftLeft n x) *
            ∏ j ∈ Finset.range (m + 1), (1 + (shiftLeft n)^[2 * j + 1] (shiftLeft n x)))
        = ((shiftLeft n)^[2 * m + 3] x *
            ∏ j ∈ Finset.range s, (1 + (shiftLeft n)^[2 * j + 1] ((shiftLeft n)^[2] x))) *
          ((shiftLeft n)^[2 * s] ((shiftLeft n)^[2] x) *
            ∏ j ∈ Finset.range (m + 1), (1 + (shiftLeft n)^[2 * j + 1] (shiftLeft n x))) := by
          rw [hlead]; ring
      _ = 0 := by
          rw [prod_eq_zero_of_mem_mul_eq_zero (Finset.range s) _ hmem _ hkill, zero_mul]

private lemma shiftLeft_sq_mul_gamma_shift_eq_zero {n l : ℕ} (hl : 1 ≤ l) (x : Fin n → ZMod 2) :
    (shiftLeft n)^[2] x * gamma n (2 * l) (shiftLeft n x) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [gamma_def, Nat.mul_div_right (m + 1) (by decide)]
  have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hkill : (shiftLeft n)^[2] x *
      (1 + (shiftLeft n)^[2 * 0 + 1] (shiftLeft n x)) = 0 := by
    rw [mul_zero, zero_add, ← Function.iterate_succ_apply]
    exact zmod2_pi_mul_one_add_self _
  calc (shiftLeft n)^[2] x * ((shiftLeft n)^[2 * (m + 1)] (shiftLeft n x) *
          ∏ j ∈ Finset.range (m + 1), (1 + (shiftLeft n)^[2 * j + 1] (shiftLeft n x)))
      = ((shiftLeft n)^[2] x *
          ∏ j ∈ Finset.range (m + 1), (1 + (shiftLeft n)^[2 * j + 1] (shiftLeft n x))) *
        (shiftLeft n)^[2 * (m + 1)] (shiftLeft n x) := by ring
    _ = 0 := by
        rw [prod_eq_zero_of_mem_mul_eq_zero (Finset.range (m + 1)) _ hmem _ hkill, zero_mul]

private lemma gamma_two_comp_sum (n t : ℕ) (a : ℕ → ZMod 2) (x : Fin n → ZMod 2) :
    gamma n 2 (gamma n 0 x + ∑ i ∈ Finset.Icc 1 t, a i • gamma n (2 * i) x) =
      gamma n 2 x + ∑ i ∈ Finset.Icc 1 t, a i • gamma n (2 * i + 2) x := by
  set S₁ : Finset ℕ := Finset.Icc 1 t
  set tail : Fin n → ZMod 2 := ∑ i ∈ S₁, a i • gamma n (2 * i) x
  have hs2 : (shiftLeft n)^[2] (gamma n 0 x + tail) =
      (shiftLeft n)^[2] x + ∑ i ∈ S₁, a i • gamma n (2 * i) ((shiftLeft n)^[2] x) := by
    simp only [tail, gamma_zero, id_eq, shiftLeft_iterate_add, shiftLeft_iterate_sum,
      shiftLeft_iterate_smul, shiftLeft_iterate_gamma]
  have hs1 : 1 + shiftLeft n (gamma n 0 x + tail) =
      (1 + shiftLeft n x) + ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) := by
    simp only [tail, gamma_zero, id_eq, map_add, map_sum, map_smul, shiftLeft_gamma]
    ring
  rw [gamma_two, hs2, hs1]
  have hcross1 : (shiftLeft n)^[2] x * ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    calc (shiftLeft n)^[2] x * (a l • gamma n (2 * l) (shiftLeft n x))
        = a l • ((shiftLeft n)^[2] x * gamma n (2 * l) (shiftLeft n x)) := by
          ext z; simp [mul_comm, mul_left_comm]
      _ = 0 := by rw [shiftLeft_sq_mul_gamma_shift_eq_zero hl1 x, smul_zero]
  have hcross2 : (∑ i ∈ S₁, a i • gamma n (2 * i) ((shiftLeft n)^[2] x)) *
      ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    calc (a i • gamma n (2 * i) ((shiftLeft n)^[2] x)) *
          (a l • gamma n (2 * l) (shiftLeft n x))
        = (a i * a l) •
          (gamma n (2 * i) ((shiftLeft n)^[2] x) * gamma n (2 * l) (shiftLeft n x)) := by
          ext z; simp; ring
      _ = 0 := by rw [gamma_shift_mul_gamma_shift_eq_zero hl1 x, smul_zero]
  have hmain : (∑ i ∈ S₁, a i • gamma n (2 * i) ((shiftLeft n)^[2] x)) * (1 + shiftLeft n x) =
      ∑ i ∈ S₁, a i • gamma n (2 * i + 2) x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gamma_two_mul_add_two]
    ext z; simp; ring
  calc ((shiftLeft n)^[2] x + ∑ i ∈ S₁, a i • gamma n (2 * i) ((shiftLeft n)^[2] x)) *
        ((1 + shiftLeft n x) + ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x))
      = (shiftLeft n)^[2] x * (1 + shiftLeft n x) +
          (shiftLeft n)^[2] x * ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) +
          ((∑ i ∈ S₁, a i • gamma n (2 * i) ((shiftLeft n)^[2] x)) * (1 + shiftLeft n x) +
           (∑ i ∈ S₁, a i • gamma n (2 * i) ((shiftLeft n)^[2] x)) *
             ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x)) := by ring
    _ = gamma n 2 x + ∑ i ∈ S₁, a i • gamma n (2 * i + 2) x := by
        rw [← gamma_two, hcross1, hmain, hcross2, add_zero, add_zero]

/-- **Left-composition closure** (`key_lem:first_closure_property`): for any $n \ge 0$, any even
$m = 2r \ge 2$ ($r \ge 1$), and any $f = \gamma_0 + \sum_{i=1}^t a_i \gamma_{2i}$, we have
$\gamma_{2r} \circ f = \gamma_{2r} + \sum_{i=1}^t a_i \gamma_{2i + 2r}$. -/
theorem gamma_comp_sum (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) (a : ℕ → ZMod 2)
    (x : Fin n → ZMod 2) :
    gamma n (2 * r) (gamma n 0 x + ∑ i ∈ Finset.Icc 1 t, a i • gamma n (2 * i) x) =
      gamma n (2 * r) x + ∑ i ∈ Finset.Icc 1 t, a i • gamma n (2 * i + 2 * r) x := by
  induction r, hr using Nat.le_induction generalizing x with
  | base =>
    simpa using gamma_two_comp_sum n t a x
  | succ r _ ih =>
    set S₁ : Finset ℕ := Finset.Icc 1 t
    set f : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
      fun y ↦ gamma n 0 y + ∑ i ∈ S₁, a i • gamma n (2 * i) y
    have hf_shift : ∀ (k : ℕ) (y : Fin n → ZMod 2),
        (shiftLeft n)^[k] (f y) = f ((shiftLeft n)^[k] y) := by
      intro k y
      dsimp only [f]
      simp only [gamma_zero, id_eq, shiftLeft_iterate_add, shiftLeft_iterate_sum,
        shiftLeft_iterate_smul, shiftLeft_iterate_gamma]
    have hstep : gamma n (2 * (r + 1)) (f x) =
        gamma n (2 * r) (f ((shiftLeft n)^[2] x)) * (1 + shiftLeft n (f x)) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, gamma_two_mul_add_two, hf_shift 2 x]
    rw [hstep, ih ((shiftLeft n)^[2] x)]
    have hs1 : 1 + shiftLeft n (f x) =
        (1 + shiftLeft n x) + ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) := by
      dsimp only [f]
      simp only [gamma_zero, id_eq, map_add, map_sum, map_smul, shiftLeft_gamma]
      ring
    rw [hs1]
    have hcross1 : gamma n (2 * r) ((shiftLeft n)^[2] x) *
        ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      calc gamma n (2 * r) ((shiftLeft n)^[2] x) * (a l • gamma n (2 * l) (shiftLeft n x))
          = a l • (gamma n (2 * r) ((shiftLeft n)^[2] x) * gamma n (2 * l) (shiftLeft n x)) := by
            ext z; simp; ring
        _ = 0 := by rw [gamma_shift_mul_gamma_shift_eq_zero hl1 x, smul_zero]
    have hcross2 : (∑ i ∈ S₁, a i • gamma n (2 * i + 2 * r) ((shiftLeft n)^[2] x)) *
        ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [show 2 * i + 2 * r = 2 * (i + r) by omega]
      calc (a i • gamma n (2 * (i + r)) ((shiftLeft n)^[2] x)) *
            (a l • gamma n (2 * l) (shiftLeft n x))
          = (a i * a l) •
            (gamma n (2 * (i + r)) ((shiftLeft n)^[2] x) * gamma n (2 * l) (shiftLeft n x)) := by
            ext z; simp; ring
        _ = 0 := by rw [gamma_shift_mul_gamma_shift_eq_zero hl1 x, smul_zero]
    have hterm1 : gamma n (2 * r) ((shiftLeft n)^[2] x) * (1 + shiftLeft n x) =
        gamma n (2 * (r + 1)) x := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, gamma_two_mul_add_two]
    have hterm2 : (∑ i ∈ S₁, a i • gamma n (2 * i + 2 * r) ((shiftLeft n)^[2] x)) *
        (1 + shiftLeft n x) =
        ∑ i ∈ S₁, a i • gamma n (2 * i + 2 * (r + 1)) x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * i + 2 * r = 2 * (i + r) by omega,
        show 2 * i + 2 * (r + 1) = 2 * (i + r) + 2 by omega, gamma_two_mul_add_two]
      ext z; simp; ring
    calc (gamma n (2 * r) ((shiftLeft n)^[2] x) +
            ∑ i ∈ S₁, a i • gamma n (2 * i + 2 * r) ((shiftLeft n)^[2] x)) *
          ((1 + shiftLeft n x) + ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x))
        = gamma n (2 * r) ((shiftLeft n)^[2] x) * (1 + shiftLeft n x) +
            gamma n (2 * r) ((shiftLeft n)^[2] x) *
              ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x) +
            ((∑ i ∈ S₁, a i • gamma n (2 * i + 2 * r) ((shiftLeft n)^[2] x)) *
              (1 + shiftLeft n x) +
             (∑ i ∈ S₁, a i • gamma n (2 * i + 2 * r) ((shiftLeft n)^[2] x)) *
               ∑ l ∈ S₁, a l • gamma n (2 * l) (shiftLeft n x)) := by ring
      _ = gamma n (2 * (r + 1)) x + ∑ i ∈ S₁, a i • gamma n (2 * i + 2 * (r + 1)) x := by
          rw [hterm1, hcross1, hterm2, hcross2, add_zero, add_zero]

/-- Range-indexed form of `gamma_comp_sum` with `a 0 = 1`:
$\gamma_{2r} \circ \left(\sum_{i=0}^t a_i \gamma_{2i}\right) =
\sum_{i=0}^t a_i \gamma_{2i + 2r}$ for $r \ge 1$. -/
theorem gamma_comp_sum_range (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (t : ℕ) (a : ℕ → ZMod 2)
    (ha0 : a 0 = 1) (x : Fin n → ZMod 2) :
    gamma n (2 * r) (∑ i ∈ Finset.range (t + 1), a i • gamma n (2 * i) x) =
      ∑ i ∈ Finset.range (t + 1), a i • gamma n (2 * i + 2 * r) x := by
  have hsplit : ∀ f : ℕ → Fin n → ZMod 2,
      (∑ i ∈ Finset.range (t + 1), a i • f i) =
        f 0 + ∑ i ∈ Finset.Icc 1 t, a i • f i := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < t + 1),
      ha0, one_smul]
    rfl
  rw [hsplit (fun i ↦ gamma n (2 * i) x), hsplit (fun i ↦ gamma n (2 * i + 2 * r) x)]
  simpa using gamma_comp_sum n hr t a x

end CompositionClosure

/-! ### Spaces `Γ_n`, `G_n`, `R_n`, and `M_n` -/

section SpacesAndQuotient

/-- Evaluation of a binary polynomial $F = \sum a_i X^i \in \mathbb{F}_2[X]$ as the
shift-invariant function $\sum a_i \gamma_{2i}$ on $\mathbb{F}_2^n$. -/
noncomputable def evalGammas (n : ℕ) :
    (ZMod 2)[X] →ₗ[ZMod 2] ((Fin n → ZMod 2) → (Fin n → ZMod 2)) where
  toFun F := ∑ i ∈ F.support, F.coeff i • gamma n (2 * i)
  map_add' F G := by
    classical
    have hFG : ∑ i ∈ (F + G).support, (F + G).coeff i • gamma n (2 * i) =
        ∑ i ∈ F.support ∪ G.support, (F + G).coeff i • gamma n (2 * i) :=
      Finset.sum_subset (support_add : (F + G).support ⊆ F.support ∪ G.support)
        fun i _ hi ↦ by rw [notMem_support_iff.mp hi, zero_smul]
    have hF : ∑ i ∈ F.support, F.coeff i • gamma n (2 * i) =
        ∑ i ∈ F.support ∪ G.support, F.coeff i • gamma n (2 * i) :=
      Finset.sum_subset Finset.subset_union_left
        fun i _ hi ↦ by rw [notMem_support_iff.mp hi, zero_smul]
    have hG : ∑ i ∈ G.support, G.coeff i • gamma n (2 * i) =
        ∑ i ∈ F.support ∪ G.support, G.coeff i • gamma n (2 * i) :=
      Finset.sum_subset Finset.subset_union_right
        fun i _ hi ↦ by rw [notMem_support_iff.mp hi, zero_smul]
    rw [hFG, hF, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_add, add_smul]
  map_smul' c F := by
    have hc : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with rfl | rfl <;> simp

/-- Definitional unfolding of `evalGammas`. -/
lemma evalGammas_def (n : ℕ) (F : (ZMod 2)[X]) :
    evalGammas n F = ∑ i ∈ F.support, F.coeff i • gamma n (2 * i) := rfl

/-- Evaluating `evalGammas n` at `1` gives `gamma n 0 = id`. -/
@[simp, grind =] lemma evalGammas_one (n : ℕ) : evalGammas n 1 = gamma n 0 := by
  rw [evalGammas_def, Finset.sum_eq_single 0
    (fun b _ hb ↦ by simp [coeff_one, hb])
    (fun h0 ↦ absurd (by simp : ((1 : (ZMod 2)[X]).coeff 0) = 1)
      (by rw [notMem_support_iff.mp h0]; decide)),
    show (1 : (ZMod 2)[X]).coeff 0 = 1 by simp, one_smul, mul_zero]

/-- Evaluating `evalGammas n` at `X ^ k` gives `gamma n (2 * k)`. -/
@[simp, grind =] lemma evalGammas_X_pow (n k : ℕ) :
    evalGammas n (X ^ k) = gamma n (2 * k) := by
  rw [evalGammas_def, support_X_pow, Finset.sum_singleton, coeff_X_pow_self, one_smul]

/-- Evaluating `evalGammas n` at `X` gives `gamma n 2`. -/
@[simp, grind =] lemma evalGammas_X (n : ℕ) : evalGammas n X = gamma n 2 := by
  simpa using evalGammas_X_pow n 1

/-- Sum expansion of `evalGammas n F` over any `Finset.range N` containing `F.support`. -/
lemma evalGammas_eq_sum_range (n : ℕ) {F : (ZMod 2)[X]} {N : ℕ}
    (hN : ∀ i ∈ F.support, i < N) :
    evalGammas n F = ∑ i ∈ Finset.range N, F.coeff i • gamma n (2 * i) := by
  rw [evalGammas_def]
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (hN i hi)) fun i _ hi ↦ ?_
  simp [notMem_support_iff.mp hi]

/-- The $\mathbb{F}_2$-vector space $\Gamma_n = \mathrm{span}\{\gamma_{2k} : k \ge 0\}$ of
functions $\mathbb{F}_2^n \to \mathbb{F}_2^n$. -/
def GammaSubspace (n : ℕ) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) → (Fin n → ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range fun k : ℕ ↦ gamma n (2 * k))

/-- Definitional unfolding of `GammaSubspace`. -/
lemma gammaSubspace_def (n : ℕ) :
    GammaSubspace n = Submodule.span (ZMod 2) (Set.range fun k : ℕ ↦ gamma n (2 * k)) := rfl

/-- Every `gamma n (2 * k)` belongs to `GammaSubspace n`. -/
@[simp] lemma gamma_two_mul_mem_gammaSubspace (n k : ℕ) :
    gamma n (2 * k) ∈ GammaSubspace n :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Every `evalGammas n F` belongs to `GammaSubspace n`. -/
@[simp] lemma evalGammas_mem_gammaSubspace (n : ℕ) (F : (ZMod 2)[X]) :
    evalGammas n F ∈ GammaSubspace n := by
  rw [evalGammas_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (gamma_two_mul_mem_gammaSubspace n i)

/-- Every `evalGammas n F` maps `0` to `0`. -/
@[simp] lemma evalGammas_map_zero (n : ℕ) (F : (ZMod 2)[X]) : evalGammas n F 0 = 0 := by
  rw [evalGammas_def, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

/-- Evaluating `evalGammas n F` at the all-ones vector `1` yields `F.eval 0 • 1`. -/
@[simp] lemma evalGammas_map_one (n : ℕ) (F : (ZMod 2)[X]) :
    evalGammas n F 1 = F.eval 0 • (1 : Fin n → ZMod 2) := by
  rw [evalGammas_def, Finset.sum_apply]
  by_cases h0 : (0 : ℕ) ∈ F.support
  · rw [← Finset.add_sum_erase F.support _ h0]
    have hrest : (∑ i ∈ F.support.erase 0, (F.coeff i • gamma n (2 * i)) 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rw [Pi.smul_apply, gamma_two_mul_map_one n (by omega), smul_zero]
    rw [hrest, add_zero, Pi.smul_apply, mul_zero, gamma_zero, id_eq, coeff_zero_eq_eval_zero]
  · have hsum0 : (∑ i ∈ F.support, (F.coeff i • gamma n (2 * i)) 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
      rw [Pi.smul_apply, gamma_two_mul_map_one n (by omega), smul_zero]
    have hFe0 : F.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact notMem_support_iff.mp h0
    rw [hsum0, hFe0, zero_smul]

/-- Membership in `GammaSubspace n` is equivalent to lying in the image of `evalGammas n`. -/
theorem mem_gammaSubspace_iff_exists_poly (n : ℕ)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    f ∈ GammaSubspace n ↔ ∃ F : (ZMod 2)[X], evalGammas n F = f := by
  constructor
  · intro hf
    rw [gammaSubspace_def] at hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      exact ⟨X ^ k, evalGammas_X_pow n k⟩
    | zero => exact ⟨0, map_zero (evalGammas n)⟩
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨Fu, rfl⟩
      rcases ihv with ⟨Fv, rfl⟩
      exact ⟨Fu + Fv, map_add (evalGammas n) Fu Fv⟩
    | smul c u _ ihu =>
      rcases ihu with ⟨Fu, rfl⟩
      exact ⟨c • Fu, map_smul (evalGammas n) c Fu⟩
  · rintro ⟨F, rfl⟩
    exact evalGammas_mem_gammaSubspace n F

/-- The affine coset $G_n = \gamma_0 + \mathrm{span}\{\gamma_{2k} : k \ge 1\}$. -/
def GSet (n : ℕ) : Set ((Fin n → ZMod 2) → (Fin n → ZMod 2)) :=
  { f | ∃ h ∈ Submodule.span (ZMod 2) (Set.range fun k : ℕ ↦ gamma n (2 * (k + 1))),
      f = gamma n 0 + h }

/-- Definitional unfolding of `GSet`. -/
lemma gSet_def (n : ℕ) :
    GSet n = { f | ∃ h ∈ Submodule.span (ZMod 2) (Set.range fun k : ℕ ↦ gamma n (2 * (k + 1))),
      f = gamma n 0 + h } := rfl

/-- Membership characterization of `GSet n` as the image of polynomials with `F.eval 0 = 1`
under `evalGammas n`. -/
theorem mem_gSet_iff_exists_poly (n : ℕ)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    f ∈ GSet n ↔ ∃ F : (ZMod 2)[X], F.eval 0 = 1 ∧ evalGammas n F = f := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    induction hh using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      refine ⟨1 + X ^ (k + 1), by simp, ?_⟩
      simp [map_add]
    | zero =>
      refine ⟨1, by simp, ?_⟩
      simp
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨Fu, hFu0, hFu⟩
      rcases ihv with ⟨Fv, hFv0, hFv⟩
      refine ⟨1 + (Fu - 1) + (Fv - 1), by simp [hFu0, hFv0], ?_⟩
      have h1 : evalGammas n (1 + (Fu - 1) + (Fv - 1)) =
          gamma n 0 + (evalGammas n Fu - gamma n 0) + (evalGammas n Fv - gamma n 0) := by
        simp [map_add, map_sub]
      rw [h1, hFu, hFv]
      ext x i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    | smul c u _ ihu =>
      rcases ihu with ⟨Fu, hFu0, hFu⟩
      have hc : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc with rfl | rfl
      · refine ⟨1, by simp, ?_⟩
        simp
      · refine ⟨Fu, hFu0, ?_⟩
        simp [hFu]
  · rintro ⟨F, hF0, rfl⟩
    have hcoeff0 : F.coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using hF0
    have hdecomp : F = 1 + ∑ i ∈ F.support.erase 0, C (F.coeff i) * X ^ i := by
      have h0mem : (0 : ℕ) ∈ F.support := mem_support_iff.mpr (by simp [hcoeff0])
      calc F = ∑ i ∈ F.support, C (F.coeff i) * X ^ i := as_sum_support_C_mul_X_pow F
        _ = C (F.coeff 0) * X ^ 0 + ∑ i ∈ F.support.erase 0, C (F.coeff i) * X ^ i :=
            (Finset.add_sum_erase F.support (fun i ↦ C (F.coeff i) * X ^ i) h0mem).symm
        _ = 1 + ∑ i ∈ F.support.erase 0, C (F.coeff i) * X ^ i := by simp [hcoeff0]
    refine ⟨∑ i ∈ F.support.erase 0, F.coeff i • gamma n (2 * i),
      Submodule.sum_mem _ fun i hi ↦ ?_, ?_⟩
    · have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · conv_lhs => rw [hdecomp, map_add, evalGammas_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, evalGammas_X_pow]

/-- Every injective (in particular bijective) function in $\Gamma_n$ belongs to $G_n$ for
$n \ge 1$, because $\gamma_{2k}(0) = 0$ for all $k \ge 0$ and $\gamma_{2k}(\mathbf{1}) = 0$ for
all $k \ge 1$. -/
theorem mem_gSet_of_mem_gammaSubspace_of_injective {n : ℕ} (hn0 : 0 < n)
    {f : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hf : f ∈ GammaSubspace n)
    (hinj : Function.Injective f) :
    f ∈ GSet n := by
  rcases (mem_gammaSubspace_iff_exists_poly n f).mp hf with ⟨F, rfl⟩
  refine (mem_gSet_iff_exists_poly n _).mpr ⟨F, ?_, rfl⟩
  have h10 : (1 : Fin n → ZMod 2) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn0⟩
    exact one_ne_zero h0
  have hne : F.eval 0 • (1 : Fin n → ZMod 2) ≠ 0 := by
    rw [← evalGammas_map_one n F, ← evalGammas_map_zero n F]
    exact fun heq ↦ h10 (hinj heq)
  have hFe0_ne : F.eval 0 ≠ 0 := fun h ↦ hne (by rw [h, zero_smul])
  generalize h : F.eval 0 = b
  fin_cases b
  · exact absurd h hFe0_ne
  · rfl

/-- Left-composition closure on `GSet n`: for every `r ≥ 1` and `f ∈ GSet n`,
`gamma n (2 * r) ∘ f ∈ Submodule.span (ZMod 2) (Set.range fun k ↦ gamma n (2 * (k + 1)))`. -/
theorem gamma_comp_mem_span_succ (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {f : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hf : f ∈ GSet n) :
    gamma n (2 * r) ∘ f ∈
      Submodule.span (ZMod 2) (Set.range fun k : ℕ ↦ gamma n (2 * (k + 1))) := by
  rcases (mem_gSet_iff_exists_poly n f).mp hf with ⟨F, hF0, rfl⟩
  have hcoeff0 : F.coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using hF0
  have hN : ∀ i ∈ F.support, i < F.support.sup id + 1 := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have heq : evalGammas n F =
      ∑ i ∈ Finset.range (F.support.sup id + 1), F.coeff i • gamma n (2 * i) :=
    evalGammas_eq_sum_range n hN
  have hcomp : gamma n (2 * r) ∘ evalGammas n F =
      ∑ i ∈ Finset.range (F.support.sup id + 1), F.coeff i • gamma n (2 * i + 2 * r) := by
    ext x z
    rw [Function.comp_apply, heq, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply]
    rw [gamma_comp_sum_range n hr (F.support.sup id) F.coeff hcoeff0 x, Finset.sum_apply]
  rw [hcomp]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨k, hk⟩ : ∃ k, 2 * i + 2 * r = 2 * (k + 1) := ⟨i + r - 1, by omega⟩
  exact Submodule.subset_span ⟨k, congrArg (gamma n) hk.symm⟩

/-- Left-composition closure into $\Gamma_n$ (`key_lem:first_closure_property`): for `1 ≤ r` and
`f ∈ GSet n`, `gamma n (2 * r) ∘ f ∈ GammaSubspace n`. -/
theorem gamma_comp_mem_gammaSubspace (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {f : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hf : f ∈ GSet n) :
    gamma n (2 * r) ∘ f ∈ GammaSubspace n := by
  refine Submodule.span_mono ?_ (gamma_comp_mem_span_succ n hr hf)
  rintro _ ⟨k, rfl⟩
  exact ⟨k + 1, rfl⟩

/-- Multiplicative closure of `evalGammas` on polynomials with constant term `1`:
for `F, G ∈ F_2[X]` with `F(0) = 1` and `G(0) = 1`, `(evalGammas n F) ∘ (evalGammas n G) =
evalGammas n (F * G)`. -/
theorem evalGammas_comp_eq_mul (n : ℕ) {F G : (ZMod 2)[X]}
    (hF0 : F.eval 0 = 1) (hG0 : G.eval 0 = 1) :
    evalGammas n F ∘ evalGammas n G = evalGammas n (F * G) := by
  have hFc0 : F.coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using hF0
  have hGc0 : G.coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using hG0
  let tF := F.support.sup id
  let tG := G.support.sup id
  have hF_eq : evalGammas n F =
      ∑ i ∈ Finset.range (tF + 1), F.coeff i • gamma n (2 * i) :=
    evalGammas_eq_sum_range n fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hG_eq : evalGammas n G =
      ∑ j ∈ Finset.range (tG + 1), G.coeff j • gamma n (2 * j) :=
    evalGammas_eq_sum_range n fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have hFG_eq : evalGammas n (F * G) =
      ∑ i ∈ Finset.range (tF + 1), ∑ j ∈ Finset.range (tG + 1),
        (F.coeff i * G.coeff j) • gamma n (2 * i + 2 * j) := by
    have hF_poly : F = ∑ i ∈ Finset.range (tF + 1), C (F.coeff i) * X ^ i := by
      conv_lhs => rw [as_sum_support_C_mul_X_pow F]
      exact Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) fun i _ hi ↦ by
        simp [notMem_support_iff.mp hi]
    have hG_poly : G = ∑ j ∈ Finset.range (tG + 1), C (G.coeff j) * X ^ j := by
      conv_lhs => rw [as_sum_support_C_mul_X_pow G]
      exact Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))) fun j _ hj ↦ by
        simp [notMem_support_iff.mp hj]
    conv_lhs => rw [hF_poly, hG_poly, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (C (F.coeff i) * X ^ i) * (C (G.coeff j) * X ^ j) =
        (F.coeff i * G.coeff j) • X ^ (i + j) := by
      simp only [← smul_eq_C_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        ← pow_add, mul_comm (G.coeff j) (F.coeff i)]
    rw [hterm, map_smul, evalGammas_X_pow, show 2 * (i + j) = 2 * i + 2 * j by omega]
  rw [hFG_eq]
  ext x z
  rw [Function.comp_apply, hF_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hFc0, one_mul, mul_zero, gamma_zero, id_eq, hG_eq]
    simp [Finset.sum_apply]
  · rw [hG_eq]
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [gamma_comp_sum_range n hi tG G.coeff hGc0 x, Finset.sum_apply]
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, add_comm (2 * j) (2 * i)]

/-- `GSet n` is closed under function composition and contains `gamma n 0 = id`. -/
theorem comp_mem_gSet {n : ℕ} {f g : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hf : f ∈ GSet n) (hg : g ∈ GSet n) : f ∘ g ∈ GSet n := by
  rcases (mem_gSet_iff_exists_poly n f).mp hf with ⟨F, hF0, rfl⟩
  rcases (mem_gSet_iff_exists_poly n g).mp hg with ⟨G, hG0, rfl⟩
  rw [evalGammas_comp_eq_mul n hF0 hG0]
  exact (mem_gSet_iff_exists_poly n _).mpr ⟨F * G, by simp [hF0, hG0], rfl⟩

/-- `gamma n 0` belongs to `GSet n`. -/
lemma gamma_zero_mem_gSet (n : ℕ) : gamma n 0 ∈ GSet n :=
  ⟨0, Submodule.zero_mem _, (add_zero _).symm⟩

/-- Bundled subtype of functions in $G_n$, forming a commutative monoid under composition. -/
@[ext]
structure GMonoid (n : ℕ) where
  /-- The underlying map `Fin n → ZMod 2 → Fin n → ZMod 2`. -/
  toFun : (Fin n → ZMod 2) → (Fin n → ZMod 2)
  /-- Proof that `toFun` lies in `GSet n`. -/
  mem_gSet' : toFun ∈ GSet n

/-- Function coercion for elements of `GMonoid n`. -/
instance (n : ℕ) : CoeFun (GMonoid n) (fun _ ↦ (Fin n → ZMod 2) → (Fin n → ZMod 2)) where
  coe f := f.toFun

/-- Commutative monoid structure on `GMonoid n` given by function composition with identity
`gamma n 0`. -/
instance (n : ℕ) : CommMonoid (GMonoid n) where
  one := ⟨gamma n 0, gamma_zero_mem_gSet n⟩
  mul f g := ⟨f.1 ∘ g.1, comp_mem_gSet f.2 g.2⟩
  mul_assoc f g h := by ext x z; rfl
  one_mul f := by
    ext x z
    change (gamma n 0 ∘ f.1) x z = f.1 x z
    rw [gamma_zero]; rfl
  mul_one f := by
    ext x z
    change (f.1 ∘ gamma n 0) x z = f.1 x z
    rw [gamma_zero]; rfl
  mul_comm f g := by
    ext x z
    rcases (mem_gSet_iff_exists_poly n f.1).mp f.2 with ⟨F, hF0, hF⟩
    rcases (mem_gSet_iff_exists_poly n g.1).mp g.2 with ⟨G, hG0, hG⟩
    change (f.1 ∘ g.1) x z = (g.1 ∘ f.1) x z
    rw [← hF, ← hG, evalGammas_comp_eq_mul n hF0 hG0,
      evalGammas_comp_eq_mul n hG0 hF0, mul_comm F G]

/-- The quotient ring $\mathcal{R}_n = \mathbb{F}_2[X] / (X^n + X^{n/2})$. -/
abbrev RQuot (n : ℕ) : Type :=
  (ZMod 2)[X] ⧸ Ideal.span ({X ^ n + X ^ (n / 2)} : Set (ZMod 2)[X])

/-- The canonical quotient ring homomorphism $\mathbb{F}_2[X] \to+* \mathcal{R}_n$. -/
noncomputable def rQuotMk (n : ℕ) : (ZMod 2)[X] →+* RQuot n :=
  Ideal.Quotient.mk (Ideal.span ({X ^ n + X ^ (n / 2)} : Set (ZMod 2)[X]))

/-- Definitional unfolding of `rQuotMk`. -/
lemma rQuotMk_def (n : ℕ) :
    rQuotMk n = Ideal.Quotient.mk (Ideal.span ({X ^ n + X ^ (n / 2)} : Set (ZMod 2)[X])) := rfl

/-- The multiplicative submonoid $\mathcal{M}_n = \{[F(X)] \in \mathcal{R}_n : F(0) = 1\}$. -/
noncomputable def MSubmonoid (n : ℕ) : Submonoid (RQuot n) where
  carrier := { r | ∃ F : (ZMod 2)[X], F.eval 0 = 1 ∧ rQuotMk n F = r }
  one_mem' := ⟨1, by simp, map_one (rQuotMk n)⟩
  mul_mem' := by
    rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨F * G, by simp [hF, hG], map_mul (rQuotMk n) F G⟩

/-- Membership characterization for `MSubmonoid n`. -/
@[simp, grind =] lemma mem_mSubmonoid_iff (n : ℕ) (r : RQuot n) :
    r ∈ MSubmonoid n ↔ ∃ F : (ZMod 2)[X], F.eval 0 = 1 ∧ rQuotMk n F = r :=
  Iff.rfl

/-- Explicit polynomial-sum form of `MSubmonoid n` matching
$\{[1 + \sum_{i=1}^t a_i X^i] : t \ge 1, a_i \in \mathbb{F}_2\}$. -/
theorem mem_mSubmonoid_iff_exists_sum (n : ℕ) (r : RQuot n) :
    r ∈ MSubmonoid n ↔
      ∃ (t : ℕ) (_ : 1 ≤ t) (a : ℕ → ZMod 2),
        rQuotMk n (1 + ∑ i ∈ Finset.Icc 1 t, C (a i) * X ^ i) = r := by
  rw [mem_mSubmonoid_iff]
  constructor
  · rintro ⟨F, hF0, rfl⟩
    have hcoeff0 : F.coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using hF0
    let t := max 1 (F.support.sup id)
    refine ⟨t, le_max_left 1 _, F.coeff, congrArg (rQuotMk n) ?_⟩
    conv_rhs => rw [as_sum_support_C_mul_X_pow F]
    have hsub : F.support ⊆ Finset.range (t + 1) := fun i hi ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right 1 _)))
    rw [Finset.sum_subset hsub (fun i _ hi ↦ by simp [notMem_support_iff.mp hi]),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < t + 1),
      Nat.zero_add, hcoeff0, map_one, pow_zero, mul_one, ← Finset.Ico_succ_right_eq_Icc 1 t,
      Order.succ_eq_add_one]
  · rintro ⟨t, _, a, rfl⟩
    refine ⟨1 + ∑ i ∈ Finset.Icc 1 t, C (a i) * X ^ i, ?_, rfl⟩
    rw [← coe_evalRingHom, map_add, map_one, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_eq_zero (fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [zero_pow (by omega : i ≠ 0), mul_zero]), add_zero]

end SpacesAndQuotient

end Papers.arxiv_2509_24839
