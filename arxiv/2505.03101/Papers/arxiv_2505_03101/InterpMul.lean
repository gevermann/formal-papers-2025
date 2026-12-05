module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03101.EvalRem

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation, Dividend Reconstruction, and Multiplication over $\mathrm{GF}(2^{2^L})$

This module formalizes Sections 3 and 4 of Chunlei Liu, "Multiplication of polynomials over the
binary field" (`arXiv:2505.03101`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Interpolation and dividend reconstruction mechanisms (Section 3, Lemmas 3.1 and 3.2)**:
   - `poly_eq_of_eval_add_varpi_eq`: uniqueness of degree-$< 2^m$ polynomials on shifted Cantor
     evaluation grids $a + \varpi_u$ ($u < 2^m$).
   - `interp_mechanism`: reduces degree-$< 2^m$ interpolation to dividend reconstruction from the
     sub-interpolants $r_j$.
   - `dividend_reconstruction_mechanism` and `dividend_reconstruction_degree_lt`: reduces dividend
     reconstruction to Gao–Mateer recombination of interpolated coefficient polynomials $t_i$.
2. **Constructive circuits for interpolation (`IA`) and dividend reconstruction (`DRA`)**:
   - `interpBase1Circuit` for $m = 1$, non-recursive step combinator `draStepCircuit`, and the
     mutually interplaying circuits `interpCircuit` ($\mathrm{IA}$) and `draCircuit`
     ($\mathrm{DRA}$), together with exact correctness (`interpCircuit_eval`, `draCircuit_eval`,
     `interpCircuit_eval_evalCircuit`, `evalCircuit_eval_interpCircuit`).
   - Theorem 3.3 (`\label{interpolation}`): multiplicative bound `interpCircuit_mulCount_le`
     ($\le 2^{m - 1} m$) and additive bounds `interpCircuit_addCount_le_nat`,
     `interpCircuit_addCount_le` ($\le 2^m m (1 + \log_2 m)$).
3. **Multiplication over $\mathrm{GF}(2^{2^L})$ (`MA`, Section 4)**:
   - Lemma 4.1 (`mul_mechanism`): multiplication via evaluation at $\varpi_0, \dots,
     \varpi_{2^{m+1}-1}$.
   - `zeroPadCircuit`, `mulCircuit` ($\mathrm{MA}$), exact correctness (`mulCircuit_eval_poly`,
     `mulCircuit_eval`), and Theorem 4.2 (`\label{multiplicaion}`): `mulCircuit_mulCount_le`
     ($\le 2^m (3m + 5)$), `mulCircuit_addCount_le_nat`, and `mulCircuit_addCount_le`
     ($\le 3 \cdot 2^{m+1} (m + 1) (1 + \log_2(m + 1))$).

## Source correspondence

* Section 3, Lemma 3.1: `poly_eq_of_eval_add_varpi_eq`, `interp_mechanism`.
* Section 3, Lemma 3.2: `dividend_reconstruction_mechanism`, `dividend_reconstruction_degree_lt`.
* Section 3, `IA` and `DRA` pseudocode: `interpBase1Circuit`, `draStepCircuit`, `interpCircuit`,
  `draCircuit`, `interpCircuit_eval`, `draCircuit_eval`, `interpCircuit_eval_evalCircuit`,
  `evalCircuit_eval_interpCircuit`.
* Section 3, Theorem 3.3 (`\label{interpolation}`): `interpCircuit_mulCount_le`,
  `interpCircuit_addCount_rec`, `interpCircuit_addCount_two_pow_le_nat`,
  `interpCircuit_addCount_le_nat`, `interpCircuit_addCount_le`, `draCircuit_mulCount_le`,
  `draCircuit_addCount_le`.
* Section 4, Lemma 4.1: `mul_mechanism`.
* Section 4, `MA` pseudocode: `zeroPadCircuit`, `mulCircuit`, `mulCircuit_eval_poly`,
  `mulCircuit_eval`.
* Section 4, Theorem 4.2 (`\label{multiplicaion}`): `mulCircuit_mulCount_le`,
  `mulCircuit_addCount_le_nat`, `mulCircuit_addCount_le`.
-/

public section

namespace Papers.arxiv_2505_03101

open Finset

/-! ### 1. Interpolation and Dividend Reconstruction Mechanisms (Lemmas 3.1 and 3.2) -/

private lemma clog_sub_bounds {m : ℕ} (hm1 : 1 < m) :
    1 ≤ 2 ^ (Nat.clog 2 m - 1) ∧ 2 ^ (Nat.clog 2 m - 1) < m ∧
      1 ≤ m - 2 ^ (Nat.clog 2 m - 1) ∧ m - 2 ^ (Nat.clog 2 m - 1) < m := by
  have hs_lt : 2 ^ (Nat.clog 2 m - 1) < m := two_pow_pred_clog_lt_self hm1
  have hs_ge : 1 ≤ 2 ^ (Nat.clog 2 m - 1) := Nat.one_le_two_pow
  omega

private lemma add_mul_two_pow_lt {m s i j : ℕ} (hs : s ≤ m) (hi : i < 2 ^ s)
    (hj : j < 2 ^ (m - s)) : i + j * 2 ^ s < 2 ^ m := by
  have h1 : i + j * 2 ^ s < (j + 1) * 2 ^ s := by
    rw [add_mul, one_mul]; omega
  have h2 : (j + 1) * 2 ^ s ≤ 2 ^ (m - s) * 2 ^ s :=
    Nat.mul_le_mul_right _ hj
  have hpow : 2 ^ (m - s) * 2 ^ s = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  exact lt_of_lt_of_le h1 (h2.trans_eq hpow)

/-- Uniqueness of polynomials of degree $< 2^m$ on the shifted Cantor evaluation grid
$\{a + \varpi_u : u < 2^m\}$ for $m \le 2^L$. -/
theorem poly_eq_of_eval_add_varpi_eq {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) {m : ℕ} (hmL : m ≤ 2 ^ L) (a : GF2Pow L)
    {f g : Polynomial (GF2Pow L)} (hf : f.degree < (2 ^ m : ℕ)) (hg : g.degree < (2 ^ m : ℕ))
    (heval : ∀ u : Fin (2 ^ m), f.eval (a + varpi L β u.val) = g.eval (a + varpi L β u.val)) :
    f = g := by
  classical
  by_contra hne
  have hp : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hp_deg : (f - g).degree < (2 ^ m : ℕ) :=
    (Polynomial.degree_sub_le f g).trans_lt (max_lt hf hg)
  have hp_natDeg : (f - g).natDegree < 2 ^ m := by
    rw [Polynomial.degree_eq_natDegree hp] at hp_deg
    exact WithBot.coe_lt_coe.mp hp_deg
  let pts : Fin (2 ^ m) → GF2Pow L := fun u ↦ a + varpi L β u.val
  have hpts_inj : Function.Injective pts := by
    intro u₁ u₂ heq
    have hvar : varpi L β u₁.val = varpi L β u₂.val := add_left_cancel heq
    have hpow : 2 ^ m ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right two_pos hmL
    exact Fin.ext (varpi_injOn hβ (lt_of_lt_of_le u₁.isLt hpow)
      (lt_of_lt_of_le u₂.isLt hpow) hvar)
  let S : Finset (GF2Pow L) := Finset.univ.image pts
  have hS_card : S.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have hS_sub : S ⊆ (f - g).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heval u, sub_self]
  have hcard_le : 2 ^ m ≤ (f - g).natDegree :=
    calc
      2 ^ m = S.card := hS_card.symm
      _ ≤ (f - g).roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
  omega

/-- Interpolation mechanism (repaired Lemma 3.1): for $1 < m \le 2^L$, $l = \lceil \log_2 m \rceil$,
$s = 2^{l - 1}$, $d = m - s$, and $b = a^{2^s} - a$, if each $r_j$ interpolates the $j$-th block
$v_{i + j \cdot 2^s}$ at $a + \varpi_{j \cdot 2^s} + \varpi_i$ and $f$ has remainders $r_j$ modulo
$X^{2^s} - X - (b + \varpi_j)$, then $f(a + \varpi_u) = v_u$ for every $u < 2^m$. -/
theorem interp_mechanism {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) {m : ℕ}
    (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (a : GF2Pow L) (v : Fin (2 ^ m) → GF2Pow L)
    (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
    (hr : ∀ (i : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))))
        (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
        (h : i.val + j.val * 2 ^ (2 ^ (Nat.clog 2 m - 1)) < 2 ^ m),
      (r j).eval (a + varpi L β (j.val * 2 ^ (2 ^ (Nat.clog 2 m - 1))) + varpi L β i.val) =
        v ⟨i.val + j.val * 2 ^ (2 ^ (Nat.clog 2 m - 1)), h⟩)
    (f : Polynomial (GF2Pow L))
    (hf : ∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
      f %ₘ (Polynomial.X ^ (2 ^ (2 ^ (Nat.clog 2 m - 1))) - Polynomial.X -
        Polynomial.C ((a ^ 2 ^ (2 ^ (Nat.clog 2 m - 1)) - a) + varpi L β j.val)) = r j)
    (u : Fin (2 ^ m)) :
    f.eval (a + varpi L β u.val) = v u := by
  set s := 2 ^ (Nat.clog 2 m - 1)
  set d := m - s
  have hbd := clog_sub_bounds hm1
  let j : Fin (2 ^ d) := ⟨u.val / 2 ^ s, by
    have hpow : 2 ^ m = 2 ^ s * 2 ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hbd.2.1.le]
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt hpow)⟩
  let i : Fin (2 ^ s) := ⟨u.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩
  have hij : i.val + j.val * 2 ^ s = u.val := by
    dsimp only [i, j]
    rw [mul_comm, Nat.mod_add_div]
  have hev := eval_mechanism hβ hm1 hmL a f i.isLt j.isLt
  dsimp only at hev
  rw [hf j, hr i j (hij.symm ▸ u.isLt)] at hev
  have hu : (⟨i.val + j.val * 2 ^ s, hij.symm ▸ u.isLt⟩ : Fin (2 ^ m)) = u := Fin.ext hij
  rw [hu, hij] at hev
  exact hev

/-- Dividend reconstruction mechanism (repaired Lemma 3.2): if $r_j$ have degree $< 2^s$
($s = 2^{\lceil \log_2 m \rceil - 1}$), $t_i(b + \varpi_j) = [X^i] r_j$ for all $i < 2^s$ and
$j < 2^{m - s}$, and $f$ has Gao–Mateer expansion $(t_i)$ at $X^{2^s} - X$, then
$f \bmod (X^{2^s} - X - (b + \varpi_j)) = r_j$ for all $j$. -/
theorem dividend_reconstruction_mechanism {L m : ℕ} (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
    (hr_deg : ∀ j, (r j).degree < (2 ^ (2 ^ (Nat.clog 2 m - 1)) : ℕ))
    (t : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
    (ht : ∀ (i : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))))
        (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
      (t i).eval (b + varpi L β j.val) = (r j).coeff i.val)
    {f : Polynomial (GF2Pow L)} (hf : IsGaoMateerExpansion (2 ^ (Nat.clog 2 m - 1)) f t)
    (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))) :
    f %ₘ (Polynomial.X ^ (2 ^ (2 ^ (Nat.clog 2 m - 1))) - Polynomial.X -
      Polynomial.C (b + varpi L β j.val)) = r j := by
  have hrem := remainder_mechanism_gf2 β b j.val hf
  dsimp only at hrem
  rw [hrem]
  have hfun : (fun i : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) ↦ (t i).eval (b + varpi L β j.val)) =
      fun i ↦ (r j).coeff i.val := funext fun i ↦ ht i j
  rw [hfun]
  exact polyOfVec_coeff_eq_self (r j) ((Polynomial.degree_lt_iff_coeff_zero _ _).mp (hr_deg j))

/-- Degree bound for dividend reconstruction: if $1 < m$ and every Gao–Mateer component $t_i$ has
degree $< 2^{m - s}$ ($s = 2^{\lceil \log_2 m \rceil - 1}$), then the reconstructed dividend $f$
has degree $< 2^m$. -/
theorem dividend_reconstruction_degree_lt {L m : ℕ} (hm1 : 1 < m)
    {f : Polynomial (GF2Pow L)} {t : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L)}
    (hf : IsGaoMateerExpansion (2 ^ (Nat.clog 2 m - 1)) f t)
    (ht_deg : ∀ i, (t i).degree < (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)) : ℕ)) :
    f.degree < (2 ^ m : ℕ) := by
  have hbd := clog_sub_bounds hm1
  have hpow : 2 ^ (m - 2 ^ (Nat.clog 2 m - 1)) * 2 ^ (2 ^ (Nat.clog 2 m - 1)) = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hbd.2.1.le]
  rw [← hpow]
  exact (hf.degree_lt_iff Nat.one_le_two_pow (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))).mpr ht_deg

/-! ### 2. Base-Case Interpolation Circuit ($m = 1$) -/

/-- Base-case ($m = 1$) arithmetic circuit interpolating $(v_0, v_1)$ at $(a, a + 1)$ into
$f(X) = (v_0 - a(v_0 + v_1)) + (v_0 + v_1) X$ using $1$ multiplication gate and $2$ additive
gates. -/
def interpBase1Circuit (K : Type*) (a : K) : ArithCircuit K (Fin 2) (Fin 2) where
  size := 3
  gates k :=
    if hk0 : k.val = 0 then .add (.input ⟨0, Nat.two_pos⟩) (.input ⟨1, Nat.one_lt_succ_succ 0⟩)
    else if hk1 : k.val = 1 then .mul (.const a) (.gate ⟨0, Nat.pos_of_ne_zero hk0⟩)
    else .sub (.input ⟨0, Nat.two_pos⟩) (.gate ⟨1, by omega⟩)
  outputs u :=
    if u.val = 0 then .gate ⟨2, Nat.lt_succ_self 2⟩ else .gate ⟨0, Nat.zero_lt_succ 2⟩

/-- Definitional unfolding of `interpBase1Circuit`. -/
theorem interpBase1Circuit_def (K : Type*) (a : K) :
    interpBase1Circuit K a =
      { size := 3
        gates k :=
          if hk0 : k.val = 0 then
            .add (.input ⟨0, Nat.two_pos⟩) (.input ⟨1, Nat.one_lt_succ_succ 0⟩)
          else if hk1 : k.val = 1 then .mul (.const a) (.gate ⟨0, Nat.pos_of_ne_zero hk0⟩)
          else .sub (.input ⟨0, Nat.two_pos⟩) (.gate ⟨1, by omega⟩)
        outputs u :=
          if u.val = 0 then .gate ⟨2, Nat.lt_succ_self 2⟩ else .gate ⟨0, Nat.zero_lt_succ 2⟩ } := by
  rw [interpBase1Circuit]

/-- `interpBase1Circuit` uses exactly $1$ multiplication gate. -/
@[simp, grind =]
theorem interpBase1Circuit_mulCount (K : Type*) (a : K) :
    (interpBase1Circuit K a).mulCount = 1 := by
  rw [ArithCircuit.mulCount_def]
  change #{k : Fin 3 | ((interpBase1Circuit K a).gates k).isMul = true} = 1
  refine Finset.card_eq_one.mpr ⟨⟨1, Nat.one_lt_succ_succ 1⟩, ?_⟩
  ext k
  fin_cases k <;> simp [interpBase1Circuit]

/-- `interpBase1Circuit` uses exactly $2$ additive gates. -/
@[simp, grind =]
theorem interpBase1Circuit_addCount (K : Type*) (a : K) :
    (interpBase1Circuit K a).addCount = 2 := by
  rw [ArithCircuit.addCount_def]
  change #{k : Fin 3 | ((interpBase1Circuit K a).gates k).isAdd = true} = 2
  have hset : (Finset.univ.filter fun k : Fin 3 ↦
      ((interpBase1Circuit K a).gates k).isAdd = true) =
      ({⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.lt_succ_self 2⟩} : Finset (Fin 3)) := by
    ext k
    fin_cases k <;> simp [interpBase1Circuit]
  rw [hset]
  decide

private lemma interpBase1Circuit_gateVal_0 {K : Type*} [CommRing K] (a : K) (v : Fin 2 → K) :
    (interpBase1Circuit K a).gateVal v ⟨0, Nat.zero_lt_succ 2⟩ = v 0 + v 1 := by
  rw [ArithCircuit.gateVal_eq]
  simp [interpBase1Circuit]

private lemma interpBase1Circuit_gateVal_1 {K : Type*} [CommRing K] (a : K) (v : Fin 2 → K) :
    (interpBase1Circuit K a).gateVal v ⟨1, Nat.one_lt_succ_succ 1⟩ = a * (v 0 + v 1) := by
  rw [ArithCircuit.gateVal_eq]
  have h1 : (interpBase1Circuit K a).gates ⟨1, Nat.one_lt_succ_succ 1⟩ =
      .mul (.const a) (.gate ⟨0, Nat.zero_lt_one⟩) := by
    simp [interpBase1Circuit]
  rw [h1, ArithGate.evalVal_mul, ArithWire.evalVal_const, ArithWire.evalVal_gate]
  exact congrArg (a * ·) (interpBase1Circuit_gateVal_0 a v)

private lemma interpBase1Circuit_gateVal_2 {K : Type*} [CommRing K] (a : K) (v : Fin 2 → K) :
    (interpBase1Circuit K a).gateVal v ⟨2, Nat.lt_succ_self 2⟩ = v 0 - a * (v 0 + v 1) := by
  rw [ArithCircuit.gateVal_eq]
  have h2 : (interpBase1Circuit K a).gates ⟨2, Nat.lt_succ_self 2⟩ =
      .sub (.input ⟨0, Nat.two_pos⟩) (.gate ⟨1, Nat.one_lt_two⟩) := by
    simp [interpBase1Circuit]
  rw [h2, ArithGate.evalVal_sub, ArithWire.evalVal_input, ArithWire.evalVal_gate]
  exact congrArg (v 0 - ·) (interpBase1Circuit_gateVal_1 a v)

/-- Pointwise evaluation of `interpBase1Circuit`. -/
theorem interpBase1Circuit_eval {K : Type*} [CommRing K] (a : K) (v : Fin 2 → K) (u : Fin 2) :
    (interpBase1Circuit K a).eval v u =
      if u.val = 0 then v 0 - a * (v 0 + v 1) else v 0 + v 1 := by
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]
  rcases u with ⟨u, hu⟩
  rcases u with _ | _ | u
  · have hout : (interpBase1Circuit K a).outputs ⟨0, hu⟩ = .gate ⟨2, Nat.lt_succ_self 2⟩ := by
      simp [interpBase1Circuit]
    rw [hout, ArithWire.evalVal_gate]
    exact interpBase1Circuit_gateVal_2 a v
  · have hout : (interpBase1Circuit K a).outputs ⟨1, hu⟩ = .gate ⟨0, Nat.zero_lt_succ 2⟩ := by
      simp [interpBase1Circuit]
    rw [hout, ArithWire.evalVal_gate]
    exact interpBase1Circuit_gateVal_0 a v
  · omega

/-- Correctness of `interpBase1Circuit` over `GF2Pow L` with respect to `varpi`. -/
theorem interpBase1Circuit_eval_poly {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (a : GF2Pow L) (v : Fin (2 ^ 1) → GF2Pow L) (u : Fin (2 ^ 1)) :
    (polyOfVec ((interpBase1Circuit (GF2Pow L) a).eval v)).eval (a + varpi L β u.val) = v u := by
  rw [polyOfVec_def]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, interpBase1Circuit_eval]
  fin_cases u
  · simp [varpi_zero]; ring
  · simp only [varpi_one hβ, ↓reduceIte, one_ne_zero]
    have hchar : v 0 + v 0 = 0 := CharTwo.add_self_eq_zero (v 0)
    calc
      v 0 - a * (v 0 + v 1) + (v 0 + v 1) * (a + 1)
        = (v 0 + v 0) + v 1 := by ring
      _ = v 1 := by rw [hchar, zero_add]

/-! ### 3. Constructive Interpolation (`IA`) and Dividend Reconstruction (`DRA`) Circuits -/

/-- Non-recursive dividend reconstruction step combinator (`DRA`): runs $2^s$ parallel copies of
`interpSub` ($s = 2^{\lceil \log_2 m \rceil - 1}$) on the transposed coefficient blocks and
recombines them via `gaoMateerRecombineCircuit`. -/
def draStepCircuit (L m : ℕ) (hm1 : 1 < m)
    (interpSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) × Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ m)) :=
  let s := 2 ^ (Nat.clog 2 m - 1)
  have hs : 1 ≤ s := Nat.one_le_two_pow
  have hsm : s ≤ m := (two_pow_pred_clog_lt_self hm1).le
  let interpC := (ArithCircuit.concatFin fun i : Fin (2 ^ s) ↦
    interpSub.mapInput fun j : Fin (2 ^ (m - s)) ↦ (j, i)).mapOutput
    fun p : Fin (2 ^ s) × Fin (2 ^ (m - s)) ↦ ⟨p.1, p.2⟩
  let recombC := gaoMateerRecombineCircuit (K := GF2Pow L) s m hs hsm
  ArithCircuit.compose interpC recombC

/-- Definitional unfolding of `draStepCircuit`. -/
theorem draStepCircuit_def (L m : ℕ) (hm1 : 1 < m)
    (interpSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    draStepCircuit L m hm1 interpSub =
      ArithCircuit.compose
        ((ArithCircuit.concatFin fun i : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) ↦
          interpSub.mapInput fun j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) ↦ (j, i)).mapOutput
          fun p : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) ×
            Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) ↦ ⟨p.1, p.2⟩)
        (gaoMateerRecombineCircuit (K := GF2Pow L) (2 ^ (Nat.clog 2 m - 1)) m
          Nat.one_le_two_pow (two_pow_pred_clog_lt_self hm1).le) := by
  rw [draStepCircuit]

/-- Exact multiplication count of `draStepCircuit`. -/
@[simp, grind =]
theorem draStepCircuit_mulCount (L m : ℕ) (hm1 : 1 < m)
    (interpSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    (draStepCircuit L m hm1 interpSub).mulCount =
      2 ^ (2 ^ (Nat.clog 2 m - 1)) * interpSub.mulCount := by
  simp [draStepCircuit, gaoMateerRecombineCircuit_mulCount]

/-- Exact addition count of `draStepCircuit`. -/
theorem draStepCircuit_addCount_eq (L m : ℕ) (hm1 : 1 < m)
    (interpSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    (draStepCircuit L m hm1 interpSub).addCount =
      2 ^ (2 ^ (Nat.clog 2 m - 1)) * interpSub.addCount +
        (gaoMateerRecombineCircuit (K := GF2Pow L) (2 ^ (Nat.clog 2 m - 1)) m
          Nat.one_le_two_pow (two_pow_pred_clog_lt_self hm1).le).addCount := by
  simp [draStepCircuit]

/-- Upper bound on the addition count of `draStepCircuit`. -/
theorem draStepCircuit_addCount_le (L m : ℕ) (hm1 : 1 < m)
    (interpSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    (draStepCircuit L m hm1 interpSub).addCount ≤
      2 ^ (2 ^ (Nat.clog 2 m - 1)) * interpSub.addCount +
        2 ^ (m - 1) * (m - 2 ^ (Nat.clog 2 m - 1)) := by
  rw [draStepCircuit_addCount_eq]
  exact Nat.add_le_add_left (gaoMateerRecombineCircuit_addCount_le _ _ _ _) _

/-- Conditional correctness of `draStepCircuit` given a correct sub-interpolator `interpSub`. -/
theorem draStepCircuit_eval {L m : ℕ} (hm1 : 1 < m) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (interpSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))))
    (hinterp : ∀ v (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
      (polyOfVec (interpSub.eval v)).eval (b + varpi L β j.val) = v j)
    (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) × Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) → GF2Pow L)
    (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))) :
    (polyOfVec ((draStepCircuit L m hm1 interpSub).eval r)) %ₘ
        (Polynomial.X ^ (2 ^ (2 ^ (Nat.clog 2 m - 1))) - Polynomial.X -
          Polynomial.C (b + varpi L β j.val)) =
      polyOfVec (fun i ↦ r (j, i)) := by
  have hs : 1 ≤ 2 ^ (Nat.clog 2 m - 1) := Nat.one_le_two_pow
  have hsm : 2 ^ (Nat.clog 2 m - 1) ≤ m := (two_pow_pred_clog_lt_self hm1).le
  let s := 2 ^ (Nat.clog 2 m - 1)
  let d := m - s
  let interpC := (ArithCircuit.concatFin fun i : Fin (2 ^ s) ↦
    interpSub.mapInput fun j' : Fin (2 ^ d) ↦ (j', i)).mapOutput
    fun p : Fin (2 ^ s) × Fin (2 ^ d) ↦ ⟨p.1, p.2⟩
  have hgm := gaoMateerRecombineCircuit_eval s m hs hsm (interpC.eval r)
  have heval_eq : (draStepCircuit L m hm1 interpSub).eval r =
      (gaoMateerRecombineCircuit s m hs hsm).eval (interpC.eval r) := by
    simp [draStepCircuit, interpC, s, d]
  rw [heval_eq]
  refine dividend_reconstruction_mechanism β b (fun j' ↦ polyOfVec (fun i ↦ r (j', i)))
    (fun j' ↦ degree_polyOfVec_lt _)
    (fun i ↦ polyOfVec (fun j' ↦ interpC.eval r (i, j'))) ?_ hgm j
  intro i j'
  have hcoord : (fun k : Fin (2 ^ d) ↦ interpC.eval r (i, k)) =
      interpSub.eval (fun k : Fin (2 ^ d) ↦ r (k, i)) := by
    ext k
    simp [interpC]
    rfl
  rw [hcoord, hinterp (fun k ↦ r (k, i)) j', coeff_polyOfVec, dite_eq_left i.isLt]

/-- Constructive interpolation circuit `interpCircuit L β a m` ($\mathrm{IA}(v, a, m, L)$)
computing the coefficients of the unique degree-$< 2^m$ polynomial $f$ over $\mathrm{GF}(2^{2^L})$
with $f(a + \varpi_u) = v_u$ for all $u < 2^m$. -/
noncomputable def interpCircuit (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    (m : ℕ) → ArithCircuit (GF2Pow L) (Fin (2 ^ m)) (Fin (2 ^ m))
  | 0 => ArithCircuit.id (GF2Pow L) (Fin (2 ^ 0))
  | 1 => interpBase1Circuit (GF2Pow L) a
  | m + 2 =>
    let m' := m + 2
    let s := 2 ^ (Nat.clog 2 m' - 1)
    let d := m' - s
    have hm1 : 1 < m' := by omega
    have hbd := clog_sub_bounds hm1
    let interpSlices := (ArithCircuit.concatFin fun j : Fin (2 ^ d) ↦
      (interpCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).mapInput
        fun i : Fin (2 ^ s) ↦ ⟨i.val + j.val * 2 ^ s,
          add_mul_two_pow_lt hbd.2.1.le i.isLt j.isLt⟩).mapOutput
      fun p : Fin (2 ^ d) × Fin (2 ^ s) ↦ ⟨p.1, p.2⟩
    let draC := draStepCircuit L m' hm1 (interpCircuit L β (a ^ 2 ^ s - a) d)
    ArithCircuit.compose interpSlices draC
termination_by m => m
decreasing_by
  · exact hbd.2.1
  · exact hbd.2.2.2

/-- Unfolding of `interpCircuit` at $m = 0$. -/
theorem interpCircuit_zero (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    interpCircuit L β a 0 = ArithCircuit.id (GF2Pow L) (Fin (2 ^ 0)) := by
  rw [interpCircuit]

/-- Unfolding of `interpCircuit` at $m = 1$. -/
theorem interpCircuit_one (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    interpCircuit L β a 1 = interpBase1Circuit (GF2Pow L) a := by
  rw [interpCircuit]

private lemma interpCircuit_add_two (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) (m : ℕ) :
    interpCircuit L β a (m + 2) =
      let m' := m + 2
      let s := 2 ^ (Nat.clog 2 m' - 1)
      let d := m' - s
      have hm1 : 1 < m' := by omega
      have hbd := clog_sub_bounds hm1
      let interpSlices := (ArithCircuit.concatFin fun j : Fin (2 ^ d) ↦
        (interpCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).mapInput
          fun i : Fin (2 ^ s) ↦ ⟨i.val + j.val * 2 ^ s,
            add_mul_two_pow_lt hbd.2.1.le i.isLt j.isLt⟩).mapOutput
        fun p : Fin (2 ^ d) × Fin (2 ^ s) ↦ ⟨p.1, p.2⟩
      let draC := draStepCircuit L m' hm1 (interpCircuit L β (a ^ 2 ^ s - a) d)
      ArithCircuit.compose interpSlices draC := by
  conv_lhs => rw [interpCircuit]

/-- Constructive dividend reconstruction circuit `draCircuit L β b m hm1` ($\mathrm{DRA}(r, b, m, l,
L)$) computing the degree-$< 2^m$ polynomial whose remainder modulo
$X^{2^{2^{l - 1}}} - X - (b + \varpi_j)$ is $r_j$ for all $j < 2^{m - 2^{l - 1}}$. -/
noncomputable def draCircuit (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (m : ℕ) (hm1 : 1 < m) :
    ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) × Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ m)) :=
  draStepCircuit L m hm1 (interpCircuit L β b (m - 2 ^ (Nat.clog 2 m - 1)))

/-- Definitional unfolding of `draCircuit`. -/
theorem draCircuit_def (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L) (m : ℕ)
    (hm1 : 1 < m) :
    draCircuit L β b m hm1 =
      draStepCircuit L m hm1 (interpCircuit L β b (m - 2 ^ (Nat.clog 2 m - 1))) := by
  rw [draCircuit]

/-! ### 4. Correctness of `interpCircuit` and `draCircuit` -/

/-- Correctness of `interpCircuit`: for any Cantor basis $\beta$, $m \le 2^L$, arbitrary shift $a$,
and value vector `v`, the interpolated polynomial evaluates to `v u` at $a + \varpi_u$. -/
theorem interpCircuit_eval {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hmL : m ≤ 2 ^ L) (a : GF2Pow L) (v : Fin (2 ^ m) → GF2Pow L) (u : Fin (2 ^ m)) :
    (polyOfVec ((interpCircuit L β a m).eval v)).eval (a + varpi L β u.val) = v u := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases m with _ | m
    · rw [interpCircuit_zero, ArithCircuit.eval_id, Fin.eq_zero u, polyOfVec_def]
      simp [varpi_zero]
    · rcases m with _ | m
      · rw [interpCircuit_one]
        exact interpBase1Circuit_eval_poly hβ a v u
      · let m' := m + 2
        let s := 2 ^ (Nat.clog 2 m' - 1)
        let d := m' - s
        have hm1 : 1 < m' := by omega
        have hbd := clog_sub_bounds hm1
        have hsL : s ≤ 2 ^ L := le_trans hbd.2.1.le hmL
        have hdL : d ≤ 2 ^ L := le_trans hbd.2.2.2.le hmL
        let sliceOut : Fin (2 ^ d) × Fin (2 ^ s) → GF2Pow L := fun p ↦
          (interpCircuit L β (a + varpi L β (p.1.val * 2 ^ s)) s).eval
            (fun i' : Fin (2 ^ s) ↦ v ⟨i'.val + p.1.val * 2 ^ s,
              add_mul_two_pow_lt hbd.2.1.le i'.isLt p.1.isLt⟩) p.2
        have hstep : (interpCircuit L β a m').eval v =
            (draStepCircuit L m' hm1 (interpCircuit L β (a ^ 2 ^ s - a) d)).eval sliceOut := by
          rw [interpCircuit_add_two]
          simp only [ArithCircuit.eval_compose]
          congr 1
          ext ⟨j, i⟩
          simp [sliceOut, s, d, m']
          rfl
        rw [hstep]
        refine interp_mechanism hβ hm1 hmL a v (fun j ↦ polyOfVec (fun i ↦ sliceOut (j, i)))
          ?_ _ ?_ u
        · intro i j h
          have hi := ih s hbd.2.1 hsL (a + varpi L β (j.val * 2 ^ s))
            (fun i' : Fin (2 ^ s) ↦ v ⟨i'.val + j.val * 2 ^ s,
              add_mul_two_pow_lt hbd.2.1.le i'.isLt j.isLt⟩) i
          exact hi
        · intro j
          exact draStepCircuit_eval hm1 β (a ^ 2 ^ s - a) _
            (fun w j' ↦ ih d hbd.2.2.2 hdL (a ^ 2 ^ s - a) w j') sliceOut j

/-- Correctness of `draCircuit`: for any Cantor basis $\beta$, $1 < m \le 2^L$, and shift $b$,
the polynomial output by `draCircuit` has remainder `polyOfVec (fun i ↦ r (j, i))` modulo
$X^{2^s} - X - (b + \varpi_j)$. -/
theorem draCircuit_eval {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (b : GF2Pow L)
    (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) × Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) → GF2Pow L)
    (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))) :
    (polyOfVec ((draCircuit L β b m hm1).eval r)) %ₘ
        (Polynomial.X ^ (2 ^ (2 ^ (Nat.clog 2 m - 1))) - Polynomial.X -
          Polynomial.C (b + varpi L β j.val)) =
      polyOfVec (fun i ↦ r (j, i)) := by
  have hbd := clog_sub_bounds hm1
  rw [draCircuit_def]
  exact draStepCircuit_eval hm1 β b _
    (fun w j' ↦ interpCircuit_eval hβ (le_trans hbd.2.2.2.le hmL) b w j') r j

/-- Interpolation is a left inverse to evaluation on degree-$< 2^m$ coefficient vectors. -/
theorem interpCircuit_eval_evalCircuit {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) {m : ℕ} (hmL : m ≤ 2 ^ L) (a : GF2Pow L)
    (c : Fin (2 ^ m) → GF2Pow L) :
    (interpCircuit L β a m).eval ((evalCircuit L β a m).eval c) = c := by
  refine polyOfVec_injective (poly_eq_of_eval_add_varpi_eq hβ hmL a
    (degree_polyOfVec_lt _) (degree_polyOfVec_lt _) fun u ↦ ?_)
  rw [interpCircuit_eval hβ hmL, evalCircuit_eval hβ hmL]

/-- Evaluation is a left inverse to interpolation on length-$2^m$ value vectors. -/
theorem evalCircuit_eval_interpCircuit {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L}
    (hβ : IsCantorBasis L β) {m : ℕ} (hmL : m ≤ 2 ^ L) (a : GF2Pow L)
    (v : Fin (2 ^ m) → GF2Pow L) :
    (evalCircuit L β a m).eval ((interpCircuit L β a m).eval v) = v := by
  ext u
  rw [evalCircuit_eval hβ hmL, interpCircuit_eval hβ hmL]

/-! ### 5. Complexity Bounds for `interpCircuit` and `draCircuit` (Theorem 3.3) -/

/-- The multiplication gate count of `interpCircuit L β a m` is independent of the shift `a`. -/
theorem interpCircuit_mulCount_indep (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a₁ a₂ : GF2Pow L) (m : ℕ) :
    (interpCircuit L β a₁ m).mulCount = (interpCircuit L β a₂ m).mulCount := by
  induction m using Nat.strongRecOn generalizing a₁ a₂ with
  | ind m ih =>
    rcases m with _ | m
    · simp [interpCircuit_zero]
    · rcases m with _ | m
      · rw [interpCircuit_one, interpCircuit_one, interpBase1Circuit_mulCount,
          interpBase1Circuit_mulCount]
      · have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        let s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        let d := m + 2 - s
        rw [interpCircuit_add_two, interpCircuit_add_two]
        simp only [ArithCircuit.mulCount_compose, ArithCircuit.mulCount_mapOutput,
          ArithCircuit.mulCount_concatFin, ArithCircuit.mulCount_mapInput,
          draStepCircuit_mulCount]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ih s hbd.2.1 _ _
        · exact congrArg (2 ^ s * ·) (ih d hbd.2.2.2 _ _)

/-- The addition gate count of `interpCircuit L β a m` is independent of the shift `a`. -/
theorem interpCircuit_addCount_indep (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a₁ a₂ : GF2Pow L) (m : ℕ) :
    (interpCircuit L β a₁ m).addCount = (interpCircuit L β a₂ m).addCount := by
  induction m using Nat.strongRecOn generalizing a₁ a₂ with
  | ind m ih =>
    rcases m with _ | m
    · simp [interpCircuit_zero]
    · rcases m with _ | m
      · rw [interpCircuit_one, interpCircuit_one, interpBase1Circuit_addCount,
          interpBase1Circuit_addCount]
      · have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        let s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        let d := m + 2 - s
        rw [interpCircuit_add_two, interpCircuit_add_two]
        simp only [ArithCircuit.addCount_compose, ArithCircuit.addCount_mapOutput,
          ArithCircuit.addCount_concatFin, ArithCircuit.addCount_mapInput,
          draStepCircuit_addCount_eq]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ih s hbd.2.1 _ _
        · congr 1
          exact congrArg (2 ^ s * ·) (ih d hbd.2.2.2 _ _)

private lemma interpCircuit_mulCount_eq (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm1 : 1 < m) :
    let s := 2 ^ (Nat.clog 2 m - 1)
    (interpCircuit L β a m).mulCount =
      2 ^ (m - s) * (interpCircuit L β 0 s).mulCount +
        2 ^ s * (interpCircuit L β 0 (m - s)).mulCount := by
  rcases m with _ | _ | m
  · omega
  · omega
  · set s := 2 ^ (Nat.clog 2 (m + 2) - 1)
    set d := m + 2 - s
    rw [interpCircuit_add_two]
    simp only [ArithCircuit.mulCount_compose, ArithCircuit.mulCount_mapOutput,
      ArithCircuit.mulCount_concatFin, ArithCircuit.mulCount_mapInput, draStepCircuit_mulCount]
    congr 1
    · have hsum : ∑ j : Fin (2 ^ d),
          (interpCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).mulCount =
          ∑ _j : Fin (2 ^ d), (interpCircuit L β 0 s).mulCount :=
        Finset.sum_congr rfl fun j _ ↦ interpCircuit_mulCount_indep L β _ 0 s
      rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    · exact congrArg (2 ^ s * ·) (interpCircuit_mulCount_indep L β _ 0 d)

/-- Theorem 3.3 (`\label{interpolation}`, multiplications): `interpCircuit L β a m` uses at most
$2^{m - 1} m$ multiplication gates. -/
theorem interpCircuit_mulCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) (m : ℕ) :
    (interpCircuit L β a m).mulCount ≤ 2 ^ (m - 1) * m := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases m with _ | m
    · simp [interpCircuit_zero]
    · rcases m with _ | m
      · rw [interpCircuit_one, interpBase1Circuit_mulCount]; norm_num
      · have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        set s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        set d := m + 2 - s
        rw [interpCircuit_mulCount_eq L β a hm1]
        have ihs := ih s hbd.2.1 (0 : GF2Pow L)
        have ihd := ih d hbd.2.2.2 (0 : GF2Pow L)
        have hpow1 : 2 ^ d * 2 ^ (s - 1) = 2 ^ (m + 2 - 1) := by
          rw [← pow_add, show d + (s - 1) = m + 2 - 1 by omega]
        have hpow2 : 2 ^ s * 2 ^ (d - 1) = 2 ^ (m + 2 - 1) := by
          rw [← pow_add, show s + (d - 1) = m + 2 - 1 by omega]
        calc
          2 ^ d * (interpCircuit L β 0 s).mulCount + 2 ^ s * (interpCircuit L β 0 d).mulCount
            ≤ 2 ^ d * (2 ^ (s - 1) * s) + 2 ^ s * (2 ^ (d - 1) * d) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ ihs) (Nat.mul_le_mul_left _ ihd)
          _ = 2 ^ (m + 2 - 1) * s + 2 ^ (m + 2 - 1) * d := by
              rw [← mul_assoc, hpow1, ← mul_assoc, hpow2]
          _ = 2 ^ (m + 2 - 1) * (m + 2) := by
              rw [← mul_add, show s + d = m + 2 by omega]

/-- Multiplication gate bound for `draCircuit`. -/
theorem draCircuit_mulCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (m : ℕ) (hm1 : 1 < m) :
    (draCircuit L β b m hm1).mulCount ≤
      2 ^ (2 ^ (Nat.clog 2 m - 1)) * 2 ^ (m - 2 ^ (Nat.clog 2 m - 1) - 1) *
        (m - 2 ^ (Nat.clog 2 m - 1)) := by
  rw [draCircuit_def, draStepCircuit_mulCount, mul_assoc]
  exact Nat.mul_le_mul_left _ (interpCircuit_mulCount_le L β b _)

/-- At $m = 1$, `interpCircuit` uses exactly $2$ additive gates. -/
@[simp]
theorem interpCircuit_addCount_one (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    (interpCircuit L β a 1).addCount = 2 := by
  rw [interpCircuit_one, interpBase1Circuit_addCount]

/-- Addition gate upper bound for `draCircuit`. -/
theorem draCircuit_addCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (m : ℕ) (hm1 : 1 < m) :
    (draCircuit L β b m hm1).addCount ≤
      2 ^ (2 ^ (Nat.clog 2 m - 1)) *
        (interpCircuit L β b (m - 2 ^ (Nat.clog 2 m - 1))).addCount +
        2 ^ (m - 1) * (m - 2 ^ (Nat.clog 2 m - 1)) := by
  rw [draCircuit_def]
  exact draStepCircuit_addCount_le L m hm1 _

/-- Sharp additive recurrence for `interpCircuit`: for $m > 1$ and
$s = 2^{\lceil \log_2 m \rceil - 1}$,
$I_1(m) \le 2^{m - s} I_1(s) + 2^s I_1(m - s) + 2^{m - 1} (m - s)$. -/
theorem interpCircuit_addCount_rec (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm1 : 1 < m) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    (interpCircuit L β a m).addCount ≤
      2 ^ (m - s) * (interpCircuit L β 0 s).addCount +
        2 ^ s * (interpCircuit L β 0 (m - s)).addCount + 2 ^ (m - 1) * (m - s) := by
  rcases m with _ | _ | m
  · omega
  · omega
  · dsimp only
    set s := 2 ^ (Nat.clog 2 (m + 2) - 1)
    set d := m + 2 - s
    rw [interpCircuit_add_two]
    simp only [ArithCircuit.addCount_compose, ArithCircuit.addCount_mapOutput,
      ArithCircuit.addCount_concatFin, ArithCircuit.addCount_mapInput]
    have hdra := draStepCircuit_addCount_le L (m + 2) (by omega)
      (interpCircuit L β (a ^ 2 ^ s - a) d)
    rw [interpCircuit_addCount_indep L β (a ^ 2 ^ s - a) 0 d] at hdra
    have hslices : ∑ j : Fin (2 ^ d),
        (interpCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).addCount =
        2 ^ d * (interpCircuit L β 0 s).addCount := by
      have hconst : ∑ j : Fin (2 ^ d),
          (interpCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).addCount =
          ∑ _j : Fin (2 ^ d), (interpCircuit L β 0 s).addCount :=
        Finset.sum_congr rfl fun j _ ↦ interpCircuit_addCount_indep L β _ 0 s
      rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [hslices]
    have hle := Nat.add_le_add_left hdra (2 ^ d * (interpCircuit L β 0 s).addCount)
    refine hle.trans_eq ?_
    ring

/-- Power-of-two additive bound for `interpCircuit` ($\mathbb{N}$-form for $l \ge 1$):
`interpCircuit L β a (2 ^ l)` uses at most $2^{2^l} \cdot 2^{l - 1} (l + 2)$ additive gates. -/
theorem interpCircuit_addCount_two_pow_le_nat (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a : GF2Pow L) {l : ℕ} (hl : 1 ≤ l) :
    (interpCircuit L β a (2 ^ l)).addCount ≤ 2 ^ (2 ^ l) * 2 ^ (l - 1) * (l + 2) := by
  induction l generalizing a with
  | zero => omega
  | succ l ih =>
    have hm1 : 1 < 2 ^ (l + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero l)
    have hclog : Nat.clog 2 (2 ^ (l + 1)) = l + 1 := Nat.clog_pow 2 (l + 1) one_lt_two
    have hs : 2 ^ (Nat.clog 2 (2 ^ (l + 1)) - 1) = 2 ^ l := by
      rw [hclog, Nat.add_sub_cancel]
    have hd : 2 ^ (l + 1) - 2 ^ l = 2 ^ l := by
      rw [pow_succ]; omega
    have hrec := interpCircuit_addCount_rec L β a hm1
    dsimp only at hrec
    rw [hs, hd] at hrec
    rcases l with _ | l
    · rw [pow_zero, interpCircuit_addCount_one] at hrec
      norm_num at hrec ⊢
      omega
    · have ih' := ih (0 : GF2Pow L) (Nat.le_add_left 1 l)
      have hpow_m : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
      have hpow_double : 2 ^ (2 ^ (l + 1 + 1)) = 2 ^ (2 ^ (l + 1)) * 2 ^ (2 ^ (l + 1)) := by
        rw [hpow_m, two_mul, pow_add]
      have hpow_l : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ, mul_comm]
      have hpow_m1 : 2 * 2 ^ (2 ^ (l + 1 + 1) - 1) = 2 ^ (2 ^ (l + 1 + 1)) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      calc
        (interpCircuit L β a (2 ^ (l + 1 + 1))).addCount
          ≤ 2 ^ (2 ^ (l + 1)) * (interpCircuit L β 0 (2 ^ (l + 1))).addCount +
              2 ^ (2 ^ (l + 1)) * (interpCircuit L β 0 (2 ^ (l + 1))).addCount +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := hrec
        _ = 2 * (2 ^ (2 ^ (l + 1)) * (interpCircuit L β 0 (2 ^ (l + 1))).addCount) +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := by ring
        _ ≤ 2 * (2 ^ (2 ^ (l + 1)) * (2 ^ (2 ^ (l + 1)) * 2 ^ l * (l + 1 + 2))) +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := by
            refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ?_)) _
            simpa only [Nat.add_sub_cancel] using ih'
        _ = 2 ^ (2 ^ (l + 1 + 1)) * 2 ^ (l + 1) * (l + 3) +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := by
            rw [hpow_double]
            conv_lhs =>
              lhs
              rw [show 2 * (2 ^ (2 ^ (l + 1)) * (2 ^ (2 ^ (l + 1)) * 2 ^ l * (l + 1 + 2))) =
                (2 ^ (2 ^ (l + 1)) * 2 ^ (2 ^ (l + 1))) * (2 * 2 ^ l) * (l + 3) by ring]
            rw [← hpow_l]
        _ = 2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) * (2 * l + 7) := by
            rw [← hpow_m1]; ring
        _ ≤ 2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) * (2 * (l + 1 + 1 + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (2 ^ (l + 1 + 1)) * 2 ^ (l + 1 + 1 - 1) * (l + 1 + 1 + 2) := by
            rw [show l + 1 + 1 - 1 = l + 1 by omega, ← hpow_m1]; ring

/-- Theorem 3.3 (`\label{interpolation}`, sharp $\mathbb{N}$-form): for every $m \in \mathbb{N}$,
`interpCircuit L β a m` uses at most $2^m m (1 + \lfloor \log_2 m \rfloor)$ additive gates. -/
theorem interpCircuit_addCount_le_nat (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    (m : ℕ) :
    (interpCircuit L β a m).addCount ≤ 2 ^ m * m * (1 + Nat.log 2 m) := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases m with _ | m
    · simp [interpCircuit_zero]
    · rcases m with _ | m
      · rw [interpCircuit_addCount_one]; simp
      · set m' := m + 2
        have hm1 : 1 < m' := by omega
        set l := Nat.clog 2 m'
        have hm_le : m' ≤ 2 ^ l := Nat.le_pow_clog one_lt_two m'
        have hl_pos : 1 ≤ l := by
          by_contra hlt
          have hl0 : l = 0 := by omega
          rw [hl0, pow_zero] at hm_le
          omega
        rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
        · have hcor := interpCircuit_addCount_two_pow_le_nat L β a hl_pos
          have hlog : Nat.log 2 (2 ^ l) = l := Nat.log_pow one_lt_two l
          have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hl_pos, pow_succ, mul_comm]
          rw [hm_eq, hlog]
          calc
            (interpCircuit L β a (2 ^ l)).addCount
              ≤ 2 ^ (2 ^ l) * 2 ^ (l - 1) * (l + 2) := hcor
            _ ≤ 2 ^ (2 ^ l) * 2 ^ (l - 1) * (2 * (1 + l)) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = 2 ^ (2 ^ l) * (2 * 2 ^ (l - 1)) * (1 + l) := by ring
            _ = 2 ^ (2 ^ l) * 2 ^ l * (1 + l) := by rw [← hpow]
        · have hbd := clog_sub_bounds hm1
          set s := 2 ^ (l - 1)
          set d := m' - s
          have hk_ge : 1 ≤ l - 1 := by
            by_contra hlt
            have hl1 : l = 1 := by omega
            rw [hl1, pow_one] at hm_lt
            omega
          have hlog_m : Nat.log 2 m' = l - 1 := by
            refine (Nat.log_eq_iff (by omega)).mpr ⟨hbd.2.1.le, ?_⟩
            rwa [Nat.sub_add_cancel hl_pos]
          have hlog_s : Nat.log 2 s = l - 1 := Nat.log_pow one_lt_two (l - 1)
          have hd_lt_s : d < s := by
            have h2s : 2 ^ l = 2 * s := by
              dsimp only [s]; conv_lhs => rw [← Nat.sub_add_cancel hl_pos, pow_succ, mul_comm]
            omega
          have hlog_d : Nat.log 2 d < l - 1 := Nat.log_lt_of_lt_pow (by omega) hd_lt_s
          have ihs := ih s hbd.2.1 (0 : GF2Pow L)
          have ihd := ih d hbd.2.2.2 (0 : GF2Pow L)
          rw [hlog_s] at ihs
          have ihd' : (interpCircuit L β 0 d).addCount ≤ 2 ^ d * d * (l - 1) :=
            ihd.trans (Nat.mul_le_mul_left _ (by omega))
          have hpow_sd : 2 ^ d * 2 ^ s = 2 ^ m' := by
            rw [← pow_add, Nat.sub_add_cancel hbd.2.1.le]
          have hpow_sd' : 2 ^ s * 2 ^ d = 2 ^ m' := by
            rw [mul_comm, hpow_sd]
          have hpow_m1 : 2 ^ (m' - 1) ≤ 2 ^ m' := Nat.pow_le_pow_right two_pos (by omega)
          calc
            (interpCircuit L β a m').addCount
              ≤ 2 ^ d * (interpCircuit L β 0 s).addCount +
                  2 ^ s * (interpCircuit L β 0 d).addCount + 2 ^ (m' - 1) * d :=
                interpCircuit_addCount_rec L β a hm1
            _ ≤ 2 ^ d * (2 ^ s * s * (1 + (l - 1))) +
                  2 ^ s * (2 ^ d * d * (l - 1)) + 2 ^ m' * d := by
                refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ihs)
                  (Nat.mul_le_mul_left _ ihd')) (Nat.mul_le_mul_right _ hpow_m1)
            _ = (2 ^ d * 2 ^ s) * s * (1 + (l - 1)) +
                  (2 ^ s * 2 ^ d) * d * (l - 1) + 2 ^ m' * d := by ring
            _ = 2 ^ m' * s * (1 + (l - 1)) + 2 ^ m' * d * (1 + (l - 1)) := by
                rw [hpow_sd, hpow_sd']; ring
            _ = 2 ^ m' * (s + d) * (1 + (l - 1)) := by ring
            _ = 2 ^ m' * m' * (1 + Nat.log 2 m') := by
                rw [hlog_m, show s + d = m' by omega]

/-- Theorem 3.3 (`\label{interpolation}`, $\mathbb{R}$-form): for every $m \ge 1$,
`interpCircuit L β a m` uses at most $2^m m (1 + \log_2 m)$ additive gates. -/
theorem interpCircuit_addCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm : 1 ≤ m) :
    ((interpCircuit L β a m).addCount : ℝ) ≤ (2 ^ m : ℝ) * (m : ℝ) * (1 + Real.logb 2 m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hm_pos]
    norm_cast
    exact Nat.pow_log_le_self 2 (by omega)
  have hnat : ((interpCircuit L β a m).addCount : ℝ) ≤
      ((2 ^ m * m * (1 + Nat.log 2 m) : ℕ) : ℝ) := by
    exact_mod_cast interpCircuit_addCount_le_nat L β a m
  refine hnat.trans ?_
  push_cast
  have hnonneg : (0 : ℝ) ≤ (2 ^ m : ℝ) * (m : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hnonneg

/-! ### 6. Multiplication over $\mathrm{GF}(2^{2^L})$ (`MA`, Section 4) -/

/-- Multiplication mechanism (repaired Lemma 4.1): if $m + 1 \le 2^L$, $\deg f, \deg g < 2^m$,
$\deg h < 2^{m + 1}$, and $h(\varpi_i) = f(\varpi_i) g(\varpi_i)$ for all $i < 2^{m + 1}$, then
$h = f g$. -/
theorem mul_mechanism {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) {m : ℕ}
    (hmL : m + 1 ≤ 2 ^ L) {f g h : Polynomial (GF2Pow L)} (hf : f.degree < (2 ^ m : ℕ))
    (hg : g.degree < (2 ^ m : ℕ)) (hh : h.degree < (2 ^ (m + 1) : ℕ))
    (heval : ∀ i : Fin (2 ^ (m + 1)),
      h.eval (varpi L β i.val) = f.eval (varpi L β i.val) * g.eval (varpi L β i.val)) :
    h = f * g := by
  have hfg_deg : (f * g).degree < (2 ^ (m + 1) : ℕ) := by
    by_cases hf0 : f = 0
    · simp only [hf0, zero_mul, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · by_cases hg0 : g = 0
      · simp only [hg0, mul_zero, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hf0] at hf
        rw [Polynomial.degree_eq_natDegree hg0] at hg
        have hf_nat : f.natDegree < 2 ^ m := WithBot.coe_lt_coe.mp hf
        have hg_nat : g.natDegree < 2 ^ m := WithBot.coe_lt_coe.mp hg
        have hsum : f.natDegree + g.natDegree < 2 ^ (m + 1) := by
          rw [pow_succ]; omega
        calc
          (f * g).degree ≤ f.degree + g.degree := Polynomial.degree_mul_le f g
          _ = ((f.natDegree + g.natDegree : ℕ) : WithBot ℕ) := by
              rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hg0,
                Nat.cast_add]
          _ < (2 ^ (m + 1) : ℕ) := WithBot.coe_lt_coe.mpr hsum
  refine poly_eq_of_eval_add_varpi_eq hβ hmL 0 hh hfg_deg fun i ↦ ?_
  simpa only [zero_add, Polynomial.eval_mul] using heval i

/-- Zero-gate circuit padding a length-$2^m$ coefficient vector with trailing zeros to length
$2^{m + 1}$. -/
def zeroPadCircuit (K : Type*) [Zero K] (m : ℕ) :
    ArithCircuit K (Fin (2 ^ m)) (Fin (2 ^ (m + 1))) :=
  ArithCircuit.constWire fun k : Fin (2 ^ (m + 1)) ↦
    if hk : k.val < 2 ^ m then .input ⟨k.val, hk⟩ else .const 0

/-- Definitional unfolding of `zeroPadCircuit`. -/
theorem zeroPadCircuit_def (K : Type*) [Zero K] (m : ℕ) :
    zeroPadCircuit K m =
      ArithCircuit.constWire fun k : Fin (2 ^ (m + 1)) ↦
        if hk : k.val < 2 ^ m then .input ⟨k.val, hk⟩ else .const 0 := by
  rw [zeroPadCircuit]

/-- `zeroPadCircuit` uses zero multiplication gates. -/
@[simp, grind =]
theorem zeroPadCircuit_mulCount (K : Type*) [Zero K] (m : ℕ) :
    (zeroPadCircuit K m).mulCount = 0 := by
  simp [zeroPadCircuit]

/-- `zeroPadCircuit` uses zero addition gates. -/
@[simp, grind =]
theorem zeroPadCircuit_addCount (K : Type*) [Zero K] (m : ℕ) :
    (zeroPadCircuit K m).addCount = 0 := by
  simp [zeroPadCircuit]

/-- Pointwise evaluation of `zeroPadCircuit`. -/
theorem zeroPadCircuit_eval {K : Type*} [CommRing K] (m : ℕ) (c : Fin (2 ^ m) → K)
    (k : Fin (2 ^ (m + 1))) :
    (zeroPadCircuit K m).eval c k = if hk : k.val < 2 ^ m then c ⟨k.val, hk⟩ else 0 := by
  rw [zeroPadCircuit_def, ArithCircuit.eval_constWire]
  split_ifs <;> rfl

/-- Zero-padding preserves the represented polynomial `polyOfVec c`. -/
theorem polyOfVec_zeroPadCircuit_eval {K : Type*} [CommRing K] (m : ℕ) (c : Fin (2 ^ m) → K) :
    polyOfVec ((zeroPadCircuit K m).eval c) = polyOfVec c := by
  ext n
  simp only [coeff_polyOfVec, zeroPadCircuit_eval]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso
    have hlt : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ m)
    omega
  · rfl

/-- Constructive polynomial multiplication circuit `mulCircuit L β m` ($\mathrm{MA}(f, g, m, L)$)
multiplying two degree-$< 2^m$ polynomials over $\mathrm{GF}(2^{2^L})$ via evaluation at
$\varpi_0, \dots, \varpi_{2^{m + 1} - 1}$, pointwise multiplication, and interpolation. -/
noncomputable def mulCircuit (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (m : ℕ) :
    ArithCircuit (GF2Pow L) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ (m + 1))) :=
  let evalPad := ArithCircuit.compose (zeroPadCircuit (GF2Pow L) m) (evalCircuit L β 0 (m + 1))
  let evalPair := ArithCircuit.pair (evalPad.mapInput Sum.inl) (evalPad.mapInput Sum.inr)
  let prodVals := ArithCircuit.compose evalPair
    (ArithCircuit.pointwiseMul (Fin (2 ^ (m + 1))))
  ArithCircuit.compose prodVals (interpCircuit L β 0 (m + 1))

/-- Definitional unfolding of `mulCircuit`. -/
theorem mulCircuit_def (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (m : ℕ) :
    mulCircuit L β m =
      ArithCircuit.compose
        (ArithCircuit.compose
          (ArithCircuit.pair
            ((ArithCircuit.compose (zeroPadCircuit (GF2Pow L) m)
              (evalCircuit L β 0 (m + 1))).mapInput Sum.inl)
            ((ArithCircuit.compose (zeroPadCircuit (GF2Pow L) m)
              (evalCircuit L β 0 (m + 1))).mapInput Sum.inr))
          (ArithCircuit.pointwiseMul (Fin (2 ^ (m + 1)))))
        (interpCircuit L β 0 (m + 1)) := by
  rw [mulCircuit]

/-- Polynomial correctness of `mulCircuit`: for any Cantor basis $\beta$ and $m + 1 \le 2^L$,
`mulCircuit L β m` computes the exact product `polyOfVec f * polyOfVec g`. -/
theorem mulCircuit_eval_poly {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hmL : m + 1 ≤ 2 ^ L) (f g : Fin (2 ^ m) → GF2Pow L) :
    polyOfVec ((mulCircuit L β m).eval (Sum.elim f g)) = polyOfVec f * polyOfVec g := by
  refine mul_mechanism hβ hmL (degree_polyOfVec_lt f) (degree_polyOfVec_lt g)
    (degree_polyOfVec_lt _) fun i ↦ ?_
  rw [mulCircuit_def, ArithCircuit.eval_compose]
  have hinterp := interpCircuit_eval hβ hmL 0
    ((ArithCircuit.compose
      (ArithCircuit.pair
        ((ArithCircuit.compose (zeroPadCircuit (GF2Pow L) m)
          (evalCircuit L β 0 (m + 1))).mapInput Sum.inl)
        ((ArithCircuit.compose (zeroPadCircuit (GF2Pow L) m)
          (evalCircuit L β 0 (m + 1))).mapInput Sum.inr))
      (ArithCircuit.pointwiseMul (Fin (2 ^ (m + 1))))).eval (Sum.elim f g)) i
  rw [zero_add] at hinterp
  rw [hinterp]
  simp only [ArithCircuit.eval_compose, ArithCircuit.eval_pointwiseMul, ArithCircuit.eval_pair,
    ArithCircuit.eval_mapInput, Sum.elim_inl, Sum.elim_inr]
  have hcomp_inl : Sum.elim f g ∘ Sum.inl = f := rfl
  have hcomp_inr : Sum.elim f g ∘ Sum.inr = g := rfl
  rw [hcomp_inl, hcomp_inr, evalCircuit_eval hβ hmL, evalCircuit_eval hβ hmL, zero_add,
    polyOfVec_zeroPadCircuit_eval, polyOfVec_zeroPadCircuit_eval]

/-- Coefficient-wise correctness of `mulCircuit`. -/
theorem mulCircuit_eval {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hmL : m + 1 ≤ 2 ^ L) (f g : Fin (2 ^ m) → GF2Pow L) (k : Fin (2 ^ (m + 1))) :
    (mulCircuit L β m).eval (Sum.elim f g) k = (polyOfVec f * polyOfVec g).coeff k.val := by
  rw [← mulCircuit_eval_poly hβ hmL f g, coeff_polyOfVec, dite_eq_left k.isLt]

/-- Theorem 4.2 (`\label{multiplicaion}`, multiplications): `mulCircuit L β m` uses at most
$2^m (3m + 5)$ multiplication gates in $\mathrm{GF}(2^{2^L})$. -/
theorem mulCircuit_mulCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (m : ℕ) :
    (mulCircuit L β m).mulCount ≤ 2 ^ m * (3 * m + 5) := by
  rw [mulCircuit_def]
  simp only [ArithCircuit.mulCount_compose, ArithCircuit.mulCount_pair,
    ArithCircuit.mulCount_mapInput, zeroPadCircuit_mulCount, zero_add,
    ArithCircuit.mulCount_pointwiseMul, Fintype.card_fin]
  have hev := evalCircuit_mulCount_le L β 0 (m + 1)
  have hint := interpCircuit_mulCount_le L β 0 (m + 1)
  simp only [Nat.add_sub_cancel] at hev hint
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  calc
    (evalCircuit L β 0 (m + 1)).mulCount + (evalCircuit L β 0 (m + 1)).mulCount +
        2 ^ (m + 1) + (interpCircuit L β 0 (m + 1)).mulCount
      ≤ 2 ^ m * (m + 1) + 2 ^ m * (m + 1) + 2 * 2 ^ m + 2 ^ m * (m + 1) := by omega
    _ = 2 ^ m * (3 * m + 5) := by ring

/-- Theorem 4.2 (`\label{multiplicaion}`, sharp $\mathbb{N}$-form additions): `mulCircuit L β m`
uses at most $3 \cdot 2^{m + 1} (m + 1) (1 + \lfloor \log_2 (m + 1) \rfloor)$ additive gates. -/
theorem mulCircuit_addCount_le_nat (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (m : ℕ) :
    (mulCircuit L β m).addCount ≤
      3 * 2 ^ (m + 1) * (m + 1) * (1 + Nat.log 2 (m + 1)) := by
  rw [mulCircuit_def]
  simp only [ArithCircuit.addCount_compose, ArithCircuit.addCount_pair,
    ArithCircuit.addCount_mapInput, zeroPadCircuit_addCount, zero_add,
    ArithCircuit.addCount_pointwiseMul, add_zero]
  have hev := evalCircuit_addCount_le_nat L β 0 (m + 1)
  have hint := interpCircuit_addCount_le_nat L β 0 (m + 1)
  calc
    (evalCircuit L β 0 (m + 1)).addCount + (evalCircuit L β 0 (m + 1)).addCount +
        (interpCircuit L β 0 (m + 1)).addCount
      ≤ 2 ^ (m + 1) * (m + 1) * (1 + Nat.log 2 (m + 1)) +
          2 ^ (m + 1) * (m + 1) * (1 + Nat.log 2 (m + 1)) +
          2 ^ (m + 1) * (m + 1) * (1 + Nat.log 2 (m + 1)) := by omega
    _ = 3 * 2 ^ (m + 1) * (m + 1) * (1 + Nat.log 2 (m + 1)) := by ring

/-- Theorem 4.2 (`\label{multiplicaion}`, $\mathbb{R}$-form additions): `mulCircuit L β m` uses
at most $3 \cdot 2^{m + 1} (m + 1) (1 + \log_2 (m + 1))$ additive gates in
$\mathrm{GF}(2^{2^L})$. -/
theorem mulCircuit_addCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (m : ℕ) :
    ((mulCircuit L β m).addCount : ℝ) ≤
      3 * (2 ^ (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (1 + Real.logb 2 (m + 1)) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog : (Nat.log 2 (m + 1) : ℝ) ≤ Real.logb 2 (m + 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hm_pos)]
    norm_cast
    exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  have hnat : ((mulCircuit L β m).addCount : ℝ) ≤
      ((3 * 2 ^ (m + 1) * (m + 1) * (1 + Nat.log 2 (m + 1)) : ℕ) : ℝ) := by
    exact_mod_cast mulCircuit_addCount_le_nat L β m
  refine hnat.trans ?_
  push_cast
  have hnonneg : (0 : ℝ) ≤ 3 * (2 ^ (m + 1) : ℝ) * ((m : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hnonneg

end Papers.arxiv_2505_03101

end
