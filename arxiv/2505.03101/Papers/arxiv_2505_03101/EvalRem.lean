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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_03101.CantorOrder
public import Papers.arxiv_2505_03101.GaoMateer

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Evaluation and Remaindering Algorithms over $\mathrm{GF}(2^{2^L})$

This module formalizes Section 2 of Chunlei Liu, "Multiplication of polynomials over the binary
field" (`arXiv:2505.03101`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Evaluation and remaindering mechanisms (`eval_mechanism`, `remainder_mechanism`)**:
   - Lemma 2.2 (`eval_mechanism` for $0 \le i < 2^{2^{l-1}}$ and `eval_mechanism_source` for
     $0 \le i < 2^{l-1}$): reduces evaluation of $f$ at $a + \varpi_{i + j \cdot 2^s}$ to
     evaluation of $r_j = f \bmod (X^{2^s} - X - (b + \varpi_j))$ at $a_j + \varpi_i$, together
     with the subspace-complement invariant `add_varpi_mul_notMem_W` (complementing
     `pow_two_pow_sub_notMem_W`).
   - Lemma 2.4 (`remainder_mechanism`, `remainder_mechanism_gf2`): expresses the remainder
     $f \bmod (X^{2^k} - X - c)$ directly from the evaluations of the Gao–Mateer polynomials
     $\hat{f}_i$ at $c$.
2. **Constructive circuits (`evalCircuit`, `remCircuit`)**:
   - `evalBase1Circuit` for $m = 1$, non-recursive step combinator `remStepCircuit`, and the
     mutually interplaying evaluation circuit `evalCircuit` ($\mathrm{EA}$) and remaindering
     circuit `remCircuit` ($\mathrm{RA}$), with exact correctness theorems `evalCircuit_eval` and
     `remCircuit_eval`.
3. **Multiplicative and additive complexity bounds**:
   - Gate-count independence of shift `a` (`evalCircuit_mulCount_indep`,
     `evalCircuit_addCount_indep`).
   - Theorem 2.5 (`evalCircuit_mulCount_le`, `remCircuit_mulCount_le`): at most $2^{m-1} m$
     multiplications.
   - Lemma 2.6 (`evalCircuit_addCount_rec`, `evalCircuit_addCount_div_le_sharp`,
     `evalCircuit_addCount_div_le`): additive recurrence.
   - Corollary 2.7 (`evalCircuit_addCount_two_pow_le_nat`, `evalCircuit_addCount_two_pow_le`):
     Gao–Mateer bound $2^{2^l} \cdot 2^l (1 + l/2)$ at $m = 2^l$.
   - Theorem 2.8 (`evalCircuit_addCount_le_nat`, `evalCircuit_addCount_le`): general bound
     $2^m m (1 + \log_2 m)$ additions.

## Source correspondence

* Section 2, Lemma 2.2: `eval_mechanism`, `eval_mechanism_source`, `add_varpi_mul_notMem_W`.
* Section 2, Lemma 2.4: `remainder_mechanism`, `remainder_mechanism_polyOfVec`,
  `remainder_mechanism_gf2`.
* Section 2, `EA` and `RA` pseudocode: `evalBase1Circuit`, `remStepCircuit`, `evalCircuit`,
  `remCircuit`, `evalCircuit_eval`, `remCircuit_eval`.
* Section 2, Theorem 2.5 (`\label{multiplication}`): `evalCircuit_mulCount_le`,
  `remCircuit_mulCount_le`.
* Section 2, Lemma 2.6: `evalCircuit_addCount_rec`, `evalCircuit_addCount_div_le_sharp`,
  `evalCircuit_addCount_div_le`.
* Section 2, Corollary 2.7: `evalCircuit_addCount_two_pow_zero`,
  `evalCircuit_addCount_two_pow_le_nat`, `evalCircuit_addCount_two_pow_le`.
* Section 2, Theorem 2.8 (`\label{addition}`): `evalCircuit_addCount_le_nat`,
  `evalCircuit_addCount_le`.
-/

public section

namespace Papers.arxiv_2505_03101

open Finset

/-! ### 1. Evaluation and Remaindering Mechanisms (Lemmas 2.2 and 2.4) -/

private lemma clog_sub_bounds {m : ℕ} (hm1 : 1 < m) :
    1 ≤ 2 ^ (Nat.clog 2 m - 1) ∧ 2 ^ (Nat.clog 2 m - 1) < m ∧
      1 ≤ m - 2 ^ (Nat.clog 2 m - 1) ∧ m - 2 ^ (Nat.clog 2 m - 1) < m := by
  have hs_lt : 2 ^ (Nat.clog 2 m - 1) < m := two_pow_pred_clog_lt_self hm1
  have hs_ge : 1 ≤ 2 ^ (Nat.clog 2 m - 1) := Nat.one_le_two_pow
  omega

/-- Complement invariance under $a \mapsto a + \varpi_{j \cdot 2^s}$: if $a \notin W_m$, $s < m$,
and $j < 2^{m - s}$, then $a + \varpi_{j \cdot 2^s} \notin W_s$. Combined with
`pow_two_pow_sub_notMem_W`, this shows that all recursive calls in `EA` and `RA` preserve the
$W$-complement domain invariant. -/
theorem add_varpi_mul_notMem_W {L : ℕ} (β : Fin (2 ^ L) → GF2Pow L) {m s j : ℕ} (hs : s < m)
    (hj : j < 2 ^ (m - s)) {a : GF2Pow L} (ha : a ∉ W L β m) :
    a + varpi L β (j * 2 ^ s) ∉ W L β s := by
  intro hmem
  have hlt : j * 2 ^ s < 2 ^ m := by
    have hmul : j * 2 ^ s < 2 ^ (m - s) * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos s)
    rwa [← pow_add, Nat.sub_add_cancel hs.le] at hmul
  have hwj : varpi L β (j * 2 ^ s) ∈ W L β m := varpi_lt_two_pow_mem_W β hlt
  have hadd : a + varpi L β (j * 2 ^ s) ∈ W L β m := W_mono L β hs.le hmem
  have ha_mem : a ∈ W L β m := by
    simpa only [add_sub_cancel_right] using Submodule.sub_mem (W L β m) hadd hwj
  exact ha ha_mem

/-- Non-vacuity of the $W$-complement domain: for any Cantor basis and $m < 2^L$, the element
$\beta(m)$ lies outside $W_m$. -/
theorem exists_notMem_W_of_lt {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm : m < 2 ^ L) : ∃ a : GF2Pow L, a ∉ W L β m := by
  refine ⟨β ⟨m, hm⟩, fun hmem ↦ ?_⟩
  rw [W_eq_cantorSubspace hβ, mem_cantorSubspace_iff] at hmem
  have h1 : frobDiff^[m] (β ⟨m, hm⟩) = 1 := hβ.frobDiff_iterate_eq_one ⟨m, hm⟩
  rw [hmem] at h1
  exact zero_ne_one h1

/-- Evaluation mechanism (Lemma 2.2, full range $0 \le i < 2^{2^{l-1}}$): for $1 < m \le 2^L$,
$l = \lceil \log_2 m \rceil$, $s = 2^{l - 1}$, $b = a^{2^s} - a$,
$a_j = a + \varpi_{j \cdot 2^s}$, and
$r_j = f \bmod (X^{2^s} - X - (b + \varpi_j))$, every $i < 2^s$ and $j < 2^{m - s}$ satisfy
$f(a + \varpi_{i + j \cdot 2^s}) = r_j(a_j + \varpi_i)$. -/
theorem eval_mechanism {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β) {m : ℕ}
    (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (a : GF2Pow L) (f : Polynomial (GF2Pow L)) {i j : ℕ}
    (hi : i < 2 ^ (2 ^ (Nat.clog 2 m - 1))) (hj : j < 2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    let b := a ^ 2 ^ s - a
    let a_j := a + varpi L β (j * 2 ^ s)
    let r_j := f %ₘ (Polynomial.X ^ 2 ^ s - Polynomial.X - Polynomial.C (b + varpi L β j))
    f.eval (a + varpi L β (i + j * 2 ^ s)) = r_j.eval (a_j + varpi L β i) := by
  dsimp only
  set l := Nat.clog 2 m
  set s := 2 ^ (l - 1)
  set b := a ^ 2 ^ s - a
  set a_j := a + varpi L β (j * 2 ^ s)
  set μ : Polynomial (GF2Pow L) :=
    Polynomial.X ^ 2 ^ s - Polynomial.X - Polynomial.C (b + varpi L β j)
  have hpoint : a + varpi L β (i + j * 2 ^ s) = a_j + varpi L β i := by
    rw [varpi_add_mul_two_pow β hi j, add_comm (varpi L β i), ← add_assoc]
  have hroot : μ.eval (a_j + varpi L β i) = 0 := by
    rw [← hpoint]
    simp only [μ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [eval_mechanism_varpi_eq hβ hm1 hmL a hi hj, sub_self]
  have hdiv : f %ₘ μ + μ * (f /ₘ μ) = f := Polynomial.modByMonic_add_div f μ
  calc
    f.eval (a + varpi L β (i + j * 2 ^ s))
      = f.eval (a_j + varpi L β i) := by rw [hpoint]
    _ = (f %ₘ μ + μ * (f /ₘ μ)).eval (a_j + varpi L β i) := by rw [hdiv]
    _ = (f %ₘ μ).eval (a_j + varpi L β i) := by simp [hroot]

/-- Source-range specialization of `eval_mechanism` for
$0 \le i < 2^{\lceil \log_2 m \rceil - 1}$. -/
theorem eval_mechanism_source {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (a : GF2Pow L) (f : Polynomial (GF2Pow L))
    {i j : ℕ} (hi : i < 2 ^ (Nat.clog 2 m - 1))
    (hj : j < 2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    let b := a ^ 2 ^ s - a
    let a_j := a + varpi L β (j * 2 ^ s)
    let r_j := f %ₘ (Polynomial.X ^ 2 ^ s - Polynomial.X - Polynomial.C (b + varpi L β j))
    f.eval (a + varpi L β (i + j * 2 ^ s)) = r_j.eval (a_j + varpi L β i) :=
  eval_mechanism hβ hm1 hmL a f (lt_trans hi Nat.lt_two_pow_self) hj

private lemma x_pow_two_pow_sub_x_sub_c_monic_deg {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) (c : R) :
    (Polynomial.X ^ (2 ^ k) - Polynomial.X - Polynomial.C c).Monic ∧
      (Polynomial.X ^ (2 ^ k) - Polynomial.X - Polynomial.C c).degree =
        ((2 ^ k : ℕ) : WithBot ℕ) := by
  have h2le : 2 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  have hlow : (Polynomial.X + Polynomial.C c : Polynomial R).degree < (2 ^ k : WithBot ℕ) := by
    have hX : (Polynomial.X : Polynomial R).degree ≤ (1 : WithBot ℕ) := Polynomial.degree_X_le
    have hC : (Polynomial.C c : Polynomial R).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
    have h1 : (Polynomial.C c : Polynomial R).degree ≤ (1 : WithBot ℕ) :=
      hC.trans (by exact_mod_cast Nat.zero_le 1)
    have hsum : (Polynomial.X + Polynomial.C c : Polynomial R).degree ≤ (1 : WithBot ℕ) :=
      (Polynomial.degree_add_le _ _).trans (max_le hX h1)
    exact lt_of_le_of_lt hsum (by exact_mod_cast (by omega : 1 < 2 ^ k))
  have heq :
      (Polynomial.X ^ (2 ^ k) - Polynomial.X - Polynomial.C c : Polynomial R) =
        Polynomial.X ^ (2 ^ k) - (Polynomial.X + Polynomial.C c) := by ring
  rw [heq]
  refine ⟨Polynomial.monic_X_pow_sub hlow, ?_⟩
  have hlt : (Polynomial.X + Polynomial.C c : Polynomial R).degree <
      (Polynomial.X ^ (2 ^ k) : Polynomial R).degree := by
    rwa [Polynomial.degree_X_pow]
  rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

/-- Remaindering mechanism (repaired Lemma 2.4): if $k \ge 1$ and $(\hat{f}_i)_{i < 2^k}$ is
the Gao–Mateer expansion of $f$ at $X^{2^k} - X$, then for every scalar $c$, the remainder of
$f$ modulo $X^{2^k} - X - c$ equals $\sum_{i = 0}^{2^k - 1} \hat{f}_i(c) X^i$. -/
theorem remainder_mechanism {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {f : Polynomial R}
    {fhat : Fin (2 ^ k) → Polynomial R} (hf : IsGaoMateerExpansion k f fhat) (c : R) :
    f %ₘ (Polynomial.X ^ (2 ^ k) - Polynomial.X - Polynomial.C c) =
      ∑ i : Fin (2 ^ k), Polynomial.C ((fhat i).eval c) * Polynomial.X ^ i.val := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · set q : Polynomial R := Polynomial.X ^ (2 ^ k) - Polynomial.X
    set μ : Polynomial R := q - Polynomial.C c
    set r : Polynomial R :=
      ∑ i : Fin (2 ^ k), Polynomial.C ((fhat i).eval c) * Polynomial.X ^ i.val
    obtain ⟨hμ_monic, hμ_deg⟩ := x_pow_two_pow_sub_x_sub_c_monic_deg hk c
    have hμ_dvd : ∀ i : Fin (2 ^ k),
        ∃ Q : Polynomial R, (fhat i).comp q - Polynomial.C ((fhat i).eval c) = μ * Q := by
      intro i
      have hdvd : Polynomial.X - Polynomial.C c ∣ fhat i - Polynomial.C ((fhat i).eval c) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, sub_self]
      obtain ⟨h, hh⟩ := hdvd
      refine ⟨h.comp q, ?_⟩
      have hcomp := congrArg (fun p : Polynomial R ↦ p.comp q) hh
      simpa only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.C_comp] using hcomp
    choose Q hQ using hμ_dvd
    let Qsum : Polynomial R := ∑ i : Fin (2 ^ k), Polynomial.X ^ i.val * Q i
    have hsplit : r + μ * Qsum = f := by
      rw [isGaoMateerExpansion_iff] at hf
      rw [hf]
      simp only [r, Qsum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (fhat i).comp q = Polynomial.C ((fhat i).eval c) + μ * Q i :=
        eq_add_of_sub_eq' (hQ i)
      rw [hi, mul_add]
      ring
    have hr_deg : r.degree < μ.degree := by
      rw [hμ_deg]
      simpa only [r, polyOfVec_def] using
        degree_polyOfVec_lt (fun i : Fin (2 ^ k) ↦ (fhat i).eval c)
    have hmod := (Polynomial.div_modByMonic_unique Qsum r hμ_monic ⟨hsplit, hr_deg⟩).2
    simpa only [μ, q] using hmod

/-- Remaindering mechanism expressed via `polyOfVec`. -/
theorem remainder_mechanism_polyOfVec {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {f : Polynomial R} {fhat : Fin (2 ^ k) → Polynomial R}
    (hf : IsGaoMateerExpansion k f fhat) (c : R) :
    f %ₘ (Polynomial.X ^ (2 ^ k) - Polynomial.X - Polynomial.C c) =
      polyOfVec (fun i : Fin (2 ^ k) ↦ (fhat i).eval c) := by
  rw [polyOfVec_def]
  exact remainder_mechanism hk hf c

/-- Specialization of `remainder_mechanism` to $\mathrm{GF}(2^{2^L})$ at $k = 2^{l - 1}$ and
$c = b + \varpi_j$. -/
theorem remainder_mechanism_gf2 {L m : ℕ} (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L) (j : ℕ)
    {f : Polynomial (GF2Pow L)}
    {fhat : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L)}
    (hf : IsGaoMateerExpansion (2 ^ (Nat.clog 2 m - 1)) f fhat) :
    let s := 2 ^ (Nat.clog 2 m - 1)
    f %ₘ (Polynomial.X ^ (2 ^ s) - Polynomial.X - Polynomial.C (b + varpi L β j)) =
      polyOfVec (fun i : Fin (2 ^ s) ↦ (fhat i).eval (b + varpi L β j)) :=
  remainder_mechanism_polyOfVec Nat.one_le_two_pow hf (b + varpi L β j)

/-! ### 2. Constructive Evaluation (`EA`) and Remaindering (`RA`) Circuits -/

/-- Base-case ($m = 1$) arithmetic circuit evaluating $f(X) = c_0 + c_1 X$ at $(a, a + 1)$ using
$1$ multiplication gate and $2$ addition gates. -/
def evalBase1Circuit (K : Type*) (a : K) : ArithCircuit K (Fin 2) (Fin 2) where
  size := 3
  gates k :=
    if hk0 : k.val = 0 then .mul (.const a) (.input ⟨1, Nat.one_lt_succ_succ 0⟩)
    else if hk1 : k.val = 1 then
      .add (.input ⟨0, Nat.two_pos⟩) (.gate ⟨0, Nat.pos_of_ne_zero hk0⟩)
    else .add (.gate ⟨1, by omega⟩) (.input ⟨1, Nat.one_lt_succ_succ 0⟩)
  outputs u :=
    if u.val = 0 then .gate ⟨1, Nat.one_lt_succ_succ 1⟩ else .gate ⟨2, Nat.lt_succ_self 2⟩

/-- Definitional unfolding of `evalBase1Circuit`. -/
theorem evalBase1Circuit_def (K : Type*) (a : K) :
    evalBase1Circuit K a =
      { size := 3
        gates k :=
          if hk0 : k.val = 0 then .mul (.const a) (.input ⟨1, Nat.one_lt_succ_succ 0⟩)
          else if hk1 : k.val = 1 then
            .add (.input ⟨0, Nat.two_pos⟩) (.gate ⟨0, Nat.pos_of_ne_zero hk0⟩)
          else .add (.gate ⟨1, by omega⟩) (.input ⟨1, Nat.one_lt_succ_succ 0⟩)
        outputs u :=
          if u.val = 0 then .gate ⟨1, Nat.one_lt_succ_succ 1⟩
          else .gate ⟨2, Nat.lt_succ_self 2⟩ } := by
  rw [evalBase1Circuit]

/-- `evalBase1Circuit` uses exactly $1$ multiplication gate. -/
@[simp, grind =]
theorem evalBase1Circuit_mulCount (K : Type*) (a : K) :
    (evalBase1Circuit K a).mulCount = 1 := by
  rw [ArithCircuit.mulCount_def]
  change #{k : Fin 3 | ((evalBase1Circuit K a).gates k).isMul = true} = 1
  refine Finset.card_eq_one.mpr ⟨⟨0, Nat.zero_lt_succ 2⟩, ?_⟩
  ext k
  fin_cases k <;> simp [evalBase1Circuit]

/-- `evalBase1Circuit` uses exactly $2$ addition gates. -/
@[simp, grind =]
theorem evalBase1Circuit_addCount (K : Type*) (a : K) :
    (evalBase1Circuit K a).addCount = 2 := by
  rw [ArithCircuit.addCount_def]
  change #{k : Fin 3 | ((evalBase1Circuit K a).gates k).isAdd = true} = 2
  have hset : (Finset.univ.filter fun k : Fin 3 ↦
      ((evalBase1Circuit K a).gates k).isAdd = true) =
      ({⟨1, Nat.one_lt_succ_succ 1⟩, ⟨2, Nat.lt_succ_self 2⟩} : Finset (Fin 3)) := by
    ext k
    fin_cases k <;> simp [evalBase1Circuit]
  rw [hset]
  decide

private lemma evalBase1Circuit_gateVal_0 {K : Type*} [CommRing K] (a : K)
    (c : Fin 2 → K) :
    (evalBase1Circuit K a).gateVal c ⟨0, Nat.zero_lt_succ 2⟩ = a * c 1 := by
  rw [ArithCircuit.gateVal_eq]
  simp [evalBase1Circuit]

private lemma evalBase1Circuit_gateVal_1 {K : Type*} [CommRing K] (a : K)
    (c : Fin 2 → K) :
    (evalBase1Circuit K a).gateVal c ⟨1, Nat.one_lt_succ_succ 1⟩ = c 0 + a * c 1 := by
  rw [ArithCircuit.gateVal_eq]
  have h0 : (evalBase1Circuit K a).gates ⟨1, Nat.one_lt_succ_succ 1⟩ =
      .add (.input ⟨0, Nat.two_pos⟩) (.gate ⟨0, Nat.zero_lt_one⟩) := by
    simp [evalBase1Circuit]
  rw [h0, ArithGate.evalVal_add, ArithWire.evalVal_input, ArithWire.evalVal_gate]
  exact congrArg (c 0 + ·) (evalBase1Circuit_gateVal_0 a c)

private lemma evalBase1Circuit_gateVal_2 {K : Type*} [CommRing K] (a : K)
    (c : Fin 2 → K) :
    (evalBase1Circuit K a).gateVal c ⟨2, Nat.lt_succ_self 2⟩ = (c 0 + a * c 1) + c 1 := by
  rw [ArithCircuit.gateVal_eq]
  have h1 : (evalBase1Circuit K a).gates ⟨2, Nat.lt_succ_self 2⟩ =
      .add (.gate ⟨1, Nat.one_lt_two⟩) (.input ⟨1, Nat.one_lt_succ_succ 0⟩) := by
    simp [evalBase1Circuit]
  rw [h1, ArithGate.evalVal_add, ArithWire.evalVal_gate, ArithWire.evalVal_input]
  exact congrArg (· + c 1) (evalBase1Circuit_gateVal_1 a c)

/-- Pointwise evaluation of `evalBase1Circuit`. -/
theorem evalBase1Circuit_eval {K : Type*} [CommRing K] (a : K) (c : Fin 2 → K)
    (u : Fin 2) :
    (evalBase1Circuit K a).eval c u =
      if u.val = 0 then c 0 + a * c 1 else (c 0 + a * c 1) + c 1 := by
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]
  rcases u with ⟨u, hu⟩
  rcases u with _ | _ | u
  · have hout : (evalBase1Circuit K a).outputs ⟨0, hu⟩ =
        .gate ⟨1, Nat.one_lt_succ_succ 1⟩ := by
      simp [evalBase1Circuit]
    rw [hout, ArithWire.evalVal_gate]
    exact evalBase1Circuit_gateVal_1 a c
  · have hout : (evalBase1Circuit K a).outputs ⟨1, hu⟩ =
        .gate ⟨2, Nat.lt_succ_self 2⟩ := by
      simp [evalBase1Circuit]
    rw [hout, ArithWire.evalVal_gate]
    exact evalBase1Circuit_gateVal_2 a c
  · omega

/-- Correctness of `evalBase1Circuit` over `GF2Pow L` with respect to `varpi`. -/
theorem evalBase1Circuit_eval_poly {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (a : GF2Pow L) (c : Fin (2 ^ 1) → GF2Pow L) (u : Fin (2 ^ 1)) :
    (evalBase1Circuit (GF2Pow L) a).eval c u = (polyOfVec c).eval (a + varpi L β u.val) := by
  rw [evalBase1Circuit_eval, polyOfVec_def]
  have hsum : ∑ i : Fin (2 ^ 1), Polynomial.C (c i) * Polynomial.X ^ i.val =
      Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X := by
    change ∑ i : Fin 2, Polynomial.C (c i) * Polynomial.X ^ i.val = _
    rw [Fin.sum_univ_two]
    simp
  rw [hsum]
  fin_cases u
  · simp [varpi_zero]; ring
  · simp [varpi_one hβ]; ring

/-- Non-recursive remaindering step combinator (`RA`): expands the degree-$< 2^m$ input polynomial
at $X^{2^s} - X$ ($s = 2^{\lceil \log_2 m \rceil - 1}$), evaluates each of the $2^s$ Gao–Mateer
polynomials at $2^{m - s}$ points using `evalSub`, and transposes $(i, j) \mapsto (j, i)$. -/
def remStepCircuit (L m : ℕ) (hm1 : 1 < m)
    (evalSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    ArithCircuit (GF2Pow L) (Fin (2 ^ m))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) × Fin (2 ^ (2 ^ (Nat.clog 2 m - 1)))) :=
  let s := 2 ^ (Nat.clog 2 m - 1)
  have hs : 1 ≤ s := Nat.one_le_two_pow
  have hsm : s ≤ m := (two_pow_pred_clog_lt_self hm1).le
  let expC := gaoMateerExpandCircuit (K := GF2Pow L) s m hs hsm
  let evalC := ArithCircuit.concatFin fun i : Fin (2 ^ s) ↦
    evalSub.mapInput fun j : Fin (2 ^ (m - s)) ↦ (i, j)
  (ArithCircuit.compose expC evalC).mapOutput fun p ↦ ⟨p.2, p.1⟩

/-- Definitional unfolding of `remStepCircuit`. -/
theorem remStepCircuit_def (L m : ℕ) (hm1 : 1 < m)
    (evalSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    remStepCircuit L m hm1 evalSub =
      (ArithCircuit.compose
        (gaoMateerExpandCircuit (K := GF2Pow L) (2 ^ (Nat.clog 2 m - 1)) m
          Nat.one_le_two_pow (two_pow_pred_clog_lt_self hm1).le)
        (ArithCircuit.concatFin fun i : Fin (2 ^ (2 ^ (Nat.clog 2 m - 1))) ↦
          evalSub.mapInput fun j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) ↦ (i, j))).mapOutput
        fun p ↦ ⟨p.2, p.1⟩ := by
  rw [remStepCircuit]

/-- Exact multiplication count of `remStepCircuit`. -/
@[simp, grind =]
theorem remStepCircuit_mulCount (L m : ℕ) (hm1 : 1 < m)
    (evalSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    (remStepCircuit L m hm1 evalSub).mulCount =
      2 ^ (2 ^ (Nat.clog 2 m - 1)) * evalSub.mulCount := by
  simp [remStepCircuit, gaoMateerExpandCircuit_mulCount]

/-- Exact addition count of `remStepCircuit`. -/
theorem remStepCircuit_addCount_eq (L m : ℕ) (hm1 : 1 < m)
    (evalSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    (remStepCircuit L m hm1 evalSub).addCount =
      (gaoMateerExpandCircuit (K := GF2Pow L) (2 ^ (Nat.clog 2 m - 1)) m
        Nat.one_le_two_pow (two_pow_pred_clog_lt_self hm1).le).addCount +
        2 ^ (2 ^ (Nat.clog 2 m - 1)) * evalSub.addCount := by
  simp [remStepCircuit]

/-- Upper bound on the addition count of `remStepCircuit`. -/
theorem remStepCircuit_addCount_le (L m : ℕ) (hm1 : 1 < m)
    (evalSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))) :
    (remStepCircuit L m hm1 evalSub).addCount ≤
      2 ^ (m - 1) * (m - 2 ^ (Nat.clog 2 m - 1)) +
        2 ^ (2 ^ (Nat.clog 2 m - 1)) * evalSub.addCount := by
  rw [remStepCircuit_addCount_eq]
  exact Nat.add_le_add_right (gaoMateerExpandCircuit_addCount_le _ _ _ _) _

/-- Conditional correctness of `remStepCircuit` given a correct sub-evaluator `evalSub`. -/
theorem remStepCircuit_eval {L m : ℕ} (hm1 : 1 < m) (β : Fin (2 ^ L) → GF2Pow L)
    (b : GF2Pow L)
    (evalSub : ArithCircuit (GF2Pow L)
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))))
    (heval : ∀ v (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
      evalSub.eval v j = (polyOfVec v).eval (b + varpi L β j.val))
    (c : Fin (2 ^ m) → GF2Pow L) (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))) :
    polyOfVec (fun i ↦ (remStepCircuit L m hm1 evalSub).eval c (j, i)) =
      (polyOfVec c) %ₘ
        (Polynomial.X ^ (2 ^ (2 ^ (Nat.clog 2 m - 1))) - Polynomial.X -
          Polynomial.C (b + varpi L β j.val)) := by
  have hs : 1 ≤ 2 ^ (Nat.clog 2 m - 1) := Nat.one_le_two_pow
  have hsm : 2 ^ (Nat.clog 2 m - 1) ≤ m := (two_pow_pred_clog_lt_self hm1).le
  let expC := gaoMateerExpandCircuit (K := GF2Pow L) (2 ^ (Nat.clog 2 m - 1)) m hs hsm
  have hgm := gaoMateerExpandCircuit_eval (2 ^ (Nat.clog 2 m - 1)) m hs hsm c
  have hrem := remainder_mechanism_gf2 β b j.val hgm
  dsimp only at hrem
  rw [hrem]
  congr 1
  ext i
  simp only [remStepCircuit, ArithCircuit.eval_mapOutput, Function.comp_apply,
    ArithCircuit.eval_compose, ArithCircuit.eval_concatFin, ArithCircuit.eval_mapInput]
  exact heval (fun j' ↦ expC.eval c (i, j')) j

/-- Constructive evaluation circuit `evalCircuit L β a m` ($\mathrm{EA}(f, a, m, L)$) computing
$(f(a + \varpi_0), \dots, f(a + \varpi_{2^m - 1}))$ for a degree-$< 2^m$ polynomial over
$\mathrm{GF}(2^{2^L})$. -/
noncomputable def evalCircuit (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    (m : ℕ) → ArithCircuit (GF2Pow L) (Fin (2 ^ m)) (Fin (2 ^ m))
  | 0 => ArithCircuit.id (GF2Pow L) (Fin (2 ^ 0))
  | 1 => evalBase1Circuit (GF2Pow L) a
  | m + 2 =>
    let m' := m + 2
    let s := 2 ^ (Nat.clog 2 m' - 1)
    let d := m' - s
    have hm1 : 1 < m' := by omega
    have hbd := clog_sub_bounds hm1
    let remC := remStepCircuit L m' hm1 (evalCircuit L β (a ^ 2 ^ s - a) d)
    let evalRems := ArithCircuit.concatFin fun j : Fin (2 ^ d) ↦
      (evalCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).mapInput
        fun i : Fin (2 ^ s) ↦ (j, i)
    (ArithCircuit.compose remC evalRems).mapOutput fun u : Fin (2 ^ m') ↦
      ⟨⟨u.val / 2 ^ s, by
          have hpow : 2 ^ m' = 2 ^ s * 2 ^ d := by
            rw [← pow_add, Nat.add_sub_cancel' hbd.2.1.le]
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt hpow)⟩,
       ⟨u.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩⟩
termination_by m => m
decreasing_by
  · exact hbd.2.2.2
  · exact hbd.2.1

/-- Unfolding of `evalCircuit` at $m = 0$. -/
theorem evalCircuit_zero (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    evalCircuit L β a 0 = ArithCircuit.id (GF2Pow L) (Fin (2 ^ 0)) := by
  rw [evalCircuit]

/-- Unfolding of `evalCircuit` at $m = 1$. -/
theorem evalCircuit_one (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    evalCircuit L β a 1 = evalBase1Circuit (GF2Pow L) a := by
  rw [evalCircuit]

private lemma evalCircuit_add_two (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) (m : ℕ) :
    evalCircuit L β a (m + 2) =
      let m' := m + 2
      let s := 2 ^ (Nat.clog 2 m' - 1)
      let d := m' - s
      have hm1 : 1 < m' := by omega
      have hbd := clog_sub_bounds hm1
      let remC := remStepCircuit L m' hm1 (evalCircuit L β (a ^ 2 ^ s - a) d)
      let evalRems := ArithCircuit.concatFin fun j : Fin (2 ^ d) ↦
        (evalCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).mapInput
          fun i : Fin (2 ^ s) ↦ (j, i)
      (ArithCircuit.compose remC evalRems).mapOutput fun u : Fin (2 ^ m') ↦
        ⟨⟨u.val / 2 ^ s, by
            have hpow : 2 ^ m' = 2 ^ s * 2 ^ d := by
              rw [← pow_add, Nat.add_sub_cancel' hbd.2.1.le]
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt hpow)⟩,
         ⟨u.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩⟩ := by
  conv_lhs => rw [evalCircuit]

/-- Constructive remaindering circuit `remCircuit L β b m hm1` ($\mathrm{RA}(f, b, m, l, L)$)
computing the coefficients of $r_j = f \bmod (X^{2^{2^{l-1}}} - X - (b + \varpi_j))$ for all
$j < 2^{m - 2^{l-1}}$. -/
noncomputable def remCircuit (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (m : ℕ) (hm1 : 1 < m) :
    ArithCircuit (GF2Pow L) (Fin (2 ^ m))
      (Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) × Fin (2 ^ (2 ^ (Nat.clog 2 m - 1)))) :=
  remStepCircuit L m hm1 (evalCircuit L β b (m - 2 ^ (Nat.clog 2 m - 1)))

/-- Definitional unfolding of `remCircuit`. -/
theorem remCircuit_def (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L) (m : ℕ)
    (hm1 : 1 < m) :
    remCircuit L β b m hm1 =
      remStepCircuit L m hm1 (evalCircuit L β b (m - 2 ^ (Nat.clog 2 m - 1))) := by
  rw [remCircuit]

/-! ### 3. Correctness of `evalCircuit` and `remCircuit` -/

/-- Correctness of `evalCircuit`: for any Cantor basis $\beta$, $m \le 2^L$, arbitrary shift $a$,
and degree-$< 2^m$ polynomial encoded by `c`, `(evalCircuit L β a m).eval c u` equals
$(polyOfVec\, c)(a + \varpi_u)$. -/
theorem evalCircuit_eval {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hmL : m ≤ 2 ^ L) (a : GF2Pow L) (c : Fin (2 ^ m) → GF2Pow L) (u : Fin (2 ^ m)) :
    (evalCircuit L β a m).eval c u = (polyOfVec c).eval (a + varpi L β u.val) := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases m with _ | m
    · rw [evalCircuit_zero, ArithCircuit.eval_id, Fin.eq_zero u, polyOfVec_def]
      simp [varpi_zero]
    · rcases m with _ | m
      · rw [evalCircuit_one]
        exact evalBase1Circuit_eval_poly hβ a c u
      · let s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        let d := m + 2 - s
        have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        have hsL : s ≤ 2 ^ L := le_trans hbd.2.1.le hmL
        have hdL : d ≤ 2 ^ L := le_trans hbd.2.2.2.le hmL
        let j : Fin (2 ^ d) := ⟨u.val / 2 ^ s, by
          have hpow : 2 ^ (m + 2) = 2 ^ s * 2 ^ d := by
            rw [← pow_add, Nat.add_sub_cancel' hbd.2.1.le]
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt hpow)⟩
        let i : Fin (2 ^ s) := ⟨u.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩
        have hij : i.val + j.val * 2 ^ s = u.val := by
          dsimp only [i, j]
          rw [mul_comm, Nat.mod_add_div]
        have hrem := remStepCircuit_eval hm1 β (a ^ 2 ^ s - a)
          (evalCircuit L β (a ^ 2 ^ s - a) d)
          (fun v j' ↦ ih d hbd.2.2.2 hdL (a ^ 2 ^ s - a) v j') c j
        rw [evalCircuit_add_two]
        simp only [ArithCircuit.eval_mapOutput, Function.comp_apply, ArithCircuit.eval_compose,
          ArithCircuit.eval_concatFin, ArithCircuit.eval_mapInput]
        rw [ih s hbd.2.1 hsL _ _ i]
        change (polyOfVec fun x : Fin (2 ^ s) ↦
            (remStepCircuit L (m + 2) hm1 (evalCircuit L β (a ^ 2 ^ s - a) d)).eval c (j, x)).eval
            (a + varpi L β (j.val * 2 ^ s) + varpi L β i.val) =
          (polyOfVec c).eval (a + varpi L β u.val)
        rw [hrem]
        have hev := eval_mechanism hβ hm1 hmL a (polyOfVec c) i.isLt j.isLt
        dsimp only at hev
        rw [hij] at hev
        exact hev.symm

/-- Correctness of `remCircuit`: for any Cantor basis $\beta$, $1 < m \le 2^L$, and shift $b$,
`polyOfVec (fun i ↦ (remCircuit L β b m hm1).eval c (j, i))` equals
$(polyOfVec\, c) \bmod (X^{2^s} - X - (b + \varpi_j))$. -/
theorem remCircuit_eval {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    {m : ℕ} (hm1 : 1 < m) (hmL : m ≤ 2 ^ L) (b : GF2Pow L) (c : Fin (2 ^ m) → GF2Pow L)
    (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))) :
    polyOfVec (fun i ↦ (remCircuit L β b m hm1).eval c (j, i)) =
      (polyOfVec c) %ₘ
        (Polynomial.X ^ (2 ^ (2 ^ (Nat.clog 2 m - 1))) - Polynomial.X -
          Polynomial.C (b + varpi L β j.val)) := by
  have hbd := clog_sub_bounds hm1
  rw [remCircuit_def]
  exact remStepCircuit_eval hm1 β b _
    (fun v j' ↦ evalCircuit_eval hβ (le_trans hbd.2.2.2.le hmL) b v j') c j

/-! ### 4. Complexity Bounds (Theorem 2.5, Lemma 2.6, Corollary 2.7, Theorem 2.8) -/

/-- The multiplication gate count of `evalCircuit L β a m` is independent of the shift `a`. -/
theorem evalCircuit_mulCount_indep (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a₁ a₂ : GF2Pow L) (m : ℕ) :
    (evalCircuit L β a₁ m).mulCount = (evalCircuit L β a₂ m).mulCount := by
  induction m using Nat.strongRecOn generalizing a₁ a₂ with
  | ind m ih =>
    rcases m with _ | m
    · simp [evalCircuit_zero]
    · rcases m with _ | m
      · rw [evalCircuit_one, evalCircuit_one, evalBase1Circuit_mulCount,
          evalBase1Circuit_mulCount]
      · have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        let s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        let d := m + 2 - s
        rw [evalCircuit_add_two, evalCircuit_add_two]
        simp only [ArithCircuit.mulCount_mapOutput, ArithCircuit.mulCount_compose,
          remStepCircuit_mulCount, ArithCircuit.mulCount_concatFin,
          ArithCircuit.mulCount_mapInput]
        congr 1
        · exact congrArg (2 ^ s * ·) (ih d hbd.2.2.2 _ _)
        · refine Finset.sum_congr rfl fun j _ ↦ ih s hbd.2.1 _ _

/-- The addition gate count of `evalCircuit L β a m` is independent of the shift `a`. -/
theorem evalCircuit_addCount_indep (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a₁ a₂ : GF2Pow L) (m : ℕ) :
    (evalCircuit L β a₁ m).addCount = (evalCircuit L β a₂ m).addCount := by
  induction m using Nat.strongRecOn generalizing a₁ a₂ with
  | ind m ih =>
    rcases m with _ | m
    · simp [evalCircuit_zero]
    · rcases m with _ | m
      · rw [evalCircuit_one, evalCircuit_one, evalBase1Circuit_addCount,
          evalBase1Circuit_addCount]
      · have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        let s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        let d := m + 2 - s
        rw [evalCircuit_add_two, evalCircuit_add_two]
        simp only [ArithCircuit.addCount_mapOutput, ArithCircuit.addCount_compose,
          remStepCircuit_addCount_eq, ArithCircuit.addCount_concatFin,
          ArithCircuit.addCount_mapInput]
        congr 1
        · congr 1
          exact congrArg (2 ^ s * ·) (ih d hbd.2.2.2 _ _)
        · refine Finset.sum_congr rfl fun j _ ↦ ih s hbd.2.1 _ _

private lemma evalCircuit_mulCount_eq (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm1 : 1 < m) :
    let s := 2 ^ (Nat.clog 2 m - 1)
    (evalCircuit L β a m).mulCount =
      2 ^ s * (evalCircuit L β 0 (m - s)).mulCount +
        2 ^ (m - s) * (evalCircuit L β 0 s).mulCount := by
  rcases m with _ | _ | m
  · omega
  · omega
  · set s := 2 ^ (Nat.clog 2 (m + 2) - 1)
    set d := m + 2 - s
    rw [evalCircuit_add_two]
    simp only [ArithCircuit.mulCount_mapOutput, ArithCircuit.mulCount_compose,
      remStepCircuit_mulCount, ArithCircuit.mulCount_concatFin, ArithCircuit.mulCount_mapInput]
    congr 1
    · exact congrArg (2 ^ s * ·) (evalCircuit_mulCount_indep L β _ 0 d)
    · have hsum : ∑ j : Fin (2 ^ d),
          (evalCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).mulCount =
          ∑ _j : Fin (2 ^ d), (evalCircuit L β 0 s).mulCount :=
        Finset.sum_congr rfl fun j _ ↦ evalCircuit_mulCount_indep L β _ 0 s
      rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- Theorem 2.5 (`\label{multiplication}`): `evalCircuit L β a m` uses at most $2^{m - 1} m$
multiplication gates. -/
theorem evalCircuit_mulCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) (m : ℕ) :
    (evalCircuit L β a m).mulCount ≤ 2 ^ (m - 1) * m := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases m with _ | m
    · simp [evalCircuit_zero]
    · rcases m with _ | m
      · rw [evalCircuit_one, evalBase1Circuit_mulCount]; norm_num
      · have hm1 : 1 < m + 2 := by omega
        have hbd := clog_sub_bounds hm1
        set s := 2 ^ (Nat.clog 2 (m + 2) - 1)
        set d := m + 2 - s
        rw [evalCircuit_mulCount_eq L β a hm1]
        have ihd := ih d hbd.2.2.2 (0 : GF2Pow L)
        have ihs := ih s hbd.2.1 (0 : GF2Pow L)
        have hpow1 : 2 ^ s * 2 ^ (d - 1) = 2 ^ (m + 2 - 1) := by
          rw [← pow_add, show s + (d - 1) = m + 2 - 1 by omega]
        have hpow2 : 2 ^ d * 2 ^ (s - 1) = 2 ^ (m + 2 - 1) := by
          rw [← pow_add, show d + (s - 1) = m + 2 - 1 by omega]
        calc
          2 ^ s * (evalCircuit L β 0 d).mulCount + 2 ^ d * (evalCircuit L β 0 s).mulCount
            ≤ 2 ^ s * (2 ^ (d - 1) * d) + 2 ^ d * (2 ^ (s - 1) * s) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ ihd) (Nat.mul_le_mul_left _ ihs)
          _ = 2 ^ (m + 2 - 1) * d + 2 ^ (m + 2 - 1) * s := by
              rw [← mul_assoc, hpow1, ← mul_assoc, hpow2]
          _ = 2 ^ (m + 2 - 1) * (m + 2) := by
              rw [← mul_add, show d + s = m + 2 by omega]

/-- Multiplication gate bound for `remCircuit`. -/
theorem remCircuit_mulCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (m : ℕ) (hm1 : 1 < m) :
    (remCircuit L β b m hm1).mulCount ≤
      2 ^ (2 ^ (Nat.clog 2 m - 1)) * 2 ^ (m - 2 ^ (Nat.clog 2 m - 1) - 1) *
        (m - 2 ^ (Nat.clog 2 m - 1)) := by
  rw [remCircuit_def, remStepCircuit_mulCount, mul_assoc]
  exact Nat.mul_le_mul_left _ (evalCircuit_mulCount_le L β b _)

/-- At $m = 1$, `evalCircuit` uses exactly $2$ addition gates. -/
@[simp]
theorem evalCircuit_addCount_one (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L) :
    (evalCircuit L β a 1).addCount = 2 := by
  rw [evalCircuit_one, evalBase1Circuit_addCount]

/-- Addition gate upper bound for `remCircuit`. -/
theorem remCircuit_addCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
    (m : ℕ) (hm1 : 1 < m) :
    (remCircuit L β b m hm1).addCount ≤
      2 ^ (m - 1) * (m - 2 ^ (Nat.clog 2 m - 1)) +
        2 ^ (2 ^ (Nat.clog 2 m - 1)) *
          (evalCircuit L β b (m - 2 ^ (Nat.clog 2 m - 1))).addCount := by
  rw [remCircuit_def]
  exact remStepCircuit_addCount_le L m hm1 _

/-- Lemma 2.6 (sharp natural-number recurrence): for $m > 1$ and
$s = 2^{\lceil \log_2 m \rceil - 1}$,
$E_1(m) \le 2^{m - s} E_1(s) + 2^s E_1(m - s) + 2^{m - 1} (m - s)$. -/
theorem evalCircuit_addCount_rec (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm1 : 1 < m) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    (evalCircuit L β a m).addCount ≤
      2 ^ (m - s) * (evalCircuit L β 0 s).addCount +
        2 ^ s * (evalCircuit L β 0 (m - s)).addCount + 2 ^ (m - 1) * (m - s) := by
  rcases m with _ | _ | m
  · omega
  · omega
  · dsimp only
    set s := 2 ^ (Nat.clog 2 (m + 2) - 1)
    set d := m + 2 - s
    rw [evalCircuit_add_two]
    simp only [ArithCircuit.addCount_mapOutput, ArithCircuit.addCount_compose,
      ArithCircuit.addCount_concatFin, ArithCircuit.addCount_mapInput]
    have hrem := remStepCircuit_addCount_le L (m + 2) (by omega)
      (evalCircuit L β (a ^ 2 ^ s - a) d)
    rw [evalCircuit_addCount_indep L β (a ^ 2 ^ s - a) 0 d] at hrem
    have heval : ∑ j : Fin (2 ^ d),
        (evalCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).addCount =
        2 ^ d * (evalCircuit L β 0 s).addCount := by
      have hconst : ∑ j : Fin (2 ^ d),
          (evalCircuit L β (a + varpi L β (j.val * 2 ^ s)) s).addCount =
          ∑ _j : Fin (2 ^ d), (evalCircuit L β 0 s).addCount :=
        Finset.sum_congr rfl fun j _ ↦ evalCircuit_addCount_indep L β _ 0 s
      rw [hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [heval]
    have hrem' : (remStepCircuit L (m + 2) (by omega)
        (evalCircuit L β (a ^ 2 ^ s - a) d)).addCount +
        2 ^ d * (evalCircuit L β 0 s).addCount ≤
        (2 ^ (m + 2 - 1) * d + 2 ^ s * (evalCircuit L β 0 d).addCount) +
          2 ^ d * (evalCircuit L β 0 s).addCount := Nat.add_le_add_right hrem _
    refine hrem'.trans_eq ?_
    ring

/-- Lemma 2.6 (sharp normalized $\mathbb{R}$-form):
$\frac{E_1(m)}{2^m} \le \frac{E_1(s)}{2^s} + \frac{E_1(m - s)}{2^{m - s}} + \frac{m - s}{2}$. -/
theorem evalCircuit_addCount_div_le_sharp (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm1 : 1 < m) :
    let l := Nat.clog 2 m
    let s := 2 ^ (l - 1)
    ((evalCircuit L β a m).addCount : ℝ) / (2 ^ m : ℝ) ≤
      ((evalCircuit L β 0 s).addCount : ℝ) / (2 ^ s : ℝ) +
        ((evalCircuit L β 0 (m - s)).addCount : ℝ) / (2 ^ (m - s) : ℝ) +
        ((m - s : ℕ) : ℝ) / 2 := by
  dsimp only
  set s := 2 ^ (Nat.clog 2 m - 1)
  have hbd := clog_sub_bounds hm1
  have hrec : ((evalCircuit L β a m).addCount : ℝ) ≤
      (2 ^ (m - s) : ℝ) * ((evalCircuit L β 0 s).addCount : ℝ) +
        (2 ^ s : ℝ) * ((evalCircuit L β 0 (m - s)).addCount : ℝ) +
        (2 ^ (m - 1) : ℝ) * ((m - s : ℕ) : ℝ) := by
    exact_mod_cast evalCircuit_addCount_rec L β a hm1
  have hpos_m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hpos_s : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  have hpos_d : (0 : ℝ) < (2 ^ (m - s) : ℝ) := by positivity
  have hpow_sd : (2 ^ s : ℝ) * (2 ^ (m - s) : ℝ) = (2 ^ m : ℝ) := by
    norm_cast; rw [← pow_add, Nat.add_sub_cancel' hbd.2.1.le]
  have hpow_m1 : (2 : ℝ) * (2 ^ (m - 1) : ℝ) = (2 ^ m : ℝ) := by
    norm_cast; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [div_le_iff₀ hpos_m]
  refine hrec.trans_eq ?_
  field_simp
  rw [mul_comm (2 ^ (m - s) : ℝ) (2 ^ s : ℝ), hpow_sd, ← hpow_m1]
  ring

/-- Lemma 2.6 (normalized $\mathbb{R}$-form as stated in the paper):
$\frac{E_1(m)}{2^m} \le \frac{E_1(2^{l-1})}{2^{2^{l-1}}} +
\frac{E_1(m - 2^{l-1})}{2^{m - 2^{l-1}}} + m - 2^{l-1}$. -/
theorem evalCircuit_addCount_div_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm1 : 1 < m) :
    let l := Nat.clog 2 m
    ((evalCircuit L β a m).addCount : ℝ) / (2 ^ m : ℝ) ≤
      ((evalCircuit L β 0 (2 ^ (l - 1))).addCount : ℝ) / (2 ^ (2 ^ (l - 1)) : ℝ) +
        ((evalCircuit L β 0 (m - 2 ^ (l - 1))).addCount : ℝ) / (2 ^ (m - 2 ^ (l - 1)) : ℝ) +
        ((m : ℝ) - (2 ^ (l - 1) : ℝ)) := by
  dsimp only
  have hbd := clog_sub_bounds hm1
  have hcast : ((m - 2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) =
      (m : ℝ) - (2 ^ (Nat.clog 2 m - 1) : ℝ) := by
    rw [Nat.cast_sub hbd.2.1.le, Nat.cast_pow, Nat.cast_ofNat]
  have hsharp := evalCircuit_addCount_div_le_sharp L β a hm1
  dsimp only at hsharp
  have hhalf : ((m - 2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) / 2 ≤
      (m : ℝ) - (2 ^ (Nat.clog 2 m - 1) : ℝ) := by
    rw [← hcast]
    have hnonneg : (0 : ℝ) ≤ ((m - 2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  linarith

/-- Base case $l = 0$ of Corollary 2.7: `evalCircuit L β a (2 ^ 0)` uses exactly $2$ additions. -/
theorem evalCircuit_addCount_two_pow_zero (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a : GF2Pow L) :
    (evalCircuit L β a (2 ^ 0)).addCount = 2 := by
  simpa using evalCircuit_addCount_one L β a

/-- Corollary 2.7 (Gao–Mateer, $\mathbb{N}$-form for $l \ge 1$): `evalCircuit L β a (2 ^ l)` uses
at most $2^{2^l} \cdot 2^{l - 1} (l + 2)$ addition gates. -/
theorem evalCircuit_addCount_two_pow_le_nat (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L)
    (a : GF2Pow L) {l : ℕ} (hl : 1 ≤ l) :
    (evalCircuit L β a (2 ^ l)).addCount ≤ 2 ^ (2 ^ l) * 2 ^ (l - 1) * (l + 2) := by
  induction l generalizing a with
  | zero => omega
  | succ l ih =>
    have hm1 : 1 < 2 ^ (l + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero l)
    have hclog : Nat.clog 2 (2 ^ (l + 1)) = l + 1 := Nat.clog_pow 2 (l + 1) one_lt_two
    have hs : 2 ^ (Nat.clog 2 (2 ^ (l + 1)) - 1) = 2 ^ l := by
      rw [hclog, Nat.add_sub_cancel]
    have hd : 2 ^ (l + 1) - 2 ^ l = 2 ^ l := by
      rw [pow_succ]; omega
    have hrec := evalCircuit_addCount_rec L β a hm1
    dsimp only at hrec
    rw [hs, hd] at hrec
    rcases l with _ | l
    · rw [pow_zero, evalCircuit_addCount_one] at hrec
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
        (evalCircuit L β a (2 ^ (l + 1 + 1))).addCount
          ≤ 2 ^ (2 ^ (l + 1)) * (evalCircuit L β 0 (2 ^ (l + 1))).addCount +
              2 ^ (2 ^ (l + 1)) * (evalCircuit L β 0 (2 ^ (l + 1))).addCount +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := hrec
        _ = 2 * (2 ^ (2 ^ (l + 1)) * (evalCircuit L β 0 (2 ^ (l + 1))).addCount) +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := by ring
        _ ≤ 2 * (2 ^ (2 ^ (l + 1)) * (2 ^ (2 ^ (l + 1)) * 2 ^ l * (l + 1 + 2))) +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := by
            refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ?_)) _
            simpa only [Nat.add_sub_cancel] using ih'
        _ = 2 ^ (2 ^ (l + 1 + 1)) * 2 ^ (l + 1) * (l + 3) +
              2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) := by
            rw [hpow_double]; conv_lhs => lhs; rw [show 2 * (2 ^ (2 ^ (l + 1)) *
              (2 ^ (2 ^ (l + 1)) * 2 ^ l * (l + 1 + 2))) =
              (2 ^ (2 ^ (l + 1)) * 2 ^ (2 ^ (l + 1))) * (2 * 2 ^ l) * (l + 3) by ring]
            rw [← hpow_l]
        _ = 2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) * (2 * l + 7) := by
            rw [← hpow_m1]; ring
        _ ≤ 2 ^ (2 ^ (l + 1 + 1) - 1) * 2 ^ (l + 1) * (2 * (l + 1 + 1 + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (2 ^ (l + 1 + 1)) * 2 ^ (l + 1 + 1 - 1) * (l + 1 + 1 + 2) := by
            rw [show l + 1 + 1 - 1 = l + 1 by omega, ← hpow_m1]; ring

/-- Corollary 2.7 (Gao–Mateer, $\mathbb{R}$-form): for every $l \in \mathbb{N}$,
`evalCircuit L β a (2 ^ l)` uses at most $2^{2^l} \cdot 2^l (1 + l / 2)$ addition gates. -/
theorem evalCircuit_addCount_two_pow_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    (l : ℕ) :
    ((evalCircuit L β a (2 ^ l)).addCount : ℝ) ≤
      (2 ^ (2 ^ l) : ℝ) * (2 ^ l : ℝ) * (1 + (l : ℝ) / 2) := by
  rcases l with _ | l
  · rw [evalCircuit_addCount_two_pow_zero]
    norm_num
  · have hnat : ((evalCircuit L β a (2 ^ (l + 1))).addCount : ℝ) ≤
        ((2 ^ (2 ^ (l + 1)) * 2 ^ l * (l + 1 + 2) : ℕ) : ℝ) := by
      exact_mod_cast evalCircuit_addCount_two_pow_le_nat L β a (Nat.succ_pos l)
    have hpow : (2 : ℝ) * (2 ^ l : ℝ) = (2 ^ (l + 1) : ℝ) := by
      norm_cast; rw [pow_succ, mul_comm]
    refine hnat.trans_eq ?_
    push_cast
    rw [← hpow]
    ring

/-- Theorem 2.8 (`\label{addition}`, sharp $\mathbb{N}$-form): for every $m \in \mathbb{N}$,
`evalCircuit L β a m` uses at most $2^m m (1 + \lfloor \log_2 m \rfloor)$ addition gates. -/
theorem evalCircuit_addCount_le_nat (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    (m : ℕ) :
    (evalCircuit L β a m).addCount ≤ 2 ^ m * m * (1 + Nat.log 2 m) := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases m with _ | m
    · simp [evalCircuit_zero]
    · rcases m with _ | m
      · rw [evalCircuit_addCount_one]; simp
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
        · have hcor := evalCircuit_addCount_two_pow_le_nat L β a hl_pos
          have hlog : Nat.log 2 (2 ^ l) = l := Nat.log_pow one_lt_two l
          have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hl_pos, pow_succ, mul_comm]
          rw [hm_eq, hlog]
          calc
            (evalCircuit L β a (2 ^ l)).addCount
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
            have hle0 : l - 1 = 0 := by omega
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
          have ihd' : (evalCircuit L β 0 d).addCount ≤ 2 ^ d * d * (l - 1) :=
            ihd.trans (Nat.mul_le_mul_left _ (by omega))
          have hpow_sd : 2 ^ d * 2 ^ s = 2 ^ m' := by
            rw [← pow_add, Nat.sub_add_cancel hbd.2.1.le]
          have hpow_sd' : 2 ^ s * 2 ^ d = 2 ^ m' := by
            rw [mul_comm, hpow_sd]
          have hpow_m1 : 2 ^ (m' - 1) ≤ 2 ^ m' := Nat.pow_le_pow_right two_pos (by omega)
          calc
            (evalCircuit L β a m').addCount
              ≤ 2 ^ d * (evalCircuit L β 0 s).addCount +
                  2 ^ s * (evalCircuit L β 0 d).addCount + 2 ^ (m' - 1) * d :=
                evalCircuit_addCount_rec L β a hm1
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

/-- Theorem 2.8 (`\label{addition}`, $\mathbb{R}$-form): for every $m \ge 1$,
`evalCircuit L β a m` uses at most $2^m m (1 + \log_2 m)$ addition gates. -/
theorem evalCircuit_addCount_le (L : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a : GF2Pow L)
    {m : ℕ} (hm : 1 ≤ m) :
    ((evalCircuit L β a m).addCount : ℝ) ≤ (2 ^ m : ℝ) * (m : ℝ) * (1 + Real.logb 2 m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hm_pos]
    norm_cast
    exact Nat.pow_log_le_self 2 (by omega)
  have hnat : ((evalCircuit L β a m).addCount : ℝ) ≤
      ((2 ^ m * m * (1 + Nat.log 2 m) : ℕ) : ℝ) := by
    exact_mod_cast evalCircuit_addCount_le_nat L β a m
  refine hnat.trans ?_
  push_cast
  have hnonneg : (0 : ℝ) ≤ (2 ^ m : ℝ) * (m : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hnonneg

end Papers.arxiv_2505_03101

end
