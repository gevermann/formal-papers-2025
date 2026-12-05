module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2511_22881.CountingSolutions
public import Papers.arxiv_2511_22881.Orthogonality
public import Papers.arxiv_2511_22881.TonelliShanks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tonelli–Shanks Characterization via Alternating Order and Alternating Families

This module formalizes the characterization of Tonelli–Shanks polynomials via alternating order,
divisor-sum counts for alternating families, probabilistic heuristics, degree arithmetic
progressions, and flip-shift orbits, following Chnaras and Kupinsky (`arXiv:2511.22881v1`), proved
under standard Lean axioms.

## Main declarations

- `alternatingExtend`, `isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq`,
  `tonelliShanksPoly_mod_eq_fourierSquareRootPoly`,
  `tonelliShanksPoly_eq_fourierSquareRootPoly_of_three_le`: alternating extension of sign vectors
  and identification of Tonelli–Shanks polynomials with Fourier square-root interpolants.
- `exists_tonelliShanksPoly_mod_eq_iff_alternatingOrder`,
  `mem_tonelliShanksPolys_fourierSquareRootPoly_iff`,
  `mem_tonelliShanksPolys_fourierSquareRootPoly_iff_isAlternatingPeriodic`,
  `counterexample_tonelliShanks_unreduced_q_eq_one_p5`: characterization of Tonelli–Shanks
  polynomials via alternating order $2^{s - 1}$ (modulo $X^r - 1$ for all odd $q \ge 1$, and
  identically in $\mathbb{F}_p[X]$ for $q \ge 3$, with counterexample at $q = 1, p = 5$).
- `card_reducedSquareRootPolys_eq_card_tonelliShanksPolys_pow`,
  `tonelliShanksPoly_eq_sum_admissible`, `natDegree_tonelliShanksPoly_of_top_vanishing`,
  `tonelliShanks_main_theorem`, `example41AllOnesPoly`, `example_5_21_p41`: admissible exponent
  expansion, Tonelli–Shanks summary theorem, and explicit degree-$18$ verification at $p = 41$.
- `altOrderFamily`, `altOrderCount`, `altOrderCount_self_pos`, `nonempty_altOrderFamily`,
  `sum_divisors_altOrderCount`, `sum_divisors_card_altOrderFamily`, `altOrderCount_ge`,
  `altOrderCount_ge_real`, `card_altOrderFamily_two_pow`: alternating-order families
  $\mathcal{F}_d$, non-emptiness, divisor-sum identities $\sum_{\ell \mid d} N(\ell) = 2^d$, and
  lower bounds $N(d) \ge 2^d - \tau(d) 2^{\lfloor d / 2 \rfloor}$.
- `HeuristicH1`, `HeuristicH2`, `NaiveHeuristicHPrime`, `not_naiveHeuristicHPrime_p11`,
  `abs_prob_coeff_eq_zero_sub_inv_le`: probabilistic heuristic predicates, disproof of exact
  uniform independence at $p = 11$, and uniform probability bound from character-sum error.
- `coeff_eq_zero_of_mem_altOrderFamily`, `exists_natDegree_eq_of_mem_altOrderFamily`,
  `exists_natDegree_lt_of_mem_altOrderFamily_of_three_le`,
  `card_image_flipShiftOrbit_fourierSquareRootPoly`, `two_mul_dvd_card_altOrderFamily`,
  `altOrderFamily_two_pow_eq_tonelliShanksPolys`, `tonelliShanks_degrees_progression`: arithmetic
  progression of degrees and flip-shift orbit structure in $\mathcal{F}_d$.

## Source correspondence

- `main.tex:85–87` (`main th: TS polys`, Theorem 1.3)
- `main.tex:1226–1386` (Section 5.5: Proposition 5.18, Remark 5.19, Corollary 5.20, Example 5.21)
- `main.tex:1534–1627` (Sections 6.2–6.3: Conjecture 6.5, Remark 6.6, $\mathcal{F}_d$, $N(d)$,
  Proposition 6.7, Remark 6.8)
- `main.tex:1774–1778` (Corollary 6.9)

## Formalization Notes

- In Proposition 5.18 (`main.tex:1226–1297`), exact equality $f_\varepsilon = f_{\mathrm{TS}}$ in
  $\mathbb{F}_p[X]$ holds for $q \ge 3$ (`mem_tonelliShanksPolys_fourierSquareRootPoly_iff`), while
  at $q = 1$ (e.g. $p = 5$, `counterexample_tonelliShanks_unreduced_q_eq_one_p5`) unreduced
  Tonelli–Shanks polynomials can have degree $r = (p - 1)/2$ and agree modulo $X^r - 1$
  (`exists_tonelliShanksPoly_mod_eq_iff_alternatingOrder`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset FiniteField

private lemma odd_prime_half {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    0 < (p - 1) / 2 ∧ 2 * ((p - 1) / 2) = p - 1 ∧ p - 1 = 2 * ((p - 1) / 2) ∧
      (2 : ZMod p) ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  refine ⟨by omega, by omega, by omega, fun h2 ↦ ?_⟩
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2))
  omega

private lemma signCast_neg_one_pow {R : Type*} [Ring R] (n : ℕ) :
    signCast (R := R) ((-1 : ℤˣ) ^ n) = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, signCast_mul, ih, signCast_neg_one, pow_succ]

private lemma isPrimitiveRoot_of_pow_eq_one {R : Type*} [CommMonoid R] (x : R) (k : ℕ)
    (hk : 0 < k) (h1 : x ^ k = 1) (hne : ∀ r < k, 0 < r → x ^ r ≠ 1) : IsPrimitiveRoot x k := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨h1, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hpow : x ^ l = x ^ (l % k) := by
    conv_lhs => rw [← Nat.div_add_mod l k]
    rw [pow_add, pow_mul, h1, one_pow, one_mul]
  exact hne (l % k) (Nat.mod_lt l hk)
    (Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)) (hpow ▸ hl)

private lemma isCoprime_odd_two_int {D : ℕ} (hD : Odd D) : IsCoprime (D : ℤ) 2 := by
  obtain ⟨m, rfl⟩ := hD; exact ⟨1, -(m : ℤ), by push_cast; ring⟩

private lemma odd_of_odd_mul_left {a b : ℕ} (h : Odd (a * b)) : Odd a := by
  by_contra ha; obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp ha; obtain ⟨m, hm⟩ := h
  rw [add_mul] at hm; omega

/-! ### Alternating extensions and Tonelli–Shanks polynomials revisited -/

/-- Alternating extension of $h \in E_d$ to $E_r$ ($d > 0$):
$n \mapsto (-1)^{\lfloor n / d \rfloor} h_{n \bmod d}$. -/
def alternatingExtend (r d : ℕ) (hd : 0 < d) (h : SignVec d) : SignVec r :=
  fun n ↦ (-1 : ℤˣ) ^ ((n : ℕ) / d) * h ⟨(n : ℕ) % d, Nat.mod_lt _ hd⟩

theorem alternatingExtend_def (r d : ℕ) (hd : 0 < d) (h : SignVec d) (n : Fin r) :
    alternatingExtend r d hd h n =
      (-1 : ℤˣ) ^ ((n : ℕ) / d) * h ⟨(n : ℕ) % d, Nat.mod_lt _ hd⟩ := by rfl

private theorem isAlternatingPeriodic_alternatingExtend {r d : ℕ} (hd_dvd : d ∣ r) (hd : 0 < d)
    (h : SignVec d) : IsAlternatingPeriodic d (alternatingExtend r d hd h) := by
  rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]; refine ⟨hd_dvd, hd, fun x y _ ↦ ?_⟩
  rw [alternatingExtend_def, alternatingExtend_def]; dsimp
  have hdiv : (d * (x : ℕ) + (y : ℕ)) / d = (x : ℕ) := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt y.isLt, add_zero]
  have hmod : (d * (x : ℕ) + (y : ℕ)) % d = (y : ℕ) := by
    rw [mul_comm d (x : ℕ), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
  simp only [hdiv, Nat.div_eq_of_lt y.isLt, pow_zero, one_mul]
  exact congrArg ((-1 : ℤˣ) ^ (x : ℕ) * h ·) (Fin.ext (hmod.trans (Nat.mod_eq_of_lt y.isLt).symm))

private theorem alternatingExtend_restrict {r d : ℕ} (hd : d ≤ r) {ε : SignVec r}
    (hper : IsAlternatingPeriodic d ε) :
    alternatingExtend r d
      (((isPeriodicUpToSign_def d _ ε).mp ((isAlternatingPeriodic_def d ε).mp hper)).2.1)
      (fun y : Fin d ↦ ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd⟩) = ε := by
  obtain ⟨hd_dvd, hd_pos, hblk⟩ :=
    (isPeriodicUpToSign_def d _ ε).mp ((isAlternatingPeriodic_def d ε).mp hper)
  have hdD : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
  funext n; rw [alternatingExtend_def]
  have hx_lt : (n : ℕ) / d < r / d :=
    (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hdD]; exact n.isLt)
  have h := hblk ⟨(n : ℕ) / d, hx_lt⟩ ⟨(n : ℕ) % d, Nat.mod_lt _ hd_pos⟩
    (by dsimp; have := Nat.div_add_mod (n : ℕ) d; omega)
  dsimp at h; exact h.symm.trans (congrArg ε (Fin.ext (Nat.div_add_mod (n : ℕ) d)))

private theorem restrict_alternatingExtend {r d : ℕ} (hd_pos : 0 < d) (hd : d ≤ r)
    (h : SignVec d) :
    (fun y : Fin d ↦ alternatingExtend r d hd_pos h ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd⟩) = h := by
  funext y; rw [alternatingExtend_def]; dsimp
  simp only [Nat.div_eq_of_lt y.isLt, pow_zero, one_mul]
  exact congrArg h (Fin.ext (Nat.mod_eq_of_lt y.isLt))

/-- For $r = 2^{s - 1} q$ ($q$ odd), $\varepsilon \in E_r$ is alternating periodic of order
$2^{s - 1}$ iff $a(\varepsilon) = 2^{s - 1}$. -/
theorem isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq {r s q : ℕ} (hq_odd : Odd q)
    (hr_eq : r = 2 ^ (s - 1) * q) (ε : SignVec r) :
    IsAlternatingPeriodic (2 ^ (s - 1)) ε ↔ alternatingOrder ε = 2 ^ (s - 1) := by
  have hr_pos : 0 < r := by rw [hr_eq]; have := hq_odd.pos; positivity
  have hr_div : r / 2 ^ (s - 1) = q := by rw [hr_eq, Nat.mul_div_cancel_left q (by positivity)]
  refine ⟨fun hper ↦ ?_, fun ha ↦ ha ▸ alternatingOrder_isAlternatingPeriodic hr_pos ε⟩
  have hneg := flipShiftPerm_pow_eq_neg_of_isAlternatingPeriodic (hr_div ▸ hq_odd) hper
  have hfix : (flipShiftPerm r ^ (2 * 2 ^ (s - 1))) ε = ε := by
    rw [two_mul, pow_add, Equiv.Perm.mul_apply, hneg, flipShiftPerm_pow_neg, hneg, neg_neg]
  have hdvd2 : flipShiftOrder ε ∣ 2 * 2 ^ (s - 1) := (flipShiftPerm_pow_eq_self_iff ε).mp hfix
  rw [flipShiftOrder_eq_two_mul_alternatingOrder hr_pos ε] at hdvd2
  obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd2
  have hdiv_a : r / alternatingOrder ε = t * q :=
    Nat.div_eq_of_eq_mul_right (alternatingOrder_pos hr_pos ε)
      (hr_eq.trans (by rw [ht, mul_assoc]))
  have ht_odd : Odd t := odd_of_odd_mul_left (hdiv_a ▸ odd_div_alternatingOrder hr_pos ε)
  have ht1 : t = 1 := (ht_odd.coprime_two_right.pow_right (s - 1)).eq_one_of_dvd
    ⟨alternatingOrder ε, by rw [ht, mul_comm]⟩
  rw [ht1, mul_one] at ht; exact ht.symm

private lemma prime_sub_one_helpers {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) :
    1 ≤ s ∧ (p - 1) / 2 = 2 ^ (s - 1) * q ∧ 0 < (p - 1) / 2 ∧ 2 * ((p - 1) / 2) = p - 1 := by
  obtain ⟨hr_pos, h2r, -, -⟩ := odd_prime_half hp
  have hs : 1 ≤ s := by
    rcases s with _ | s
    · obtain ⟨m, rfl⟩ := hq_odd; simp only [pow_zero, one_mul] at hp_eq; omega
    · omega
  have h2pow : 2 ^ s = 2 * 2 ^ (s - 1) := by rcases s with _ | s <;> [omega; simp [pow_succ']]
  refine ⟨hs, ?_, hr_pos, h2r⟩; rw [h2pow, mul_assoc] at hp_eq; omega

/-- Evaluation of `tonelliShanksPoly s q (γ ^ q) h` at $\gamma^{2(dx + y)}$ ($d = 2^{s - 1}$,
$0 \le y < d$). -/
theorem eval_tonelliShanksPoly_pow_two_mul {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ (p - 1)) (h : SignVec (2 ^ (s - 1))) (x : ℕ) {y : ℕ}
    (hy : y < 2 ^ (s - 1)) :
    (tonelliShanksPoly s q (γ ^ q) h).eval (γ ^ (2 * (2 ^ (s - 1) * x + y))) =
      signCast ((-1 : ℤˣ) ^ x * h ⟨y, hy⟩) * γ ^ (2 ^ (s - 1) * x + y) := by
  obtain ⟨hs, hr_eq, hr_pos, h2r⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  let d := 2 ^ (s - 1); let a : ZMod p := γ ^ (2 * (d * x + y))
  have h2pow : 2 ^ s = 2 * d := by rcases s with _ | s <;> [omega; simp [d, pow_succ']]
  have hp1_pos : 0 < p - 1 := by omega
  have hγ_ne : γ ≠ 0 := hγ.ne_zero hp1_pos.ne'
  have hζ_prim : IsPrimitiveRoot ((γ ^ q) ^ 2) d :=
    (hγ.pow hp1_pos (by rw [hp_eq, mul_comm])).pow (by positivity) h2pow
  have ha_mem : a ∈ cosetSquares p q ((γ ^ q) ^ 2) y := by
    rw [mem_cosetSquares, mem_quadraticResidues_iff]
    refine ⟨⟨pow_ne_zero _ hγ_ne, ⟨γ ^ (d * x + y), by dsimp [a]; ring⟩⟩, ?_⟩; dsimp [a]
    rw [← pow_mul, show 2 * (d * x + y) * q = (p - 1) * x + q * 2 * y by rw [hp_eq, h2pow]; ring,
      pow_add, pow_mul, hγ.pow_eq_one, one_pow, one_mul, pow_mul, pow_mul]
  rw [eval_tonelliShanksPoly_of_mem_cosetSquares hζ_prim rfl h ⟨y, hy⟩ ha_mem,
    minimalCosetPoly_def, eval_mul, eval_C, eval_pow, eval_X]
  have h2q : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨m, rfl⟩ := hq_odd; omega
  have hγr : γ ^ (d * q) = -1 := hr_eq ▸ primitiveRoot_two_mul_pow_eq_neg_one hr_pos (by rwa [h2r])
  have ha_pow : a ^ ((q + 1) / 2) = (-1 : ZMod p) ^ x * γ ^ (d * x + y) * (γ ^ q) ^ y := by
    dsimp [a]
    rw [← pow_mul, show 2 * (d * x + y) * ((q + 1) / 2) = (d * x + y) * (2 * ((q + 1) / 2)) by
        ring,
      h2q, show (d * x + y) * (q + 1) = (d * q) * x + (d * x + y) + q * y by ring,
      pow_add, pow_add, pow_mul, hγr, pow_mul]
  rw [ha_pow, signCast_mul, signCast_neg_one_pow]
  calc signCast (h ⟨y, hy⟩) * ((γ ^ q)⁻¹ ^ y * ((-1 : ZMod p) ^ x * γ ^ (d * x + y) * (γ ^ q) ^ y))
      = ((-1 : ZMod p) ^ x * signCast (h ⟨y, hy⟩) * γ ^ (d * x + y)) *
          ((γ ^ q)⁻¹ ^ y * (γ ^ q) ^ y) := by ring
    _ = (-1 : ZMod p) ^ x * signCast (h ⟨y, hy⟩) * γ ^ (d * x + y) := by
        rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero q hγ_ne), one_pow, mul_one]

/-- Modulo-$(X^r - 1)$ reduction of `tonelliShanksPoly s q (γ ^ q) h` equals
`fourierSquareRootPoly γ` at the alternating extension of $h$, for all odd $q \ge 1$. -/
theorem tonelliShanksPoly_mod_eq_fourierSquareRootPoly {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ (p - 1)) (h : SignVec (2 ^ (s - 1))) :
    tonelliShanksPoly s q (γ ^ q) h %ₘ (X ^ ((p - 1) / 2) - 1) =
      fourierSquareRootPoly γ
        (alternatingExtend ((p - 1) / 2) (2 ^ (s - 1)) (by positivity) h) := by
  obtain ⟨hr_pos, h2r, hr2, h2_ne⟩ := odd_prime_half hp
  let r := (p - 1) / 2; let P := tonelliShanksPoly s q (γ ^ q) h; let Q : (ZMod p)[X] := X ^ r - 1
  have hγ2 : IsPrimitiveRoot (γ ^ 2) r := hγ.pow (by omega) hr2
  have hQ_monic : Q.Monic := by simpa [Q] using monic_X_pow_sub_C (1 : ZMod p) hr_pos.ne'
  have hQ_deg : Q.degree = r := by simpa [Q] using degree_X_pow_sub_C hr_pos (1 : ZMod p)
  have hrem_deg : (P %ₘ Q).natDegree < r := by
    by_cases h0 : P %ₘ Q = 0
    · rw [h0, natDegree_zero]; exact hr_pos
    · exact (natDegree_lt_iff_degree_lt h0).mpr (hQ_deg ▸ degree_modByMonic_lt P hQ_monic)
  have heval_eq : ∀ n : Fin r, (P %ₘ Q).eval ((γ ^ 2) ^ (n : ℕ)) =
      signCast (alternatingExtend r (2 ^ (s - 1)) (by positivity) h n) * γ ^ (n : ℕ) := fun n ↦ by
    have hQ_eval : Q.eval ((γ ^ 2) ^ (n : ℕ)) = 0 := by
      simp only [Q, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm (n : ℕ) r, pow_mul, hγ2.pow_eq_one, one_pow, sub_self]
    have hdiv := congrArg (eval ((γ ^ 2) ^ (n : ℕ))) (modByMonic_add_div P Q)
    rw [eval_add, eval_mul, hQ_eval, zero_mul, add_zero] at hdiv
    have hev := eval_tonelliShanksPoly_pow_two_mul hp hq_odd hp_eq hγ h
      ((n : ℕ) / 2 ^ (s - 1)) (Nat.mod_lt (n : ℕ) (by positivity))
    rw [Nat.div_add_mod (n : ℕ) (2 ^ (s - 1)), pow_mul γ 2 (n : ℕ)] at hev
    rwa [hdiv, alternatingExtend_def]
  have hrem_sq : ComputesSquareRootsOn (subgroupNodes r (γ ^ 2)) (P %ₘ Q) := by
    rw [computesSquareRootsOn_iff]; intro a ha; obtain ⟨m, hm, rfl⟩ := mem_subgroupNodes.mp ha
    have hev := heval_eq ⟨m, hm⟩; dsimp at hev
    rw [hev, mul_pow, signCast_sq, one_mul, ← pow_mul, mul_comm m 2, pow_mul]
  obtain ⟨ε', hε'_eq, -⟩ := eq_fourierSquareRootPoly_of_eval hp hr_pos hγ2 hrem_sq hrem_deg
  have hε'_ext : ε' = alternatingExtend r (2 ^ (s - 1)) (by positivity) h := by
    funext n; have hev1 := congrArg (eval ((γ ^ 2) ^ (n : ℕ))) hε'_eq
    rw [heval_eq n, eval_fourierSquareRootPoly_pow hγ2] at hev1
    exact (signCast_injective h2_ne
      (mul_right_cancel₀ (pow_ne_zero _ (hγ.ne_zero (by omega))) hev1)).symm
  rwa [← hε'_ext]

/-- When $q \ge 3$, `tonelliShanksPoly s q (γ ^ q) h` equals `fourierSquareRootPoly γ` at the
alternating extension of $h$. -/
theorem tonelliShanksPoly_eq_fourierSquareRootPoly_of_three_le {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hp_eq : p - 1 = 2 ^ s * q) {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ (p - 1)) (h : SignVec (2 ^ (s - 1))) :
    tonelliShanksPoly s q (γ ^ q) h =
      fourierSquareRootPoly γ
        (alternatingExtend ((p - 1) / 2) (2 ^ (s - 1)) (by positivity) h) := by
  obtain ⟨hr_pos, -, -, -⟩ := odd_prime_half hp
  let r := (p - 1) / 2
  have hdeg_le := natDegree_tonelliShanksPoly_le hp hq_odd hp_eq (γ ^ q) h
  have hdeg_lt : (tonelliShanksPoly s q (γ ^ q) h).natDegree < r := by dsimp [r]; omega
  have hQ_monic : (X ^ r - 1 : (ZMod p)[X]).Monic :=
    by simpa using monic_X_pow_sub_C (1 : ZMod p) hr_pos.ne'
  have hQ_deg : (X ^ r - 1 : (ZMod p)[X]).degree = r :=
    by simpa using degree_X_pow_sub_C hr_pos (1 : ZMod p)
  have hmod : tonelliShanksPoly s q (γ ^ q) h %ₘ (X ^ r - 1) = tonelliShanksPoly s q (γ ^ q) h := by
    rw [modByMonic_eq_self_iff hQ_monic, hQ_deg]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg_lt)
  rw [← hmod]; exact tonelliShanksPoly_mod_eq_fourierSquareRootPoly hp hq_odd hp_eq hγ h

/-- Modulo-$(X^r - 1)$ characterization of Tonelli–Shanks polynomials via alternating order
$2^{s - 1}$, valid for all odd $q \ge 1$. -/
theorem exists_tonelliShanksPoly_mod_eq_iff_alternatingOrder {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ (p - 1)) (ε : SignVec ((p - 1) / 2)) :
    (∃ f ∈ tonelliShanksPolys p s q (γ ^ q),
      f %ₘ (X ^ ((p - 1) / 2) - 1) = fourierSquareRootPoly γ ε) ↔
      alternatingOrder ε = 2 ^ (s - 1) := by
  obtain ⟨-, hr_eq, hr_pos, h2r⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  let r := (p - 1) / 2; let d := 2 ^ (s - 1)
  have hd_dvd : d ∣ r := ⟨q, hr_eq⟩
  have hd_le : d ≤ r := Nat.le_of_dvd hr_pos hd_dvd
  have hγ2 : IsPrimitiveRoot (γ ^ 2) r := hγ.pow (by omega) (by rw [← h2r])
  rw [← isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq hq_odd hr_eq ε]
  refine ⟨fun ⟨f, hf_mem, hmod⟩ ↦ ?_, fun hper ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hf_mem
    rw [tonelliShanksPoly_mod_eq_fourierSquareRootPoly hp hq_odd hp_eq hγ h] at hmod
    rw [← fourierSquareRootPoly_injective hp hγ2 hmod]
    exact isAlternatingPeriodic_alternatingExtend hd_dvd (by positivity) h
  · let h : SignVec d := fun y ↦ ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd_le⟩
    refine ⟨tonelliShanksPoly s q (γ ^ q) h, mem_tonelliShanksPolys.mpr ⟨h, rfl⟩, ?_⟩
    rw [tonelliShanksPoly_mod_eq_fourierSquareRootPoly hp hq_odd hp_eq hγ h,
      alternatingExtend_restrict hd_le hper]

/-- For odd $q \ge 3$, $f_\varepsilon \in \mathrm{tonelliShanksPolys}\ p\ s\ q\ (\gamma^q)$ iff
$a(\varepsilon) = 2^{s - 1}$. -/
theorem mem_tonelliShanksPolys_fourierSquareRootPoly_iff {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hp_eq : p - 1 = 2 ^ s * q) {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ (p - 1)) (ε : SignVec ((p - 1) / 2)) :
    fourierSquareRootPoly γ ε ∈ tonelliShanksPolys p s q (γ ^ q) ↔
      alternatingOrder ε = 2 ^ (s - 1) := by
  rw [← exists_tonelliShanksPoly_mod_eq_iff_alternatingOrder hp hq_odd hp_eq hγ ε]
  have hmod : ∀ f ∈ tonelliShanksPolys p s q (γ ^ q), f %ₘ (X ^ ((p - 1) / 2) - 1) = f := by
    intro f hf; obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hf
    rw [tonelliShanksPoly_mod_eq_fourierSquareRootPoly hp hq_odd hp_eq hγ h,
      tonelliShanksPoly_eq_fourierSquareRootPoly_of_three_le hp hq_odd hq3 hp_eq hγ h]
  exact ⟨fun hf ↦ ⟨_, hf, hmod _ hf⟩, fun ⟨f, hf, heq⟩ ↦ (hmod f hf ▸ heq) ▸ hf⟩

/-- For odd $q \ge 3$, $f_\varepsilon \in \mathrm{tonelliShanksPolys}\ p\ s\ q\ (\gamma^q)$ iff
$\varepsilon$ is alternating periodic of order $2^{s - 1}$. -/
theorem mem_tonelliShanksPolys_fourierSquareRootPoly_iff_isAlternatingPeriodic {p s q : ℕ}
    [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hp_eq : p - 1 = 2 ^ s * q)
    {γ : ZMod p} (hγ : IsPrimitiveRoot γ (p - 1)) (ε : SignVec ((p - 1) / 2)) :
    fourierSquareRootPoly γ ε ∈ tonelliShanksPolys p s q (γ ^ q) ↔
      IsAlternatingPeriodic (2 ^ (s - 1)) ε := by
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  rw [mem_tonelliShanksPolys_fourierSquareRootPoly_iff hp hq_odd hq3 hp_eq hγ ε,
    isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq hq_odd hr_eq ε]

local instance instFactPrime5Alt : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- At $q = 1, p = 5$ ($s = 2, r = 2, \gamma = 2$), `tonelliShanksPoly 2 1 2 (fun _ ↦ 1)` equals
$4 X^2 + 2 X$ of degree $2 = r$, so it agrees with its degree-$1$ Fourier representative modulo
$X^2 - 1$ rather than identically in $\mathbb{F}_5[X]$. -/
theorem counterexample_tonelliShanks_unreduced_q_eq_one_p5 :
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ Odd 1 ∧ 5 - 1 = 2 ^ 2 * 1 ∧
      IsPrimitiveRoot (2 : ZMod 5) (5 - 1) ∧
      alternatingOrder (fun _ : Fin 2 ↦ (1 : ℤˣ)) = 2 ^ (2 - 1) ∧
      tonelliShanksPoly 2 1 (2 : ZMod 5) (fun _ ↦ 1) = 4 * X ^ 2 + 2 * X ∧
      (tonelliShanksPoly 2 1 (2 : ZMod 5) (fun _ ↦ 1)).natDegree = 2 ∧
      fourierSquareRootPoly (2 : ZMod 5) (fun _ : Fin 2 ↦ (1 : ℤˣ)) ∉
        tonelliShanksPolys 5 2 1 (2 : ZMod 5) ∧
      tonelliShanksPoly 2 1 (2 : ZMod 5) (fun _ ↦ 1) %ₘ (X ^ 2 - 1) =
        fourierSquareRootPoly (2 : ZMod 5) (fun _ : Fin 2 ↦ (1 : ℤˣ)) := by
  have hprim : IsPrimitiveRoot (2 : ZMod 5) 4 :=
    isPrimitiveRoot_of_pow_eq_one (2 : ZMod 5) 4 (by decide) (by decide) fun r hr1 hr2 ↦ by
      interval_cases r <;> decide
  have hmul23 : ((2 ^ (2 - 1) : ℕ) : ZMod 5) * 3 = 1 := by decide
  have hc2_val : (3 : ZMod 5) * ∑ x : Fin (2 ^ (2 - 1)), (2 : ZMod 5) ^ (x : ℕ) = 4 := by decide
  have hsub14 : (1 : ZMod 5) - 4 = 2 := by decide
  have hinv2 : ((2 ^ (2 - 1) : ℕ) : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right hmul23
  have hζ_prim : IsPrimitiveRoot ((2 : ZMod 5) ^ 2) (2 ^ (2 - 1)) := hprim.pow (by decide) rfl
  let ε₁ : SignVec 2 := fun _ ↦ 1
  have hper : IsAlternatingPeriodic 2 ε₁ := by
    rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
    refine ⟨dvd_rfl, by decide, fun x _ _ ↦ ?_⟩; fin_cases x; simp [ε₁]
  have ha : alternatingOrder ε₁ = 2 :=
    (isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq (s := 2) odd_one rfl ε₁).mp hper
  set f := tonelliShanksPoly 2 1 (2 : ZMod 5) (fun _ ↦ 1)
  have hdeg_ts : f.natDegree = 2 :=
    natDegree_tonelliShanksPoly_ones (by decide) odd_one (by decide) hζ_prim rfl
  have hts_eq : f = 4 * X ^ 2 + 2 * X := by
    have hc0 : f.coeff 0 = 0 :=
      coeff_tonelliShanksPoly_eq_zero_of_forall_ne (by decide) odd_one (by decide) (2 : ZMod 5)
        (fun _ ↦ 1) fun n hn ↦ by interval_cases n <;> decide
    have hc2 : f.coeff 2 = 4 := by
      have hm := coeff_tonelliShanksPoly_max_natDegree (by decide) odd_one (by decide) hζ_prim rfl
        (fun _ ↦ 1)
      simp only [show (5 - 1) / 2 - (1 - 1) / 2 = 2 by decide, hinv2, signCast_one, one_mul] at hm
      exact hm.trans hc2_val
    have hev1 : f.eval 1 = 1 := by
      simpa [f] using eval_tonelliShanksPoly_pow_two_mul (p := 5) (s := 2) (q := 1) (by decide)
        odd_one (by decide) hprim (fun _ ↦ 1) 0 (by decide : 0 < 2)
    have hf_sum : f = C (f.coeff 0) + C (f.coeff 1) * X + C (f.coeff 2) * X ^ 2 := by
      ext k; rcases k with _ | _ | _ | k <;>
        [simp; simp; simp; (rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp)]
    have hc1 : f.coeff 1 = 2 := by
      have he := congrArg (eval 1) hf_sum
      simp only [hev1, hc0, hc2, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow,
        mul_one, zero_add] at he
      calc f.coeff 1 = (f.coeff 1 + 4) - 4 := by ring
        _ = 1 - 4 := by rw [← he]
        _ = 2 := hsub14
    rw [hf_sum, hc0, hc1, hc2]; simp only [C_0, zero_add, map_ofNat]; ring
  have hmod_eq : f %ₘ (X ^ 2 - 1) = fourierSquareRootPoly (2 : ZMod 5) ε₁ := by
    have hm := tonelliShanksPoly_mod_eq_fourierSquareRootPoly (p := 5) (s := 2) (q := 1)
      (by decide) odd_one (by decide) hprim (fun _ ↦ 1)
    simp only [show (5 - 1) / 2 = 2 by decide, pow_one] at hm
    exact hm.trans (congrArg (fourierSquareRootPoly (2 : ZMod 5))
      (alternatingExtend_restrict (le_refl 2) hper))
  have hnot_mem : fourierSquareRootPoly (2 : ZMod 5) ε₁ ∉
      tonelliShanksPolys 5 2 1 (2 : ZMod 5) := by
    rw [mem_tonelliShanksPolys]; rintro ⟨h, hfeq⟩
    have hdeg_f := natDegree_fourierSquareRootPoly_lt (by decide) hζ_prim ε₁
    have hQ_monic : (X ^ 2 - 1 : (ZMod 5)[X]).Monic :=
      by simpa using monic_X_pow_sub_C (1 : ZMod 5) (by decide)
    have hQ_deg : (X ^ 2 - 1 : (ZMod 5)[X]).degree = ((2 : ℕ) : WithBot ℕ) := by
      rw [← C_1]; exact degree_X_pow_sub_C (by decide) 1
    have hmod_f : fourierSquareRootPoly (2 : ZMod 5) ε₁ %ₘ (X ^ 2 - 1) =
        fourierSquareRootPoly (2 : ZMod 5) ε₁ := by
      rw [modByMonic_eq_self_iff hQ_monic, hQ_deg]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg_f)
    have hm := tonelliShanksPoly_mod_eq_fourierSquareRootPoly (p := 5) (s := 2) (q := 1)
      (by decide) odd_one (by decide) hprim h
    simp only [show (5 - 1) / 2 = 2 by decide, pow_one] at hm; rw [hfeq, hmod_f] at hm
    have hh_eq : h = fun _ ↦ 1 := by
      rw [← restrict_alternatingExtend (by positivity : 0 < 2 ^ (2 - 1))
        (by decide : 2 ^ (2 - 1) ≤ (5 - 1) / 2) h,
        fourierSquareRootPoly_injective (by decide) hζ_prim hm.symm]
    rw [hh_eq] at hfeq; rw [← hfeq, hdeg_ts] at hdeg_f; omega
  exact ⟨by decide, by decide, odd_one, by decide, hprim, ha, hts_eq, hdeg_ts, hnot_mem, hmod_eq⟩

/-- Power relation `#(reducedSquareRootPolys p) = #(tonelliShanksPolys p s q τ) ^ q`. -/
theorem card_reducedSquareRootPolys_eq_card_tonelliShanksPolys_pow {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) :
    #(reducedSquareRootPolys p) = #(tonelliShanksPolys p s q τ) ^ q := by
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  rw [card_reducedSquareRootPolys hp, card_tonelliShanksPolys hp hq_odd hp_eq hζ hτ,
    ← pow_mul, hr_eq]

/-- Expansion of `tonelliShanksPoly s q τ h` over the admissible exponents
$k_t = \frac{q + 1}{2} + t q$ ($0 \le t < 2^{s - 1}$). -/
theorem tonelliShanksPoly_eq_sum_admissible {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) (τ : ZMod p) (h : SignVec (2 ^ (s - 1))) :
    tonelliShanksPoly s q τ h =
      ∑ t ∈ Finset.range (2 ^ (s - 1)),
        C ((tonelliShanksPoly s q τ h).coeff ((q + 1) / 2 + t * q)) *
          X ^ ((q + 1) / 2 + t * q) := by
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  have hmax : (2 ^ (s - 1) - 1) * q + (q + 1) / 2 = (p - 1) / 2 - (q - 1) / 2 := by
    rw [hr_eq]; obtain ⟨m, rfl⟩ := hq_odd
    have := Nat.sub_one_mul (2 ^ (s - 1)) (2 * m + 1)
    have : 2 * m + 1 ≤ 2 ^ (s - 1) * (2 * m + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  ext m; conv_rhs => rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases hex : ∃ t < 2 ^ (s - 1), m = (q + 1) / 2 + t * q
  · obtain ⟨t₀, ht₀, rfl⟩ := hex
    rw [Finset.sum_eq_single t₀]
    · simp
    · intro t _ hne
      have hmul_ne : (q + 1) / 2 + t₀ * q ≠ (q + 1) / 2 + t * q := fun heq ↦
        hne (Nat.eq_of_mul_eq_mul_right hq_odd.pos (by omega)).symm
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hmul_ne, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr ht₀) hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun t ht ↦ by
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (hex t (Finset.mem_range.mp ht)), mul_zero]]
    refine coeff_tonelliShanksPoly_eq_zero_of_forall_ne hp hq_odd hp_eq τ h fun n hn ↦ ?_
    have hs1 := (Nat.sub_mul (2 ^ (s - 1) - 1) n q).symm
    have hle : n * q ≤ (2 ^ (s - 1) - 1) * q := Nat.mul_le_mul_right q (by omega)
    rw [show (p - 1) / 2 - (q - 1) / 2 - n * q = (q + 1) / 2 + (2 ^ (s - 1) - 1 - n) * q by omega]
    exact hex (2 ^ (s - 1) - 1 - n) (by omega)

/-- Exact degree of `tonelliShanksPoly s q τ h` determined by the first nonvanishing top
admissible coefficient. -/
theorem natDegree_tonelliShanksPoly_of_top_vanishing {p s q ℓ : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) (τ : ZMod p) (h : SignVec (2 ^ (s - 1)))
    (hℓ : ℓ < 2 ^ (s - 1))
    (hvan : ∀ j < ℓ,
      (tonelliShanksPoly s q τ h).coeff ((q + 1) / 2 + (2 ^ (s - 1) - 1 - j) * q) = 0)
    (hne : (tonelliShanksPoly s q τ h).coeff ((q + 1) / 2 + (2 ^ (s - 1) - 1 - ℓ) * q) ≠ 0) :
    (tonelliShanksPoly s q τ h).natDegree = (q + 1) / 2 + (2 ^ (s - 1) - 1 - ℓ) * q ∧
      (q + 1) / 2 + (2 ^ (s - 1) - 1 - ℓ) * q = (p - 1) / 2 - (q - 1) / 2 - ℓ * q := by
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  have hident : (q + 1) / 2 + (2 ^ (s - 1) - 1 - ℓ) * q = (p - 1) / 2 - (q - 1) / 2 - ℓ * q := by
    rw [hr_eq]; obtain ⟨m, rfl⟩ := hq_odd
    have := Nat.sub_one_mul (2 ^ (s - 1)) (2 * m + 1)
    have := (Nat.sub_mul (2 ^ (s - 1) - 1) ℓ (2 * m + 1)).symm
    have : ℓ * (2 * m + 1) ≤ (2 ^ (s - 1) - 1) * (2 * m + 1) :=
      Nat.mul_le_mul_right (2 * m + 1) (by omega)
    have : 2 * m + 1 ≤ 2 ^ (s - 1) * (2 * m + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  refine ⟨le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm_gt ↦ ?_)
    (le_natDegree_of_ne_zero hne), hident⟩
  have hexpand := congrArg (fun P : (ZMod p)[X] ↦ P.coeff m)
    (tonelliShanksPoly_eq_sum_admissible hp hq_odd hp_eq τ h)
  rw [hexpand, ← lcoeff_apply, map_sum]; simp only [lcoeff_apply]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Finset.mem_range] at ht; rw [coeff_C_mul, coeff_X_pow]
  by_cases hmt : m = (q + 1) / 2 + t * q
  · subst hmt
    have hgt_t : 2 ^ (s - 1) - 1 - ℓ < t := (Nat.mul_lt_mul_right hq_odd.pos).mp (by omega)
    have hc0 := hvan (2 ^ (s - 1) - 1 - t) (by omega)
    rw [show 2 ^ (s - 1) - 1 - (2 ^ (s - 1) - 1 - t) = t by omega] at hc0; simp [hc0]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hmt, mul_zero]

/-- Cardinality, possible degrees, admissible monomial support, attainment of maximum degree, and
strict majority of maximum-degree polynomials in `tonelliShanksPolys`. -/
theorem tonelliShanks_main_theorem {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    (hτ : τ ^ 2 = ζ) :
    #(tonelliShanksPolys p s q τ) = 2 ^ (2 ^ (s - 1)) ∧
      (∀ f ∈ tonelliShanksPolys p s q τ, ∃ n < 2 ^ (s - 1),
        f.natDegree = (p - 1) / 2 - (q - 1) / 2 - n * q ∧
          f.natDegree = ((2 ^ s - 1) * p + 1) / 2 ^ (s + 1) - n * q) ∧
      (∀ f ∈ tonelliShanksPolys p s q τ, ∀ i : ℕ, f.coeff i ≠ 0 →
        ∃ n < 2 ^ (s - 1), i = (p - 1) / 2 - (q - 1) / 2 - n * q) ∧
      (∃ f ∈ tonelliShanksPolys p s q τ, f.natDegree = (p - 1) / 2 - (q - 1) / 2) ∧
      2 ^ (2 ^ (s - 1)) / 2 <
        #((tonelliShanksPolys p s q τ).filter
          fun f ↦ f.natDegree = (p - 1) / 2 - (q - 1) / 2) := by
  have hformula := sub_div_two_eq_mul_add_one_div_two_pow hp hq_odd hp_eq
  refine ⟨card_tonelliShanksPolys hp hq_odd hp_eq hζ hτ, ?_, ?_, ?_,
    majority_tonelliShanksPolys_max_natDegree hp hq_odd hp_eq hζ hτ⟩
  · intro f hf; obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hf
    obtain ⟨n, hn, hdeg⟩ := exists_natDegree_tonelliShanksPoly_eq hp hq_odd hp_eq hζ hτ h
    exact ⟨n, hn, hdeg, by rw [hdeg, hformula]⟩
  · intro f hf i hci; obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hf
    by_contra hall; push Not at hall
    exact hci (coeff_tonelliShanksPoly_eq_zero_of_forall_ne hp hq_odd hp_eq τ h hall)
  · exact ⟨tonelliShanksPoly s q τ (fun _ ↦ 1), mem_tonelliShanksPolys.mpr ⟨fun _ ↦ 1, rfl⟩,
      natDegree_tonelliShanksPoly_ones hp hq_odd hp_eq hζ hτ⟩

local instance instFactPrime41 : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- The all-ones Tonelli–Shanks polynomial
$26 X^{18} + 10 X^{13} + 11 X^8 + 36 X^3 \in \mathbb{F}_{41}[X]$ at $p = 41$. -/
noncomputable def example41AllOnesPoly : (ZMod 41)[X] :=
  26 * X ^ 18 + 10 * X ^ 13 + 11 * X ^ 8 + 36 * X ^ 3

theorem example41AllOnesPoly_def :
    example41AllOnesPoly = 26 * X ^ 18 + 10 * X ^ 13 + 11 * X ^ 8 + 36 * X ^ 3 := by rfl

/-- Explicit verification at $p = 41$ ($p - 1 = 2^3 \cdot 5$, $\tau = 6^5 = 27 \in \mathbb{F}_{41}$)
of the $16$-element Tonelli–Shanks family and the all-ones polynomial of degree $18$. -/
theorem example_5_21_p41 :
    #(tonelliShanksPolys 41 3 5 (27 : ZMod 41)) = 16 ∧
      tonelliShanksPoly 3 5 (27 : ZMod 41) (fun _ ↦ 1) = example41AllOnesPoly ∧
      example41AllOnesPoly.natDegree = 18 ∧
      ComputesSquareRoots example41AllOnesPoly := by
  have hζ32 : IsPrimitiveRoot (32 : ZMod 41) (2 ^ (3 - 1)) :=
    isPrimitiveRoot_of_pow_eq_one (32 : ZMod 41) (2 ^ (3 - 1)) (by decide) (by decide)
      fun r hr1 hr2 ↦ by interval_cases r <;> decide
  have hτ27 : (27 : ZMod 41) ^ 2 = 32 := by decide
  have hmul27 : (27 : ZMod 41) * 38 = 1 := by decide
  have hcoeff_y : ∀ y < 4, 26 * ((32 : ZMod 41) ^ y) ^ 3 + 10 * ((32 : ZMod 41) ^ y) ^ 2 +
      11 * (32 : ZMod 41) ^ y + 36 = (38 : ZMod 41) ^ y := fun y hy ↦ by
    interval_cases y <;> decide
  have hinv27 : (27 : ZMod 41)⁻¹ = 38 := inv_eq_of_mul_eq_one_right hmul27
  have hcard : #(tonelliShanksPolys 41 3 5 (27 : ZMod 41)) = 16 := by
    simpa using card_tonelliShanksPolys (p := 41) (s := 3) (q := 5) (by decide) (by decide)
      (by decide) hζ32 hτ27
  set fTS := tonelliShanksPoly 3 5 (27 : ZMod 41) (fun _ ↦ 1)
  have hfTS_deg : fTS.natDegree = 18 := by
    simpa [fTS] using natDegree_tonelliShanksPoly_ones (p := 41) (s := 3) (q := 5) (by decide)
      (by decide) (by decide) hζ32 hτ27
  have hfTS_sq : ComputesSquareRoots fTS :=
    computesSquareRoots_tonelliShanksPoly (by decide) (by decide) (by decide) hζ32 hτ27 (fun _ ↦ 1)
  have hex_deg_le : example41AllOnesPoly.natDegree ≤ 18 := by
    have hc : example41AllOnesPoly =
        C 26 * X ^ 18 + C 10 * X ^ 13 + C 11 * X ^ 8 + C 36 * X ^ 3 := by
      rw [example41AllOnesPoly_def]; simp [map_ofNat]
    rw [hc]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
        ((natDegree_C_mul_X_pow_le _ _).trans (by decide))))
        ((natDegree_C_mul_X_pow_le _ _).trans (by decide))))
      ((natDegree_C_mul_X_pow_le _ _).trans (by decide)))
  have heq_poly : fTS = example41AllOnesPoly := by
    by_contra hne
    have hdiff_ne : fTS - example41AllOnesPoly ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_deg : (fTS - example41AllOnesPoly).natDegree ≤ 18 :=
      (natDegree_sub_le _ _).trans (max_le (le_of_eq hfTS_deg) hex_deg_le)
    have heval_eq : ∀ a ∈ quadraticResidues (ZMod 41),
        (fTS - example41AllOnesPoly).eval a = 0 := by
      intro a ha
      rw [← biUnion_cosetSquares (p := 41) (s := 3) (q := 5) (by decide) (by decide) (by decide)
        hζ32, Finset.mem_biUnion] at ha
      obtain ⟨y, hy_mem, hay⟩ := ha; have hy : y < 4 := Finset.mem_range.mp hy_mem
      have hev1 := eval_tonelliShanksPoly_of_mem_cosetSquares (s := 3) hζ32 hτ27 (fun _ ↦ 1)
        ⟨y, hy⟩ hay
      simp only [signCast_one, one_mul, minimalCosetPoly_def, eval_mul, eval_C, eval_pow, eval_X,
        show (5 + 1) / 2 = 3 by decide, hinv27] at hev1
      have ha5 : a ^ 5 = (32 : ZMod 41) ^ y := (mem_cosetSquares.mp hay).2
      have hex_ev : example41AllOnesPoly.eval a = (26 * ((32 : ZMod 41) ^ y) ^ 3 +
          10 * ((32 : ZMod 41) ^ y) ^ 2 + 11 * (32 : ZMod 41) ^ y + 36) * a ^ 3 := by
        rw [example41AllOnesPoly_def]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
        calc 26 * a ^ 18 + 10 * a ^ 13 + 11 * a ^ 8 + 36 * a ^ 3
            = (26 * (a ^ 5) ^ 3 + 10 * (a ^ 5) ^ 2 + 11 * a ^ 5 + 36) * a ^ 3 := by ring
          _ = _ := by rw [ha5]
      rw [eval_sub, show fTS.eval a = (38 : ZMod 41) ^ y * a ^ 3 from hev1, hex_ev, hcoeff_y y hy,
        sub_self]
    have hroots : 20 ≤ (fTS - example41AllOnesPoly).natDegree :=
      (card_quadraticResidues_zmod (p := 41) (by decide)).symm.trans_le
        ((Multiset.card_le_card
          (Multiset.le_iff_subset (quadraticResidues (ZMod 41)).nodup |>.mpr
            fun a ha ↦ (mem_roots hdiff_ne).mpr (heval_eq a ha))).trans
          (Polynomial.card_roots' _))
    omega
  exact ⟨hcard, heq_poly, heq_poly ▸ hfTS_deg, heq_poly ▸ hfTS_sq⟩

/-! ### Heuristics, alternating families $\mathcal{F}_d$, counts $N(d)$, degrees, and orbits -/

/-- The family $\mathcal{F}_d = \{f_\varepsilon \in \mathcal{F}_{\mathrm{red}} :
a(\varepsilon) = d\}$. -/
noncomputable def altOrderFamily {p : ℕ} [Fact p.Prime] (ζ : ZMod p) (d : ℕ) :
    Finset (ZMod p)[X] :=
  ((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
    fun ε ↦ alternatingOrder ε = d).image (fourierSquareRootPoly ζ)

theorem altOrderFamily_def {p : ℕ} [Fact p.Prime] (ζ : ZMod p) (d : ℕ) :
    altOrderFamily ζ d =
      ((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
        fun ε ↦ alternatingOrder ε = d).image (fourierSquareRootPoly ζ) := by rfl

@[simp, grind =]
theorem mem_altOrderFamily {p d : ℕ} [Fact p.Prime] {ζ : ZMod p} {f : (ZMod p)[X]} :
    f ∈ altOrderFamily ζ d ↔
      ∃ ε : SignVec ((p - 1) / 2), alternatingOrder ε = d ∧ fourierSquareRootPoly ζ ε = f := by
  simp [altOrderFamily]

/-- Count $N_r(d) = \#\{\varepsilon \in E_r : a(\varepsilon) = d\}$ of length-$r$ sign vectors of
alternating order $d$. -/
noncomputable def altOrderCount (r d : ℕ) : ℕ :=
  #((Finset.univ : Finset (SignVec r)).filter fun ε ↦ alternatingOrder ε = d)

theorem altOrderCount_def (r d : ℕ) :
    altOrderCount r d =
      #((Finset.univ : Finset (SignVec r)).filter fun ε ↦ alternatingOrder ε = d) := by rfl

/-- Cardinality of `altOrderFamily ζ d` equals `altOrderCount ((p - 1) / 2) d`. -/
theorem card_altOrderFamily {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ZMod p}
    (hζ2 : IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2)) (d : ℕ) :
    #(altOrderFamily ζ d) = altOrderCount ((p - 1) / 2) d := by
  rw [altOrderFamily_def, altOrderCount_def,
    Finset.card_image_of_injOn (fourierSquareRootPoly_injective hp hζ2).injOn]

/-- Uniform single-coefficient vanishing heuristic $\mathbb{P}(c_k = 0) = \frac{1}{p} + O(2^{-r})$
across all odd primes $p$ and exponents $0 \le k < \frac{p - 1}{2}$. -/
def HeuristicH1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ζ : ZMod p),
    IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2) → ∀ k < (p - 1) / 2,
      |((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
          fun ε ↦ (fourierSquareRootPoly ζ ε).coeff k = 0) : ℕ) : ℝ) /
        (2 : ℝ) ^ ((p - 1) / 2) - 1 / (p : ℝ)| ≤ C / (2 : ℝ) ^ ((p - 1) / 2)

theorem heuristicH1_def :
    HeuristicH1 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ζ : ZMod p),
        IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2) → ∀ k < (p - 1) / 2,
          |((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
              fun ε ↦ (fourierSquareRootPoly ζ ε).coeff k = 0) : ℕ) : ℝ) /
            (2 : ℝ) ^ ((p - 1) / 2) - 1 / (p : ℝ)| ≤ C / (2 : ℝ) ^ ((p - 1) / 2) := by rfl

@[simp, grind =]
theorem heuristicH1_iff :
    HeuristicH1 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ζ : ZMod p),
        IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2) → ∀ k < (p - 1) / 2,
          |((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
              fun ε ↦ (fourierSquareRootPoly ζ ε).coeff k = 0) : ℕ) : ℝ) /
            (2 : ℝ) ^ ((p - 1) / 2) - 1 / (p : ℝ)| ≤ C / (2 : ℝ) ^ ((p - 1) / 2) := by rfl

/-- Approximate independence at tolerance $\delta$ of vanishing events for admissible coefficients
$k \equiv r - \frac{D - 1}{2} \pmod D$ ($D = r / d$) inside the non-empty family $\mathcal{F}_d$. -/
def HeuristicH2 {p : ℕ} [Fact p.Prime] (ζ : ZMod p) (d : ℕ) (δ : ℝ) : Prop :=
  (altOrderFamily ζ d).Nonempty ∧
    ∀ I : Finset ℕ,
      (∀ k ∈ I, k < (p - 1) / 2 ∧
        (((p - 1) / 2 / d : ℕ) : ℤ) ∣
          ((k : ℤ) - (((p - 1) / 2 - ((p - 1) / 2 / d - 1) / 2 : ℕ) : ℤ))) →
      |((#((altOrderFamily ζ d).filter fun f ↦ ∀ k ∈ I, f.coeff k = 0) : ℕ) : ℝ) /
          (#(altOrderFamily ζ d) : ℝ) -
        ∏ k ∈ I, ((#((altOrderFamily ζ d).filter fun f ↦ f.coeff k = 0) : ℕ) : ℝ) /
          (#(altOrderFamily ζ d) : ℝ)| ≤ δ

theorem heuristicH2_def {p : ℕ} [Fact p.Prime] (ζ : ZMod p) (d : ℕ) (δ : ℝ) :
    HeuristicH2 ζ d δ ↔
      (altOrderFamily ζ d).Nonempty ∧
        ∀ I : Finset ℕ,
          (∀ k ∈ I, k < (p - 1) / 2 ∧
            (((p - 1) / 2 / d : ℕ) : ℤ) ∣
              ((k : ℤ) - (((p - 1) / 2 - ((p - 1) / 2 / d - 1) / 2 : ℕ) : ℤ))) →
          |((#((altOrderFamily ζ d).filter fun f ↦ ∀ k ∈ I, f.coeff k = 0) : ℕ) : ℝ) /
              (#(altOrderFamily ζ d) : ℝ) -
            ∏ k ∈ I, ((#((altOrderFamily ζ d).filter fun f ↦ f.coeff k = 0) : ℕ) : ℝ) /
              (#(altOrderFamily ζ d) : ℝ)| ≤ δ := by rfl

@[simp, grind =]
theorem heuristicH2_iff {p : ℕ} [Fact p.Prime] {ζ : ZMod p} {d : ℕ} {δ : ℝ} :
    HeuristicH2 ζ d δ ↔
      (altOrderFamily ζ d).Nonempty ∧
        ∀ I : Finset ℕ,
          (∀ k ∈ I, k < (p - 1) / 2 ∧
            (((p - 1) / 2 / d : ℕ) : ℤ) ∣
              ((k : ℤ) - (((p - 1) / 2 - ((p - 1) / 2 / d - 1) / 2 : ℕ) : ℤ))) →
          |((#((altOrderFamily ζ d).filter fun f ↦ ∀ k ∈ I, f.coeff k = 0) : ℕ) : ℝ) /
              (#(altOrderFamily ζ d) : ℝ) -
            ∏ k ∈ I, ((#((altOrderFamily ζ d).filter fun f ↦ f.coeff k = 0) : ℕ) : ℝ) /
              (#(altOrderFamily ζ d) : ℝ)| ≤ δ := by rfl

/-- Naive uniform independence model $\mathbb{P}(c_i = 0\ \forall i \in I) = p^{-|I|}$ for finite
index sets $I \subseteq \{0, \dots, r - 1\}$. -/
def NaiveHeuristicHPrime {p : ℕ} [Fact p.Prime] (ζ : ZMod p) : Prop :=
  ∀ I : Finset ℕ, (∀ i ∈ I, i < (p - 1) / 2) →
    ((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
        fun ε ↦ ∀ i ∈ I, (fourierSquareRootPoly ζ ε).coeff i = 0) : ℕ) : ℝ) /
      (2 : ℝ) ^ ((p - 1) / 2) = ((p : ℝ) ^ (#I))⁻¹

theorem naiveHeuristicHPrime_def {p : ℕ} [Fact p.Prime] (ζ : ZMod p) :
    NaiveHeuristicHPrime ζ ↔
      ∀ I : Finset ℕ, (∀ i ∈ I, i < (p - 1) / 2) →
        ((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
            fun ε ↦ ∀ i ∈ I, (fourierSquareRootPoly ζ ε).coeff i = 0) : ℕ) : ℝ) /
          (2 : ℝ) ^ ((p - 1) / 2) = ((p : ℝ) ^ (#I))⁻¹ := by rfl

@[simp, grind =]
theorem naiveHeuristicHPrime_iff {p : ℕ} [Fact p.Prime] {ζ : ZMod p} :
    NaiveHeuristicHPrime ζ ↔
      ∀ I : Finset ℕ, (∀ i ∈ I, i < (p - 1) / 2) →
        ((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
            fun ε ↦ ∀ i ∈ I, (fourierSquareRootPoly ζ ε).coeff i = 0) : ℕ) : ℝ) /
          (2 : ℝ) ^ ((p - 1) / 2) = ((p : ℝ) ^ (#I))⁻¹ := by rfl

local instance instFactPrime11Alt : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The exact naive model `NaiveHeuristicHPrime` fails at $p = 11$ already on singletons
$I = \{0\}$ (since $2^5 = 32$ is not divisible by $11$). -/
theorem not_naiveHeuristicHPrime_p11 (ζ : ZMod 11) : ¬ NaiveHeuristicHPrime ζ := by
  intro hH
  have h0 := hH {0} (by decide)
  set m : ℕ := #((Finset.univ : Finset (SignVec ((11 - 1) / 2))).filter
    fun ε ↦ ∀ i ∈ ({0} : Finset ℕ), (fourierSquareRootPoly ζ ε).coeff i = 0)
  have hm_real : (m : ℝ) * 11 = 32 := by
    simp only [Finset.card_singleton, pow_one, show (11 - 1) / 2 = 5 by decide] at h0
    have hmul := congrArg (· * (32 * 11 : ℝ)) h0
    linarith [show ((m : ℝ) / (2 : ℝ) ^ 5) * (32 * 11 : ℝ) = (m : ℝ) * 11 by ring,
      show ((11 : ℝ)⁻¹) * (32 * 11 : ℝ) = 32 by norm_num]
  have hm_nat : m * 11 = 32 := by exact_mod_cast hm_real
  omega

/-- Vanishing of `coeff k` ($k < r$) coincides with `signedHalfSumZeroSet r ζ (1 - 2 * k)`. -/
theorem card_filter_coeff_eq_zero_eq_card_signedHalfSumZeroSet {p k : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hk : k < (p - 1) / 2) :
    #((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
        fun ε ↦ (fourierSquareRootPoly (ζ : ZMod p) ε).coeff k = 0) =
      #(signedHalfSumZeroSet ((p - 1) / 2) ζ (1 - 2 * (k : ℤ))) := by
  obtain ⟨hr_pos, -, hr2, -⟩ := odd_prime_half hp
  have hζ2 : IsPrimitiveRoot ((ζ : ZMod p) ^ 2) ((p - 1) / 2) := hζ.pow (by omega) hr2
  have hr_ne := natCast_ne_zero_of_isPrimitiveRoot hr_pos hζ2
  congr 1; ext ε
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_signedHalfSumZeroSet,
    coeff_fourierSquareRootPoly_units hr_pos hζ2 ε hk, mul_eq_zero, inv_eq_zero, hr_ne, false_or]

/-- Any bound $|p \cdot \#V_{r, 1 - 2k} - 2^r| \le p - 1$ implies
$|\mathbb{P}(c_k = 0) - 1/p| \le 1 / 2^r$. -/
theorem abs_prob_coeff_eq_zero_sub_inv_le {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1)) (hk : k < (p - 1) / 2)
    (hcount : |(p : ℤ) * (#(signedHalfSumZeroSet ((p - 1) / 2) ζ (1 - 2 * (k : ℤ))) : ℤ) -
      2 ^ ((p - 1) / 2)| ≤ p - 1) :
    |((#((Finset.univ : Finset (SignVec ((p - 1) / 2))).filter
          fun ε ↦ (fourierSquareRootPoly (ζ : ZMod p) ε).coeff k = 0) : ℕ) : ℝ) /
        (2 : ℝ) ^ ((p - 1) / 2) - 1 / (p : ℝ)| ≤ 1 / (2 : ℝ) ^ ((p - 1) / 2) := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((p - 1) / 2) := by positivity
  rw [card_filter_coeff_eq_zero_eq_card_signedHalfSumZeroSet hp hζ hk]
  set V : ℕ := #(signedHalfSumZeroSet ((p - 1) / 2) ζ (1 - 2 * (k : ℤ)))
  have hcount_r : |(p : ℝ) * (V : ℝ) - (2 : ℝ) ^ ((p - 1) / 2)| ≤ (p : ℝ) - 1 := by
    have : (|(p : ℤ) * (V : ℤ) - 2 ^ ((p - 1) / 2)| : ℝ) ≤ ((p : ℤ) - 1 : ℤ) := by
      exact_mod_cast hcount
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Int.cast_one] using this
  have hfrac : (V : ℝ) / (2 : ℝ) ^ ((p - 1) / 2) - 1 / (p : ℝ) =
      ((p : ℝ) * (V : ℝ) - (2 : ℝ) ^ ((p - 1) / 2)) / ((p : ℝ) * (2 : ℝ) ^ ((p - 1) / 2)) := by
    field_simp
  have hrhs : 1 / (2 : ℝ) ^ ((p - 1) / 2) * ((p : ℝ) * (2 : ℝ) ^ ((p - 1) / 2)) = (p : ℝ) := by
    field_simp
  rw [hfrac, abs_div, abs_of_pos (mul_pos hp_pos h2_pos),
    div_le_iff₀ (mul_pos hp_pos h2_pos), hrhs]; linarith

private lemma units_neg_one_pow_odd {q : ℕ} (hq : Odd q) : (-1 : ℤˣ) ^ q = -1 := by
  obtain ⟨m, rfl⟩ := hq
  rw [pow_add, pow_one, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul]

private theorem isAlternatingPeriodic_mul_of_odd {r ℓ q : ℕ} (hq_dvd : ℓ * q ∣ r) (hq_odd : Odd q)
    {ε : SignVec r} (hper : IsAlternatingPeriodic ℓ ε) : IsAlternatingPeriodic (ℓ * q) ε := by
  obtain ⟨hℓ_dvd, hℓ_pos, hblk⟩ :=
    (isPeriodicUpToSign_def ℓ _ ε).mp ((isAlternatingPeriodic_def ℓ ε).mp hper)
  have hℓr : ℓ * (r / ℓ) = r := Nat.mul_div_cancel' hℓ_dvd
  rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
  refine ⟨hq_dvd, Nat.mul_pos hℓ_pos hq_odd.pos, fun x y hxy ↦ ?_⟩
  have hy_eq : ℓ * ((y : ℕ) / ℓ) + (y : ℕ) % ℓ = (y : ℕ) := Nat.div_add_mod (y : ℕ) ℓ
  have hxy_eq : ℓ * (q * (x : ℕ) + (y : ℕ) / ℓ) + (y : ℕ) % ℓ = ℓ * q * (x : ℕ) + (y : ℕ) := by
    calc ℓ * (q * (x : ℕ) + (y : ℕ) / ℓ) + (y : ℕ) % ℓ
        = ℓ * q * (x : ℕ) + (ℓ * ((y : ℕ) / ℓ) + (y : ℕ) % ℓ) := by ring
      _ = ℓ * q * (x : ℕ) + (y : ℕ) := by rw [hy_eq]
  have hx'_lt : q * (x : ℕ) + (y : ℕ) / ℓ < r / ℓ := (Nat.mul_lt_mul_left hℓ_pos).mp (by
    have : ℓ * (q * (x : ℕ) + (y : ℕ) / ℓ) ≤ ℓ * q * (x : ℕ) + (y : ℕ) := by
      rw [← hxy_eq]; exact Nat.le_add_right _ _
    omega)
  have hy'_lt : (y : ℕ) / ℓ < r / ℓ := lt_of_le_of_lt (Nat.le_add_left _ _) hx'_lt
  have h1 := hblk ⟨q * (x : ℕ) + (y : ℕ) / ℓ, hx'_lt⟩ ⟨(y : ℕ) % ℓ, Nat.mod_lt _ hℓ_pos⟩
    (by dsimp; rw [hxy_eq]; exact hxy)
  have h2 := hblk ⟨(y : ℕ) / ℓ, hy'_lt⟩ ⟨(y : ℕ) % ℓ, Nat.mod_lt _ hℓ_pos⟩
    (by dsimp; rw [hy_eq]; exact lt_of_le_of_lt (Nat.le_add_left _ _) hxy)
  dsimp at h1 h2
  have hfin1 : (⟨ℓ * (q * (x : ℕ) + (y : ℕ) / ℓ) + (y : ℕ) % ℓ,
      by rw [hxy_eq]; exact hxy⟩ : Fin r) = ⟨ℓ * q * (x : ℕ) + (y : ℕ), hxy⟩ := Fin.ext hxy_eq
  have hfin2 : (⟨ℓ * ((y : ℕ) / ℓ) + (y : ℕ) % ℓ,
      by rw [hy_eq]; exact lt_of_le_of_lt (Nat.le_add_left _ _) hxy⟩ : Fin r) =
      ⟨(y : ℕ), lt_of_le_of_lt (Nat.le_add_left _ _) hxy⟩ := Fin.ext hy_eq
  rw [← hfin1, h1, ← hfin2, h2, pow_add, pow_mul, units_neg_one_pow_odd hq_odd, mul_assoc]

/-- Alternating extension from $E_d$ to $E_r$ ($d \mid r$, $r / d$ odd) preserves
`alternatingOrder`. -/
theorem alternatingOrder_alternatingExtend {r d : ℕ} (hd_dvd : d ∣ r) (hd_pos : 0 < d)
    (hodd : Odd (r / d)) (h : SignVec d) :
    alternatingOrder (alternatingExtend r d hd_pos h) = alternatingOrder h := by
  let ε := alternatingExtend r d hd_pos h; let ℓ := alternatingOrder h
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hodd
  have hd_le : d ≤ r := Nat.le_of_dvd hr_pos hd_dvd
  have hℓ_pos : 0 < ℓ := alternatingOrder_pos hd_pos h
  have hℓ_dvd : ℓ ∣ d := alternatingOrder_dvd hd_pos h
  have hq_odd : Odd (d / ℓ) := odd_div_alternatingOrder hd_pos h
  have hℓq : ℓ * (d / ℓ) = d := Nat.mul_div_cancel' hℓ_dvd
  have hdD : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
  have hrℓ_eq : r / ℓ = d / ℓ * (r / d) :=
    Nat.div_eq_of_eq_mul_right hℓ_pos (by rw [← mul_assoc, hℓq, hdD])
  have hper_ℓ : IsAlternatingPeriodic ℓ ε := by
    obtain ⟨-, -, hblk_h⟩ := (isPeriodicUpToSign_def ℓ _ h).mp
      ((isAlternatingPeriodic_def ℓ h).mp (alternatingOrder_isAlternatingPeriodic hd_pos h))
    rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
    refine ⟨hℓ_dvd.trans hd_dvd, hℓ_pos, fun x y hxy ↦ ?_⟩
    dsimp only [ε]; rw [alternatingExtend_def, alternatingExtend_def]; dsimp
    let a := (x : ℕ) / (d / ℓ); let b := (x : ℕ) % (d / ℓ)
    have hb_lt : b < d / ℓ := Nat.mod_lt _ hq_odd.pos
    have hx_ab : d / ℓ * a + b = (x : ℕ) := Nat.div_add_mod (x : ℕ) (d / ℓ)
    have hrem_lt : ℓ * b + (y : ℕ) < d := by
      have : ℓ * (b + 1) ≤ d := hℓq ▸ Nat.mul_le_mul_left ℓ hb_lt
      rw [mul_add, mul_one] at this; omega
    have hdecomp : ℓ * (x : ℕ) + (y : ℕ) = a * d + (ℓ * b + (y : ℕ)) := by
      calc ℓ * (x : ℕ) + (y : ℕ) = ℓ * (d / ℓ * a + b) + (y : ℕ) := by rw [hx_ab]
        _ = a * (ℓ * (d / ℓ)) + (ℓ * b + (y : ℕ)) := by ring
        _ = a * d + (ℓ * b + (y : ℕ)) := by rw [hℓq]
    have hdiv : (ℓ * (x : ℕ) + (y : ℕ)) / d = a := by
      rw [hdecomp, mul_comm a d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod : (ℓ * (x : ℕ) + (y : ℕ)) % d = ℓ * b + (y : ℕ) := by
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hy_d : (y : ℕ) < d := lt_of_lt_of_le y.isLt (Nat.le_of_dvd hd_pos hℓ_dvd)
    have hh_step := hblk_h ⟨b, hb_lt⟩ ⟨(y : ℕ), y.isLt⟩ hrem_lt; dsimp at hh_step
    rw [hdiv, show (⟨(ℓ * (x : ℕ) + (y : ℕ)) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
        ⟨ℓ * b + (y : ℕ), hrem_lt⟩ from Fin.ext hmod, hh_step, Nat.div_eq_of_lt hy_d, pow_zero,
      one_mul, show (⟨(y : ℕ) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = ⟨(y : ℕ), hy_d⟩ from
        Fin.ext (Nat.mod_eq_of_lt hy_d), ← mul_assoc, ← hx_ab, pow_add, pow_mul,
      units_neg_one_pow_odd hq_odd]
  have hle1 : alternatingOrder ε ≤ ℓ :=
    alternatingOrder_le_of_isAlternatingPeriodic hr_pos (hrℓ_eq ▸ hq_odd.mul hodd) hper_ℓ
  let m := alternatingOrder ε
  have hm_pos : 0 < m := alternatingOrder_pos hr_pos ε
  have hneg := flipShiftPerm_pow_eq_neg_of_isAlternatingPeriodic hodd
    (isAlternatingPeriodic_alternatingExtend hd_dvd hd_pos h)
  have hfix : (flipShiftPerm r ^ (2 * d)) ε = ε := by
    rw [two_mul, pow_add, Equiv.Perm.mul_apply, hneg, flipShiftPerm_pow_neg, hneg, neg_neg]
  have hm_dvd_d : m ∣ d := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    (flipShiftOrder_eq_two_mul_alternatingOrder hr_pos ε ▸
      (flipShiftPerm_pow_eq_self_iff ε).mp hfix)
  have hrm_eq : r / m = d / m * (r / d) :=
    Nat.div_eq_of_eq_mul_right hm_pos (by rw [← mul_assoc, Nat.mul_div_cancel' hm_dvd_d, hdD])
  have hm_odd_d : Odd (d / m) := odd_of_odd_mul_left (hrm_eq ▸ odd_div_alternatingOrder hr_pos ε)
  have hper_m_h : IsAlternatingPeriodic m h := by
    obtain ⟨-, -, hblk_ε⟩ := (isPeriodicUpToSign_def m _ ε).mp
      ((isAlternatingPeriodic_def m ε).mp (alternatingOrder_isAlternatingPeriodic hr_pos ε))
    rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
    refine ⟨hm_dvd_d, hm_pos, fun x y hxy ↦ ?_⟩
    have hx_lt : (x : ℕ) < r / m := (Nat.mul_lt_mul_left hm_pos).mp (by
      rw [Nat.mul_div_cancel' (alternatingOrder_dvd hr_pos ε)]
      exact (Nat.le_add_right _ _).trans_lt (lt_of_lt_of_le hxy hd_le))
    have hstep := hblk_ε ⟨(x : ℕ), hx_lt⟩ y (lt_of_lt_of_le hxy hd_le); dsimp at hstep
    have hrest := restrict_alternatingExtend hd_pos hd_le h
    have hr1 := congrFun hrest ⟨m * (x : ℕ) + (y : ℕ), hxy⟩
    have hr2 := congrFun hrest ⟨(y : ℕ), lt_of_le_of_lt (Nat.le_add_left _ _) hxy⟩
    dsimp at hr1 hr2; rwa [← hr1, ← hr2]
  exact le_antisymm hle1 (alternatingOrder_le_of_isAlternatingPeriodic hd_pos hm_odd_d hper_m_h)

/-- For $d \mid r$ ($d > 0$, $r / d$ odd) and $\ell \mid d$, `altOrderCount r ℓ =
altOrderCount d ℓ`. -/
theorem altOrderCount_eq_of_odd_div {r d ℓ : ℕ} (hd_dvd : d ∣ r) (hd_pos : 0 < d)
    (hodd : Odd (r / d)) (hℓ_dvd : ℓ ∣ d) : altOrderCount r ℓ = altOrderCount d ℓ := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hodd
  have hd_le : d ≤ r := Nat.le_of_dvd hr_pos hd_dvd
  have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ_dvd hd_pos
  have hℓq : ℓ * (d / ℓ) = d := Nat.mul_div_cancel' hℓ_dvd
  have hdD : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
  rw [altOrderCount_def, altOrderCount_def]
  by_cases hq_odd : Odd (d / ℓ)
  · symm
    refine Finset.card_bij (fun h _ ↦ alternatingExtend r d hd_pos h) (fun h hh ↦ ?_)
      (fun h₁ _ h₂ _ heq ↦ ?_) (fun ε hε ↦ ?_)
    · rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_univ _,
        (alternatingOrder_alternatingExtend hd_dvd hd_pos hodd h).trans hh.2⟩
    · rw [← restrict_alternatingExtend hd_pos hd_le h₁,
        ← restrict_alternatingExtend hd_pos hd_le h₂, heq]
    · have haε : alternatingOrder ε = ℓ := (Finset.mem_filter.mp hε).2
      have hper_d : IsAlternatingPeriodic d ε := hℓq ▸ isAlternatingPeriodic_mul_of_odd
        (hℓq.symm ▸ hd_dvd) hq_odd (haε ▸ alternatingOrder_isAlternatingPeriodic hr_pos ε)
      let h : SignVec d := fun y ↦ ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd_le⟩
      have hext : alternatingExtend r d hd_pos h = ε := alternatingExtend_restrict hd_le hper_d
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hext⟩
      rw [← alternatingOrder_alternatingExtend hd_dvd hd_pos hodd h, hext, haε]
  · have hrℓ_eq : r / ℓ = d / ℓ * (r / d) :=
      Nat.div_eq_of_eq_mul_right hℓ_pos (by rw [← mul_assoc, hℓq, hdD])
    have he1 : ((Finset.univ : Finset (SignVec r)).filter fun ε ↦ alternatingOrder ε = ℓ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ε _ ha ↦
        hq_odd (odd_of_odd_mul_left (hrℓ_eq ▸ ha ▸ odd_div_alternatingOrder hr_pos ε))
    have he2 : ((Finset.univ : Finset (SignVec d)).filter fun h ↦ alternatingOrder h = ℓ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun h _ ha ↦ hq_odd (ha ▸ odd_div_alternatingOrder hd_pos h)
    simp [he1, he2]

/-- Every positive length $d$ admits at least one sign vector of alternating order $d$:
`0 < altOrderCount d d`. -/
theorem altOrderCount_self_pos {d : ℕ} (hd : 0 < d) : 0 < altOrderCount d d := by
  rw [altOrderCount_def, Finset.card_pos]
  by_cases hd2 : d ≤ 2
  · interval_cases d
    · refine ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hpos := alternatingOrder_pos (by decide : 0 < 1) (fun _ : Fin 1 ↦ (1 : ℤˣ))
      have hle := Nat.le_of_dvd (by decide : 0 < 1)
        (alternatingOrder_dvd (by decide : 0 < 1) (fun _ : Fin 1 ↦ (1 : ℤˣ)))
      omega
    · refine ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hper2 : IsAlternatingPeriodic (2 ^ (2 - 1)) (fun _ : Fin 2 ↦ (1 : ℤˣ)) :=
        (isAlternatingPeriodic_def _ _).mpr ((isPeriodicUpToSign_def _ _ _).mpr
          ⟨dvd_rfl, by decide, fun x _ _ ↦ by fin_cases x; simp⟩)
      simpa using (isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq (s := 2) odd_one rfl
        (fun _ : Fin 2 ↦ (1 : ℤˣ))).mp hper2
  · let h : SignVec d := fun i ↦ if (i : ℕ) = 0 then -1 else 1
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let ℓ := alternatingOrder h
    have hℓ_pos : 0 < ℓ := alternatingOrder_pos hd h
    have hℓ_dvd : ℓ ∣ d := alternatingOrder_dvd hd h
    have hℓ_odd : Odd (d / ℓ) := odd_div_alternatingOrder hd h
    have hℓ_le : ℓ ≤ d := Nat.le_of_dvd hd hℓ_dvd
    by_contra hne
    have hlt : ℓ < d := lt_of_le_of_ne hℓ_le hne
    have hq_ge3 : 3 ≤ d / ℓ := by
      obtain ⟨m, hm⟩ := hℓ_odd
      have hq_gt1 : 1 < d / ℓ := by
        by_contra hle1
        have hmul := Nat.mul_div_cancel' hℓ_dvd
        have hq1 : d / ℓ = 1 := by omega
        rw [hq1, mul_one] at hmul; exact hne hmul
      omega
    have h2ℓ_lt : 2 * ℓ < d := by
      have hmul := Nat.mul_div_cancel' hℓ_dvd
      have h3ℓ : ℓ * 3 ≤ d := hmul ▸ Nat.mul_le_mul_left ℓ hq_ge3
      omega
    obtain ⟨-, -, hblk⟩ := (isPeriodicUpToSign_def ℓ _ h).mp
      ((isAlternatingPeriodic_def ℓ h).mp (alternatingOrder_isAlternatingPeriodic hd h))
    have hb2 := hblk ⟨2, by omega⟩ ⟨0, hℓ_pos⟩ (by dsimp; omega)
    dsimp [h] at hb2
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)] at hb2
    exact absurd hb2 (by decide)

/-- Whenever $d \mid \frac{p - 1}{2}$, $0 < d$, and $\frac{p - 1}{2} / d$ is odd, the family
`altOrderFamily ζ d` is non-empty. -/
theorem nonempty_altOrderFamily {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ZMod p}
    (hζ2 : IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2)) (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d)
    (hodd : Odd (((p - 1) / 2) / d)) : (altOrderFamily ζ d).Nonempty := by
  rw [← Finset.card_pos, card_altOrderFamily hp hζ2 d,
    altOrderCount_eq_of_odd_div hd_dvd hd_pos hodd dvd_rfl]
  exact altOrderCount_self_pos hd_pos

/-- Divisor-sum identity $\sum_{\ell \mid d} N(\ell) = 2^d$. -/
theorem sum_divisors_altOrderCount {d : ℕ} (hd : 0 < d) :
    ∑ ℓ ∈ d.divisors, altOrderCount d ℓ = 2 ^ d := by
  have hfib := Finset.card_eq_sum_card_fiberwise fun h (_ : h ∈ (Finset.univ : Finset (SignVec d)))
    ↦ Nat.mem_divisors.mpr ⟨alternatingOrder_dvd hd h, hd.ne'⟩
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card ℤˣ = 2 by decide] at hfib
  simpa only [altOrderCount_def] using hfib.symm

/-- Divisor-sum identity $\sum_{\ell \mid d} \#\mathcal{F}_\ell = 2^d$ for $d \mid r$ with $r / d$
odd. -/
theorem sum_divisors_card_altOrderFamily {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ζ : ZMod p}
    (hζ2 : IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2)) (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d)
    (hodd : Odd (((p - 1) / 2) / d)) : ∑ ℓ ∈ d.divisors, #(altOrderFamily ζ ℓ) = 2 ^ d := by
  rw [← sum_divisors_altOrderCount hd_pos]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
    rw [card_altOrderFamily hp hζ2 ℓ,
      altOrderCount_eq_of_odd_div hd_dvd hd_pos hodd (Nat.dvd_of_mem_divisors hℓ)]

/-- Trivial upper bound $N_r(\ell) \le 2^\ell$. -/
theorem altOrderCount_le_two_pow {r ℓ : ℕ} (hr : 0 < r) : altOrderCount r ℓ ≤ 2 ^ ℓ := by
  by_cases hvalid : 0 < ℓ ∧ ℓ ∣ r ∧ Odd (r / ℓ)
  · obtain ⟨hℓ_pos, hℓ_dvd, hℓ_odd⟩ := hvalid
    rw [altOrderCount_eq_of_odd_div hℓ_dvd hℓ_pos hℓ_odd dvd_rfl, altOrderCount_def]
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 by decide]
  · have hemp : ((Finset.univ : Finset (SignVec r)).filter fun ε ↦ alternatingOrder ε = ℓ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ε _ hε ↦ hvalid
        ⟨hε ▸ alternatingOrder_pos hr ε, hε ▸ alternatingOrder_dvd hr ε,
          hε ▸ odd_div_alternatingOrder hr ε⟩
    rw [altOrderCount_def, hemp, Finset.card_empty]; positivity

/-- Integer lower bound $N(d) \ge 2^d - \tau(d) 2^{\lfloor d / 2 \rfloor}$. -/
theorem altOrderCount_ge {d : ℕ} (hd : 0 < d) :
    (2 : ℤ) ^ d - (#(d.divisors) : ℤ) * (2 : ℤ) ^ (d / 2) ≤ (altOrderCount d d : ℤ) := by
  have hsum := sum_divisors_altOrderCount hd
  rw [← Nat.insert_self_properDivisors hd.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  have hprop_bound : ∑ ℓ ∈ d.properDivisors, altOrderCount d ℓ ≤
      #(d.properDivisors) * 2 ^ (d / 2) := by
    rw [← smul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun ℓ hℓ ↦ ?_
    obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hℓ
    have h2ℓ : 2 * ℓ ≤ d := by
      rcases k with _ | _ | k <;> [simp at hk; simp at hk; skip] <;> try omega
      calc 2 * ℓ = ℓ * 2 := by ring
        _ ≤ ℓ * (k + 2) := Nat.mul_le_mul_left ℓ (by omega)
        _ = d := hk.symm
    exact (altOrderCount_le_two_pow hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hcard_le : #(d.properDivisors) ≤ #(d.divisors) := by
    rw [← Nat.insert_self_properDivisors hd.ne']
    exact Finset.card_le_card (Finset.subset_insert _ _)
  have htot := hprop_bound.trans (Nat.mul_le_mul_right _ hcard_le)
  have hsum_z : (altOrderCount d d : ℤ) + (∑ ℓ ∈ d.properDivisors, altOrderCount d ℓ : ℕ) =
      (2 : ℤ) ^ d := by exact_mod_cast hsum
  have htot_z : ((∑ ℓ ∈ d.properDivisors, altOrderCount d ℓ : ℕ) : ℤ) ≤
      (#(d.divisors) : ℤ) * (2 : ℤ) ^ (d / 2) := by exact_mod_cast htot
  linarith

/-- Real-exponent lower bound $N(d) \ge 2^d - \tau(d) 2^{d / 2}$. -/
theorem altOrderCount_ge_real {d : ℕ} (hd : 0 < d) :
    (2 : ℝ) ^ d - (#(d.divisors) : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (altOrderCount d d : ℝ) := by
  have hz : (2 : ℝ) ^ d - (#(d.divisors) : ℝ) * (2 : ℝ) ^ (d / 2 : ℕ) ≤
      (altOrderCount d d : ℝ) := by exact_mod_cast altOrderCount_ge hd
  have h2 : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 2
  have hrpow : (2 : ℝ) ^ (d / 2 : ℕ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg #(d.divisors))
  linarith

/-- Exact count `altOrderCount (2 ^ k) (2 ^ k) = 2 ^ (2 ^ k)` at powers of $2$. -/
theorem altOrderCount_two_pow (k : ℕ) : altOrderCount (2 ^ k) (2 ^ k) = 2 ^ (2 ^ k) := by
  rw [altOrderCount_def, Finset.filter_eq_self.mpr fun h _ ↦ ?_, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 by decide]
  have hd_pos : 0 < 2 ^ k := by positivity
  have hmul := Nat.mul_div_cancel' (alternatingOrder_dvd hd_pos h)
  have hq1 : 2 ^ k / alternatingOrder h = 1 :=
    ((odd_div_alternatingOrder hd_pos h).coprime_two_right.pow_right k).eq_one_of_dvd
      ⟨alternatingOrder h, by rw [mul_comm, hmul]⟩
  rw [hq1, mul_one] at hmul; exact hmul

/-- Exact count $\#\mathcal{F}_{2^{s - 1}} = 2^{2^{s - 1}}$. -/
theorem card_altOrderFamily_two_pow {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ2 : IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2)) :
    #(altOrderFamily ζ (2 ^ (s - 1))) = 2 ^ (2 ^ (s - 1)) := by
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  have hr_div : (p - 1) / 2 / 2 ^ (s - 1) = q := by
    rw [hr_eq, Nat.mul_div_cancel_left q (by positivity)]
  rw [card_altOrderFamily hp hζ2,
    altOrderCount_eq_of_odd_div ⟨q, hr_eq⟩ (by positivity) (hr_div ▸ hq_odd) dvd_rfl,
    altOrderCount_two_pow]

/-- Admissible coefficient support in $\mathcal{F}_d$: if $D = r / d$ does not divide
$k - (r - \frac{D - 1}{2})$, then $f.\mathrm{coeff}\ k = 0$ for every $f \in \mathcal{F}_d$. -/
theorem coeff_eq_zero_of_mem_altOrderFamily {p d k : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d) (hodd : Odd (((p - 1) / 2) / d))
    {f : (ZMod p)[X]} (hf : f ∈ altOrderFamily (ζ : ZMod p) d)
    (hndvd : ¬(((((p - 1) / 2) / d : ℕ) : ℤ) ∣
      ((k : ℤ) - (((p - 1) / 2 - (((p - 1) / 2) / d - 1) / 2 : ℕ) : ℤ)))) :
    f.coeff k = 0 := by
  obtain ⟨hr_pos, -, hr2, -⟩ := odd_prime_half hp
  have hζ2 : IsPrimitiveRoot ((ζ : ZMod p) ^ 2) ((p - 1) / 2) := hζ.pow (by omega) hr2
  obtain ⟨ε, ha, rfl⟩ := mem_altOrderFamily.mp hf
  by_cases hk_lt : k < (p - 1) / 2
  · rw [coeff_fourierSquareRootPoly_units hr_pos hζ2 ε hk_lt]
    have hper : IsAlternatingPeriodic d ε := ha ▸ alternatingOrder_isAlternatingPeriodic hr_pos ε
    rw [signedHalfSum_of_isAlternatingPeriodic hp hζ hper hodd (Nat.le_of_dvd hr_pos hd_dvd)
      ⟨-(k : ℤ), by ring⟩]
    refine mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hdvd12 ↦ absurd ?_ hndvd)
    set r := (p - 1) / 2; set D := r / d
    have hdD : d * D = r := Nat.mul_div_cancel' hd_dvd
    have ⟨m, hm⟩ := hodd
    have hle : (D - 1) / 2 ≤ r :=
      ((Nat.div_le_self _ _).trans (Nat.sub_le D 1)).trans (hdD ▸ Nat.le_mul_of_pos_left D hd_pos)
    have hr_sub : ((r - (D - 1) / 2 : ℕ) : ℤ) = ((d : ℤ) - 1) * (D : ℤ) + ((m : ℤ) + 1) := by
      rw [Nat.cast_sub hle, show (D - 1) / 2 = m by omega, ← hdD]
      push_cast; rw [hm]; push_cast; ring
    have hD_z : (D : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    have h2diff : 2 * ((k : ℤ) - ((r - (D - 1) / 2 : ℕ) : ℤ)) =
        -(1 - 2 * (k : ℤ)) - (2 * (d : ℤ) - 1) * (D : ℤ) := by rw [hr_sub, hD_z]; ring
    exact (isCoprime_odd_two_int hodd).dvd_of_dvd_mul_left
      (h2diff ▸ dvd_sub (dvd_neg.mpr hdvd12) (dvd_mul_left _ _))
  · exact coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_fourierSquareRootPoly_lt hr_pos hζ2 ε) (not_lt.mp hk_lt))

/-- Every polynomial in $\mathcal{F}_d$ ($d \mid r$, $D = r / d$ odd) has degree of the form
$r - \frac{D - 1}{2} - n D$ for some $0 \le n \le d$. -/
theorem exists_natDegree_eq_of_mem_altOrderFamily {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d) (hodd : Odd (((p - 1) / 2) / d))
    {f : (ZMod p)[X]} (hf : f ∈ altOrderFamily (ζ : ZMod p) d) :
    ∃ n ≤ d,
      f.natDegree + n * (((p - 1) / 2) / d) = (p - 1) / 2 - (((p - 1) / 2) / d - 1) / 2 ∧
        f.natDegree = (p - 1) / 2 - (((p - 1) / 2) / d - 1) / 2 - n * (((p - 1) / 2) / d) := by
  obtain ⟨hr_pos, -, hr2, -⟩ := odd_prime_half hp
  have hζ2 : IsPrimitiveRoot ((ζ : ZMod p) ^ 2) ((p - 1) / 2) := hζ.pow (by omega) hr2
  obtain ⟨ε, -, hfeq⟩ := mem_altOrderFamily.mp hf
  have hf_ne : f ≠ 0 := hfeq ▸ fourierSquareRootPoly_ne_zero hr_pos hζ2 ε
  have hf_deg : f.natDegree < (p - 1) / 2 := hfeq ▸ natDegree_fourierSquareRootPoly_lt hr_pos hζ2 ε
  have hdvd : ((((p - 1) / 2) / d : ℕ) : ℤ) ∣
      ((f.natDegree : ℤ) - (((p - 1) / 2 - (((p - 1) / 2) / d - 1) / 2 : ℕ) : ℤ)) := by
    by_contra hndvd
    exact leadingCoeff_ne_zero.mpr hf_ne
      (coeff_eq_zero_of_mem_altOrderFamily hp hζ hd_dvd hd_pos hodd hf hndvd)
  set r := (p - 1) / 2; set D := r / d
  obtain ⟨q, hq⟩ := hdvd
  have hdD : d * D = r := Nat.mul_div_cancel' hd_dvd
  have hD_pos : 0 < D := hodd.pos
  have hsub_le : (D - 1) / 2 ≤ r :=
    ((Nat.div_le_self _ _).trans (Nat.sub_le D 1)).trans (hdD ▸ Nat.le_mul_of_pos_left D hd_pos)
  have hle_top : f.natDegree ≤ r - (D - 1) / 2 := by
    by_contra hgt; push Not at hgt
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : (f.natDegree : ℤ) - ((r - (D - 1) / 2 : ℕ) : ℤ) ≤ 0 :=
        hq ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D) (by omega)
      omega
    have hge_D : (D : ℤ) ≤ (f.natDegree : ℤ) - ((r - (D - 1) / 2 : ℕ) : ℤ) :=
      hq ▸ le_mul_of_one_le_right (Nat.cast_nonneg D) hq_pos
    rw [Nat.cast_sub hsub_le] at hge_D; omega
  let n : ℕ := (-q).toNat
  have hq_neg : 0 ≤ -q := by
    by_contra hneg
    have : 0 < (f.natDegree : ℤ) - ((r - (D - 1) / 2 : ℕ) : ℤ) :=
      hq ▸ mul_pos (Nat.cast_pos.mpr hD_pos) (by omega)
    omega
  have hn_eq : (f.natDegree : ℤ) + (n : ℤ) * (D : ℤ) = ((r - (D - 1) / 2 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hq_neg, neg_mul, mul_comm q (D : ℤ), ← hq]; ring
  have hn_nat : f.natDegree + n * D = r - (D - 1) / 2 := by exact_mod_cast hn_eq
  exact ⟨n, Nat.le_of_mul_le_mul_right (by rw [hdD]; omega) hD_pos, hn_nat, by omega⟩

/-- Strict index bound $n < d$ for the degree progression in $\mathcal{F}_d$ whenever
$r / d \ge 3$. -/
theorem exists_natDegree_lt_of_mem_altOrderFamily_of_three_le {p d : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d) (hodd : Odd (((p - 1) / 2) / d))
    (hD3 : 3 ≤ ((p - 1) / 2) / d) {f : (ZMod p)[X]} (hf : f ∈ altOrderFamily (ζ : ZMod p) d) :
    ∃ n < d,
      f.natDegree + n * (((p - 1) / 2) / d) = (p - 1) / 2 - (((p - 1) / 2) / d - 1) / 2 ∧
        f.natDegree = (p - 1) / 2 - (((p - 1) / 2) / d - 1) / 2 - n * (((p - 1) / 2) / d) := by
  obtain ⟨n, hn_le, hsum, hsub⟩ :=
    exists_natDegree_eq_of_mem_altOrderFamily hp hζ hd_dvd hd_pos hodd hf
  refine ⟨n, lt_of_le_of_ne hn_le fun hnd ↦ ?_, hsum, hsub⟩
  subst hnd; have : 0 < (p - 1) / 2 := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hD3
  rw [Nat.mul_div_cancel' hd_dvd] at hsum; omega

/-- Flip-shift iterates preserve membership in $\mathcal{F}_d$. -/
theorem mem_altOrderFamily_flipShiftPerm_zpow {p d : ℕ} [Fact p.Prime] (ζ : ZMod p) (n : ℤ)
    {ε : SignVec ((p - 1) / 2)} (ha : alternatingOrder ε = d) :
    fourierSquareRootPoly ζ ((flipShiftPerm ((p - 1) / 2) ^ n) ε) ∈ altOrderFamily ζ d :=
  mem_altOrderFamily.mpr ⟨_, (alternatingOrder_zpow n ε).trans ha, rfl⟩

/-- The flip-shift orbit of $\varepsilon$ ($a(\varepsilon) = d$) yields $2 d$ distinct polynomials
in $\mathcal{F}_d$. -/
theorem card_image_flipShiftOrbit_fourierSquareRootPoly {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : ZMod p} (hζ2 : IsPrimitiveRoot (ζ ^ 2) ((p - 1) / 2))
    {ε : SignVec ((p - 1) / 2)} (ha : alternatingOrder ε = d) :
    #((flipShiftOrbit ε).image (fourierSquareRootPoly ζ)) = 2 * d := by
  obtain ⟨hr_pos, -, -, -⟩ := odd_prime_half hp
  rw [Finset.card_image_of_injOn (fourierSquareRootPoly_injective hp hζ2).injOn,
    ← flipShiftOrder_def, flipShiftOrder_eq_two_mul_alternatingOrder hr_pos ε, ha]

/-- Flip-shift iterates preserve `natDegree` of `fourierSquareRootPoly`. -/
theorem natDegree_fourierSquareRootPoly_flipShiftPerm_zpow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1)) (n : ℤ)
    (ε : SignVec ((p - 1) / 2)) :
    (fourierSquareRootPoly (ζ : ZMod p) ((flipShiftPerm ((p - 1) / 2) ^ n) ε)).natDegree =
      (fourierSquareRootPoly (ζ : ZMod p) ε).natDegree := by
  obtain ⟨-, h2r, -, -⟩ := odd_prime_half hp
  have hζ2r : IsPrimitiveRoot (ζ : ZMod p) (2 * ((p - 1) / 2)) := by rwa [h2r]
  have hle : ∀ (m : ℕ),
      (fourierSquareRootPoly (ζ : ZMod p) ((flipShiftPerm ((p - 1) / 2) ^ n) ε)).natDegree ≤ m ↔
        (fourierSquareRootPoly (ζ : ZMod p) ε).natDegree ≤ m := fun m ↦ by
    rw [natDegree_fourierSquareRootPoly_le_iff hp hζ _ m,
      natDegree_fourierSquareRootPoly_le_iff hp hζ ε m,
      mem_signedHalfSumJointZeroSet_zpow_flipShiftPerm_iff hζ2r
        (fun _ hz ↦ odd_of_mem_highDegreeOddIndices hz) n ε]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Every alternating-order family $\mathcal{F}_d$ has cardinality divisible by $2 d$. -/
theorem two_mul_dvd_card_altOrderFamily {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1)) :
    2 * d ∣ #(altOrderFamily (ζ : ZMod p) d) := by
  obtain ⟨hr_pos, h2r, hr2, -⟩ := odd_prime_half hp
  let r := (p - 1) / 2
  have hζ2 : IsPrimitiveRoot ((ζ : ZMod p) ^ 2) r := hζ.pow (by omega) hr2
  have huniv : signedHalfSumJointZeroSet r ζ (∅ : Set ℤ) = Finset.univ := by
    ext ε; simp [mem_signedHalfSumJointZeroSet]
  rw [card_altOrderFamily hp hζ2 d, altOrderCount_def, ← huniv]
  exact two_mul_dvd_card_signedHalfSumJointZeroSet_filter_alternatingOrder hr_pos (by rwa [h2r])
    (by simp) d

/-- Identification $\mathcal{F}_{2^{s - 1}} = \mathrm{tonelliShanksPolys}\ p\ s\ q\ (\gamma^q)$
when $q \ge 3$. -/
theorem altOrderFamily_two_pow_eq_tonelliShanksPolys {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hp_eq : p - 1 = 2 ^ s * q) {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ (p - 1)) :
    altOrderFamily γ (2 ^ (s - 1)) = tonelliShanksPolys p s q (γ ^ q) := by
  ext f; rw [mem_altOrderFamily]
  refine ⟨fun ⟨ε, ha, hfe⟩ ↦ hfe ▸
    (mem_tonelliShanksPolys_fourierSquareRootPoly_iff hp hq_odd hq3 hp_eq hγ ε).mpr ha,
    fun hf ↦ ?_⟩
  obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hf
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  refine ⟨alternatingExtend ((p - 1) / 2) (2 ^ (s - 1)) (by positivity) h,
    (isAlternatingPeriodic_two_pow_iff_alternatingOrder_eq hq_odd hr_eq _).mp
      (isAlternatingPeriodic_alternatingExtend ⟨q, hr_eq⟩ (by positivity) h),
    (tonelliShanksPoly_eq_fourierSquareRootPoly_of_three_le hp hq_odd hq3 hp_eq hγ h).symm⟩

/-- Tonelli–Shanks degrees lie in the progression $r - \frac{q - 1}{2} - n q$
($0 \le n < 2^{s - 1}$). -/
theorem tonelliShanks_degrees_progression {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    (hτ : τ ^ 2 = ζ) {f : (ZMod p)[X]} (hf : f ∈ tonelliShanksPolys p s q τ) :
    ∃ n < 2 ^ (s - 1),
      f.natDegree + n * q = (p - 1) / 2 - (q - 1) / 2 ∧
        f.natDegree = (p - 1) / 2 - (q - 1) / 2 - n * q := by
  obtain ⟨-, hr_eq, -, -⟩ := prime_sub_one_helpers hp hq_odd hp_eq
  obtain ⟨h, rfl⟩ := mem_tonelliShanksPolys.mp hf
  obtain ⟨n, hn, hdeg⟩ := exists_natDegree_tonelliShanksPoly_eq hp hq_odd hp_eq hζ hτ h
  have hle : n * q ≤ (p - 1) / 2 - (q - 1) / 2 := by
    rw [hr_eq]; obtain ⟨m, rfl⟩ := hq_odd
    have := Nat.mul_le_mul_right (2 * m + 1) (by omega : n ≤ 2 ^ (s - 1) - 1)
    have := Nat.sub_one_mul (2 ^ (s - 1)) (2 * m + 1)
    have : 2 * m + 1 ≤ 2 ^ (s - 1) * (2 * m + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  exact ⟨n, hn, by omega, hdeg⟩

end Papers.arxiv_2511_22881
