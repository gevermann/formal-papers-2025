module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Basic Balls-and-Bins Quantities and Monotonicity in `n`

This module defines the combinatorial balls-and-bins quantities from Section 3 and Appendix A
of `arXiv:2511.16656` (v2), connects them to `TauCeti.Probability.multinomialMeasure`, and proves
the basic pigeonhole lower bound (`fact:W-ez`) as well as monotonicity of `W(q, n)` in the
number of balls `n`.

## Main definitions and results

* `Papers.arxiv_2511_16656.binLoad`: number of balls in bin `i` under assignment `f`.
* `Papers.arxiv_2511_16656.maxBinLoad`: maximum load `M_{q,n}(f)` across all `q` bins.
* `Papers.arxiv_2511_16656.ballsBinsMax`: expected maximum load `𝔼 M_{q,n}`.
* `Papers.arxiv_2511_16656.ballsBinsNormalized`: normalized expectation `W(q,n) = 𝔼 M_{q,n} / n`.
* `Papers.arxiv_2511_16656.multinomialMaxExp`: `M(p) = 𝔼[max_i X_i]` for `X ~ Mult(n; p)`.
* `Papers.arxiv_2511_16656.ballsBinsMax_eq_multinomialMaxExp`: bridge between `ballsBinsMax`
  and `multinomialMaxExp` on `uniformStdSimplex`.
* `Papers.arxiv_2511_16656.fact_W_ez`: lower bound `max (1 / q) (1 / n) ≤ W(q, n)`.
* `Papers.arxiv_2511_16656.ballsBinsMax_succ_sub`: exact ball-removal identity for
  `𝔼 M_{q, n+1} - 𝔼 M_{q, n}`.
* `Papers.arxiv_2511_16656.ballsBinsNormalized_antitone_right` and
  `Papers.arxiv_2511_16656.ballsBinsNormalized_mono_right`: `W(q, n)` is decreasing in `n`.
-/

namespace Papers.arxiv_2511_16656

public section

open Convexity MeasureTheory TauCeti.Probability

/-! ### Bin loads and maximum load -/

/-- Number of balls placed into bin `i : Fin q` by an assignment `f : Fin n → Fin q`. -/
def binLoad {q n : ℕ} (f : Fin n → Fin q) (i : Fin q) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ f j = i).card

/-- Defining formula for `binLoad`. -/
@[simp]
theorem binLoad_def {q n : ℕ} (f : Fin n → Fin q) (i : Fin q) :
    binLoad f i = (Finset.univ.filter fun j : Fin n ↦ f j = i).card := (rfl)

/-- The bin loads of any ball-to-bin assignment sum to the total number of balls `n`. -/
theorem sum_binLoad {q n : ℕ} (f : Fin n → Fin q) : ∑ i : Fin q, binLoad f i = n := by
  simp only [binLoad_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- Each individual bin load is at most the total number of balls `n`. -/
theorem binLoad_le {q n : ℕ} (f : Fin n → Fin q) (i : Fin q) : binLoad f i ≤ n := by
  rw [binLoad_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Maximum bin load `max_{i ∈ Fin q} |f⁻¹(i)|` for `f : Fin n → Fin q`
(equal to `0` when `q = 0`). -/
def maxBinLoad {q n : ℕ} (f : Fin n → Fin q) : ℕ :=
  Finset.univ.sup (binLoad f)

/-- Defining formula for `maxBinLoad`. -/
theorem maxBinLoad_def {q n : ℕ} (f : Fin n → Fin q) :
    maxBinLoad f = Finset.univ.sup (binLoad f) := (rfl)

/-- Every bin load is bounded above by `maxBinLoad f`. -/
theorem binLoad_le_maxBinLoad {q n : ℕ} (f : Fin n → Fin q) (i : Fin q) :
    binLoad f i ≤ maxBinLoad f :=
  Finset.le_sup (Finset.mem_univ i)

/-- The maximum bin load is at most the total number of balls `n`. -/
theorem maxBinLoad_le {q n : ℕ} (f : Fin n → Fin q) : maxBinLoad f ≤ n :=
  Finset.sup_le fun i _ ↦ binLoad_le f i

/-- When `1 ≤ q`, some bin attains the maximum load `maxBinLoad f`. -/
theorem exists_binLoad_eq_maxBinLoad {q n : ℕ} (hq : 1 ≤ q) (f : Fin n → Fin q) :
    ∃ i : Fin q, binLoad f i = maxBinLoad f := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin q))
    Finset.univ_nonempty (binLoad f)
  exact ⟨i, hi.symm⟩

/-- When at least one ball is thrown (`1 ≤ n`), the maximum bin load is at least `1`. -/
theorem one_le_maxBinLoad {q n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin q) :
    1 ≤ maxBinLoad f := by
  have hj : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n ↦ f j = f ⟨0, hn⟩) := by
    simp
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, hj⟩)).trans
    (binLoad_le_maxBinLoad f (f ⟨0, hn⟩))

/-- Pigeonhole lower bound: when `1 ≤ q`, the maximum bin load is at least `n / q`. -/
theorem div_le_maxBinLoad {q n : ℕ} (hq : 1 ≤ q) (f : Fin n → Fin q) :
    (n : ℝ) / q ≤ (maxBinLoad f : ℝ) := by
  have hqpos : (0 : ℝ) < q := by positivity
  rw [div_le_iff₀ hqpos]
  have hsum : (n : ℝ) = ∑ i : Fin q, (binLoad f i : ℝ) := by
    exact_mod_cast (sum_binLoad f).symm
  calc
    (n : ℝ) = ∑ i : Fin q, (binLoad f i : ℝ) := hsum
    _ ≤ ∑ _i : Fin q, (maxBinLoad f : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact_mod_cast binLoad_le_maxBinLoad f i
    _ = (maxBinLoad f : ℝ) * q := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Expected maximum bin load `𝔼 M_{q,n}` and normalized quantity `W(q,n)` -/

/-- Expected maximum load `𝔼 M_{q, n}` when throwing `n` balls uniformly and independently
into `q` bins. -/
noncomputable def ballsBinsMax (q n : ℕ) : ℝ :=
  (∑ f : Fin n → Fin q, (maxBinLoad f : ℝ)) / (q : ℝ) ^ n

/-- Defining formula for `ballsBinsMax`. -/
theorem ballsBinsMax_def (q n : ℕ) :
    ballsBinsMax q n = (∑ f : Fin n → Fin q, (maxBinLoad f : ℝ)) / (q : ℝ) ^ n := (rfl)

/-- `ballsBinsMax q n` is always nonnegative. -/
theorem ballsBinsMax_nonneg (q n : ℕ) : 0 ≤ ballsBinsMax q n := by
  rw [ballsBinsMax_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- With `0` balls, the expected maximum load is `0`. -/
theorem ballsBinsMax_zero_right (q : ℕ) : ballsBinsMax q 0 = 0 := by
  rw [ballsBinsMax_def]
  have hzero : ∀ f : Fin 0 → Fin q, maxBinLoad f = 0 := fun f ↦
    Nat.le_zero.mp (maxBinLoad_le f)
  simp [hzero]

/-- With `n = 1` ball and `1 ≤ q` bins, the expected maximum load is `1`. -/
theorem ballsBinsMax_one_right {q : ℕ} (hq : 1 ≤ q) : ballsBinsMax q 1 = 1 := by
  rw [ballsBinsMax_def]
  have hone : ∀ f : Fin 1 → Fin q, maxBinLoad f = 1 := fun f ↦
    le_antisymm (maxBinLoad_le f) (one_le_maxBinLoad (le_refl 1) f)
  have hqne : (q : ℝ) ≠ 0 := by positivity
  simp [hone, Finset.sum_const, hqne]

/-- With `q = 1` bin and `n` balls, the expected maximum load is `n`. -/
theorem ballsBinsMax_one_left (n : ℕ) : ballsBinsMax 1 n = n := by
  rw [ballsBinsMax_def]
  have hload : ∀ f : Fin n → Fin 1, maxBinLoad f = n := fun f ↦ by
    refine le_antisymm (maxBinLoad_le f) ?_
    calc
      n = ∑ i : Fin 1, binLoad f i := (sum_binLoad f).symm
      _ = binLoad f 0 := Fin.sum_univ_one _
      _ ≤ maxBinLoad f := binLoad_le_maxBinLoad f 0
  simp [hload]

/-- With `1 ≤ q` bins, the expected maximum load is at most `n`. -/
theorem ballsBinsMax_le_right {q n : ℕ} (hq : 1 ≤ q) : ballsBinsMax q n ≤ n := by
  rw [ballsBinsMax_def, div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ n)]
  calc
    ∑ f : Fin n → Fin q, (maxBinLoad f : ℝ)
      ≤ ∑ _f : Fin n → Fin q, (n : ℝ) := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        exact_mod_cast maxBinLoad_le f
    _ = (n : ℝ) * (q : ℝ) ^ n := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Normalized expected maximum load `W(q, n) = 𝔼 M_{q, n} / n`. -/
noncomputable def ballsBinsNormalized (q n : ℕ) : ℝ :=
  ballsBinsMax q n / (n : ℝ)

/-- Defining formula for `ballsBinsNormalized`. -/
theorem ballsBinsNormalized_def (q n : ℕ) :
    ballsBinsNormalized q n = ballsBinsMax q n / (n : ℝ) := (rfl)

/-- `ballsBinsNormalized q n` is always nonnegative. -/
theorem ballsBinsNormalized_nonneg (q n : ℕ) : 0 ≤ ballsBinsNormalized q n := by
  rw [ballsBinsNormalized_def]
  exact div_nonneg (ballsBinsMax_nonneg q n) (Nat.cast_nonneg n)

/-- For `1 ≤ q` and `1 ≤ n`, `W(q, n) ≤ 1`. -/
theorem ballsBinsNormalized_le_one {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ballsBinsNormalized q n ≤ 1 := by
  rw [ballsBinsNormalized_def, div_le_one (by positivity : (0 : ℝ) < n)]
  exact ballsBinsMax_le_right hq

/-- With `n = 1` ball and `1 ≤ q` bins, `W(q, 1) = 1`. -/
theorem ballsBinsNormalized_one_right {q : ℕ} (hq : 1 ≤ q) :
    ballsBinsNormalized q 1 = 1 := by
  rw [ballsBinsNormalized_def, ballsBinsMax_one_right hq]
  norm_num

/-- With `q = 1` bin and `1 ≤ n` balls, `W(1, n) = 1`. -/
theorem ballsBinsNormalized_one_left {n : ℕ} (hn : 1 ≤ n) :
    ballsBinsNormalized 1 n = 1 := by
  rw [ballsBinsNormalized_def, ballsBinsMax_one_left]
  exact div_self (by positivity)

/-! ### Bridge to `TauCeti.Probability.multinomialMeasure` -/

/-- Expected maximum coordinate `M(p) = 𝔼[max_{i} X_i]` for `X ~ Mult(n; p)`. -/
noncomputable def multinomialMaxExp (n : ℕ) {q : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin q)) : ℝ :=
  ∫ k, ((Finset.univ.sup k : ℕ) : ℝ) ∂TauCeti.Probability.multinomialMeasure n p

/-- Defining formula for `multinomialMaxExp`. -/
theorem multinomialMaxExp_def (n : ℕ) {q : ℕ} (p : Convexity.StdSimplex NNReal (Fin q)) :
    multinomialMaxExp n p =
      ∫ k, ((Finset.univ.sup k : ℕ) : ℝ) ∂TauCeti.Probability.multinomialMeasure n p := (rfl)

/-- Finite-sum expansion of `M(p)` over the count antidiagonal. -/
theorem multinomialMaxExp_eq_sum (n : ℕ) {q : ℕ} (p : Convexity.StdSimplex NNReal (Fin q)) :
    multinomialMaxExp n p =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        TauCeti.Probability.multinomialWeightReal p.weights k *
          ((Finset.univ.sup k : ℕ) : ℝ) := by
  rw [multinomialMaxExp_def, TauCeti.Probability.integral_multinomialMeasure]
  simp_rw [smul_eq_mul]
  congr
  exact Subsingleton.elim _ _

/-- The uniform distribution on `Fin q` as a point in the standard simplex `StdSimplex NNReal`. -/
noncomputable def uniformStdSimplex (q : ℕ) (hq : 1 ≤ q) :
    Convexity.StdSimplex NNReal (Fin q) where
  weights := Finsupp.onFinset Finset.univ (fun _ : Fin q ↦ (q : NNReal)⁻¹)
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg := zero_le
  total := by
    have hq0 : (q : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hq0]

/-- Every coordinate of `uniformStdSimplex q hq` has weight `(q : NNReal)⁻¹`. -/
@[simp]
theorem uniformStdSimplex_weights (q : ℕ) (hq : 1 ≤ q) (i : Fin q) :
    (uniformStdSimplex q hq).weights i = (q : NNReal)⁻¹ := (rfl)

private lemma binLoad_cons {q n : ℕ} (a : Fin q) (g : Fin n → Fin q) (i : Fin q) :
    binLoad (Fin.cons a g) i = binLoad g i + if a = i then 1 else 0 := by
  simp only [binLoad_def, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

private lemma sum_update_fin {q : ℕ} (k : Fin q → ℕ) (a : Fin q) (v : ℕ) :
    ∑ i : Fin q, Function.update k a v i + k a = v + ∑ i : Fin q, k i := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin q ↦ Function.update k a v i)
    (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ a)
  have hcongr : ∑ i ∈ Finset.univ.erase a, Function.update k a v i =
      ∑ i ∈ Finset.univ.erase a, k i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [Function.update_self, hcongr] at h1
  change v + ∑ i ∈ Finset.univ.erase a, k i = ∑ i : Fin q, Function.update k a v i at h1
  change k a + ∑ i ∈ Finset.univ.erase a, k i = ∑ i : Fin q, k i at h2
  omega

private lemma multinomial_succ_eq_sum_pred {q n : ℕ} (k : Fin q → ℕ)
    (hk : ∑ i : Fin q, k i = n + 1) :
    Nat.multinomial Finset.univ k =
      ∑ a : Fin q,
        if 0 < k a then Nat.multinomial Finset.univ (Function.update k a (k a - 1)) else 0 := by
  have hprod_pos : 0 < ∏ i : Fin q, Nat.factorial (k i) :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i)
  have hmul_pos : 0 < (n + 1) * ∏ i : Fin q, Nat.factorial (k i) :=
    Nat.mul_pos (Nat.succ_pos n) hprod_pos
  apply Nat.eq_of_mul_eq_mul_left hmul_pos
  rw [mul_assoc, Nat.multinomial_spec, hk, Finset.mul_sum]
  have hterm : ∀ a : Fin q,
      (n + 1) * (∏ i : Fin q, Nat.factorial (k i)) *
          (if 0 < k a then Nat.multinomial Finset.univ (Function.update k a (k a - 1)) else 0) =
        k a * Nat.factorial (n + 1) := by
    intro a
    by_cases ha : 0 < k a
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)]
      have hupdate_sum : ∑ i : Fin q, Function.update k a (k a - 1) i = n := by
        have hs := sum_update_fin k a (k a - 1)
        omega
      have hprod_fact :
          ∏ i : Fin q, Nat.factorial (k i) =
            k a * ∏ i : Fin q, Nat.factorial (Function.update k a (k a - 1) i) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Nat.factorial (k i)) (Finset.mem_univ a),
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ Nat.factorial (Function.update k a (k a - 1) i)) (Finset.mem_univ a)]
        have hcongr :
            ∏ i ∈ Finset.univ.erase a, Nat.factorial (Function.update k a (k a - 1) i) =
              ∏ i ∈ Finset.univ.erase a, Nat.factorial (k i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [Function.update_self, hcongr]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
        rw [hm, Nat.succ_sub_one, Nat.factorial_succ, mul_assoc]
      calc
        (n + 1) * (∏ i : Fin q, Nat.factorial (k i)) *
            Nat.multinomial Finset.univ (Function.update k a (k a - 1))
          = (n + 1) * k a *
              ((∏ i : Fin q, Nat.factorial (Function.update k a (k a - 1) i)) *
                Nat.multinomial Finset.univ (Function.update k a (k a - 1))) := by
            rw [hprod_fact]; ring
        _ = (n + 1) * k a * Nat.factorial n := by rw [Nat.multinomial_spec, hupdate_sum]
        _ = k a * ((n + 1) * Nat.factorial n) := by ring
        _ = k a * Nat.factorial (n + 1) := by rw [Nat.factorial_succ]
    · have hka : k a = 0 := Nat.eq_zero_of_not_pos ha
      simp [hka]
  simp_rw [hterm, ← Finset.sum_mul, hk]

private lemma sum_comp_binLoad {q : ℕ} (n : ℕ) (F : (Fin q → ℕ) → ℝ) :
    ∑ f : Fin n → Fin q, F (binLoad f) =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        (Nat.multinomial Finset.univ k : ℝ) * F k := by
  induction n generalizing F with
  | zero =>
    have hbin0 : ∀ f : Fin 0 → Fin q, binLoad f = 0 := fun f ↦ by
      ext i
      simp [binLoad_def]
    simp [hbin0, Nat.multinomial]
  | succ n ih =>
    have hsplit : ∑ f : Fin (n + 1) → Fin q, F (binLoad f) =
        ∑ p : Fin q × (Fin n → Fin q),
          F (Function.update (binLoad p.2) p.1 (binLoad p.2 p.1 + 1)) := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ Fin q)).symm _ _ fun f ↦ ?_
      have heq : binLoad f =
          Function.update (binLoad (Fin.tail f)) (f 0) (binLoad (Fin.tail f) (f 0) + 1) := by
        ext i
        have hf : f = Fin.cons (f 0) (Fin.tail f) := (Fin.cons_self_tail f).symm
        conv_lhs => rw [hf, binLoad_cons]
        by_cases h : i = f 0
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Fin.consEquiv_symm_apply, heq]
    rw [hsplit, Fintype.sum_prod_type]
    have hih : ∀ a : Fin q,
        ∑ g : Fin n → Fin q, F (Function.update (binLoad g) a (binLoad g a + 1)) =
          ∑ l ∈ Finset.piAntidiag Finset.univ n,
            (Nat.multinomial Finset.univ l : ℝ) * F (Function.update l a (l a + 1)) :=
      fun a ↦ ih (fun l ↦ F (Function.update l a (l a + 1)))
    simp_rw [hih, Finset.sum_comm (s := Finset.univ) (t := Finset.piAntidiag Finset.univ n)]
    rw [← Finset.sum_product']
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := Finset.piAntidiag Finset.univ n ×ˢ (Finset.univ : Finset (Fin q)))
      (t := Finset.piAntidiag Finset.univ (n + 1))
      (g := fun p : (Fin q → ℕ) × Fin q ↦ Function.update p.1 p.2 (p.1 p.2 + 1))
      (f := fun p : (Fin q → ℕ) × Fin q ↦
        (Nat.multinomial Finset.univ p.1 : ℝ) * F (Function.update p.1 p.2 (p.1 p.2 + 1)))
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hl, _⟩
        have hsuml : ∑ i : Fin q, p.1 i = n := (Finset.mem_piAntidiag.mp hl).1
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
        have hs := sum_update_fin p.1 p.2 (p.1 p.2 + 1)
        change ∑ i : Fin q, Function.update p.1 p.2 (p.1 p.2 + 1) i = n + 1
        omega)
    rw [← hfiber]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hksum : ∑ i : Fin q, k i = n + 1 := (Finset.mem_piAntidiag.mp hk).1
    have hfib :
        ∑ p ∈ (Finset.piAntidiag Finset.univ n ×ˢ (Finset.univ : Finset (Fin q))).filter
            (fun p ↦ Function.update p.1 p.2 (p.1 p.2 + 1) = k),
            (Nat.multinomial Finset.univ p.1 : ℝ) * F (Function.update p.1 p.2 (p.1 p.2 + 1)) =
          ∑ a : Fin q,
            if 0 < k a then
              (Nat.multinomial Finset.univ (Function.update k a (k a - 1)) : ℝ) * F k
            else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, heq⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ p.2, ?_⟩
        rw [← heq, Function.update_self]
        exact Nat.succ_pos _
      · intro p₁ hp₁ p₂ hp₂ h2
        rcases Finset.mem_filter.mp hp₁ with ⟨_, heq₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, heq₂⟩
        ext1
        · ext i
          by_cases hi : i = p₁.2
          · subst hi
            have h1 := congr_fun heq₁ p₁.2
            have h2' := congr_fun heq₂ p₁.2
            rw [← h2] at h2'
            simp only [Function.update_self] at h1 h2'
            omega
          · have h1 := congr_fun heq₁ i
            have h2' := congr_fun heq₂ i
            rw [Function.update_of_ne hi] at h1
            rw [← h2, Function.update_of_ne hi] at h2'
            exact h1.trans h2'.symm
        · exact h2
      · intro a ha
        have hka : 0 < k a := (Finset.mem_filter.mp ha).2
        refine ⟨(Function.update k a (k a - 1), a), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩,
            Finset.mem_univ a⟩, ?_⟩
        · have hs := sum_update_fin k a (k a - 1)
          change ∑ i : Fin q, Function.update k a (k a - 1) i = n
          omega
        · ext i
          by_cases hi : i = a
          · subst hi; simp [Nat.sub_add_cancel hka]
          · simp [hi]
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, heq⟩
        have hl : p.1 = Function.update k p.2 (k p.2 - 1) := by
          ext i
          by_cases hi : i = p.2
          · subst hi
            have hpe := congr_fun heq p.2
            simp only [Function.update_self] at hpe
            rw [Function.update_self]
            omega
          · have hpe := congr_fun heq i
            rw [Function.update_of_ne hi] at hpe
            rw [Function.update_of_ne hi, hpe]
        rw [heq, hl]
    rw [hfib]
    have hmult : (Nat.multinomial Finset.univ k : ℝ) =
        ∑ a : Fin q,
          if 0 < k a then
            (Nat.multinomial Finset.univ (Function.update k a (k a - 1)) : ℝ)
          else 0 := by
      exact_mod_cast multinomial_succ_eq_sum_pred k hksum
    rw [hmult, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring

/-- Canonical bridge: `ballsBinsMax q n` equals `multinomialMaxExp n (uniformStdSimplex q hq)`. -/
theorem ballsBinsMax_eq_multinomialMaxExp {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ballsBinsMax q n = multinomialMaxExp n (uniformStdSimplex q hq) := by
  rw [ballsBinsMax_def, multinomialMaxExp_eq_sum]
  have hsum := sum_comp_binLoad n (fun k : Fin q → ℕ ↦ ((Finset.univ.sup k : ℕ) : ℝ))
  change (∑ f : Fin n → Fin q, ((Finset.univ.sup (binLoad f) : ℕ) : ℝ)) / (q : ℝ) ^ n = _
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hksum : ∑ i : Fin q, k i = n := (Finset.mem_piAntidiag.mp hk).1
  rw [TauCeti.Probability.multinomialWeightReal_def]
  have hprod : ∏ i : Fin q, (((uniformStdSimplex q hq).weights i : NNReal) : ℝ) ^ k i =
      ((q : ℝ) ^ n)⁻¹ := by
    simp_rw [uniformStdSimplex_weights, NNReal.coe_inv, NNReal.coe_natCast,
      Finset.prod_pow_eq_pow_sum, hksum, inv_pow]
  rw [hprod, div_eq_mul_inv]
  ring

/-- Congruence version of permutation invariance for `multinomialMaxExp`:
if `p'` has weights `i ↦ p.weights (σ i)` for a permutation `σ`, then `M(p') = M(p)`. -/
theorem multinomialMaxExp_congr_perm (n : ℕ) {q : ℕ}
    (p p' : Convexity.StdSimplex NNReal (Fin q)) (σ : Equiv.Perm (Fin q))
    (h : ∀ i, p'.weights i = p.weights (σ i)) :
    multinomialMaxExp n p' = multinomialMaxExp n p := by
  rw [multinomialMaxExp_eq_sum, multinomialMaxExp_eq_sum]
  refine Finset.sum_bij (fun k _ i ↦ k (σ.symm i)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_piAntidiag] at hk ⊢
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    rw [← hk.1]
    exact Equiv.sum_comp σ.symm k
  · intro k₁ _ k₂ _ heq
    ext i
    have := congr_fun heq (σ i)
    simpa using this
  · intro l hl
    refine ⟨fun i ↦ l (σ i), ?_, ?_⟩
    · rw [Finset.mem_piAntidiag] at hl ⊢
      refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
      rw [← hl.1]
      exact Equiv.sum_comp σ l
    · ext i; simp
  · intro k _
    have hmult : Nat.multinomial Finset.univ (fun i ↦ k (σ.symm i)) =
        Nat.multinomial Finset.univ k := by
      simp only [Nat.multinomial]
      rw [Equiv.sum_comp σ.symm k, Equiv.prod_comp σ.symm (fun i ↦ Nat.factorial (k i))]
    have hsup : Finset.univ.sup (fun i ↦ k (σ.symm i)) = Finset.univ.sup k := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun i _ ↦ Finset.le_sup (Finset.mem_univ (σ.symm i))
      · refine Finset.sup_le fun i _ ↦ ?_
        simpa using Finset.le_sup (f := fun j ↦ k (σ.symm j)) (Finset.mem_univ (σ i))
    have hprod : ∏ i : Fin q, (p.weights i : ℝ) ^ k (σ.symm i) =
        ∏ i : Fin q, (p'.weights i : ℝ) ^ k i := by
      calc
        ∏ i : Fin q, (p.weights i : ℝ) ^ k (σ.symm i)
          = ∏ i : Fin q, (p.weights (σ i) : ℝ) ^ k (σ.symm (σ i)) :=
            (Equiv.prod_comp σ (fun i ↦ (p.weights i : ℝ) ^ k (σ.symm i))).symm
        _ = ∏ i : Fin q, (p'.weights i : ℝ) ^ k i := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [h i]
    rw [TauCeti.Probability.multinomialWeightReal_def,
      TauCeti.Probability.multinomialWeightReal_def]
    rw [hmult, hsup, hprod]

/-- Permutation invariance of `multinomialMaxExp`: `M(p ∘ σ) = M(p)`. -/
theorem multinomialMaxExp_comp_perm (n : ℕ) {q : ℕ}
    (p : Convexity.StdSimplex NNReal (Fin q)) (σ : Equiv.Perm (Fin q)) :
    multinomialMaxExp n (p.map (σ : Fin q → Fin q)) = multinomialMaxExp n p := by
  refine multinomialMaxExp_congr_perm n p (p.map (σ : Fin q → Fin q)) σ.symm fun i ↦ ?_
  simp only [Convexity.StdSimplex.weights_map]
  exact Finsupp.mapDomain_equiv_apply (f := σ) p.weights i

/-! ### Lower bound `fact:W-ez` -/

/-- Pigeonhole lower bound for `𝔼 M_{q, n}`: for `1 ≤ q`, `n / q ≤ 𝔼 M_{q, n}`. -/
theorem le_ballsBinsMax_div {q n : ℕ} (hq : 1 ≤ q) :
    (n : ℝ) / q ≤ ballsBinsMax q n := by
  rw [ballsBinsMax_def, le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ n)]
  calc
    (n : ℝ) / q * (q : ℝ) ^ n
      = ∑ _f : Fin n → Fin q, (n : ℝ) / q := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ f : Fin n → Fin q, (maxBinLoad f : ℝ) :=
      Finset.sum_le_sum fun f _ ↦ div_le_maxBinLoad hq f

/-- For `1 ≤ q` and `1 ≤ n`, `1 ≤ 𝔼 M_{q, n}`. -/
theorem one_le_ballsBinsMax {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ ballsBinsMax q n := by
  rw [ballsBinsMax_def, le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ n), one_mul]
  calc
    (q : ℝ) ^ n = ∑ _f : Fin n → Fin q, (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ f : Fin n → Fin q, (maxBinLoad f : ℝ) := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      exact_mod_cast one_le_maxBinLoad hn f

-- Source correspondence: `fact:W-ez`
/-- Lower bound on the normalized expected maximum load:
for `1 ≤ q` and `1 ≤ n`, `max (1 / q) (1 / n) ≤ W(q, n)`. -/
theorem fact_W_ez {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    max (1 / (q : ℝ)) (1 / (n : ℝ)) ≤ ballsBinsNormalized q n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [ballsBinsNormalized_def]
  refine max_le ?_ ?_
  · calc
      1 / (q : ℝ) = ((n : ℝ) / q) / n := by field_simp [hn_ne]
      _ ≤ ballsBinsMax q n / n := div_le_div_of_nonneg_right (le_ballsBinsMax_div hq) hn_pos.le
  · exact div_le_div_of_nonneg_right (one_le_ballsBinsMax hq hn) hn_pos.le

/-! ### Monotonicity of `W(q, n)` in `n` (`lem:mono`, Part 1) -/

/-- The event `E` that a ball-to-bin assignment `f` has a unique bin attaining `maxBinLoad f`. -/
def HasUniqueMaxBin {q n : ℕ} (f : Fin n → Fin q) : Prop :=
  ∃! i : Fin q, binLoad f i = maxBinLoad f

/-- Defining equivalence for `HasUniqueMaxBin`. -/
theorem hasUniqueMaxBin_def {q n : ℕ} (f : Fin n → Fin q) :
    HasUniqueMaxBin f ↔ ∃! i : Fin q, binLoad f i = maxBinLoad f := Iff.rfl

/-- Computable decidability of `HasUniqueMaxBin f`. -/
instance instDecidableHasUniqueMaxBin {q n : ℕ} (f : Fin n → Fin q) :
    Decidable (HasUniqueMaxBin f) :=
  decidable_of_iff
    ((Finset.univ.filter fun i : Fin q ↦ binLoad f i = maxBinLoad f).card = 1)
    (by
      rw [Finset.card_eq_one]
      constructor
      · rintro ⟨i, hi⟩
        have him : i ∈ Finset.univ.filter fun j : Fin q ↦ binLoad f j = maxBinLoad f := by
          rw [hi]
          simp
        refine ⟨i, (Finset.mem_filter.mp him).2, ?_⟩
        intro y hy
        have hym : y ∈ ({i} : Finset (Fin q)) := by
          rw [← hi]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        exact Finset.mem_singleton.mp hym
      · rintro ⟨i, hi, huniq⟩
        refine ⟨i, Finset.ext fun y ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hi⟩)

private lemma binLoad_eq_succAbove_add {q n : ℕ} (f : Fin (n + 1) → Fin q)
    (j : Fin (n + 1)) (i : Fin q) :
    binLoad f i = binLoad (f ∘ j.succAbove) i + if f j = i then 1 else 0 := by
  simp only [binLoad_def, Finset.card_filter]
  have hsum := Fintype.sum_equiv (finSuccEquiv' j).symm
    (fun o : Option (Fin n) ↦ if f ((finSuccEquiv' j).symm o) = i then 1 else 0)
    (fun k : Fin (n + 1) ↦ if f k = i then 1 else 0)
    (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_option, add_comm]
  simp only [finSuccEquiv'_symm_none, finSuccEquiv'_symm_some, Function.comp_apply]
  congr 1

private lemma maxBinLoad_sub_succAbove {q n : ℕ} (hq : 1 ≤ q)
    (f : Fin (n + 1) → Fin q) (j : Fin (n + 1)) :
    (maxBinLoad f : ℝ) - (maxBinLoad (f ∘ j.succAbove) : ℝ) =
      if HasUniqueMaxBin f ∧ binLoad f (f j) = maxBinLoad f then 1 else 0 := by
  have hle : maxBinLoad (f ∘ j.succAbove) ≤ maxBinLoad f := by
    refine Finset.sup_le fun i _ ↦ ?_
    have h := binLoad_eq_succAbove_add f j i
    exact (Nat.le_add_right _ _).trans (h ▸ binLoad_le_maxBinLoad f i)
  by_cases hcond : HasUniqueMaxBin f ∧ binLoad f (f j) = maxBinLoad f
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
    obtain ⟨huniq, hfj⟩ := hcond
    have hMpos : 1 ≤ maxBinLoad f := one_le_maxBinLoad (Nat.succ_pos n) f
    have hother : ∀ i : Fin q, i ≠ f j → binLoad (f ∘ j.succAbove) i ≤ maxBinLoad f - 1 := by
      intro i hi
      have hne : binLoad f i ≠ maxBinLoad f := by
        intro heq
        exact hi (huniq.unique heq hfj)
      have hlt : binLoad f i < maxBinLoad f :=
        lt_of_le_of_ne (binLoad_le_maxBinLoad f i) hne
      have hsub := binLoad_eq_succAbove_add f j i
      have hle_i : binLoad (f ∘ j.succAbove) i ≤ binLoad f i := hsub ▸ Nat.le_add_right _ _
      omega
    have hfj_sub : binLoad (f ∘ j.succAbove) (f j) = maxBinLoad f - 1 := by
      have hsub := binLoad_eq_succAbove_add f j (f j)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hsub
      omega
    have hmax_sub : maxBinLoad (f ∘ j.succAbove) = maxBinLoad f - 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        by_cases hi : i = f j
        · subst hi; exact hfj_sub.le
        · exact hother i hi
      · exact hfj_sub ▸ binLoad_le_maxBinLoad (f ∘ j.succAbove) (f j)
    rw [hmax_sub, Nat.cast_sub hMpos, Nat.cast_one]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    have hex : ∃ i : Fin q, i ≠ f j ∧ binLoad f i = maxBinLoad f := by
      obtain ⟨i₀, hi₀⟩ := exists_binLoad_eq_maxBinLoad hq f
      by_cases hi : i₀ = f j
      · have hnotu : ¬ HasUniqueMaxBin f := fun hu ↦ hcond ⟨hu, hi ▸ hi₀⟩
        rw [hasUniqueMaxBin_def] at hnotu
        by_contra hnone
        push Not at hnone
        apply hnotu
        refine ⟨i₀, hi₀, fun y hy ↦ ?_⟩
        by_contra hyne
        exact hnone y (hi ▸ hyne) hy
      · exact ⟨i₀, hi, hi₀⟩
    obtain ⟨i, hine, hi⟩ := hex
    have hsub := binLoad_eq_succAbove_add f j i
    rw [ite_eq_right_iff.mpr (fun h ↦ (hine.symm h).elim), add_zero] at hsub
    have hge : maxBinLoad f ≤ maxBinLoad (f ∘ j.succAbove) := by
      rw [← hi, hsub]
      exact binLoad_le_maxBinLoad (f ∘ j.succAbove) i
    rw [le_antisymm hle hge, sub_self]

/-- Exact ball-removal identity:
`𝔼 M_{q, n+1} - 𝔼 M_{q, n} = 𝔼[M_{q, n+1} · 1_E] / (n + 1)`. -/
theorem ballsBinsMax_succ_sub {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ballsBinsMax q (n + 1) - ballsBinsMax q n =
      (∑ f : Fin (n + 1) → Fin q, if HasUniqueMaxBin f then (maxBinLoad f : ℝ) else 0) /
        ((n + 1 : ℝ) * (q : ℝ) ^ (n + 1)) := by
  have hpoint : ∀ f : Fin (n + 1) → Fin q,
      ∑ j : Fin (n + 1), ((maxBinLoad f : ℝ) - (maxBinLoad (f ∘ j.succAbove) : ℝ)) =
        if HasUniqueMaxBin f then (maxBinLoad f : ℝ) else 0 := by
    intro f
    simp_rw [maxBinLoad_sub_succAbove hq f]
    by_cases hf : HasUniqueMaxBin f
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hf).elim)]
      obtain ⟨i₀, hi₀, huniq⟩ := hf
      have heq : ∀ j : Fin (n + 1),
          (if HasUniqueMaxBin f ∧ binLoad f (f j) = maxBinLoad f then (1 : ℝ) else 0) =
            if f j = i₀ then 1 else 0 := by
        intro j
        by_cases hfj : f j = i₀
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hfj).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨⟨i₀, hi₀, huniq⟩, hfj ▸ hi₀⟩).elim)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hfj h).elim), ite_eq_right_iff.mpr]
          rintro ⟨_, hload⟩
          exact (hfj (huniq (f j) hload)).elim
      simp_rw [heq]
      rw [← hi₀, binLoad_def, Finset.card_filter]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hf h).elim)]
      simp [hf]
  have hsum :
      (∑ f : Fin (n + 1) → Fin q,
          ∑ j : Fin (n + 1), ((maxBinLoad f : ℝ) - (maxBinLoad (f ∘ j.succAbove) : ℝ))) =
        ∑ f : Fin (n + 1) → Fin q,
          if HasUniqueMaxBin f then (maxBinLoad f : ℝ) else 0 :=
    Finset.sum_congr rfl fun f _ ↦ hpoint f
  have hsplit :
      (∑ f : Fin (n + 1) → Fin q,
          ∑ j : Fin (n + 1), ((maxBinLoad f : ℝ) - (maxBinLoad (f ∘ j.succAbove) : ℝ))) =
        (n + 1 : ℝ) * (∑ f : Fin (n + 1) → Fin q, (maxBinLoad f : ℝ)) -
          (n + 1 : ℝ) * (q : ℝ) * (∑ g : Fin n → Fin q, (maxBinLoad g : ℝ)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    · push_cast; rfl
    · rw [Finset.sum_comm]
      have hj : ∀ j : Fin (n + 1),
          (∑ f : Fin (n + 1) → Fin q, (maxBinLoad (f ∘ j.succAbove) : ℝ)) =
            (q : ℝ) * ∑ g : Fin n → Fin q, (maxBinLoad g : ℝ) := by
        intro j
        have heq := Fintype.sum_equiv (Fin.insertNthEquiv (fun _ ↦ Fin q) j)
          (fun p : Fin q × (Fin n → Fin q) ↦
            (maxBinLoad ((Fin.insertNthEquiv (fun _ ↦ Fin q) j p) ∘ j.succAbove) : ℝ))
          (fun f : Fin (n + 1) → Fin q ↦ (maxBinLoad (f ∘ j.succAbove) : ℝ))
          (fun _ ↦ rfl)
        rw [← heq]
        have hsimp : ∀ p : Fin q × (Fin n → Fin q),
            (Fin.insertNthEquiv (fun _ ↦ Fin q) j p) ∘ j.succAbove = p.2 :=
          fun p ↦ Fin.insertNth_comp_succAbove j p.1 p.2
        simp_rw [hsimp, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  rw [hsplit] at hsum
  have hqn : (q : ℝ) ^ n ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [ballsBinsMax_def, ballsBinsMax_def]
  calc
    (∑ f : Fin (n + 1) → Fin q, (maxBinLoad f : ℝ)) / (q : ℝ) ^ (n + 1) -
        (∑ g : Fin n → Fin q, (maxBinLoad g : ℝ)) / (q : ℝ) ^ n
      = ((n + 1 : ℝ) * (∑ f : Fin (n + 1) → Fin q, (maxBinLoad f : ℝ)) -
          (n + 1 : ℝ) * (q : ℝ) * (∑ g : Fin n → Fin q, (maxBinLoad g : ℝ))) /
            ((n + 1 : ℝ) * (q : ℝ) ^ (n + 1)) := by
        rw [pow_succ']
        field_simp [hn1, hqn]
    _ = (∑ f : Fin (n + 1) → Fin q, if HasUniqueMaxBin f then (maxBinLoad f : ℝ) else 0) /
          ((n + 1 : ℝ) * (q : ℝ) ^ (n + 1)) := by rw [hsum]

/-- Monotonicity of `W(q, n)` in `n`, packaged as `Antitone` on `ℕ`
with value `1` at `n = 0`. -/
theorem ballsBinsNormalized_antitone_right {q : ℕ} (hq : 1 ≤ q) :
    Antitone (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else ballsBinsNormalized q n) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ballsBinsNormalized_le_one hq (le_refl 1)
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hdiff := ballsBinsMax_succ_sub hq (n + 1)
    have hle :
        (∑ f : Fin (n + 2) → Fin q, if HasUniqueMaxBin f then (maxBinLoad f : ℝ) else 0) ≤
          ∑ f : Fin (n + 2) → Fin q, (maxBinLoad f : ℝ) := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      split_ifs
      · exact le_rfl
      · positivity
    have hden_pos : (0 : ℝ) < ((n + 2 : ℝ) * (q : ℝ) ^ (n + 2)) := by positivity
    have hsub_le :
        ballsBinsMax q (n + 2) - ballsBinsMax q (n + 1) ≤
          ballsBinsMax q (n + 2) / (n + 2 : ℝ) := by
      calc
        ballsBinsMax q (n + 2) - ballsBinsMax q (n + 1)
          = (∑ f : Fin (n + 2) → Fin q,
              if HasUniqueMaxBin f then (maxBinLoad f : ℝ) else 0) /
                ((n + 2 : ℝ) * (q : ℝ) ^ (n + 2)) := by
            convert hdiff using 2; push_cast; ring
        _ ≤ (∑ f : Fin (n + 2) → Fin q, (maxBinLoad f : ℝ)) /
              ((n + 2 : ℝ) * (q : ℝ) ^ (n + 2)) :=
            div_le_div_of_nonneg_right hle hden_pos.le
        _ = ballsBinsMax q (n + 2) / (n + 2 : ℝ) := by
            rw [ballsBinsMax_def, div_div, mul_comm (n + 2 : ℝ) ((q : ℝ) ^ (n + 2))]
    rw [ballsBinsNormalized_def, ballsBinsNormalized_def]
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have hrearr : ((n + 1 : ℝ) / (n + 2 : ℝ)) * ballsBinsMax q (n + 2) ≤
        ballsBinsMax q (n + 1) := by
      have : ballsBinsMax q (n + 2) - ballsBinsMax q (n + 2) / (n + 2 : ℝ) ≤
          ballsBinsMax q (n + 1) := by linarith
      calc
        ((n + 1 : ℝ) / (n + 2 : ℝ)) * ballsBinsMax q (n + 2)
          = ballsBinsMax q (n + 2) - ballsBinsMax q (n + 2) / (n + 2 : ℝ) := by
            field_simp [hn2_pos.ne']
            ring
        _ ≤ ballsBinsMax q (n + 1) := this
    change ballsBinsMax q (n + 2) / ((n + 2 : ℕ) : ℝ) ≤
      ballsBinsMax q (n + 1) / ((n + 1 : ℕ) : ℝ)
    rw [div_le_div_iff₀ hn2_pos hn1_pos]
    have hrearr' : (n + 1 : ℝ) * ballsBinsMax q (n + 2) ≤
        (n + 2 : ℝ) * ballsBinsMax q (n + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hrearr (show (0 : ℝ) ≤ n + 2 by positivity)
      calc
        (n + 1 : ℝ) * ballsBinsMax q (n + 2)
          = (n + 2 : ℝ) * (((n + 1 : ℝ) / (n + 2 : ℝ)) * ballsBinsMax q (n + 2)) := by
            field_simp [hn2_pos.ne']
        _ ≤ (n + 2 : ℝ) * ballsBinsMax q (n + 1) := hmul
    push_cast
    linarith

/-- Monotonicity of `W(q, n)` in `n`: for `1 ≤ q` and `1 ≤ m ≤ n`, `W(q, n) ≤ W(q, m)`. -/
theorem ballsBinsNormalized_mono_right {q m n : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ballsBinsNormalized q n ≤ ballsBinsNormalized q m := by
  have hanti := ballsBinsNormalized_antitone_right hq hmn
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hn0 : n ≠ 0 := Nat.ne_of_gt (hm.trans hmn)
  simpa [hm0, hn0] using hanti

end

end Papers.arxiv_2511_16656
