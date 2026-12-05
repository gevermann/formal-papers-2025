module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunseok Kang, Doowon Koh, and Dung The Tran,
   "Raimi's theorem for the n-dimensional torus", arXiv:2512.00935 (main_revised.tex),
   https://arxiv.org/abs/2512.00935 (DOI: https://doi.org/10.1007/s40687-026-00658-3).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.MeasureTheory.Group.FoelnerVanHove

import Mathlib.Analysis.Polynomial.Basic

/-!
# Classical Raimi–Hindman Partition Theorem and Polynomial Raimi Theorem on $\mathbb{N}^k$

Formalization under standard Lean axioms of the discrete and polynomial Raimi partition
theorems from Section 1 of Hunseok Kang, Doowon Koh, and Dung The Tran, *Raimi's theorem for the
$n$-dimensional torus* (`arXiv:2512.00935`, `main_revised.tex`), built via base-$b$
last-nonzero-digit partitions and finite-step modular progression selection.

## Main declarations

- **Last nonzero digit in base $b$**:
  - `Papers.«arxiv-2512.00935».lastNonzeroDigit`, `Papers.«arxiv-2512.00935».lastNonzeroDigit_def`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_zero`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_of_le_one`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_of_mod_ne_zero`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_of_mod_eq_zero`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_bounds`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_mul_pow`,
    `Papers.«arxiv-2512.00935».lastNonzeroDigit_eq_of_modEq`.
- **Classical Raimi–Hindman theorem on $\mathbb{N}$**:
  - `Papers.«arxiv-2512.00935».hindmanTernarySet`,
    `Papers.«arxiv-2512.00935».hindmanTernarySet_def`,
    `Papers.«arxiv-2512.00935».mem_hindmanTernarySet_iff`,
    `Papers.«arxiv-2512.00935».raimi_hindman_nat`.
- **Base-$(r+1)$ partition of $\mathbb{N}^k$ and polynomial Raimi theorem (Hegyvári–Pach–Pham)**:
  - `Papers.«arxiv-2512.00935».raimiPolyPart`, `Papers.«arxiv-2512.00935».raimiPolyPart_def`,
    `Papers.«arxiv-2512.00935».mem_raimiPolyPart_iff`,
    `Papers.«arxiv-2512.00935».pairwise_disjoint_raimiPolyPart`,
    `Papers.«arxiv-2512.00935».iUnion_raimiPolyPart`.
  - `Papers.«arxiv-2512.00935».exists_partition_polynomial_raimi`: polynomial Raimi theorem on
    $\mathbb{N}^k$ for families of non-constant integer polynomials vanishing at `0` with positive
    leading coefficients, producing a shift set $H \subseteq \mathbb{N}$ of positive lower
    asymptotic density with nonnegative polynomial shifts.
  - `Papers.«arxiv-2512.00935».exists_partition_polynomial_raimi_quad`: concrete specialization to
    $r = 2$, $k = 2$, and the polynomial family $(X, X^2)$.

## Source correspondence

- `main_revised.tex`:
  - Section 1, line 76 (Raimi's theorem and Hindman's ternary partition on $\mathbb{N}$):
    `Papers.«arxiv-2512.00935».hindmanTernarySet`, `Papers.«arxiv-2512.00935».raimi_hindman_nat`.
  - `\label{thmpolynomial-main}` (Hegyvári–Pach–Pham polynomial Raimi theorem on $\mathbb{N}^k$):
    `Papers.«arxiv-2512.00935».exists_partition_polynomial_raimi`,
    `Papers.«arxiv-2512.00935».exists_partition_polynomial_raimi_quad`.
-/

public section

namespace Papers.arxiv_2512_00935

open Filter Function MeasureTheory Polynomial Set

/-! ### 1. Last nonzero base-`b` digit -/

/-- The last (least significant) nonzero digit of `n` in base `b`, returning `0` when `b ≤ 1` or
`n = 0`. -/
def lastNonzeroDigit (b n : ℕ) : ℕ :=
  if b ≤ 1 ∨ n = 0 then 0
  else if n % b = 0 then lastNonzeroDigit b (n / b)
  else n % b
termination_by n
decreasing_by
  have hb : 1 < b := by omega
  have hn : 0 < n := by omega
  exact Nat.div_lt_self hn hb

/-- Definitional recursion equation for `Papers.«arxiv-2512.00935».lastNonzeroDigit`. -/
theorem lastNonzeroDigit_def (b n : ℕ) :
    lastNonzeroDigit b n =
      if b ≤ 1 ∨ n = 0 then 0
      else if n % b = 0 then lastNonzeroDigit b (n / b)
      else n % b := by
  rw [lastNonzeroDigit]

@[simp, grind =]
theorem lastNonzeroDigit_zero (b : ℕ) : lastNonzeroDigit b 0 = 0 := by
  rw [lastNonzeroDigit_def]
  simp

/-- When `b ≤ 1`, `lastNonzeroDigit b n` evaluates to `0`. -/
theorem lastNonzeroDigit_of_le_one {b : ℕ} (hb : b ≤ 1) (n : ℕ) :
    lastNonzeroDigit b n = 0 := by
  rw [lastNonzeroDigit_def]
  simp [hb]

/-- When `2 ≤ b` and `n` is not divisible by `b`, `lastNonzeroDigit b n` is `n % b`. -/
theorem lastNonzeroDigit_of_mod_ne_zero {b n : ℕ} (hb : 2 ≤ b) (hmod : n % b ≠ 0) :
    lastNonzeroDigit b n = n % b := by
  have hn : n ≠ 0 := by
    intro h0
    subst h0
    simp at hmod
  have hnot_le : ¬ b ≤ 1 := by omega
  rw [lastNonzeroDigit_def]
  simp [hnot_le, hn, hmod]

/-- When `n % b = 0`, dividing `n` by `b` preserves `lastNonzeroDigit b`. -/
theorem lastNonzeroDigit_of_mod_eq_zero {b n : ℕ} (hmod : n % b = 0) :
    lastNonzeroDigit b n = lastNonzeroDigit b (n / b) := by
  by_cases hcond : b ≤ 1 ∨ n = 0
  · rcases hcond with hb | rfl
    · simp [lastNonzeroDigit_of_le_one hb]
    · simp
  · push Not at hcond
    rw [lastNonzeroDigit_def]
    simp [show ¬ b ≤ 1 by omega, hcond.2, hmod]

/-- For every base `b ≥ 2` and positive natural number `n ≥ 1`, the last nonzero base-`b` digit of
`n` lies strictly between `0` and `b`. -/
theorem lastNonzeroDigit_bounds {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    1 ≤ lastNonzeroDigit b n ∧ lastNonzeroDigit b n < b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hmod : n % b = 0
    · rw [lastNonzeroDigit_of_mod_eq_zero hmod]
      have hlt : n / b < n := Nat.div_lt_self (by omega) (by omega)
      have hpos : 1 ≤ n / b := by
        rcases Nat.eq_zero_or_pos (n / b) with hzero | hpos
        · have hdiv := Nat.div_add_mod n b
          rw [hzero, hmod, mul_zero, add_zero] at hdiv
          omega
        · exact hpos
      exact ih (n / b) hlt hpos
    · rw [lastNonzeroDigit_of_mod_ne_zero hb hmod]
      exact ⟨by omega, Nat.mod_lt n (by omega)⟩

/-- Multiplying a number `m` not divisible by `b` (`b ≥ 2`) by `b ^ L` leaves its last nonzero
base-`b` digit equal to `m % b`. -/
theorem lastNonzeroDigit_mul_pow {b : ℕ} (hb : 2 ≤ b) (L : ℕ) {m : ℕ} (hm : m % b ≠ 0) :
    lastNonzeroDigit b (b ^ L * m) = m % b := by
  induction L with
  | zero =>
    simpa using lastNonzeroDigit_of_mod_ne_zero hb hm
  | succ L ih =>
    have hmul : b ^ (L + 1) * m = b * (b ^ L * m) := by ring
    have hmod : (b ^ (L + 1) * m) % b = 0 := by
      rw [hmul]
      exact Nat.mul_mod_right b (b ^ L * m)
    have hdiv : (b ^ (L + 1) * m) / b = b ^ L * m := by
      rw [hmul]
      exact Nat.mul_div_right (b ^ L * m) (by omega)
    rw [lastNonzeroDigit_of_mod_eq_zero hmod, hdiv, ih]

/-- If `1 ≤ d < b` and `n ≡ d * b ^ L [MOD b ^ (L + 1)]`, then the last nonzero base-`b` digit of
`n` equals `d`. -/
theorem lastNonzeroDigit_eq_of_modEq {b d L n : ℕ} (hd1 : 1 ≤ d) (hdb : d < b)
    (hn : n ≡ d * b ^ L [MOD b ^ (L + 1)]) :
    lastNonzeroDigit b n = d := by
  have hb : 2 ≤ b := by omega
  have hpow_pos : 0 < b ^ L := Nat.pow_pos (by omega)
  have hd_lt_pow : d * b ^ L < b ^ (L + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hdb hpow_pos
  have hrem : n % b ^ (L + 1) = d * b ^ L := by
    have hmeq : n % b ^ (L + 1) = (d * b ^ L) % b ^ (L + 1) := hn
    rw [hmeq, Nat.mod_eq_of_lt hd_lt_pow]
  have hdecomp : n = b ^ L * (b * (n / b ^ (L + 1)) + d) := by
    calc n = b ^ (L + 1) * (n / b ^ (L + 1)) + n % b ^ (L + 1) :=
          (Nat.div_add_mod n (b ^ (L + 1))).symm
      _ = (b * b ^ L) * (n / b ^ (L + 1)) + d * b ^ L := by rw [hrem, ← pow_succ']
      _ = b ^ L * (b * (n / b ^ (L + 1)) + d) := by ring
  have hm_mod : (b * (n / b ^ (L + 1)) + d) % b = d := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdb]
  have hm_ne : (b * (n / b ^ (L + 1)) + d) % b ≠ 0 := by omega
  rw [hdecomp, lastNonzeroDigit_mul_pow hb L hm_ne, hm_mod]

/-! ### 2. Finite-step modular progression selection on `ℕ` -/

/-- Given a finite cover `F' : Fin t → Set ℕ` of `{a : ℕ | 1 ≤ a}` and a base `b ≥ 1`, some piece
`F' m` admits a residue `u` at level `L₀` whose refinements `w ≡ u [MOD b ^ L₀]` intersect `F' m`
in infinitely many positive integers modulo `b ^ L` for every `L ≥ L₀`. -/
private lemma exists_infinite_modEq_progression {b t : ℕ} (hb : 0 < b) (F' : Fin t → Set ℕ)
    (hcov : {a : ℕ | 1 ≤ a} ⊆ ⋃ m : Fin t, F' m) :
    ∃ (m : Fin t) (L₀ u : ℕ), ∀ L ≥ L₀, ∀ w : ℕ, w ≡ u [MOD b ^ L₀] →
      {a ∈ F' m | 1 ≤ a ∧ a ≡ w [MOD b ^ L]}.Infinite := by
  by_contra hnot
  push Not at hnot
  have hind : ∀ s ≤ t, ∃ L u : ℕ, ∀ m : Fin t, (m : ℕ) < s →
      {a ∈ F' m | 1 ≤ a ∧ a ≡ u [MOD b ^ L]}.Finite := by
    intro s hs
    induction s with
    | zero =>
      exact ⟨0, 0, fun m hm ↦ (Nat.not_lt_zero m.1 hm).elim⟩
    | succ s ih =>
      obtain ⟨Ls, us, hLs⟩ := ih (by omega)
      let ms : Fin t := ⟨s, hs⟩
      obtain ⟨L', hLL', u', hu', hfin_ms⟩ := hnot ms Ls us
      refine ⟨L', u', fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · refine (hLs m hlt).subset ?_
        rintro a ⟨haF, ha1, hamod⟩
        refine ⟨haF, ha1, ?_⟩
        exact (Nat.ModEq.of_dvd (Nat.pow_dvd_pow b hLL') hamod).trans hu'
      · have hmeq : m = ms := Fin.ext heq
        simpa [hmeq] using hfin_ms
  obtain ⟨Lt, ut, hLt⟩ := hind t le_rfl
  have hfin_union : (⋃ m : Fin t, {a ∈ F' m | 1 ≤ a ∧ a ≡ ut [MOD b ^ Lt]}).Finite :=
    Set.finite_iUnion fun m ↦ hLt m m.isLt
  have hfin_prog : {a : ℕ | 1 ≤ a ∧ a ≡ ut [MOD b ^ Lt]}.Finite := by
    refine hfin_union.subset ?_
    rintro a ⟨ha1, hamod⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcov ha1)
    exact Set.mem_iUnion.mpr ⟨m, hm, ha1, hamod⟩
  let φ : ℕ → ℕ := fun q ↦ ut + (q + 1) * b ^ Lt
  have hpow_pos : 0 < b ^ Lt := Nat.pow_pos hb
  have hφ_inj : Injective φ := by
    intro q₁ q₂ hq
    have hmul : (q₁ + 1) * b ^ Lt = (q₂ + 1) * b ^ Lt := Nat.add_left_cancel hq
    have hsucc : q₁ + 1 = q₂ + 1 := Nat.mul_right_cancel hpow_pos hmul
    omega
  have hφ_range : Set.range φ ⊆ {a : ℕ | 1 ≤ a ∧ a ≡ ut [MOD b ^ Lt]} := by
    rintro _ ⟨q, rfl⟩
    refine ⟨?_, ?_⟩
    · have hge : 1 ≤ (q + 1) * b ^ Lt := Nat.mul_pos (by omega) hpow_pos
      dsimp only [φ]
      omega
    · change (ut + (q + 1) * b ^ Lt) % b ^ Lt = ut % b ^ Lt
      exact Nat.add_mul_mod_self_right ut (q + 1) (b ^ Lt)
  exact (Set.infinite_range_of_injective hφ_inj).mono hφ_range hfin_prog

/-- Arithmetic alignment lemma: for `2 ≤ b`, `L₀, u : ℕ`, and `x₀ := b ^ (L₀ + 1) - u % b ^ L₀`,
every target digit `1 ≤ d < b` is realized by a refinement `w ≡ u [MOD b ^ L₀]` satisfying
`w + x₀ ≡ d * b ^ L₀ [MOD b ^ (L₀ + 1)]`. -/
private lemma exists_aligned_residue {b : ℕ} (L₀ u : ℕ) {d : ℕ} (hd1 : 1 ≤ d) (hdb : d < b) :
    ∃ w : ℕ, w ≡ u [MOD b ^ L₀] ∧
      w + (b ^ (L₀ + 1) - u % b ^ L₀) ≡ d * b ^ L₀ [MOD b ^ (L₀ + 1)] := by
  have hb : 2 ≤ b := by omega
  have hpow_pos : 0 < b ^ L₀ := Nat.pow_pos (by omega)
  have hmod_lt : u % b ^ L₀ < b ^ L₀ := Nat.mod_lt u hpow_pos
  have hpow_lt : b ^ L₀ < b ^ (L₀ + 1) := by
    rw [pow_succ']
    exact (Nat.lt_mul_iff_one_lt_left hpow_pos).mpr (by omega)
  set x₀ : ℕ := b ^ (L₀ + 1) - u % b ^ L₀
  set q₀ : ℕ := u / b ^ L₀ + b
  have hux₀ : u + x₀ = q₀ * b ^ L₀ := by
    have hdiv := (Nat.div_add_mod u (b ^ L₀)).symm
    have hx₀_add : u % b ^ L₀ + x₀ = b ^ (L₀ + 1) := Nat.add_sub_of_le (by omega)
    calc u + x₀ = b ^ L₀ * (u / b ^ L₀) + (u % b ^ L₀ + x₀) := by linarith
      _ = b ^ L₀ * (u / b ^ L₀) + b ^ (L₀ + 1) := by rw [hx₀_add]
      _ = q₀ * b ^ L₀ := by rw [pow_succ']; dsimp only [q₀]; ring
  let c : ℕ := (b + d - q₀ % b) % b
  refine ⟨u + c * b ^ L₀, ?_, ?_⟩
  · change (u + c * b ^ L₀) % b ^ L₀ = u % b ^ L₀
    exact Nat.add_mul_mod_self_right u c (b ^ L₀)
  · have hsum : u + c * b ^ L₀ + x₀ = (q₀ + c) * b ^ L₀ := by
      calc u + c * b ^ L₀ + x₀ = (u + x₀) + c * b ^ L₀ := by ring
        _ = q₀ * b ^ L₀ + c * b ^ L₀ := by rw [hux₀]
        _ = (q₀ + c) * b ^ L₀ := by ring
    have hqc_mod : (q₀ + c) % b = d % b := by
      have hq_lt : q₀ % b < b := Nat.mod_lt q₀ (by omega)
      calc (q₀ + c) % b = (q₀ % b + c % b) % b := Nat.add_mod q₀ c b
        _ = (q₀ % b % b + (b + d - q₀ % b) % b) % b := by
          dsimp only [c]
          rw [Nat.mod_mod, Nat.mod_mod]
        _ = (q₀ % b + (b + d - q₀ % b)) % b := (Nat.add_mod (q₀ % b) (b + d - q₀ % b) b).symm
        _ = (b + d) % b := by rw [Nat.add_sub_of_le (by omega)]
        _ = d % b := Nat.add_mod_left b d
    rw [hsum, pow_succ']
    change ((q₀ + c) * b ^ L₀) % (b * b ^ L₀) = (d * b ^ L₀) % (b * b ^ L₀)
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hqc_mod]

/-! ### 3. Classical Raimi–Hindman theorem on `ℕ` -/

/-- **Hindman's ternary set** $E_1 \subseteq \mathbb{N}$ consisting of natural numbers whose last
nonzero digit in base `3` equals `1`. -/
def hindmanTernarySet : Set ℕ :=
  {n : ℕ | lastNonzeroDigit 3 n = 1}

/-- Definitional equation for `Papers.«arxiv-2512.00935».hindmanTernarySet`. -/
theorem hindmanTernarySet_def : hindmanTernarySet = {n : ℕ | lastNonzeroDigit 3 n = 1} := by rfl

@[simp, grind =]
theorem mem_hindmanTernarySet_iff (n : ℕ) :
    n ∈ hindmanTernarySet ↔ lastNonzeroDigit 3 n = 1 := by rfl

/-- **Raimi's partition theorem on $\mathbb{N}$ via Hindman's ternary construction.** The sets
`E₁ := hindmanTernarySet` and `E₂ := hindmanTernarySetᶜ` partition `ℕ`, and for every finite
partition `F : Fin t → Set ℕ` of `ℕ` there exist a cell `j : Fin t` and a shift `k : ℕ` such that
both `((· + k) '' F j) ∩ hindmanTernarySet` and `((· + k) '' F j) ∩ hindmanTernarySetᶜ` are
infinite. -/
theorem raimi_hindman_nat :
    Disjoint hindmanTernarySet hindmanTernarySetᶜ ∧
      hindmanTernarySet ∪ hindmanTernarySetᶜ = Set.univ ∧
      ∀ (t : ℕ) (F : Fin t → Set ℕ),
        Pairwise (Disjoint on F) →
        (⋃ j, F j) = Set.univ →
        ∃ (j : Fin t) (k : ℕ),
          (((· + k) '' F j) ∩ hindmanTernarySet).Infinite ∧
            (((· + k) '' F j) ∩ hindmanTernarySetᶜ).Infinite := by
  refine ⟨disjoint_compl_right, union_compl_self hindmanTernarySet, ?_⟩
  rintro t F - hF_univ
  have hcov : {a : ℕ | 1 ≤ a} ⊆ ⋃ j : Fin t, F j := by
    rw [hF_univ]
    exact subset_univ _
  obtain ⟨j, L₀, u, hprog⟩ := exists_infinite_modEq_progression (by decide : 0 < 3) F hcov
  let k : ℕ := 3 ^ (L₀ + 1) - u % 3 ^ L₀
  obtain ⟨w₁, hw₁_u, hw₁_k⟩ :=
    exists_aligned_residue (b := 3) L₀ u (d := 1) (by decide) (by decide)
  obtain ⟨w₂, hw₂_u, hw₂_k⟩ :=
    exists_aligned_residue (b := 3) L₀ u (d := 2) (by decide) (by decide)
  refine ⟨j, k, ?_, ?_⟩
  · have hS₁ : {a ∈ F j | 1 ≤ a ∧ a ≡ w₁ [MOD 3 ^ (L₀ + 1)]}.Infinite :=
      hprog (L₀ + 1) (Nat.le_succ L₀) w₁ hw₁_u
    refine (hS₁.image (f := (· + k)) (fun _ _ _ _ h ↦ add_right_cancel h)).mono ?_
    rintro _ ⟨a, ⟨haF, _, hamod⟩, rfl⟩
    refine ⟨⟨a, haF, rfl⟩, ?_⟩
    rw [mem_hindmanTernarySet_iff]
    exact lastNonzeroDigit_eq_of_modEq (by decide) (by decide) ((hamod.add_right k).trans hw₁_k)
  · have hS₂ : {a ∈ F j | 1 ≤ a ∧ a ≡ w₂ [MOD 3 ^ (L₀ + 1)]}.Infinite :=
      hprog (L₀ + 1) (Nat.le_succ L₀) w₂ hw₂_u
    refine (hS₂.image (f := (· + k)) (fun _ _ _ _ h ↦ add_right_cancel h)).mono ?_
    rintro _ ⟨a, ⟨haF, _, hamod⟩, rfl⟩
    refine ⟨⟨a, haF, rfl⟩, ?_⟩
    rw [Set.mem_compl_iff, mem_hindmanTernarySet_iff]
    have hd2 : lastNonzeroDigit 3 (a + k) = 2 :=
      lastNonzeroDigit_eq_of_modEq (by decide) (by decide) ((hamod.add_right k).trans hw₂_k)
    rw [hd2]
    decide

/-! ### 4. Base-`(r + 1)` partition of `Fin k → ℕ` and polynomial Raimi theorem -/

/-- The `i`-th cell of the base-`(r + 1)` last-nonzero-digit partition of `Fin k → ℕ` along the
first coordinate `⟨0, hk⟩`, placing vectors with first coordinate `0` in cell `0` and vectors with
positive first coordinate `n` in the cell corresponding to `lastNonzeroDigit (r + 1) n - 1`. -/
def raimiPolyPart {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) : Set (Fin k → ℕ) :=
  {v | if v ⟨0, hk⟩ = 0 then (i : ℕ) = 0 else lastNonzeroDigit (r + 1) (v ⟨0, hk⟩) = (i : ℕ) + 1}

/-- Definitional equation for `Papers.«arxiv-2512.00935».raimiPolyPart`. -/
theorem raimiPolyPart_def {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) :
    raimiPolyPart hk i =
      {v | if v ⟨0, hk⟩ = 0 then (i : ℕ) = 0
        else lastNonzeroDigit (r + 1) (v ⟨0, hk⟩) = (i : ℕ) + 1} := by rfl

@[simp, grind =]
theorem mem_raimiPolyPart_iff {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) (v : Fin k → ℕ) :
    v ∈ raimiPolyPart hk i ↔
      if v ⟨0, hk⟩ = 0 then (i : ℕ) = 0
      else lastNonzeroDigit (r + 1) (v ⟨0, hk⟩) = (i : ℕ) + 1 := by rfl

/-- The sets `raimiPolyPart hk i` (`i : Fin r`) are pairwise disjoint. -/
theorem pairwise_disjoint_raimiPolyPart {r k : ℕ} (hk : 1 ≤ k) :
    Pairwise (Disjoint on raimiPolyPart (r := r) hk) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_raimiPolyPart_iff] at hv₁ hv₂
  apply hne
  apply Fin.ext
  by_cases hv0 : v ⟨0, hk⟩ = 0
  · simp only [hv0, ↓reduceIte] at hv₁ hv₂
    omega
  · simp only [hv0, ↓reduceIte] at hv₁ hv₂
    omega

/-- When `1 ≤ r` and `1 ≤ k`, the sets `raimiPolyPart hk i` (`i : Fin r`) cover `Fin k → ℕ`. -/
theorem iUnion_raimiPolyPart {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (⋃ i : Fin r, raimiPolyPart hk i) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hv0 : v ⟨0, hk⟩ = 0
  · exact ⟨⟨0, hr⟩, by simp [hv0]⟩
  · have hb : 2 ≤ r + 1 := by omega
    have hn : 1 ≤ v ⟨0, hk⟩ := by omega
    obtain ⟨hd1, hdb⟩ := lastNonzeroDigit_bounds hb hn
    refine ⟨⟨lastNonzeroDigit (r + 1) (v ⟨0, hk⟩) - 1, by omega⟩, ?_⟩
    simp only [mem_raimiPolyPart_iff, hv0, ↓reduceIte]
    omega

/-- Every tail of multiples `{h : ℕ | N₁ ≤ h ∧ M ∣ h}` with `1 ≤ M` has strictly positive lower
asymptotic density along `N ↦ Set.Icc 1 N` with respect to counting measure. -/
private lemma lowerAsympDensity_multiples_tail_pos (N₁ : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    0 < MeasureTheory.lowerAsympDensity Measure.count
      (fun N ↦ Set.Icc 1 N) {h : ℕ | N₁ ≤ h ∧ M ∣ h} := by
  let H : Set ℕ := {h : ℕ | N₁ ≤ h ∧ M ∣ h}
  have hcoe : (fun N ↦ Set.Icc 1 N) = (fun N ↦ ((Finset.Icc 1 N : Finset ℕ) : Set ℕ)) := by
    ext N x
    simp
  rw [hcoe, MeasureTheory.lowerAsympDensity_count_finset]
  let ratio : ℕ → ℝ :=
    fun N ↦ ((H ∩ (Finset.Icc 1 N : Set ℕ)).ncard : ℝ) / ((Finset.Icc 1 N).card : ℝ)
  have hle1 : ∀ N, ratio N ≤ 1 := by
    intro N
    dsimp only [ratio]
    by_cases hN : (Finset.Icc 1 N).card = 0
    · simp [hN]
    · have hpos : (0 : ℝ) < ((Finset.Icc 1 N).card : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_one hpos]
      exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right
        (Finset.Icc 1 N).finite_toSet).trans_eq (Set.ncard_coe_finset (Finset.Icc 1 N))
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop ratio :=
    isCoboundedUnder_ge_of_le atTop hle1
  have hev : ∀ᶠ N in atTop, 1 / (2 * (M : ℝ)) ≤ ratio N := by
    rw [Filter.eventually_atTop]
    refine ⟨2 * (N₁ + 1) * M, fun N hN ↦ ?_⟩
    let Q : Finset ℕ := Finset.Icc (N₁ + 1) (N / M)
    let T : Finset ℕ := Q.image (fun q ↦ q * M)
    have hT_sub : (T : Set ℕ) ⊆ H ∩ (Finset.Icc 1 N : Set ℕ) := by
      rintro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨q, hq, rfl⟩
      rw [Finset.mem_Icc] at hq
      have h1le : 1 ≤ q * M := Nat.mul_pos (by omega) hM
      have hN1le : N₁ ≤ q * M := by nlinarith [hq.1]
      have hleN : q * M ≤ N := (Nat.mul_le_mul_right M hq.2).trans (Nat.div_mul_le_self N M)
      exact ⟨⟨hN1le, dvd_mul_left M q⟩, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1le, hleN⟩)⟩
    have hT_card : T.card = N / M - N₁ := by
      have hinj : Injective (fun q : ℕ ↦ q * M) := fun _ _ h ↦ Nat.mul_right_cancel hM h
      rw [Finset.card_image_of_injective Q hinj, Nat.card_Icc]
      omega
    have hT_le_ncard : T.card ≤ (H ∩ (Finset.Icc 1 N : Set ℕ)).ncard := by
      calc T.card = (T : Set ℕ).ncard := (Set.ncard_coe_finset T).symm
        _ ≤ (H ∩ (Finset.Icc 1 N : Set ℕ)).ncard :=
          Set.ncard_le_ncard hT_sub ((Finset.Icc 1 N).finite_toSet.subset Set.inter_subset_right)
    have hq_ge : 2 * N₁ + 2 ≤ N / M := by
      rw [Nat.le_div_iff_mul_le hM]
      linarith
    have hN_le : N ≤ 2 * M * T.card := by
      have hdiv := (Nat.div_add_mod N M).symm
      have hmod := Nat.mod_lt N hM
      have hlt_succ : N ≤ M * (N / M + 1) := by linarith
      have hstep : N / M + 1 ≤ 2 * (N / M - N₁) := by omega
      calc N ≤ M * (N / M + 1) := hlt_succ
        _ ≤ M * (2 * (N / M - N₁)) := Nat.mul_le_mul_left M hstep
        _ = 2 * M * T.card := by rw [hT_card]; ring
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := by nlinarith
      exact_mod_cast this
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hcard_Icc : (Finset.Icc 1 N).card = N := by
      rw [Nat.card_Icc]
      omega
    dsimp only [ratio]
    rw [hcard_Icc, div_le_div_iff₀ (by positivity) hN_pos]
    have hnat_ineq : N ≤ (H ∩ (Finset.Icc 1 N : Set ℕ)).ncard * (2 * M) := by
      nlinarith [hN_le, hT_le_ncard]
    have hreal_ineq : (N : ℝ) ≤ ((H ∩ (Finset.Icc 1 N : Set ℕ)).ncard : ℝ) * (2 * (M : ℝ)) := by
      exact_mod_cast hnat_ineq
    linarith
  have hM_pos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    positivity
  exact hM_pos.trans_le (le_liminf_of_le hcobdd hev)

/-- Non-constant integer polynomials with positive leading coefficients take nonnegative values at
all sufficiently large natural numbers. -/
private lemma exists_eventually_eval_nonneg {f : ℕ} (P : Fin f → Polynomial ℤ)
    (hdeg : ∀ j, 0 < (P j).degree) (hlead : ∀ j, 0 < (P j).leadingCoeff) :
    ∃ N₁ : ℕ, ∀ h ≥ N₁, ∀ j : Fin f, 0 ≤ (P j).eval (h : ℤ) := by
  have hev : ∀ j : Fin f, ∀ᶠ h : ℕ in atTop, 0 ≤ (P j).eval (h : ℤ) := by
    intro j
    let Q : Polynomial ℝ := (P j).map (Int.castRingHom ℝ)
    have hQ_deg : 0 < Q.degree := by
      dsimp only [Q]
      rw [Polynomial.degree_map_eq_of_injective Int.cast_injective]
      exact hdeg j
    have hQ_lead : 0 ≤ Q.leadingCoeff := by
      dsimp only [Q]
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, Int.coe_castRingHom]
      dsimp only
      exact_mod_cast (hlead j).le
    have htend : Tendsto (fun h : ℕ ↦ Q.eval (h : ℝ)) atTop atTop :=
      (Q.tendsto_atTop_of_leadingCoeff_nonneg hQ_deg hQ_lead).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop 0] with h hh
    have heval : Q.eval (h : ℝ) = (((P j).eval (h : ℤ) : ℤ) : ℝ) := by
      have hhR : (h : ℝ) = Int.castRingHom ℝ (h : ℤ) := by simp
      dsimp only [Q]
      rw [hhR, Polynomial.eval_map_apply, Int.coe_castRingHom]
    rw [heval] at hh
    exact_mod_cast hh
  simpa [Filter.eventually_atTop] using Filter.eventually_all.mpr hev

/-- **Polynomial Raimi theorem on $\mathbb{N}^k$ (Hegyvári–Pach–Pham).** Given `r ≥ 1`, `k ≥ 1`,
`t : ℕ`, and non-constant polynomials `P : Fin f → Polynomial ℤ` vanishing at `0` with positive
leading coefficients, there exists a pairwise disjoint `r`-partition `E : Fin r → Set (Fin k → ℕ)`
of `Fin k → ℕ` such that for every `t`-partition `F : Fin t → Set (Fin k → ℕ)`, there exist a cell
`m : Fin t`, a shift `x₀ : ℕ`, and a subset `H ⊆ ℕ` of positive lower asymptotic density along
`N ↦ Set.Icc 1 N` such that for every `h ∈ H` and every `j : Fin f`, `(P j).eval (h : ℤ) ≥ 0`
(so `x₀ + (P j).eval (h : ℤ)` is a nonnegative integer shift), and for every `i : Fin r`, the
diagonal polynomial shift `(F m + (x₀ + P j (h)) · 1) ∩ E i` is infinite. -/
theorem exists_partition_polynomial_raimi {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (t : ℕ)
    {f : ℕ} (P : Fin f → Polynomial ℤ)
    (hdeg : ∀ j, 0 < (P j).degree)
    (hzero : ∀ j, (P j).eval 0 = 0)
    (hlead : ∀ j, 0 < (P j).leadingCoeff) :
    ∃ E : Fin r → Set (Fin k → ℕ),
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set (Fin k → ℕ),
        Pairwise (Disjoint on F) →
        (⋃ j, F j) = Set.univ →
        ∃ (m : Fin t) (x₀ : ℕ) (H : Set ℕ),
          0 < MeasureTheory.lowerAsympDensity Measure.count (fun N ↦ Set.Icc 1 N) H ∧
          (∀ h ∈ H, ∀ j : Fin f, 0 ≤ (P j).eval (h : ℤ)) ∧
          ∀ h ∈ H, ∀ j : Fin f, ∀ i : Fin r,
            ({y : Fin k → ℕ | ∃ x ∈ F m,
              ∀ c : Fin k, (y c : ℤ) = (x c : ℤ) + ((x₀ : ℤ) + (P j).eval (h : ℤ))} ∩
                E i).Infinite := by
  let hex := exists_eventually_eval_nonneg P hdeg hlead
  let N₁ : ℕ := Classical.choose hex
  have hN₁ : ∀ h ≥ N₁, ∀ j : Fin f, 0 ≤ (P j).eval (h : ℤ) := Classical.choose_spec hex
  refine ⟨raimiPolyPart hk, pairwise_disjoint_raimiPolyPart hk, iUnion_raimiPolyPart hr hk, ?_⟩
  rintro F - hF_univ
  let b : ℕ := r + 1
  have hb : 2 ≤ b := Nat.succ_le_succ hr
  let F' : Fin t → Set ℕ := fun m ↦ {a : ℕ | (fun _ : Fin k ↦ a) ∈ F m}
  have hcov : {a : ℕ | 1 ≤ a} ⊆ ⋃ m : Fin t, F' m := by
    intro a _
    have hmem : (fun _ : Fin k ↦ a) ∈ ⋃ m : Fin t, F m := by
      rw [hF_univ]
      exact Set.mem_univ _
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  obtain ⟨m, L₀, u, hprog⟩ := exists_infinite_modEq_progression (by omega : 0 < b) F' hcov
  let x₀ : ℕ := b ^ (L₀ + 1) - u % b ^ L₀
  let M : ℕ := b ^ (L₀ + 1)
  have hM : 1 ≤ M := Nat.pow_pos (by omega)
  let H : Set ℕ := {h : ℕ | N₁ ≤ h ∧ M ∣ h}
  refine ⟨m, x₀, H, lowerAsympDensity_multiples_tail_pos N₁ hM,
    fun h hh j ↦ hN₁ h hh.1 j, ?_⟩
  intro h hh j i
  rcases hh with ⟨hhN₁, hMdvd⟩
  have hP_nonneg : 0 ≤ (P j).eval (h : ℤ) := hN₁ h hhN₁ j
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hP_nonneg
  have hhdvd : (h : ℤ) ∣ (P j).eval (h : ℤ) := by
    have hdvd_sub := Polynomial.sub_dvd_eval_sub (h : ℤ) 0 (P j)
    rwa [sub_zero, hzero j, sub_zero] at hdvd_sub
  have hMp_int : (M : ℤ) ∣ (p : ℤ) := by
    rw [← hp]
    exact dvd_trans (Int.ofNat_dvd.mpr hMdvd) hhdvd
  have hMp : M ∣ p := Int.ofNat_dvd.mp hMp_int
  let d : ℕ := (i : ℕ) + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hdb : d < b := Nat.succ_lt_succ i.isLt
  obtain ⟨w, hw_u, hw_x₀⟩ := exists_aligned_residue (b := b) L₀ u hd1 hdb
  have hS : {a ∈ F' m | 1 ≤ a ∧ a ≡ w [MOD M]}.Infinite :=
    hprog (L₀ + 1) (Nat.le_succ L₀) w hw_u
  let ψ : ℕ → Fin k → ℕ := fun a _ ↦ a + (x₀ + p)
  have hψ_inj : Injective ψ := by
    intro a₁ a₂ hψ
    have heval := congr_fun hψ ⟨0, hk⟩
    dsimp only [ψ] at heval
    exact add_right_cancel heval
  refine (hS.image (fun a₁ _ a₂ _ h ↦ hψ_inj h)).mono ?_
  rintro _ ⟨a, ⟨haF, ha1, hamod⟩, rfl⟩
  refine ⟨⟨fun _ ↦ a, haF, fun _ ↦ ?_⟩, ?_⟩
  · dsimp only [ψ]
    push_cast
    rw [hp]
  · rw [mem_raimiPolyPart_iff]
    have hpos : ψ a ⟨0, hk⟩ ≠ 0 := by
      dsimp only [ψ]
      omega
    simp only [hpos, ↓reduceIte]
    have hp_mod : p ≡ 0 [MOD M] := Nat.mod_eq_zero_of_dvd hMp
    have hsum_mod : a + (x₀ + p) ≡ d * b ^ L₀ [MOD M] := by
      calc a + (x₀ + p) = (a + x₀) + p := by ring
        _ ≡ (w + x₀) + 0 [MOD M] := (hamod.add_right x₀).add hp_mod
        _ = w + x₀ := by simp
        _ ≡ d * b ^ L₀ [MOD M] := hw_x₀
    exact lastNonzeroDigit_eq_of_modEq hd1 hdb hsum_mod

/-- Concrete non-vacuity specialization of `exists_partition_polynomial_raimi` to `r = 2` partition
cells on $\mathbb{N}^2$ (`k = 2`) and the non-constant integer polynomial family
`![X, X ^ 2] : Fin 2 → Polynomial ℤ` (`f = 2`). -/
theorem exists_partition_polynomial_raimi_quad (t : ℕ) :
    ∃ E : Fin 2 → Set (Fin 2 → ℕ),
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set (Fin 2 → ℕ),
        Pairwise (Disjoint on F) →
        (⋃ j, F j) = Set.univ →
        ∃ (m : Fin t) (x₀ : ℕ) (H : Set ℕ),
          0 < MeasureTheory.lowerAsympDensity Measure.count (fun N ↦ Set.Icc 1 N) H ∧
          (∀ h ∈ H, ∀ j : Fin 2, 0 ≤ (![Polynomial.X, Polynomial.X ^ 2] j).eval (h : ℤ)) ∧
          ∀ h ∈ H, ∀ j : Fin 2, ∀ i : Fin 2,
            ({y : Fin 2 → ℕ | ∃ x ∈ F m,
              ∀ c : Fin 2,
                (y c : ℤ) =
                  (x c : ℤ) +
                    ((x₀ : ℤ) + (![Polynomial.X, Polynomial.X ^ 2] j).eval (h : ℤ))} ∩
                E i).Infinite := by
  refine exists_partition_polynomial_raimi (by decide) (by decide) t
    ![Polynomial.X, Polynomial.X ^ 2] ?_ ?_ ?_
  · intro j
    fin_cases j <;> simp
  · intro j
    fin_cases j <;> simp
  · intro j
    fin_cases j <;> simp

end Papers.arxiv_2512_00935

end
