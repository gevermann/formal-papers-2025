module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.OptimisticQFT
public import CslibFrontier.Algorithms.Quantum.PeriodFinding
public import CslibFrontier.Foundations.Quantum.Measurement.Overlap

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimistic Multiplication and Shor's Factoring Algorithm (Theorems 6 and 7)

This module formalizes Section 3 and Appendix C (`app:shor-oqft-proof`) of `arXiv:2505.00701`:

* **Theorem 6 (`thm:opt-mult`, Optimistic multiplier)**: replacing the four `n`-qubit QFTs inside
  an in-place modular multiplier `|y⟩ ↦ |c y mod N⟩` (`2^(n - 1) < N ≤ 2^n`,
  `gcd(c, N) = gcd(c - 1, N) = 1`) with optimistic QFTs of error `ε` yields an optimistic
  multiplier with average squared error at most `16 * (2^n / N) * ε ≤ 32 * ε`.
* **Theorem 7 (`shoroqftthm`, Factoring with the optimistic multiplier)**: implementing modular
  exponentiation `|x⟩|r⟩ ↦ |x⟩|r g^x mod N⟩` via `k` controlled optimistic multipliers with
  average squared error `δ` yields average state distance `≤ k * √δ`, average squared overlap
  `≥ 1 - 2 * k * √δ` (Equation at L1079), and period-recovery probability lower-bounded via
  `Cslib.Quantum.HasExactPeriod.periodFindingOutcome_recover` and
  `Cslib.Quantum.abs_measureProb_sub_le_norm_sub`.

## Main definitions

* `Papers.arxiv_2505_00701.padModBits`: embeds `y : Fin N` into `Fin (n + a) → Bool` as
  little-endian `natToBitsLittle n y.val` padded with `a` zero ancillas.
* `Papers.arxiv_2505_00701.FourQftMultiplier`: structure capturing a 4-QFT modular multiplier
  `|y, 0⟩ ↦ |c y mod N, 0⟩` whose four `n`-qubit QFT slots act on the computational basis slices
  `|y⟩`, `|c y mod N⟩`, `|w(y)⟩` (top `n` bits of `((c - 1) y mod N) / N`), and `|c y mod N⟩`.
* `Papers.arxiv_2505_00701.FourQftMultiplier.replaceQfts`: unitary obtained by substituting
  optimistic QFTs into the four QFT slots.
* `Papers.arxiv_2505_00701.modExpOptUnitary`, `shorExactState`, `shorOptState`: exact and
  optimistic controlled modular exponentiation states in Shor's algorithm.

## Main results

* `Papers.arxiv_2505_00701.exists_fourQftMultiplier`: unconditional non-vacuity witness showing
  a genuine `FourQftMultiplier` using `qftBitRev n` and `(qftBitRev n)⁻¹` exists for all valid
  `(n, N, c)`.
* `Papers.arxiv_2505_00701.optimisticMultiplier_error_le` and
  `Papers.arxiv_2505_00701.optimisticMultiplier_error_le_32`: **Theorem 6** (`thm:opt-mult`).
* `Papers.arxiv_2505_00701.shor_optimistic_dist_avg_le`,
  `Papers.arxiv_2505_00701.shor_optimistic_overlap_avg_ge`,
  `Papers.arxiv_2505_00701.shor_optimistic_measureProb_avg_ge`, and
  `Papers.arxiv_2505_00701.shor_optimistic_periodFinding_recover_ge`: **Theorem 7**
  (`shoroqftthm`).
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real InnerProductSpace

/-! ### Arithmetic Injectivity and Modular Register Encoding -/

section ModularEncoding

/-- Embeds `y : Fin N` into an `(n + a)`-qubit computational basis string: little-endian `n`-bit
representation of `y.val` on `[0, n)` and `false` on the `a` ancilla wires `[n, n + a)`. -/
def padModBits (n N a : ℕ) (y : Fin N) : Fin (n + a) → Bool :=
  fun i => if h : i.val < n then natToBitsLittle n y.val ⟨i.val, h⟩ else false

/-- `padModBits n N a` is injective whenever `N ≤ 2^n`. -/
theorem padModBits_injective {n N a : ℕ} (hN : N ≤ 2 ^ n) :
    Function.Injective (padModBits n N a) := by
  intro y₁ y₂ h
  have hbits : natToBitsLittle n y₁.val = natToBitsLittle n y₂.val := by
    funext i
    have hi := congrFun h (Fin.castAdd a i)
    simp only [padModBits, Fin.val_castAdd, i.isLt, ↓reduceDIte] at hi
    exact hi
  have h1 : bitsToNatLittle (natToBitsLittle n y₁.val) = y₁.val :=
    bitsToNatLittle_natToBitsLittle n (lt_of_lt_of_le y₁.isLt hN)
  have h2 : bitsToNatLittle (natToBitsLittle n y₂.val) = y₂.val :=
    bitsToNatLittle_natToBitsLittle n (lt_of_lt_of_le y₂.isLt hN)
  exact Fin.ext (by rw [← h1, ← h2, hbits])

/-- Modular multiplication `y ↦ (c * y) % N` is injective on `Fin N` when `Nat.Coprime c N`. -/
theorem modMul_injective {N c : ℕ} (hc : Nat.Coprime c N) :
    Function.Injective (fun y : Fin N => (c * y.val) % N) := by
  intro y₁ y₂ h
  have hmod : c * y₁.val ≡ c * y₂.val [MOD N] := h
  have hcancel : y₁.val ≡ y₂.val [MOD N] := Nat.ModEq.cancel_left_of_coprime hc.symm hmod
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt y₁.isLt, Nat.mod_eq_of_lt y₂.isLt] at hcancel)

/-- Modular multiplication `y ↦ ⟨(c * y) % N, _⟩` is a bijection on `Fin N` for coprime `c, N`. -/
noncomputable def modMulEquiv {N c : ℕ} (hN : 0 < N) (hc : Nat.Coprime c N) : Fin N ≃ Fin N :=
  Equiv.ofBijective (fun y : Fin N => ⟨(c * y.val) % N, Nat.mod_lt _ hN⟩)
    ((Finite.injective_iff_bijective).mp fun _ _ h =>
      modMul_injective hc (congrArg Fin.val h))

/-- Top `n` binary fraction bits of `((c - 1) * y mod N) / N`: `⌊2^n * ((c - 1) * y % N) / N⌋`. -/
def topFracBits (n N c : ℕ) (y : Fin N) : ℕ :=
  (2 ^ n * (((c - 1) * y.val) % N)) / N

/-- `topFracBits n N c y < 2^n` whenever `0 < N`. -/
theorem topFracBits_lt {n N c : ℕ} (hN : 0 < N) (y : Fin N) :
    topFracBits n N c y < 2 ^ n := by
  unfold topFracBits
  rw [Nat.div_lt_iff_lt_mul hN]
  have hlt : ((c - 1) * y.val) % N < N := Nat.mod_lt _ hN
  exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)

/-- `topFracBits n N c` is injective on `Fin N` whenever `N ≤ 2^n` and `Nat.Coprime (c - 1) N`. -/
theorem topFracBits_injective {n N c : ℕ} (hN : N ≤ 2 ^ n) (hc1 : Nat.Coprime (c - 1) N) :
    Function.Injective (topFracBits n N c) := by
  intro y₁ y₂ h
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 y₁
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  set a := ((c - 1) * y₁.val) % N
  set b := ((c - 1) * y₂.val) % N
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ n * a + N ≤ 2 ^ n * b := by
        have hstep : 2 ^ n * (a + 1) ≤ 2 ^ n * b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
        rw [mul_add, mul_one] at hstep
        omega
      have hdiv : (2 ^ n * a) / N + 1 ≤ (2 ^ n * b) / N := by
        calc (2 ^ n * a) / N + 1
            = (2 ^ n * a + N) / N := (Nat.add_div_right _ hNpos).symm
          _ ≤ (2 ^ n * b) / N := Nat.div_le_div_right hle
      change (2 ^ n * a) / N = (2 ^ n * b) / N at h
      omega
    · have hle : 2 ^ n * b + N ≤ 2 ^ n * a := by
        have hstep : 2 ^ n * (b + 1) ≤ 2 ^ n * a := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hgt)
        rw [mul_add, mul_one] at hstep
        omega
      have hdiv : (2 ^ n * b) / N + 1 ≤ (2 ^ n * a) / N := by
        calc (2 ^ n * b) / N + 1
            = (2 ^ n * b + N) / N := (Nat.add_div_right _ hNpos).symm
          _ ≤ (2 ^ n * a) / N := Nat.div_le_div_right hle
      change (2 ^ n * a) / N = (2 ^ n * b) / N at h
      omega
  exact modMul_injective hc1 hab

/-- Norm of `(place e Q̃ - place e Q) |st⟩` equals the local norm `‖(Q̃ - Q) |st ∘ e⟩‖`. -/
theorem norm_place_sub_ket {n total : ℕ} (e : Fin n ↪ Fin total) (Q Q_tilde : Gate n)
    (st : Fin total → Bool) :
    ‖unitaryEquiv (place e Q_tilde) (ket st) - unitaryEquiv (place e Q) (ket st)‖ =
      ‖unitaryEquiv Q_tilde (ket (st ∘ e)) - unitaryEquiv Q (ket (st ∘ e))‖ := by
  have hsq : ‖unitaryEquiv (place e Q_tilde) (ket st) - unitaryEquiv (place e Q) (ket st)‖ ^ 2 =
      ‖unitaryEquiv Q_tilde (ket (st ∘ e)) - unitaryEquiv Q (ket (st ∘ e))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ y : Fin total → Bool,
        (unitaryEquiv (place e Q_tilde) (ket st) - unitaryEquiv (place e Q) (ket st)).ofLp y =
          if ∀ j, (¬∃ i, e i = j) → y j = st j then
            (unitaryEquiv Q_tilde (ket (st ∘ e)) - unitaryEquiv Q (ket (st ∘ e))).ofLp (y ∘ e)
          else 0 := fun y => by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        place_apply]
      split_ifs <;> simp
    simp_rw [hcoord]
    have hfilt : (∑ y : Fin total → Bool,
          ‖if ∀ j, (¬∃ i, e i = j) → y j = st j then
              (unitaryEquiv Q_tilde (ket (st ∘ e)) - unitaryEquiv Q (ket (st ∘ e))).ofLp (y ∘ e)
            else 0‖ ^ 2) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin total → Bool =>
            ∀ j, (¬∃ i, e i = j) → y j = st j),
          ‖(unitaryEquiv Q_tilde (ket (st ∘ e)) -
            unitaryEquiv Q (ket (st ∘ e))).ofLp (y ∘ e)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun y _ => y ∘ e) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
      · rw [hy₁ j hj, hy₂ j hj]
    · intro u _
      classical
      let y : Fin total → Bool := fun j =>
        if h : ∃ i, e i = j then u (Classical.choose h) else st j
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj; simp [y, hj]
      · funext i
        have hex : ∃ i', e i' = e i := ⟨i, rfl⟩
        simp only [Function.comp_apply, y, dite_eq_left hex]
        exact congrArg u (e.injective (Classical.choose_spec hex))
    · intro _ _; rfl
  nlinarith [norm_nonneg (unitaryEquiv (place e Q_tilde) (ket st) -
      unitaryEquiv (place e Q) (ket st)),
    norm_nonneg (unitaryEquiv Q_tilde (ket (st ∘ e)) - unitaryEquiv Q (ket (st ∘ e)))]

end ModularEncoding

/-! ### Theorem 6: Optimistic Multiplier (`thm:opt-mult`) -/

section OptimisticMultiplier

/-- A 4-QFT in-place modular multiplier implementing `|y, 0^a⟩ ↦ |c y mod N, 0^a⟩` for all
`y : Fin N` (as in [Kahanamoku-Meyer & Yao 2024, Appendix E], referenced in Theorem 6
`thm:opt-mult` of `arXiv:2505.00701`), with four `n`-qubit QFT slots `Q₁, Q₂, Q₃, Q₄` acting
respectively on the computational basis slices `|y⟩`, `|c y mod N⟩`, `|w(y)⟩` (top `n` bits of
`((c - 1) y mod N) / N`), and `|c y mod N⟩`. -/
structure FourQftMultiplier (n N c : ℕ) (hN_pos : 0 < N) (a : ℕ) where
  /-- Unitary preceding the first QFT slot `Q₁`. -/
  W₁ : Gate (n + a)
  /-- Unitary between the first QFT slot `Q₁` and the second QFT slot `Q₂`. -/
  W₂ : Gate (n + a)
  /-- Unitary between the second QFT slot `Q₂` and the third QFT slot `Q₃`. -/
  W₃ : Gate (n + a)
  /-- Unitary between the third QFT slot `Q₃` and the fourth QFT slot `Q₄`. -/
  W₄ : Gate (n + a)
  /-- Unitary following the fourth QFT slot `Q₄`. -/
  W₅ : Gate (n + a)
  /-- Wire embedding of the `n`-qubit register acted on by `Q₁`. -/
  e₁ : Fin n ↪ Fin (n + a)
  /-- Wire embedding of the `n`-qubit register acted on by `Q₂`. -/
  e₂ : Fin n ↪ Fin (n + a)
  /-- Wire embedding of the `n`-qubit register acted on by `Q₃`. -/
  e₃ : Fin n ↪ Fin (n + a)
  /-- Wire embedding of the `n`-qubit register acted on by `Q₄`. -/
  e₄ : Fin n ↪ Fin (n + a)
  /-- Exact `n`-qubit QFT gate in slot 1. -/
  Q₁ : Gate n
  /-- Exact `n`-qubit QFT gate in slot 2. -/
  Q₂ : Gate n
  /-- Exact `n`-qubit QFT gate in slot 3. -/
  Q₃ : Gate n
  /-- Exact `n`-qubit QFT gate in slot 4. -/
  Q₄ : Gate n
  /-- Computational basis bitstring entering slot 1 for input `y : Fin N`. -/
  st₁ : Fin N → (Fin (n + a) → Bool)
  /-- Computational basis bitstring entering slot 2 for input `y : Fin N`. -/
  st₂ : Fin N → (Fin (n + a) → Bool)
  /-- Computational basis bitstring entering slot 3 for input `y : Fin N`. -/
  st₃ : Fin N → (Fin (n + a) → Bool)
  /-- Computational basis bitstring entering slot 4 for input `y : Fin N`. -/
  st₄ : Fin N → (Fin (n + a) → Bool)
  stage1_ket : ∀ y : Fin N,
    unitaryEquiv W₁ (ket (padModBits n N a y)) = ket (st₁ y)
  stage2_ket : ∀ y : Fin N,
    unitaryEquiv (W₂ * place e₁ Q₁ * W₁) (ket (padModBits n N a y)) = ket (st₂ y)
  stage3_ket : ∀ y : Fin N,
    unitaryEquiv (W₃ * place e₂ Q₂ * W₂ * place e₁ Q₁ * W₁) (ket (padModBits n N a y)) =
      ket (st₃ y)
  stage4_ket : ∀ y : Fin N,
    unitaryEquiv
      (W₄ * place e₃ Q₃ * W₃ * place e₂ Q₂ * W₂ * place e₁ Q₁ * W₁)
      (ket (padModBits n N a y)) = ket (st₄ y)
  exact_action : ∀ y : Fin N,
    unitaryEquiv
      (W₅ * place e₄ Q₄ * W₄ * place e₃ Q₃ * W₃ * place e₂ Q₂ * W₂ * place e₁ Q₁ * W₁)
      (ket (padModBits n N a y)) =
      ket (padModBits n N a ⟨(c * y.val) % N, Nat.mod_lt _ hN_pos⟩)
  slice1_eq : ∀ y : Fin N, st₁ y ∘ e₁ = natToBitsLittle n y.val
  slice2_eq : ∀ y : Fin N, st₂ y ∘ e₂ = natToBitsLittle n ((c * y.val) % N)
  slice3_eq : ∀ y : Fin N, st₃ y ∘ e₃ = natToBitsLittle n (topFracBits n N c y)
  slice4_eq : ∀ y : Fin N, st₄ y ∘ e₄ = natToBitsLittle n ((c * y.val) % N)

/-- Exact unitary of a `FourQftMultiplier`. -/
noncomputable def FourQftMultiplier.exactGate {n N c : ℕ} {hN_pos : 0 < N} {a : ℕ}
    (M : FourQftMultiplier n N c hN_pos a) : Gate (n + a) :=
  M.W₅ * place M.e₄ M.Q₄ * M.W₄ * place M.e₃ M.Q₃ * M.W₃ *
    place M.e₂ M.Q₂ * M.W₂ * place M.e₁ M.Q₁ * M.W₁

/-- Optimistic multiplier obtained by replacing the four `n`-qubit QFTs `Q₁, Q₂, Q₃, Q₄` with
approximations `Q̃₁, Q̃₂, Q̃₃, Q̃₄`. -/
noncomputable def FourQftMultiplier.replaceQfts {n N c : ℕ} {hN_pos : 0 < N} {a : ℕ}
    (M : FourQftMultiplier n N c hN_pos a)
    (Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄ : Gate n) : Gate (n + a) :=
  M.W₅ * place M.e₄ Q_tilde₄ * M.W₄ * place M.e₃ Q_tilde₃ * M.W₃ *
    place M.e₂ Q_tilde₂ * M.W₂ * place M.e₁ Q_tilde₁ * M.W₁

/-- Elementary 4-term Cauchy-Schwarz inequality:
`(a₁ + a₂ + a₃ + a₄)² ≤ 4 * (a₁² + a₂² + a₃² + a₄²)`. -/
private theorem sq_add4_le (a₁ a₂ a₃ a₄ : ℝ) :
    (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  have h : 0 ≤ (a₁ - a₂) ^ 2 + (a₁ - a₃) ^ 2 + (a₁ - a₄) ^ 2 +
      (a₂ - a₃) ^ 2 + (a₂ - a₄) ^ 2 + (a₃ - a₄) ^ 2 := by positivity
  linarith

private theorem unitaryEquiv_mul_apply {m : ℕ} (A B : Gate m) (ψ : Qubits m) :
    unitaryEquiv (A * B) ψ = unitaryEquiv A (unitaryEquiv B ψ) := by
  rw [unitaryEquiv_mul]; rfl

private theorem norm_unitaryEquiv_comp_sub {m : ℕ} (A B₁ B₂ C : Gate m) (ψ : Qubits m) :
    ‖unitaryEquiv (A * B₁ * C) ψ - unitaryEquiv (A * B₂ * C) ψ‖ =
      ‖unitaryEquiv B₁ (unitaryEquiv C ψ) - unitaryEquiv B₂ (unitaryEquiv C ψ)‖ := by
  rw [unitaryEquiv_mul_apply, unitaryEquiv_mul_apply, unitaryEquiv_mul_apply,
    unitaryEquiv_mul_apply, ← map_sub, (unitaryEquiv A).norm_map]

/-- Sum of squared errors of an optimistic unitary over any injective slice family `s : Fin N → _`
is bounded by `2^n * ε`. -/
private theorem sum_sq_error_of_injective_slice {n N : ℕ} {Q Q_tilde : Gate n} {ε : ℝ}
    (hopt : IsOptimisticUnitary (unitaryEquiv Q) (unitaryEquiv Q_tilde) ε)
    {s : Fin N → (Fin n → Bool)} (hs : Function.Injective s) :
    ∑ y : Fin N, ‖unitaryEquiv Q_tilde (ket (s y)) - unitaryEquiv Q (ket (s y))‖ ^ 2 ≤
      ((2 ^ n : ℕ) : ℝ) * ε := by
  have hfrob : frobeniusErrorSq (unitaryEquiv Q) (unitaryEquiv Q_tilde) ≤ ε := hopt
  rw [frobeniusErrorSq_unitaryEquiv_eq_sum] at hfrob
  have hsum_eq : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ‖(Q_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x -
          (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x‖ ^ 2) =
      ∑ x : Fin n → Bool, ‖unitaryEquiv Q_tilde (ket x) - unitaryEquiv Q (ket x)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_eq] at hfrob
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have htot : ∑ x : Fin n → Bool, ‖unitaryEquiv Q_tilde (ket x) - unitaryEquiv Q (ket x)‖ ^ 2 ≤
      ((2 ^ n : ℕ) : ℝ) * ε := by
    exact (div_le_iff₀ hpos).mp hfrob |>.trans_eq (mul_comm _ _)
  have hsub : ∑ y : Fin N, ‖unitaryEquiv Q_tilde (ket (s y)) - unitaryEquiv Q (ket (s y))‖ ^ 2 ≤
      ∑ x : Fin n → Bool, ‖unitaryEquiv Q_tilde (ket x) - unitaryEquiv Q (ket x)‖ ^ 2 := by
    rw [← Finset.sum_image (f :=
      fun x => ‖unitaryEquiv Q_tilde (ket x) - unitaryEquiv Q (ket x)‖ ^ 2)
      (fun a _ b _ h => hs h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
  exact hsub.trans htot

/-- **Theorem 6 (`thm:opt-mult`, exact ratio form)**:
For any 4-QFT modular multiplier `M` with `N ≤ 2^n` and `gcd(c, N) = gcd(c - 1, N) = 1`, replacing
each of its four `n`-qubit QFTs with an optimistic approximation of error `ε` yields an optimistic
multiplier with average squared error over `y : Fin N` at most `16 * (2^n / N) * ε`. -/
theorem optimisticMultiplier_error_le {n N c a : ℕ} {hN_pos : 0 < N}
    (hN_le : N ≤ 2 ^ n) (hc : Nat.Coprime c N) (hc1 : Nat.Coprime (c - 1) N)
    (M : FourQftMultiplier n N c hN_pos a)
    {Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄ : Gate n} {ε : ℝ}
    (h1 : IsOptimisticUnitary (unitaryEquiv M.Q₁) (unitaryEquiv Q_tilde₁) ε)
    (h2 : IsOptimisticUnitary (unitaryEquiv M.Q₂) (unitaryEquiv Q_tilde₂) ε)
    (h3 : IsOptimisticUnitary (unitaryEquiv M.Q₃) (unitaryEquiv Q_tilde₃) ε)
    (h4 : IsOptimisticUnitary (unitaryEquiv M.Q₄) (unitaryEquiv Q_tilde₄) ε) :
    (∑ y : Fin N,
        ‖unitaryEquiv (M.replaceQfts Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄)
          (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(c * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
      (N : ℝ) ≤
      16 * (((2 ^ n : ℕ) : ℝ) / (N : ℝ)) * ε := by
  have hpoint : ∀ y : Fin N,
      ‖unitaryEquiv (M.replaceQfts Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄) (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(c * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ≤
        ‖unitaryEquiv Q_tilde₁ (ket (M.st₁ y ∘ M.e₁)) - unitaryEquiv M.Q₁ (ket (M.st₁ y ∘ M.e₁))‖ +
        ‖unitaryEquiv Q_tilde₂ (ket (M.st₂ y ∘ M.e₂)) - unitaryEquiv M.Q₂ (ket (M.st₂ y ∘ M.e₂))‖ +
        ‖unitaryEquiv Q_tilde₃ (ket (M.st₃ y ∘ M.e₃)) - unitaryEquiv M.Q₃ (ket (M.st₃ y ∘ M.e₃))‖ +
        ‖unitaryEquiv Q_tilde₄ (ket (M.st₄ y ∘ M.e₄)) -
          unitaryEquiv M.Q₄ (ket (M.st₄ y ∘ M.e₄))‖ := by
    intro y
    rw [← M.exact_action y]
    let ψ := ket (padModBits n N a y)
    let P₁ := place M.e₁ M.Q₁; let P_tilde₁ := place M.e₁ Q_tilde₁
    let P₂ := place M.e₂ M.Q₂; let P_tilde₂ := place M.e₂ Q_tilde₂
    let P₃ := place M.e₃ M.Q₃; let P_tilde₃ := place M.e₃ Q_tilde₃
    let P₄ := place M.e₄ M.Q₄; let P_tilde₄ := place M.e₄ Q_tilde₄
    let A₄ := M.W₅ * P_tilde₄ * M.W₄ * P_tilde₃ * M.W₃ * P_tilde₂ * M.W₂
    let A₃ := M.W₅ * P_tilde₄ * M.W₄ * P_tilde₃ * M.W₃
    let A₂ := M.W₅ * P_tilde₄ * M.W₄
    let A₁ := M.W₅
    let v₀ := unitaryEquiv (A₄ * P_tilde₁ * M.W₁) ψ
    let v₁ := unitaryEquiv (A₄ * P₁ * M.W₁) ψ
    let v₂ := unitaryEquiv (A₃ * P₂ * (M.W₂ * P₁ * M.W₁)) ψ
    let v₃ := unitaryEquiv (A₂ * P₃ * (M.W₃ * P₂ * M.W₂ * P₁ * M.W₁)) ψ
    let v₄ := unitaryEquiv (A₁ * P₄ * (M.W₄ * P₃ * M.W₃ * P₂ * M.W₂ * P₁ * M.W₁)) ψ
    have hv0_eq : unitaryEquiv (M.replaceQfts Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄) ψ = v₀ := by
      dsimp only [v₀, A₄, FourQftMultiplier.replaceQfts, P_tilde₁, P_tilde₂, P_tilde₃, P_tilde₄]
    have hv4_eq : unitaryEquiv
        (M.W₅ * P₄ * M.W₄ * P₃ * M.W₃ * P₂ * M.W₂ * P₁ * M.W₁) ψ = v₄ :=
      congrArg (fun G => unitaryEquiv G ψ) (by simp only [A₁, mul_assoc])
    have ht1 : ‖v₀ - v₁‖ =
        ‖unitaryEquiv Q_tilde₁ (ket (M.st₁ y ∘ M.e₁)) -
          unitaryEquiv M.Q₁ (ket (M.st₁ y ∘ M.e₁))‖ := by
      dsimp only [v₀, v₁]
      rw [norm_unitaryEquiv_comp_sub, M.stage1_ket y, norm_place_sub_ket]
    have ht2 : ‖v₁ - v₂‖ =
        ‖unitaryEquiv Q_tilde₂ (ket (M.st₂ y ∘ M.e₂)) -
          unitaryEquiv M.Q₂ (ket (M.st₂ y ∘ M.e₂))‖ := by
      have hv1' : v₁ = unitaryEquiv (A₃ * P_tilde₂ * (M.W₂ * P₁ * M.W₁)) ψ :=
        congrArg (fun G => unitaryEquiv G ψ) (by simp only [A₄, A₃, mul_assoc])
      rw [hv1']; dsimp only [v₂]
      rw [norm_unitaryEquiv_comp_sub, M.stage2_ket y, norm_place_sub_ket]
    have ht3 : ‖v₂ - v₃‖ =
        ‖unitaryEquiv Q_tilde₃ (ket (M.st₃ y ∘ M.e₃)) -
          unitaryEquiv M.Q₃ (ket (M.st₃ y ∘ M.e₃))‖ := by
      have hv2' : v₂ = unitaryEquiv (A₂ * P_tilde₃ * (M.W₃ * P₂ * M.W₂ * P₁ * M.W₁)) ψ :=
        congrArg (fun G => unitaryEquiv G ψ) (by simp only [A₃, A₂, mul_assoc])
      rw [hv2']; dsimp only [v₃]
      rw [norm_unitaryEquiv_comp_sub, M.stage3_ket y, norm_place_sub_ket]
    have ht4 : ‖v₃ - v₄‖ =
        ‖unitaryEquiv Q_tilde₄ (ket (M.st₄ y ∘ M.e₄)) -
          unitaryEquiv M.Q₄ (ket (M.st₄ y ∘ M.e₄))‖ := by
      have hv3' : v₃ =
          unitaryEquiv (A₁ * P_tilde₄ * (M.W₄ * P₃ * M.W₃ * P₂ * M.W₂ * P₁ * M.W₁)) ψ :=
        congrArg (fun G => unitaryEquiv G ψ) (by simp only [A₂, A₁, mul_assoc])
      rw [hv3']; dsimp only [v₄]
      rw [norm_unitaryEquiv_comp_sub, M.stage4_ket y, norm_place_sub_ket]
    have htri : ‖v₀ - v₄‖ ≤ ‖v₀ - v₁‖ + ‖v₁ - v₂‖ + ‖v₂ - v₃‖ + ‖v₃ - v₄‖ := by
      calc ‖v₀ - v₄‖ = ‖(v₀ - v₁) + (v₁ - v₂) + (v₂ - v₃) + (v₃ - v₄)‖ := by
            congr 1; abel
        _ ≤ ‖(v₀ - v₁) + (v₁ - v₂) + (v₂ - v₃)‖ + ‖v₃ - v₄‖ := norm_add_le _ _
        _ ≤ ‖(v₀ - v₁) + (v₁ - v₂)‖ + ‖v₂ - v₃‖ + ‖v₃ - v₄‖ := by
            linarith [norm_add_le ((v₀ - v₁) + (v₁ - v₂)) (v₂ - v₃)]
        _ ≤ ‖v₀ - v₁‖ + ‖v₁ - v₂‖ + ‖v₂ - v₃‖ + ‖v₃ - v₄‖ := by
            linarith [norm_add_le (v₀ - v₁) (v₁ - v₂)]
    rw [hv0_eq, hv4_eq]
    rw [ht1, ht2, ht3, ht4] at htri
    exact htri
  have hinj1 : Function.Injective (fun y : Fin N => M.st₁ y ∘ M.e₁) := by
    intro y₁ y₂ h; dsimp only at h
    rw [M.slice1_eq y₁, M.slice1_eq y₂] at h
    have hb1 := bitsToNatLittle_natToBitsLittle n (lt_of_lt_of_le y₁.isLt hN_le)
    have hb2 := bitsToNatLittle_natToBitsLittle n (lt_of_lt_of_le y₂.isLt hN_le)
    exact Fin.ext (by rw [← hb1, ← hb2, h])
  have hinj2 : Function.Injective (fun y : Fin N => M.st₂ y ∘ M.e₂) := by
    intro y₁ y₂ h; dsimp only at h
    rw [M.slice2_eq y₁, M.slice2_eq y₂] at h
    have hb1 := bitsToNatLittle_natToBitsLittle n
      (lt_of_lt_of_le (Nat.mod_lt (c * y₁.val) hN_pos) hN_le)
    have hb2 := bitsToNatLittle_natToBitsLittle n
      (lt_of_lt_of_le (Nat.mod_lt (c * y₂.val) hN_pos) hN_le)
    exact modMul_injective hc (by dsimp only; rw [← hb1, ← hb2, h])
  have hinj3 : Function.Injective (fun y : Fin N => M.st₃ y ∘ M.e₃) := by
    intro y₁ y₂ h; dsimp only at h
    rw [M.slice3_eq y₁, M.slice3_eq y₂] at h
    have hb1 := bitsToNatLittle_natToBitsLittle n (topFracBits_lt (c := c) hN_pos y₁)
    have hb2 := bitsToNatLittle_natToBitsLittle n (topFracBits_lt (c := c) hN_pos y₂)
    exact topFracBits_injective hN_le hc1 (by rw [← hb1, ← hb2, h])
  have hinj4 : Function.Injective (fun y : Fin N => M.st₄ y ∘ M.e₄) := by
    intro y₁ y₂ h; dsimp only at h
    rw [M.slice4_eq y₁, M.slice4_eq y₂] at h
    have hb1 := bitsToNatLittle_natToBitsLittle n
      (lt_of_lt_of_le (Nat.mod_lt (c * y₁.val) hN_pos) hN_le)
    have hb2 := bitsToNatLittle_natToBitsLittle n
      (lt_of_lt_of_le (Nat.mod_lt (c * y₂.val) hN_pos) hN_le)
    exact modMul_injective hc (by dsimp only; rw [← hb1, ← hb2, h])
  have hs1 := sum_sq_error_of_injective_slice h1 hinj1
  have hs2 := sum_sq_error_of_injective_slice h2 hinj2
  have hs3 := sum_sq_error_of_injective_slice h3 hinj3
  have hs4 := sum_sq_error_of_injective_slice h4 hinj4
  have hsum : ∑ y : Fin N,
      ‖unitaryEquiv (M.replaceQfts Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄) (ket (padModBits n N a y)) -
        ket (padModBits n N a ⟨(c * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2 ≤
      16 * ((2 ^ n : ℕ) : ℝ) * ε := by
    have hle : ∑ y : Fin N,
        ‖unitaryEquiv (M.replaceQfts Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄)
          (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(c * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2 ≤
        ∑ y : Fin N, 4 *
          (‖unitaryEquiv Q_tilde₁ (ket (M.st₁ y ∘ M.e₁)) -
            unitaryEquiv M.Q₁ (ket (M.st₁ y ∘ M.e₁))‖ ^ 2 +
           ‖unitaryEquiv Q_tilde₂ (ket (M.st₂ y ∘ M.e₂)) -
             unitaryEquiv M.Q₂ (ket (M.st₂ y ∘ M.e₂))‖ ^ 2 +
           ‖unitaryEquiv Q_tilde₃ (ket (M.st₃ y ∘ M.e₃)) -
             unitaryEquiv M.Q₃ (ket (M.st₃ y ∘ M.e₃))‖ ^ 2 +
           ‖unitaryEquiv Q_tilde₄ (ket (M.st₄ y ∘ M.e₄)) -
             unitaryEquiv M.Q₄ (ket (M.st₄ y ∘ M.e₄))‖ ^ 2) := by
      refine Finset.sum_le_sum fun y _ => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (hpoint y) 2).trans (sq_add4_le _ _ _ _)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      at hle
    linarith
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  rw [div_le_iff₀ hN_posR]
  have hmul : 16 * (((2 ^ n : ℕ) : ℝ) / (N : ℝ)) * ε * (N : ℝ) =
      16 * ((2 ^ n : ℕ) : ℝ) * ε := by
    field_simp [hN_posR.ne']
  linarith

/-- **Theorem 6 (`thm:opt-mult`, `O(ε)` constant form)**:
When `2^(n - 1) < N ≤ 2^n` (`1 ≤ n`), `2^n / N ≤ 2`, so replacing the four `n`-qubit QFTs with
optimistic QFTs of error `ε` yields average squared error at most `32 * ε`. -/
theorem optimisticMultiplier_error_le_32 {n N c a : ℕ} (hn : 1 ≤ n)
    (hN_lo : 2 ^ (n - 1) < N) (hN_le : N ≤ 2 ^ n)
    (hc : Nat.Coprime c N) (hc1 : Nat.Coprime (c - 1) N)
    (M : FourQftMultiplier n N c (lt_of_le_of_lt (Nat.zero_le _) hN_lo) a)
    {Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄ : Gate n} {ε : ℝ}
    (h1 : IsOptimisticUnitary (unitaryEquiv M.Q₁) (unitaryEquiv Q_tilde₁) ε)
    (h2 : IsOptimisticUnitary (unitaryEquiv M.Q₂) (unitaryEquiv Q_tilde₂) ε)
    (h3 : IsOptimisticUnitary (unitaryEquiv M.Q₃) (unitaryEquiv Q_tilde₃) ε)
    (h4 : IsOptimisticUnitary (unitaryEquiv M.Q₄) (unitaryEquiv Q_tilde₄) ε) :
    (∑ y : Fin N,
        ‖unitaryEquiv (M.replaceQfts Q_tilde₁ Q_tilde₂ Q_tilde₃ Q_tilde₄)
          (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(c * y.val) % N,
            Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hN_lo)⟩)‖ ^ 2) /
      (N : ℝ) ≤ 32 * ε := by
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN_lo
  refine (optimisticMultiplier_error_le hN_le hc hc1 M h1 h2 h3 h4).trans ?_
  have hε_nn : 0 ≤ ε := (frobeniusErrorSq_nonneg _ _).trans h1
  have h2n : 2 ^ n ≤ 2 * N := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hratio : ((2 ^ n : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN_posR]
    exact_mod_cast h2n
  nlinarith

/-- Unconditional non-vacuity construction: for every `n, N, c` with `0 < N ≤ 2^n` and
`Nat.Coprime c N`, there exists a genuine `FourQftMultiplier n N c` on `n + 2 * n` qubits using
`Q₁ = Q₂ = Q₃ = qftBitRev n` and `Q₄ = (qftBitRev n)⁻¹`. -/
theorem exists_fourQftMultiplier {n N c : ℕ} (hN_pos : 0 < N) (hN_le : N ≤ 2 ^ n)
    (hc : Nat.Coprime c N) :
    ∃ M : FourQftMultiplier n N c hN_pos (2 * n),
      M.Q₁ = qftBitRev n ∧ M.Q₂ = qftBitRev n ∧ M.Q₃ = qftBitRev n ∧
      M.Q₄ = (qftBitRev n)⁻¹ := by
  let e₀ : Fin n ↪ Fin (n + 2 * n) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let e₁ : Fin n ↪ Fin (n + 2 * n) :=
    ⟨fun i => ⟨n + i.val, by omega⟩,
      fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let e₂ : Fin n ↪ Fin (n + 2 * n) :=
    ⟨fun i => ⟨2 * n + i.val, by omega⟩,
      fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have he₀ : ∀ i : Fin n, (e₀ i : ℕ) = i.val := fun _ => rfl
  have he₁ : ∀ i : Fin n, (e₁ i : ℕ) = n + i.val := fun _ => rfl
  have he₂ : ∀ i : Fin n, (e₂ i : ℕ) = 2 * n + i.val := fun _ => rfl
  have hofPerm_ket : ∀ (p : Equiv.Perm (Fin (n + 2 * n) → Bool)) (x : Fin (n + 2 * n) → Bool),
      unitaryEquiv (Gate.ofPerm p) (ket x) = ket (p x) := fun p x => by
    ext y
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Gate.ofPerm_apply]
  have hplace_one : ∀ (e : Fin n ↪ Fin (n + 2 * n)), place e 1 = 1 := fun e => by
    apply Subtype.ext; ext y x
    rw [place_apply, Submonoid.coe_one, Submonoid.coe_one, Matrix.one_apply, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hyx]
      by_cases h1 : ∀ j, (¬∃ i, e i = j) → y j = x j
      · rw [ite_eq_left h1]
        have hne : y ∘ e ≠ x ∘ e := by
          intro h; apply hyx; funext j
          by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
          · exact h1 j hj
        rw [ite_eq_right hne]
      · rw [ite_eq_right h1]
  -- Involution `f₁` XORing `cy mod N` into reg1 and `topFracBits` into reg2 when `reg0 < N`.
  let f₁ : (Fin (n + 2 * n) → Bool) → (Fin (n + 2 * n) → Bool) := fun s i =>
    let yNat := bitsToNatLittle (s ∘ e₀)
    if hlt : yNat < N then
      if h1 : i.val < n then s i
      else if h2 : i.val < 2 * n then
        s i ^^ natToBitsLittle n ((c * yNat) % N) ⟨i.val - n, by omega⟩
      else
        s i ^^ natToBitsLittle n (topFracBits n N c ⟨yNat, hlt⟩)
          ⟨i.val - 2 * n, by have := i.isLt; omega⟩
    else s i
  have hf₁_reg0 : ∀ s, f₁ s ∘ e₀ = s ∘ e₀ := fun s => by
    funext i
    simp only [Function.comp_apply, f₁]
    by_cases hlt : bitsToNatLittle (s ∘ e₀) < N
    · rw [dite_eq_left hlt, dite_eq_left (by rw [he₀]; exact i.isLt)]
    · rw [dite_eq_right hlt]
  have hf₁_inv : Function.Involutive f₁ := fun s => by
    funext i
    dsimp only [f₁]
    rw [hf₁_reg0 s]
    split_ifs <;> simp
  let p₁ : Equiv.Perm (Fin (n + 2 * n) → Bool) := hf₁_inv.toPerm
  -- Permutation swapping reg0 and reg1, then uncomputing reg1 (`c⁻¹ * reg0 mod N`) and reg2.
  let cInv : Fin N ≃ Fin N := (modMulEquiv hN_pos hc).symm
  let fSwap : (Fin (n + 2 * n) → Bool) → (Fin (n + 2 * n) → Bool) := fun s i =>
    if h1 : i.val < n then s ⟨n + i.val, by omega⟩
    else if h2 : i.val < 2 * n then s ⟨i.val - n, by omega⟩
    else s i
  have hfSwap_inv : Function.Involutive fSwap := fun s => by
    funext i
    by_cases h1 : i.val < n
    · simp only [fSwap, dite_eq_left h1, dite_eq_right (by omega : ¬n + i.val < n),
        dite_eq_left (by omega : n + i.val < 2 * n)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases h2 : i.val < 2 * n
      · simp only [fSwap, dite_eq_right h1, dite_eq_left h2,
          dite_eq_left (by omega : i.val - n < n)]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [fSwap, dite_eq_right h1, dite_eq_right h2]
  let f₂ : (Fin (n + 2 * n) → Bool) → (Fin (n + 2 * n) → Bool) := fun s i =>
    let zNat := bitsToNatLittle (s ∘ e₀)
    if hlt : zNat < N then
      let y := cInv ⟨zNat, hlt⟩
      if h1 : i.val < n then s i
      else if h2 : i.val < 2 * n then
        s i ^^ natToBitsLittle n y.val ⟨i.val - n, by omega⟩
      else
        s i ^^ natToBitsLittle n (topFracBits n N c y) ⟨i.val - 2 * n, by have := i.isLt; omega⟩
    else s i
  have hf₂_reg0 : ∀ s, f₂ s ∘ e₀ = s ∘ e₀ := fun s => by
    funext i
    simp only [Function.comp_apply, f₂]
    by_cases hlt : bitsToNatLittle (s ∘ e₀) < N
    · rw [dite_eq_left hlt, dite_eq_left (by rw [he₀]; exact i.isLt)]
    · rw [dite_eq_right hlt]
  have hf₂_inv : Function.Involutive f₂ := fun s => by
    funext i
    dsimp only [f₂]
    rw [hf₂_reg0 s]
    split_ifs <;> simp
  let W₁ : Gate (n + 2 * n) := Gate.ofPerm p₁
  let W₂ : Gate (n + 2 * n) := place e₀ (qftBitRev n)⁻¹
  let W₃ : Gate (n + 2 * n) := place e₁ (qftBitRev n)⁻¹
  let W₄ : Gate (n + 2 * n) := place e₂ (qftBitRev n)⁻¹
  let W₅ : Gate (n + 2 * n) :=
    Gate.ofPerm hf₂_inv.toPerm * Gate.ofPerm hfSwap_inv.toPerm * place e₁ (qftBitRev n)
  let st : Fin N → (Fin (n + 2 * n) → Bool) := fun y i =>
    if h1 : i.val < n then natToBitsLittle n y.val ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then natToBitsLittle n ((c * y.val) % N) ⟨i.val - n, by omega⟩
    else natToBitsLittle n (topFracBits n N c y) ⟨i.val - 2 * n, by have := i.isLt; omega⟩
  have hW₁_ket : ∀ y : Fin N, unitaryEquiv W₁ (ket (padModBits n N (2 * n) y)) = ket (st y) := by
    intro y
    rw [show W₁ = Gate.ofPerm p₁ from rfl, hofPerm_ket]
    congr 1; funext i
    have hreg0 : bitsToNatLittle (padModBits n N (2 * n) y ∘ e₀) = y.val := by
      have hcomp : padModBits n N (2 * n) y ∘ e₀ = natToBitsLittle n y.val := by
        funext j
        simp only [Function.comp_apply, padModBits,
          dite_eq_left (by rw [he₀]; exact j.isLt : (e₀ j : ℕ) < n)]
        exact congrArg (natToBitsLittle n y.val) (Fin.ext (he₀ j))
      rw [hcomp, bitsToNatLittle_natToBitsLittle n (lt_of_lt_of_le y.isLt hN_le)]
    change f₁ (padModBits n N (2 * n) y) i = st y i
    dsimp only [f₁, st]
    rw [hreg0, dite_eq_left y.isLt]
    by_cases h1 : i.val < n
    · simp [h1, padModBits]
    · by_cases h2 : i.val < 2 * n
      · simp [h1, h2, padModBits]
      · simp [h1, h2, padModBits]
  have hcancel : ∀ (e : Fin n ↪ Fin (n + 2 * n)) (Q : Gate n),
      place e Q⁻¹ * place e Q = 1 := fun e Q => by
    rw [← place_mul, inv_mul_cancel, hplace_one]
  have hcancel' : ∀ (e : Fin n ↪ Fin (n + 2 * n)) (Q : Gate n),
      place e Q * place e Q⁻¹ = 1 := fun e Q => by
    rw [← place_mul, mul_inv_cancel, hplace_one]
  have hW₂_eq : W₂ * place e₀ (qftBitRev n) * W₁ = W₁ := by
    dsimp only [W₂]; rw [hcancel e₀ (qftBitRev n), one_mul]
  have hW₃_eq : W₃ * place e₁ (qftBitRev n) * W₂ * place e₀ (qftBitRev n) * W₁ = W₁ := by
    calc W₃ * place e₁ (qftBitRev n) * W₂ * place e₀ (qftBitRev n) * W₁
        = (W₃ * place e₁ (qftBitRev n)) * (W₂ * place e₀ (qftBitRev n) * W₁) := by group
      _ = 1 * W₁ := by rw [hW₂_eq]; dsimp only [W₃]; rw [hcancel e₁ (qftBitRev n)]
      _ = W₁ := one_mul W₁
  have hW₄_eq : W₄ * place e₂ (qftBitRev n) * W₃ * place e₁ (qftBitRev n) *
      W₂ * place e₀ (qftBitRev n) * W₁ = W₁ := by
    calc W₄ * place e₂ (qftBitRev n) * W₃ * place e₁ (qftBitRev n) *
          W₂ * place e₀ (qftBitRev n) * W₁
        = (W₄ * place e₂ (qftBitRev n)) *
            (W₃ * place e₁ (qftBitRev n) * W₂ * place e₀ (qftBitRev n) * W₁) := by group
      _ = 1 * W₁ := by rw [hW₃_eq]; dsimp only [W₄]; rw [hcancel e₂ (qftBitRev n)]
      _ = W₁ := one_mul W₁
  refine ⟨{
    W₁ := W₁, W₂ := W₂, W₃ := W₃, W₄ := W₄, W₅ := W₅
    e₁ := e₀, e₂ := e₁, e₃ := e₂, e₄ := e₁
    Q₁ := qftBitRev n, Q₂ := qftBitRev n, Q₃ := qftBitRev n, Q₄ := (qftBitRev n)⁻¹
    st₁ := st, st₂ := st, st₃ := st, st₄ := st
    stage1_ket := hW₁_ket
    stage2_ket := fun y => by rw [hW₂_eq]; exact hW₁_ket y
    stage3_ket := fun y => by rw [hW₃_eq]; exact hW₁_ket y
    stage4_ket := fun y => by rw [hW₄_eq]; exact hW₁_ket y
    exact_action := fun y => by
      have htot : W₅ * place e₁ (qftBitRev n)⁻¹ * W₄ * place e₂ (qftBitRev n) * W₃ *
          place e₁ (qftBitRev n) * W₂ * place e₀ (qftBitRev n) * W₁ =
          Gate.ofPerm hf₂_inv.toPerm * Gate.ofPerm hfSwap_inv.toPerm * W₁ := by
        calc W₅ * place e₁ (qftBitRev n)⁻¹ * W₄ * place e₂ (qftBitRev n) * W₃ *
              place e₁ (qftBitRev n) * W₂ * place e₀ (qftBitRev n) * W₁
            = (W₅ * place e₁ (qftBitRev n)⁻¹) *
                (W₄ * place e₂ (qftBitRev n) * W₃ * place e₁ (qftBitRev n) *
                  W₂ * place e₀ (qftBitRev n) * W₁) := by group
          _ = Gate.ofPerm hf₂_inv.toPerm * Gate.ofPerm hfSwap_inv.toPerm *
                (place e₁ (qftBitRev n) * place e₁ (qftBitRev n)⁻¹) * W₁ := by
              rw [hW₄_eq]; dsimp only [W₅]; group
          _ = Gate.ofPerm hf₂_inv.toPerm * Gate.ofPerm hfSwap_inv.toPerm * W₁ := by
              rw [hcancel' e₁ (qftBitRev n), mul_one]
      rw [htot, unitaryEquiv_mul, unitaryEquiv_mul, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.trans_apply, hW₁_ket y, hofPerm_ket, hofPerm_ket]
      congr 1; funext i
      let cy : Fin N := ⟨(c * y.val) % N, Nat.mod_lt _ hN_pos⟩
      have hswap_reg0 : bitsToNatLittle (fSwap (st y) ∘ e₀) = cy.val := by
        have hcomp : fSwap (st y) ∘ e₀ = natToBitsLittle n cy.val := by
          funext j
          have hj0 : (e₀ j : ℕ) = j.val := he₀ j
          have hjlt : (e₀ j : ℕ) < n := by rw [hj0]; exact j.isLt
          simp only [Function.comp_apply, fSwap, dite_eq_left hjlt]
          dsimp only [st]
          rw [dite_eq_right (by omega : ¬n + (e₀ j : ℕ) < n),
            dite_eq_left (by have := j.isLt; omega : n + (e₀ j : ℕ) < 2 * n)]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hcomp, bitsToNatLittle_natToBitsLittle n (lt_of_lt_of_le cy.isLt hN_le)]
      have hcInv_cy : cInv cy = y := (modMulEquiv hN_pos hc).symm_apply_apply y
      change f₂ (fSwap (st y)) i = padModBits n N (2 * n) cy i
      dsimp only [f₂, padModBits]
      rw [hswap_reg0, dite_eq_left cy.isLt]
      have hcInv_eq : cInv ⟨cy.val, cy.isLt⟩ = y := hcInv_cy
      rw [hcInv_eq]
      by_cases h1 : i.val < n
      · simp only [dite_eq_left h1, fSwap, st, dite_eq_right (by omega : ¬n + i.val < n),
          dite_eq_left (by omega : n + i.val < 2 * n), cy]
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases h2 : i.val < 2 * n
        · simp only [dite_eq_right h1, dite_eq_left h2, fSwap, st,
            dite_eq_left (by omega : i.val - n < n), Bool.xor_self]
        · simp only [dite_eq_right h1, dite_eq_right h2, fSwap, st, Bool.xor_self]
    slice1_eq := fun y => by
      funext i
      simp only [Function.comp_apply, st,
        dite_eq_left (by rw [he₀]; exact i.isLt : (e₀ i : ℕ) < n)]
      exact congrArg (natToBitsLittle n y.val) (Fin.ext (he₀ i))
    slice2_eq := fun y => by
      funext i
      simp only [Function.comp_apply, st,
        dite_eq_right (by rw [he₁]; omega : ¬(e₁ i : ℕ) < n),
        dite_eq_left (by rw [he₁]; have := i.isLt; omega : (e₁ i : ℕ) < 2 * n)]
      congr 1; exact Fin.ext (by dsimp; rw [he₁]; omega)
    slice3_eq := fun y => by
      funext i
      simp only [Function.comp_apply, st,
        dite_eq_right (by rw [he₂]; omega : ¬(e₂ i : ℕ) < n),
        dite_eq_right (by rw [he₂]; omega : ¬(e₂ i : ℕ) < 2 * n)]
      congr 1; exact Fin.ext (by dsimp; rw [he₂]; omega)
    slice4_eq := fun y => by
      funext i
      simp only [Function.comp_apply, st,
        dite_eq_right (by rw [he₁]; omega : ¬(e₁ i : ℕ) < n),
        dite_eq_left (by rw [he₁]; have := i.isLt; omega : (e₁ i : ℕ) < 2 * n)]
      congr 1; exact Fin.ext (by dsimp; rw [he₁]; omega)
  }, rfl, rfl, rfl, rfl⟩

end OptimisticMultiplier

/-! ### Theorem 7: Factoring with the Optimistic Multiplier (`shoroqftthm`) -/

section ShorOptimisticFactoring

/-- Sequential product of `k` bit-controlled unitaries on `Qubits m`:
for `x : ZMod (2^k)`, applies `U j` (in order `j = 0, 1, ..., k - 1`, so `U 0` acts first on the
ket) whenever bit `j` of `x.val` is `1`. -/
noncomputable def bitControlledSeq {m : ℕ} :
    ∀ {k : ℕ}, (Fin k → Gate m) → ZMod (2 ^ k) → Gate m
  | 0, _, _ => 1
  | k + 1, U, x =>
      let prev := bitControlledSeq (fun j : Fin k => U j.castSucc)
        ((x.val % 2 ^ k : ℕ) : ZMod (2 ^ k))
      if x.val.testBit k then U (Fin.last k) * prev else prev

/-- Full controlled modular exponentiation unitary on `ZMod (2^k) × (Fin m → Bool)` built from
`k` bit-controlled multiplications `U : Fin k → Gate m`. -/
noncomputable def modExpOptUnitary {k m : ℕ} (U : Fin k → Gate m) :
    unitaryGroup (ZMod (2 ^ k) × (Fin m → Bool)) ℂ :=
  controlledUnitary (bitControlledSeq U)

/-- Exact target Shor modular exponentiation state
`(1 / √(2^k)) ∑_{x : ZMod (2^k)} |x⟩ |r * g^x mod N, 0^a⟩` expressed directly as
`Cslib.Quantum.oracleState`. -/
noncomputable def shorExactState (k n N a : ℕ) (hN_pos : 0 < N) (g : ℕ) (r : Fin N) :
    EuclideanSpace ℂ (ZMod (2 ^ k) × (Fin (n + a) → Bool)) :=
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  oracleState (fun x : ZMod (2 ^ k) =>
    padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)

/-- Optimistic Shor modular exponentiation state obtained by applying `modExpOptUnitary Ũ` to
`(1 / √(2^k) ∑_x |x⟩) ⊗ |r, 0^a⟩`. -/
noncomputable def shorOptState (k n N a : ℕ) (U_tilde : Fin k → Gate (n + a)) (r : Fin N) :
    EuclideanSpace ℂ (ZMod (2 ^ k) × (Fin (n + a) → Bool)) :=
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  unitaryEquiv (modExpOptUnitary U_tilde)
    (prodState (uniformControlState (ZMod (2 ^ k))) (ket (padModBits n N a r)))

private theorem norm_prodState_local {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    ‖prodState u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖prodState u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    simp_rw [prodState_apply, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [norm_nonneg (prodState u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- The optimistic Shor state `shorOptState` always has unit norm. -/
theorem norm_shorOptState (k n N a : ℕ) (U_tilde : Fin k → Gate (n + a)) (r : Fin N) :
    ‖shorOptState k n N a U_tilde r‖ = 1 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  unfold shorOptState
  rw [LinearIsometryEquiv.norm_map, norm_prodState_local, norm_uniformControlState (ZMod (2 ^ k)),
    norm_ket, mul_one]

/-- The exact Shor state `shorExactState` always has unit norm. -/
theorem norm_shorExactState (k n N a : ℕ) (hN_pos : 0 < N) (g : ℕ) (r : Fin N) :
    ‖shorExactState k n N a hN_pos g r‖ = 1 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  exact norm_oracleState _

/-- Intermediate residue `y_j(x, r) = (r * g^(x mod 2^j)) % N` entering the `j`-th controlled
multiplier. -/
private def intermediateResidue (N g : ℕ) (hN_pos : 0 < N) (x_val j : ℕ) (r : Fin N) : Fin N :=
  ⟨(r.val * g ^ (x_val % 2 ^ j)) % N, Nat.mod_lt _ hN_pos⟩

/-- Pointwise triangle-inequality telescope for `bitControlledSeq Ũ x` against exact modular
exponentiation by `g^x mod N`. -/
private theorem bitControlledSeq_error_le {n N a : ℕ} (hN_pos : 0 < N) (g : ℕ) :
    ∀ {k : ℕ} (U_tilde : Fin k → Gate (n + a)) (x : ZMod (2 ^ k)) (r : Fin N),
      ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
          ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ≤
        ∑ j : Fin k,
          ‖unitaryEquiv (U_tilde j)
              (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
            ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
              (intermediateResidue N g hN_pos x.val j.val r).val) % N, Nat.mod_lt _ hN_pos⟩)‖
  | 0, U_tilde, x, r => by
      have : NeZero (2 ^ 0) := ⟨by norm_num⟩
      have hx0 : x.val = 0 := by have := x.val_lt; omega
      simp only [bitControlledSeq, unitaryEquiv_one, hx0,
        pow_zero, mul_one, Nat.mod_eq_of_lt r.isLt, Fin.eta, sub_self, norm_zero,
        Finset.univ_eq_empty, Finset.sum_empty, le_rfl]
  | k + 1, U_tilde, x, r => by
      have : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
      have : NeZero (2 ^ k) := ⟨by positivity⟩
      let xLo : ZMod (2 ^ k) := ((x.val % 2 ^ k : ℕ) : ZMod (2 ^ k))
      have hxLo_val : xLo.val = x.val % 2 ^ k := by
        dsimp only [xLo]; rw [ZMod.val_natCast, Nat.mod_mod]
      have hx_decomp : x.val = x.val % 2 ^ k + if x.val.testBit k then 2 ^ k else 0 := by
        have hlt : x.val < 2 ^ (k + 1) := x.val_lt
        have hdiv : x.val / 2 ^ k < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          simpa [pow_succ'] using hlt
        have hmod : x.val = 2 ^ k * (x.val / 2 ^ k) + x.val % 2 ^ k := (Nat.div_add_mod _ _).symm
        match hq : x.val / 2 ^ k with
        | 0 =>
          have htb : x.val.testBit k = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
          rw [hq, mul_zero, zero_add] at hmod
          simp only [htb, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact hmod
        | 1 =>
          have htb : x.val.testBit k = true := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
          rw [hq, mul_one] at hmod
          simp only [htb, ↓reduceIte]
          omega
        | q + 2 =>
          rw [hq] at hdiv; omega
      let U_prev : Fin k → Gate (n + a) := fun j => U_tilde j.castSucc
      have ih := bitControlledSeq_error_le hN_pos g U_prev xLo r
      have hsum_cast : (∑ j : Fin k,
            ‖unitaryEquiv (U_prev j)
                (ket (padModBits n N a (intermediateResidue N g hN_pos xLo.val j.val r))) -
              ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
                (intermediateResidue N g hN_pos xLo.val j.val r).val) % N,
                Nat.mod_lt _ hN_pos⟩)‖) =
          ∑ j : Fin k,
            ‖unitaryEquiv (U_tilde j.castSucc)
                (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
              ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
                (intermediateResidue N g hN_pos x.val j.val r).val) % N,
                Nat.mod_lt _ hN_pos⟩)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmod_eq : xLo.val % 2 ^ j.val = x.val % 2 ^ j.val := by
          rw [hxLo_val]
          exact Nat.mod_mod_of_dvd x.val (Nat.pow_dvd_pow 2 j.isLt.le)
        simp only [U_prev, intermediateResidue, hmod_eq]
      rw [hsum_cast] at ih
      rw [Fin.sum_univ_castSucc]
      have hseq_def : bitControlledSeq U_tilde x =
          if x.val.testBit k then U_tilde (Fin.last k) * bitControlledSeq U_prev xLo
          else bitControlledSeq U_prev xLo := rfl
      rw [hseq_def]
      by_cases hbit : x.val.testBit k
      · rw [ite_eq_left hbit]
        have hx_eq : x.val = x.val % 2 ^ k + 2 ^ k := by simpa [hbit] using hx_decomp
        let yMid : Fin N := intermediateResidue N g hN_pos x.val k r
        have hyMid_eq : (⟨(r.val * g ^ xLo.val) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = yMid := by
          exact Fin.ext (by simp [yMid, intermediateResidue, hxLo_val])
        have hprod_eq : (⟨(g ^ (2 ^ k) * yMid.val) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) =
            ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩ := by
          apply Fin.ext
          dsimp only [yMid, intermediateResidue]
          rw [Nat.mul_mod_mod]
          conv_rhs => rw [hx_eq, pow_add]
          congr 1; ring
        let vA := unitaryEquiv (U_tilde (Fin.last k))
          (unitaryEquiv (bitControlledSeq U_prev xLo) (ket (padModBits n N a r)))
        let vB := unitaryEquiv (U_tilde (Fin.last k)) (ket (padModBits n N a yMid))
        let vC := ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)
        have h1 : ‖vA - vB‖ =
            ‖unitaryEquiv (bitControlledSeq U_prev xLo) (ket (padModBits n N a r)) -
              ket (padModBits n N a yMid)‖ := by
          rw [← map_sub, (unitaryEquiv (U_tilde (Fin.last k))).norm_map]
        have h2 : ‖vB - vC‖ =
            ‖unitaryEquiv (U_tilde (Fin.last k)) (ket (padModBits n N a yMid)) -
              ket (padModBits n N a ⟨(g ^ (2 ^ k) * yMid.val) % N, Nat.mod_lt _ hN_pos⟩)‖ := by
          rw [hprod_eq]
        calc ‖unitaryEquiv (U_tilde (Fin.last k) * bitControlledSeq U_prev xLo)
                (ket (padModBits n N a r)) - vC‖
            = ‖vA - vC‖ := by rw [unitaryEquiv_mul_apply]
          _ = ‖(vA - vB) + (vB - vC)‖ := by congr 1; abel
          _ ≤ ‖vA - vB‖ + ‖vB - vC‖ := norm_add_le _ _
          _ = ‖unitaryEquiv (bitControlledSeq U_prev xLo) (ket (padModBits n N a r)) -
                ket (padModBits n N a yMid)‖ +
              ‖unitaryEquiv (U_tilde (Fin.last k)) (ket (padModBits n N a yMid)) -
                ket (padModBits n N a ⟨(g ^ (2 ^ k) * yMid.val) % N, Nat.mod_lt _ hN_pos⟩)‖ := by
              rw [h1, h2]
          _ ≤ _ := by
              conv_lhs => arg 1; rw [← hyMid_eq]
              simp only [Fin.val_castSucc, Fin.val_last]
              linarith [ih]
      · rw [ite_eq_right hbit]
        have hx_eq : x.val = x.val % 2 ^ k := by simpa [hbit] using hx_decomp
        have hlast_nn : 0 ≤ ‖unitaryEquiv (U_tilde (Fin.last k))
            (ket (padModBits n N a (intermediateResidue N g hN_pos x.val (Fin.last k).val r))) -
          ket (padModBits n N a ⟨(g ^ (2 ^ (Fin.last k).val) *
            (intermediateResidue N g hN_pos x.val (Fin.last k).val r).val) % N,
            Nat.mod_lt _ hN_pos⟩)‖ := norm_nonneg _
        have hx_eq' : xLo.val = x.val := by rw [hxLo_val, ← hx_eq]
        rw [hx_eq'] at ih
        simp only [Fin.val_castSucc]
        linarith

/-- Exact fiberwise norm-squared identity for `‖shorOptState - shorExactState‖²`. -/
private theorem shor_dist_sq_eq {k n N a : ℕ} (hN_pos : 0 < N) (g : ℕ)
    (U_tilde : Fin k → Gate (n + a)) (r : Fin N) :
    ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖ ^ 2 =
      (∑ x : ZMod (2 ^ k),
        ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
          ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
        ((2 ^ k : ℕ) : ℝ) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hexact : shorExactState k n N a hN_pos g r =
      ∑ x : ZMod (2 ^ k), (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
        prodState (ket x)
          (ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)) := by
    ext ⟨x, s⟩
    rw [shorExactState, oracleState_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single x]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, ket_apply,
        ↓reduceIte, one_mul, ZMod.card]
      by_cases hs : padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩ = s
      · rw [ite_eq_left hs, ite_eq_left hs.symm, mul_one]
      · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.symm), mul_zero]
    · intro z _ hzx
      simp [prodState_apply, ket_apply, Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hopt : shorOptState k n N a U_tilde r =
      ∑ x : ZMod (2 ^ k), (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
        prodState (ket x) (unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)))
          := by
    unfold shorOptState modExpOptUnitary
    dsimp only
    have hprod : prodState (uniformControlState (ZMod (2 ^ k))) (ket (padModBits n N a r)) =
        ∑ x : ZMod (2 ^ k), (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
          prodState (ket x) (ket (padModBits n N a r)) := by
      ext ⟨y, s⟩
      simp only [prodState_apply, uniformControlState_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [Ne.symm hxy]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hprod, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, unitaryEquiv_controlledUnitary_prodState_ket]
  rw [hopt, hexact, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : ZMod (2 ^ k),
      (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
          prodState (ket x) (unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r))) -
        (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
          prodState (ket x)
            (ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)) =
      (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
        prodState (ket x)
          (unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
            ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)) := fun x => by
    rw [← smul_sub]
    congr 1
    ext ⟨y, s⟩
    simp [prodState_apply, mul_sub]
  simp_rw [hterm]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hval : ∀ x : ZMod (2 ^ k), ∀ s : Fin (n + a) → Bool,
      (∑ z : ZMod (2 ^ k),
          (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) •
            prodState (ket z)
              (unitaryEquiv (bitControlledSeq U_tilde z) (ket (padModBits n N a r)) -
                ket (padModBits n N a ⟨(r.val * g ^ z.val) % N, Nat.mod_lt _ hN_pos⟩))).ofLp
          (x, s) =
        (((Real.sqrt (Fintype.card (ZMod (2 ^ k))))⁻¹ : ℝ) : ℂ) *
          (unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
            ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)).ofLp s := by
    intro x s
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · simp [prodState_apply, ket_apply]
    · intro z _ hzx; simp [prodState_apply, ket_apply, Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, ZMod.card]
  rw [div_eq_inv_mul]

/-- Average-over-`Fin N` Cauchy-Schwarz helper: `(∑ f / N)² ≤ (∑ f² / N)`. -/
private theorem avg_le_sqrt_avg_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (∑ i : ι, f i) / (Fintype.card ι : ℝ) ≤
      Real.sqrt ((∑ i : ι, f i ^ 2) / (Fintype.card ι : ℝ)) := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  have hsq : ((∑ i : ι, f i) / (Fintype.card ι : ℝ)) ^ 2 ≤
      (∑ i : ι, f i ^ 2) / (Fintype.card ι : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hN]
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Theorem 7 (`shoroqftthm`, mean-square state error over `r : Fin N`)**:
If each of the `k` controlled optimistic multipliers `Ũ j` approximates multiplication by
`g^(2^j) mod N` with average squared error at most `δ` over `y : Fin N` (and `Nat.Coprime g N`),
then the average squared state distance over `r : Fin N` is at most `k² * δ`. -/
theorem shor_optimistic_dist_sq_avg_le {k n N a : ℕ} (hN_pos : 0 < N) {g : ℕ}
    (hg : Nat.Coprime g N) {U_tilde : Fin k → Gate (n + a)} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hmult : ∀ j : Fin k,
      (∑ y : Fin N,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(g ^ (2 ^ j.val) * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
        (N : ℝ) ≤ δ) :
    (∑ r : Fin N, ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖ ^ 2) /
      (N : ℝ) ≤ (k : ℝ) ^ 2 * δ := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h2k_posR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  simp_rw [shor_dist_sq_eq hN_pos g U_tilde]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hper_x : ∀ x : ZMod (2 ^ k),
      (∑ r : Fin N,
        ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
          ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) ≤
      (k : ℝ) ^ 2 * (N : ℝ) * δ := fun x => by
    have hpt : ∀ r : Fin N,
        ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
            ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2 ≤
          (k : ℝ) * ∑ j : Fin k,
            ‖unitaryEquiv (U_tilde j)
                (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
              ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
                (intermediateResidue N g hN_pos x.val j.val r).val) % N,
                Nat.mod_lt _ hN_pos⟩)‖ ^ 2 := fun r => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (bitControlledSeq_error_le hN_pos g U_tilde x r) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ))
        (fun j : Fin k =>
          ‖unitaryEquiv (U_tilde j)
              (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
            ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
              (intermediateResidue N g hN_pos x.val j.val r).val) % N,
              Nat.mod_lt _ hN_pos⟩)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      exact h1.trans hcs
    calc ∑ r : Fin N,
          ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
            ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2
        ≤ ∑ r : Fin N, (k : ℝ) * ∑ j : Fin k,
            ‖unitaryEquiv (U_tilde j)
                (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
              ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
                (intermediateResidue N g hN_pos x.val j.val r).val) % N,
                Nat.mod_lt _ hN_pos⟩)‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => hpt r
      _ = (k : ℝ) * ∑ j : Fin k, ∑ r : Fin N,
            ‖unitaryEquiv (U_tilde j)
                (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
              ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
                (intermediateResidue N g hN_pos x.val j.val r).val) % N,
                Nat.mod_lt _ hN_pos⟩)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (k : ℝ) * ∑ _j : Fin k, ((N : ℝ) * δ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg k)
          have hcop : Nat.Coprime (g ^ (x.val % 2 ^ j.val)) N := hg.pow_left _
          let e := modMulEquiv hN_pos hcop
          have hbij : (∑ r : Fin N,
                ‖unitaryEquiv (U_tilde j)
                    (ket (padModBits n N a (intermediateResidue N g hN_pos x.val j.val r))) -
                  ket (padModBits n N a ⟨(g ^ (2 ^ j.val) *
                    (intermediateResidue N g hN_pos x.val j.val r).val) % N,
                    Nat.mod_lt _ hN_pos⟩)‖ ^ 2) =
              ∑ y : Fin N,
                ‖unitaryEquiv (U_tilde j) (ket (padModBits n N a y)) -
                  ket (padModBits n N a ⟨(g ^ (2 ^ j.val) * y.val) % N,
                    Nat.mod_lt _ hN_pos⟩)‖ ^ 2 := by
            refine Fintype.sum_equiv e _ _ fun r => ?_
            have heq : intermediateResidue N g hN_pos x.val j.val r = e r := by
              apply Fin.ext
              simp only [intermediateResidue, e, modMulEquiv, Equiv.ofBijective_apply, mul_comm]
            rw [heq]
          rw [hbij]
          have hj := (div_le_iff₀ hN_posR).mp (hmult j)
          linarith
      _ = (k : ℝ) ^ 2 * (N : ℝ) * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htot : (∑ x : ZMod (2 ^ k), ∑ r : Fin N,
        ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
          ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) ≤
      ((2 ^ k : ℕ) : ℝ) * ((k : ℝ) ^ 2 * (N : ℝ) * δ) := by
    calc _ ≤ ∑ _x : ZMod (2 ^ k), ((k : ℝ) ^ 2 * (N : ℝ) * δ) :=
          Finset.sum_le_sum fun x _ => hper_x x
      _ = ((2 ^ k : ℕ) : ℝ) * ((k : ℝ) ^ 2 * (N : ℝ) * δ) := by
          simp [ZMod.card]
  have hdiv : (∑ x : ZMod (2 ^ k), ∑ r : Fin N,
        ‖unitaryEquiv (bitControlledSeq U_tilde x) (ket (padModBits n N a r)) -
          ket (padModBits n N a ⟨(r.val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
      ((2 ^ k : ℕ) : ℝ) / (N : ℝ) ≤ (k : ℝ) ^ 2 * δ := by
    rw [div_le_iff₀ hN_posR, div_le_iff₀ h2k_posR]
    linarith
  exact hdiv

/-- **Theorem 7 (`shoroqftthm`, expected state distance)**:
The expected Euclidean distance `𝔼_r[‖ψ_opt(r) - ψ_Shor(r)‖]` is at most `k * √δ`. -/
theorem shor_optimistic_dist_avg_le {k n N a : ℕ} (hN_pos : 0 < N) {g : ℕ}
    (hg : Nat.Coprime g N) {U_tilde : Fin k → Gate (n + a)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmult : ∀ j : Fin k,
      (∑ y : Fin N,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(g ^ (2 ^ j.val) * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
        (N : ℝ) ≤ δ) :
    (∑ r : Fin N, ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖) / (N : ℝ) ≤
      (k : ℝ) * Real.sqrt δ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have h1 := avg_le_sqrt_avg_sq (fun r : Fin N =>
    ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖)
  simp only [Fintype.card_fin] at h1
  refine h1.trans ?_
  have h2 := Real.sqrt_le_sqrt (shor_optimistic_dist_sq_avg_le hN_pos hg hδ hmult)
  refine h2.trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg k)]

/-- Elementary fidelity-vs-distance inequality for unit vectors:
`1 - 2 * ‖v - u‖ ≤ ‖⟪u, v⟫_ℂ‖²`. -/
private theorem one_sub_two_norm_sub_le_norm_inner_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : H} (hu : ‖u‖ = 1) :
    1 - 2 * ‖v - u‖ ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  have hre_ge : 1 - ‖v - u‖ ≤ (⟪u, v⟫_ℂ).re := by
    have hdiff : ⟪u, v⟫_ℂ - 1 = ⟪u, v - u⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hu]; simp
    have hnorm : ‖⟪u, v⟫_ℂ - 1‖ ≤ ‖v - u‖ := by
      rw [hdiff]
      calc ‖⟪u, v - u⟫_ℂ‖ ≤ ‖u‖ * ‖v - u‖ := norm_inner_le_norm u (v - u)
        _ = ‖v - u‖ := by rw [hu, one_mul]
    have habs : |(⟪u, v⟫_ℂ).re - 1| ≤ ‖⟪u, v⟫_ℂ - 1‖ := by
      have : (⟪u, v⟫_ℂ - 1).re = (⟪u, v⟫_ℂ).re - 1 := by simp
      rw [← this]
      exact Complex.abs_re_le_norm _
    have hle : 1 - (⟪u, v⟫_ℂ).re ≤ ‖v - u‖ := by
      have := (abs_le.mp (habs.trans hnorm)).1
      linarith
    linarith
  have hre_le_norm : |(⟪u, v⟫_ℂ).re| ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_re_le_norm _
  have hsq_re : ((⟪u, v⟫_ℂ).re) ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    calc ((⟪u, v⟫_ℂ).re) ^ 2 = |(⟪u, v⟫_ℂ).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre_le_norm 2
  by_cases hpos : 0 ≤ 1 - ‖v - u‖
  · have h1 : (1 - ‖v - u‖) ^ 2 ≤ ((⟪u, v⟫_ℂ).re) ^ 2 :=
      pow_le_pow_left₀ hpos hre_ge 2
    nlinarith [sq_nonneg ‖v - u‖]
  · nlinarith [sq_nonneg ‖⟪u, v⟫_ℂ‖]

/-- **Theorem 7 (`shoroqftthm`, expected squared overlap — exact formula of `main.tex` L1079)**:
`𝔼_r[|⟨ψ_Shor(r) | ψ_opt(r)⟩|²] ≥ 1 - 2 * k * √δ`. -/
theorem shor_optimistic_overlap_avg_ge {k n N a : ℕ} (hN_pos : 0 < N) {g : ℕ}
    (hg : Nat.Coprime g N) {U_tilde : Fin k → Gate (n + a)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmult : ∀ j : Fin k,
      (∑ y : Fin N,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(g ^ (2 ^ j.val) * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
        (N : ℝ) ≤ δ) :
    1 - 2 * (k : ℝ) * Real.sqrt δ ≤
      (∑ r : Fin N,
        ‖⟪shorExactState k n N a hN_pos g r, shorOptState k n N a U_tilde r⟫_ℂ‖ ^ 2) / (N : ℝ) := by
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hdist := shor_optimistic_dist_avg_le hN_pos hg hδ hmult
  have hsum_le : (∑ r : Fin N, (1 - 2 * ‖shorOptState k n N a U_tilde r -
        shorExactState k n N a hN_pos g r‖)) ≤
      ∑ r : Fin N, ‖⟪shorExactState k n N a hN_pos g r, shorOptState k n N a U_tilde r⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_le_sum fun r _ =>
      one_sub_two_norm_sub_le_norm_inner_sq (norm_shorExactState k n N a hN_pos g r)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum] at hsum_le
  have hdiv : ((N : ℝ) - 2 * ∑ r : Fin N,
        ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖) / (N : ℝ) ≤
      (∑ r : Fin N,
        ‖⟪shorExactState k n N a hN_pos g r, shorOptState k n N a U_tilde r⟫_ℂ‖ ^ 2) / (N : ℝ) :=
    div_le_div_of_nonneg_right hsum_le hN_posR.le
  have hrew : ((N : ℝ) - 2 * ∑ r : Fin N,
        ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖) / (N : ℝ) =
      1 - 2 * ((∑ r : Fin N,
        ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖) / (N : ℝ)) := by
    field_simp [hN_posR.ne']
  linarith

/-- **Theorem 7 (`shoroqftthm`, general measurement-event success probability)**:
For any post-processing unitary `W` (such as the exact phase-estimation QFT `onFirst (qft (2^k))`)
and any measurement event `S`, the average success probability of the optimistic circuit is within
`k * √δ` of the exact Shor circuit, via `Cslib.Quantum.abs_measureProb_sub_le_norm_sub`. -/
theorem shor_optimistic_measureProb_avg_ge {k n N a : ℕ} (hN_pos : 0 < N) {g : ℕ}
    (hg : Nat.Coprime g N) {U_tilde : Fin k → Gate (n + a)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmult : ∀ j : Fin k,
      (∑ y : Fin N,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(g ^ (2 ^ j.val) * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
        (N : ℝ) ≤ δ)
    (W : unitaryGroup (ZMod (2 ^ k) × (Fin (n + a) → Bool)) ℂ)
    (S : Finset (ZMod (2 ^ k) × (Fin (n + a) → Bool))) :
    (∑ r : Fin N, measureProb (unitaryEquiv W (shorExactState k n N a hN_pos g r)) S) / (N : ℝ) -
        (k : ℝ) * Real.sqrt δ ≤
      (∑ r : Fin N, measureProb (unitaryEquiv W (shorOptState k n N a U_tilde r)) S) / (N : ℝ) := by
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hdist := shor_optimistic_dist_avg_le hN_pos hg hδ hmult
  have hpt : ∀ r : Fin N,
      measureProb (unitaryEquiv W (shorExactState k n N a hN_pos g r)) S -
        measureProb (unitaryEquiv W (shorOptState k n N a U_tilde r)) S ≤
      ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖ := fun r => by
    have h1 := abs_measureProb_sub_le_norm_sub
      (ψ := unitaryEquiv W (shorExactState k n N a hN_pos g r))
      (φ := unitaryEquiv W (shorOptState k n N a U_tilde r))
      (by rw [LinearIsometryEquiv.norm_map]; exact norm_shorExactState k n N a hN_pos g r)
      (by rw [LinearIsometryEquiv.norm_map]; exact norm_shorOptState k n N a U_tilde r)
      S
    have hnorm : ‖unitaryEquiv W (shorExactState k n N a hN_pos g r) -
        unitaryEquiv W (shorOptState k n N a U_tilde r)‖ =
        ‖shorOptState k n N a U_tilde r - shorExactState k n N a hN_pos g r‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact (le_abs_self _).trans (h1.trans hnorm.le)
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  rw [Finset.sum_sub_distrib] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hN_posR.le
  rw [sub_div] at hdiv
  linarith

/-- Bridge to `Cslib.Quantum.HasExactPeriod`: for any unit `r : (ZMod N)ˣ` and `g` with
`Nat.Coprime g N`, when the multiplicative order `ord = orderOf (ZMod.unitOfCoprime g hg)` divides
`2^k`, the modular exponentiation map `x ↦ padModBits n N a ⟨(r.val.val * g^x.val) % N, _⟩` has
exact period `ord`. -/
theorem hasExactPeriod_shorModExp {k n N a : ℕ} (hN_pos : 0 < N) (hN_le : N ≤ 2 ^ n) {g : ℕ}
    (hg : Nat.Coprime g N) (hdvd : orderOf (ZMod.unitOfCoprime g hg) ∣ 2 ^ k)
    (r : (ZMod N)ˣ) :
    have : NeZero (2 ^ k) := ⟨by positivity⟩
    HasExactPeriod
      (fun x : ZMod (2 ^ k) =>
        padModBits n N a ⟨((r : ZMod N).val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩)
      (orderOf (ZMod.unitOfCoprime g hg)) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hbase := hasExactPeriod_pow (N := 2 ^ k) (x := ZMod.unitOfCoprime g hg) hdvd
  refine ⟨hbase.dvd, fun x x' => ?_⟩
  rw [← hbase.eq_iff x x']
  constructor
  · intro h
    have hfin := padModBits_injective hN_le h
    have hval : ((r : ZMod N).val * g ^ x.val) % N = ((r : ZMod N).val * g ^ x'.val) % N :=
      congrArg Fin.val hfin
    have hz : (r : ZMod N) * (g : ZMod N) ^ x.val = (r : ZMod N) * (g : ZMod N) ^ x'.val := by
      have hcast : ((((r : ZMod N).val * g ^ x.val) % N : ℕ) : ZMod N) =
          ((((r : ZMod N).val * g ^ x'.val) % N : ℕ) : ZMod N) := congrArg Nat.cast hval
      rw [ZMod.natCast_mod, ZMod.natCast_mod] at hcast
      simpa only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hcast
    have hcancel : (g : ZMod N) ^ x.val = (g : ZMod N) ^ x'.val := by
      have := congrArg (fun z : ZMod N => (r⁻¹ : (ZMod N)ˣ).val * z) hz
      simpa [← mul_assoc] using this
    apply Units.ext
    simpa [ZMod.coe_unitOfCoprime] using hcancel
  · intro h
    congr 1; apply Fin.ext
    have hz : (g : ZMod N) ^ x.val = (g : ZMod N) ^ x'.val := by
      have := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) h
      simpa [ZMod.coe_unitOfCoprime] using this
    have hmul : ((r : ZMod N) * (g : ZMod N) ^ x.val).val =
        ((r : ZMod N) * (g : ZMod N) ^ x'.val).val :=
      congrArg (fun z : ZMod N => ((r : ZMod N) * z).val) hz
    have hrew : ∀ m : ℕ, ((r : ZMod N) * (g : ZMod N) ^ m).val =
        ((r : ZMod N).val * g ^ m) % N := fun m => by
      have h1 : (r : ZMod N) * (g : ZMod N) ^ m = (((r : ZMod N).val * g ^ m : ℕ) : ZMod N) := by
        push_cast; simp
      rw [h1, ZMod.val_natCast]
    rw [hrew x.val, hrew x'.val] at hmul
    exact hmul

/-- **Theorem 7 (`shoroqftthm`, end-to-end period-finding recovery over `(ZMod N)ˣ`)**:
Sampling `r` uniformly from the multiplicative group `(ZMod N)ˣ` (cardinality `φ(N)`), applying
`modExpOptUnitary Ũ` built from `k` optimistic multipliers of average squared error `δ` over
`Fin N` followed by the exact phase-estimation QFT `onFirst (qft (2^k))`, the average probability
of recovering the exact period `ord = orderOf (ZMod.unitOfCoprime g hg)` (when `ord ∣ 2^k`) is at
least `φ(ord) / ord - k * √((N / φ(N)) * δ) ≥ 1 / (log₂ ord + 1) - k * √((N / φ(N)) * δ)`. -/
theorem shor_optimistic_periodFinding_recover_ge {k n N a : ℕ} (hN_pos : 0 < N)
    (hN_le : N ≤ 2 ^ n) {g : ℕ} (hg : Nat.Coprime g N)
    (hdvd : orderOf (ZMod.unitOfCoprime g hg) ∣ 2 ^ k)
    {U_tilde : Fin k → Gate (n + a)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hmult : ∀ j : Fin k,
      (∑ y : Fin N,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits n N a y)) -
          ket (padModBits n N a ⟨(g ^ (2 ^ j.val) * y.val) % N, Nat.mod_lt _ hN_pos⟩)‖ ^ 2) /
        (N : ℝ) ≤ δ) :
    have : NeZero (2 ^ k) := ⟨by positivity⟩
    have : NeZero N := ⟨hN_pos.ne'⟩
    let ord := orderOf (ZMod.unitOfCoprime g hg)
    let Srec : Finset (ZMod (2 ^ k) × (Fin (n + a) → Bool)) :=
      Finset.univ.filter fun p => (2 ^ k) / Nat.gcd (2 ^ k) p.1.val = ord
    ((Nat.log 2 ord + 1 : ℕ) : ℝ)⁻¹ -
        (k : ℝ) * Real.sqrt (((N : ℝ) / (Nat.totient N : ℝ)) * δ) ≤
      (∑ r : (ZMod N)ˣ,
        measureProb
          (unitaryEquiv (onFirst (qft (2 ^ k)))
            (shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩))
          Srec) / (Nat.totient N : ℝ) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  dsimp only
  set ord := orderOf (ZMod.unitOfCoprime g hg)
  set Srec : Finset (ZMod (2 ^ k) × (Fin (n + a) → Bool)) :=
    Finset.univ.filter fun p => (2 ^ k) / Nat.gcd (2 ^ k) p.1.val = ord
  have hphi_pos : 0 < Nat.totient N := Nat.totient_pos.mpr hN_pos
  have hphi_posR : (0 : ℝ) < (Nat.totient N : ℝ) := Nat.cast_pos.mpr hphi_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hcard_units : Fintype.card (ZMod N)ˣ = Nat.totient N := ZMod.card_units_eq_totient N
  -- Step 1: For every unit `r : (ZMod N)ˣ`, exact period finding recovers `ord` with prob ≥ 1/(log₂
  -- ord + 1).
  have hexact_prob : ∀ r : (ZMod N)ˣ,
      ((Nat.log 2 ord + 1 : ℕ) : ℝ)⁻¹ ≤
        measureProb
          (unitaryEquiv (onFirst (qft (2 ^ k)))
            (shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩))
          Srec := fun r => by
    let f : ZMod (2 ^ k) → (Fin (n + a) → Bool) := fun x =>
      padModBits n N a ⟨((r : ZMod N).val * g ^ x.val) % N, Nat.mod_lt _ hN_pos⟩
    have hper : HasExactPeriod f ord := hasExactPeriod_shorModExp hN_pos hN_le hg hdvd r
    have hinv := hper.inv_log_add_one_le_periodFindingOutcome_recover
    -- Show `unitaryEquiv (onFirst (qft (2^k))) (shorExactState ...) = periodState f` via entries.
    have hstate_eq : unitaryEquiv (onFirst (qft (2 ^ k)))
        (shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩) =
        periodState f := by
      ext ⟨y, s⟩
      rw [periodState_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ∑ b : Fin (n + a) → Bool,
          ((onFirst (qft (2 ^ k)) :
            unitaryGroup (ZMod (2 ^ k) × (Fin (n + a) → Bool)) ℂ) : Matrix _ _ ℂ) (y, s) (x, b) *
            (oracleState f).ofLp (x, b) = _
      simp only [onFirst_apply, oracleState_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, qft_apply]
      by_cases hx : f x = s
      · rw [ite_eq_left hx.symm, ite_eq_left hx]
        have hsq : (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ k : ℕ) : ℂ))⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_inv, Complex.ofReal_natCast]
        calc (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (ZMod.stdAddChar (y * x) : ℂ) *
              (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
            = ((((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
                  (ZMod.stdAddChar (x * y) : ℂ) := by
              rw [mul_comm y x]; ring
          _ = (((2 ^ k : ℕ) : ℂ))⁻¹ * (ZMod.stdAddChar (x * y) : ℂ) := by rw [hsq]
      · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx]
    rw [hstate_eq]
    have hsum_s : ∀ y : ZMod (2 ^ k),
        ∑ s : Fin (n + a) → Bool, ‖(periodState f).ofLp (y, s)‖ ^ 2 =
          if 2 ^ k / ord ∣ y.val then (ord : ℝ)⁻¹ else 0 := fun y => by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun s _ hs => by
        rw [periodState_apply_of_forall_ne (fun x hx => hs (Finset.mem_image.mpr
          ⟨x, Finset.mem_univ _, hx⟩)), norm_zero, sq, mul_zero],
        Finset.sum_congr rfl (g := fun _ => if 2 ^ k / ord ∣ y.val then ((ord : ℝ) ^ 2)⁻¹ else 0)
          fun s hs => by
            obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hs
            exact hper.norm_periodState_apply_sq x₀ y,
        Finset.sum_const, hper.card_image, nsmul_eq_mul]
      have hord : (ord : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hper.pos.ne'
      split_ifs
      · field_simp
      · rw [mul_zero]
    have hpmf_eq : (periodFindingOutcome f).toOuterMeasure {y | 2 ^ k / Nat.gcd (2 ^ k) y.val =
      ord} =
        ENNReal.ofReal (measureProb (periodState f) Srec) := by
      rw [PMF.toOuterMeasure_apply,
        tsum_eq_sum (s := Finset.univ.filter fun y : ZMod (2 ^ k) =>
          2 ^ k / Nat.gcd (2 ^ k) y.val = ord)
          (fun y hy => by
            have : y ∉ {y : ZMod (2 ^ k) | 2 ^ k / Nat.gcd (2 ^ k) y.val = ord} := by
              simpa using hy
            simp [this])]
      have hterm : ∀ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ k) =>
            2 ^ k / Nat.gcd (2 ^ k) y.val = ord),
          Set.indicator {y : ZMod (2 ^ k) | 2 ^ k / Nat.gcd (2 ^ k) y.val = ord}
            (periodFindingOutcome f) y =
          ENNReal.ofReal (∑ s : Fin (n + a) → Bool, ‖(periodState f).ofLp (y, s)‖ ^ 2) := by
        intro y hy
        have hy' : 2 ^ k / Nat.gcd (2 ^ k) y.val = ord := by simpa using hy
        rw [Set.indicator_of_mem hy', hper.periodFindingOutcome_apply, hsum_s y]
        split_ifs
        · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hper.pos), ENNReal.ofReal_natCast]
        · exact ENNReal.ofReal_zero.symm
      rw [Finset.sum_congr rfl hterm,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
      congr 1
      simp only [measureProb, Srec, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : 2 ^ k / Nat.gcd (2 ^ k) y.val = ord
      · simp [hy]
      · simp [hy]
    rw [hpmf_eq] at hinv
    have hlhs_eq : ((Nat.log 2 ord + 1 : ℕ) : ENNReal)⁻¹ =
        ENNReal.ofReal (((Nat.log 2 ord + 1 : ℕ) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [hlhs_eq] at hinv
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => by positivity)).mp hinv
  -- Step 2: Average distance over units `r : (ZMod N)ˣ` is bounded by `k * √((N / φ(N)) * δ)`.
  have hunit_sq : (∑ r : (ZMod N)ˣ,
        ‖shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩ -
          shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩‖ ^ 2) /
      (Nat.totient N : ℝ) ≤ (k : ℝ) ^ 2 * (((N : ℝ) / (Nat.totient N : ℝ)) * δ) := by
    let emb : (ZMod N)ˣ → Fin N := fun r => ⟨(r : ZMod N).val, ZMod.val_lt _⟩
    have hemb_inj : Function.Injective emb := by
      intro r₁ r₂ h
      have hv : (r₁ : ZMod N).val = (r₂ : ZMod N).val := congrArg Fin.val h
      exact Units.ext ((ZMod.val_injective N) hv)
    have hsub : (∑ r : (ZMod N)ˣ,
          ‖shorOptState k n N a U_tilde (emb r) - shorExactState k n N a hN_pos g (emb r)‖ ^ 2) ≤
        ∑ y : Fin N, ‖shorOptState k n N a U_tilde y - shorExactState k n N a hN_pos g y‖ ^ 2 := by
      rw [← Finset.sum_image
        (f := fun y : Fin N => ‖shorOptState k n N a U_tilde y -
          shorExactState k n N a hN_pos g y‖ ^ 2)
        (fun a _ b _ h => hemb_inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have hfull := (div_le_iff₀ hN_posR).mp (shor_optimistic_dist_sq_avg_le hN_pos hg hδ hmult)
    have hcomb := hsub.trans hfull
    rw [div_le_iff₀ hphi_posR]
    have hrhs : (k : ℝ) ^ 2 * ((N : ℝ) / (Nat.totient N : ℝ) * δ) * (Nat.totient N : ℝ) =
        (k : ℝ) ^ 2 * δ * (N : ℝ) := by
      field_simp [hphi_posR.ne']
    linarith
  have hunit_dist : (∑ r : (ZMod N)ˣ,
        ‖shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩ -
          shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩‖) /
      (Nat.totient N : ℝ) ≤ (k : ℝ) * Real.sqrt (((N : ℝ) / (Nat.totient N : ℝ)) * δ) := by
    have : Nonempty (ZMod N)ˣ := ⟨1⟩
    have hcs := avg_le_sqrt_avg_sq (fun r : (ZMod N)ˣ =>
      ‖shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩ -
        shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩‖)
    rw [hcard_units] at hcs
    refine hcs.trans ((Real.sqrt_le_sqrt hunit_sq).trans ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg k)]
  -- Step 3: Combine via `abs_measureProb_sub_le_norm_sub`.
  have hpt : ∀ r : (ZMod N)ˣ,
      ((Nat.log 2 ord + 1 : ℕ) : ℝ)⁻¹ -
        ‖shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩ -
          shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩‖ ≤
      measureProb
        (unitaryEquiv (onFirst (qft (2 ^ k)))
          (shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩)) Srec := fun r => by
    have h1 := abs_measureProb_sub_le_norm_sub
      (ψ := unitaryEquiv (onFirst (qft (2 ^ k)))
        (shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩))
      (φ := unitaryEquiv (onFirst (qft (2 ^ k)))
        (shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩))
      (by rw [LinearIsometryEquiv.norm_map]; exact norm_shorExactState k n N a hN_pos g _)
      (by rw [LinearIsometryEquiv.norm_map]; exact norm_shorOptState k n N a U_tilde _)
      Srec
    have hnorm : ‖unitaryEquiv (onFirst (qft (2 ^ k)))
          (shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩) -
        unitaryEquiv (onFirst (qft (2 ^ k)))
          (shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩)‖ =
        ‖shorOptState k n N a U_tilde ⟨(r : ZMod N).val, ZMod.val_lt _⟩ -
          shorExactState k n N a hN_pos g ⟨(r : ZMod N).val, ZMod.val_lt _⟩‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    have hle := (le_abs_self _).trans (h1.trans hnorm.le)
    linarith [hexact_prob r]
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_units, nsmul_eq_mul]
    at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hphi_posR.le
  rw [sub_div, mul_div_cancel_left₀ _ hphi_posR.ne'] at hdiv
  linarith

end ShorOptimisticFactoring

end Papers.arxiv_2505_00701
