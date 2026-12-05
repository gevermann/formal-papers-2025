module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.GlobalProtocol
public import Papers.arxiv_2503_23404.CutSeparation
public import CslibFrontier.Computability.Streaming.MultiPass
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Streaming Lower Bounds for Max-Cut and Max-DiCut (Theorems 1.1 and 1.2)

This module completes the formalization of *Multi-Pass Streaming Lower Bounds for Approximating
Max-Cut* (`arXiv:2503.23404`, `introduction.tex:71-93` and `main.tex:75-97`):

* **Multi-player multi-pass streaming simulation** (`toNIHProtocol`, `depth_toNIHProtocol_le`,
  `run_toNIHProtocol`): simulates any `k`-pass `b`-bit streaming algorithm over a `K`-part
  concatenated stream using a `K`-player NIH communication protocol of depth at most
  `(k * K - 1) * b + 1`.
* **Theorem 1.1** (`maxCut_streaming_lower_bound_linear`, `maxCut_streaming_lower_bound`,
  `thm:main_into`): for every `ε > 0`, any randomized `k`-pass `(1/2 + ε)`-approximation streaming
  algorithm for Max-Cut (with failure probability at most `0.01`) requires `Ω_ε(n^{1/3} / k)` bits
  of space.
* **Theorem 1.2** (`maxDiCut_streaming_lower_bound`, `introduction.tex:89-93`): the same
  `Ω_ε(n^{1/3} / k)` space lower bound for Maximum Directed Cut, via replacing each undirected edge
  `{u, v}` with the bidirectional pair `(u, v)` and `(v, u)`.
* **Non-vacuity witnesses** (`nonvacuous_global_rectangle`, `nonvacuous_approximatesMaxCut`,
  `nonvacuous_approximatesMaxDiCut`): unconditional non-degenerate witnesses certifying that the
  hypotheses of the main theorems are jointly satisfiable.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Multi-Player Multi-Pass Streaming to NIH Communication Simulation -/

section StreamingToNIH

/-- Concatenation of `K` player stream chunks `part i (x i)`. -/
def fullStream {K : ℕ} {X : Fin K → Type*} {α : Type*}
    (part : ∀ i : Fin K, X i → List α) (x : ∀ i, X i) : List α :=
  (List.finRange K).flatMap fun i => part i (x i)

theorem fullStream_eq {K : ℕ} {X : Fin K → Type*} {α : Type*}
    (part : ∀ i : Fin K, X i → List α) (x : ∀ i, X i) :
    fullStream part x = (List.finRange K).flatMap fun i => part i (x i) := by
  rfl

private theorem take_succ_finRange (K j : ℕ) (hj : j < K) :
    (List.finRange K).take (j + 1) = (List.finRange K).take j ++ [⟨j, hj⟩] := by
  rw [List.take_add_one]
  have hlen : j < (List.finRange K).length := by simpa using hj
  rw [List.getElem?_eq_getElem hlen]
  simp [List.getElem_finRange]

private theorem prefix_flatMap_take {α β : Type*} (f : α → List β) (l : List α) (m : ℕ) :
    (l.take m).flatMap f <+: l.flatMap f :=
  ⟨(l.drop m).flatMap f, by rw [← List.flatMap_append, List.take_append_drop]⟩

/-- Recursive turn-by-turn simulation of a `p`-pass `b`-bit streaming algorithm `A` over a `K`-part
stream by a `K`-player NIH protocol (`main.tex:92-94`). `rem` is the number of remaining player
turns before the final turn, `t` is the current turn index (`pass = t / K`, `player = t % K`), and
`q` is the publicly known memory state at the start of turn `t`. -/
private noncomputable def simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    ℕ → ℕ → σ → NIHProtocol X Bool
  | 0, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      NIHProtocol.speak i
        (fun xi => dec (A.output (A.endPass (A.stateFrom q (part i xi)))))
        (NIHProtocol.output false) (NIHProtocol.output true)
  | rem + 1, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      NIHProtocol.sendBits i b
        (fun xi =>
          let q' := A.stateFrom q (part i xi)
          enc (if t % K + 1 = K then A.endPass q' else q'))
        (fun w => simTurns A p M b enc hK part dec rem (t + 1) (A.decode p M b enc w))

/-- `K`-player NIH protocol simulating `p` passes of a `b`-bit streaming algorithm `A` over
`fullStream part x` and applying decision function `dec` to the output (`main.tex:92-94`). -/
noncomputable def toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    NIHProtocol X Bool :=
  simTurns A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem depth_simTurns_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    (rem t : ℕ) (q : σ) :
    (simTurns A p M b enc hK part dec rem t q).depth ≤ rem * b + 1 := by
  induction rem generalizing t q with
  | zero => simp [simTurns]
  | succ rem ih =>
    simp only [simTurns]
    exact (NIHProtocol.depth_sendBits_le _ _ _ _ fun w => ih (t + 1) _).trans
      (le_of_eq (by ring))

/-- The `K`-player simulation of `p` passes of a `b`-bit streaming algorithm has depth at most
`(p * K - 1) * b + 1`. -/
theorem depth_toNIHProtocol_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    (toNIHProtocol A p M b enc hK part dec).depth ≤ (p * K - 1) * b + 1 :=
  depth_simTurns_le A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem run_simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} {enc : σ → Cslib.BitString b}
    (henc : Set.InjOn enc (A.reachable p M)) (hK : 0 < K)
    (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M)
    (rem t : ℕ) (ht : t + rem + 1 = p * K) :
    (simTurns A p M b enc hK part dec rem t
      (A.stateFrom (A.passes (fullStream part x) (t / K))
        (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))).run x =
      dec (A.run p (fullStream part x)) := by
  set s := fullStream part x
  induction rem generalizing t with
  | zero =>
    have ht_eq : t + 1 = p * K := by omega
    have hmod : t % K + 1 = K := by
      have h1 : (t + 1) % K = 0 := by rw [ht_eq, Nat.mul_mod_left]
      have h2 : t % K < K := Nat.mod_lt t hK
      have h3 : (t % K + 1) % K = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      by_contra hne
      have hlt : t % K + 1 < K := by omega
      rw [Nat.mod_eq_of_lt hlt] at h3
      omega
    have hdiv : t / K + 1 = p := by
      have h1 := Nat.div_add_mod t K
      have h2 : K * (t / K + 1) = K * p := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hK h2
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K)) s := by
      rw [← A.stateFrom_append]
      congr 1
      have htake : ((List.finRange K).take (t % K)).flatMap (fun j => part j (x j)) ++
            part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩) =
          ((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j) := by
        rw [take_succ_finRange K (t % K) (Nat.mod_lt t hK), List.flatMap_append]
        simp
      rw [htake, hmod, List.take_of_length_le (by simp)]
      rfl
    simp only [simTurns, NIHProtocol.run_speak, NIHProtocol.run_output]
    rw [hstep, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ,
      hdiv, ← Cslib.Streaming.MultiPass.run]
    cases dec (A.run p s) <;> rfl
  | succ rem ih =>
    simp only [simTurns, NIHProtocol.run_sendBits]
    have ht_lt : t < p * K := by omega
    have hdiv_lt : t / K < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j)) := by
      rw [← A.stateFrom_append]
      congr 1
      rw [take_succ_finRange K (t % K) (Nat.mod_lt t hK), List.flatMap_append]
      simp
    rw [hstep]
    by_cases hmod : t % K + 1 = K
    · rw [ite_eq_left_iff.mpr fun h => absurd hmod h]
      have htake_full :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) = s := by
        rw [hmod, List.take_of_length_le (by simp)]; rfl
      rw [htake_full, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ]
      have hdiv_succ : (t + 1) / K = t / K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_div_right _ hK]
      have hmod_succ : (t + 1) % K = 0 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_mod_right]
      have hdiv_next_lt : t / K + 1 < p := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 < p * K := by omega
        nlinarith
      rw [A.decode_enc henc (A.passes_mem_reachable hm hdiv_next_lt)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_succ, hmod_succ] at hrec
      simpa using hrec
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmod]
      have hmod_lt : t % K + 1 < K := by have := Nat.mod_lt t hK; omega
      have hdiv_same : (t + 1) / K = t / K := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt hmod_lt, add_zero]
      have hmod_same : (t + 1) % K = t % K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      have hpref :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) <+: s :=
        prefix_flatMap_take (fun j => part j (x j)) (List.finRange K) (t % K + 1)
      rw [A.decode_enc henc (A.stateFrom_mem_reachable hm hdiv_lt hpref)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_same, hmod_same] at hrec
      exact hrec

/-- Exact correctness of `toNIHProtocol`: whenever `enc` is injective on `A.reachable p M` and
`fullStream part x` has length at most `M`, the `K`-player simulation outputs
`dec (A.run p (fullStream part x))`. -/
theorem run_toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} (hp : 0 < p)
    {enc : σ → Cslib.BitString b} (henc : Set.InjOn enc (A.reachable p M))
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M) :
    (toNIHProtocol A p M b enc hK part dec).run x = dec (A.run p (fullStream part x)) := by
  have h1 : 0 + (p * K - 1) + 1 = p * K := by
    have : 1 ≤ p * K := Nat.mul_pos hp hK
    omega
  have h := run_simTurns A henc hK part dec hm (p * K - 1) 0 h1
  simpa [toNIHProtocol] using h

end StreamingToNIH

/-! ### Randomized Reduction and Theorem 1.1 (`thm:main_into`) -/

section MaxCutLowerBound

/-- Switching expectation order for `randAdv`: for a finite input type `Y`, the probability that
`(μ.map sim).bind (fun p => D.map p.run)` outputs `true` equals
`∑ y : Y, (D y).toReal * (μ.toOuterMeasure {A | (sim A).run y = true}).toReal`. -/
private theorem prob_true_map_bind_eq {α Y : Type*} [Fintype Y]
    (μ : PMF α) (D : PMF Y) (f : α → Y → Bool) :
    ((μ.bind fun a => D.map (f a)).toOuterMeasure {true}).toReal =
      ∑ y : Y, (D y).toReal * (μ.toOuterMeasure {a | f a y = true}).toReal := by
  classical
  have h1 : (μ.bind fun a => D.map (f a)).toOuterMeasure {true} =
      ∑ y : Y, D y * μ.toOuterMeasure {a | f a y = true} := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply]
    have hinner (a : α) :
        μ a * (D.map (f a)) true =
          ∑ y : Y, if f a y = true then μ a * D y else 0 := by
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : f a y = true
      · simp [h]
      · simp [h, eq_comm]
    have hts (a : α) : (∑ y : Y, if f a y = true then μ a * D y else 0) =
        ∑' y : Y, if f a y = true then μ a * D y else 0 := (tsum_fintype _).symm
    simp_rw [hinner, hts]
    rw [tsum_comm, tsum_fintype]
    refine sum_congr rfl fun y _ => ?_
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    by_cases h : f a y = true
    · have hm : a ∈ {a | f a y = true} := h
      rw [ite_eq_left_iff.mpr fun h' => absurd h h', Set.indicator_of_mem hm, mul_comm]
    · have hnm : a ∉ {a | f a y = true} := h
      rw [ite_eq_right_iff.mpr fun h' => absurd h' h, Set.indicator_of_notMem hnm, mul_zero]
  rw [h1, ENNReal.toReal_sum]
  · refine sum_congr rfl fun y _ => ENNReal.toReal_mul
  · intro y _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top D y)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)

/-- Linear-stream-length form of **Theorem 1.1** (`introduction.tex:74-76`, `main.tex:75-97`,
`thm:main_into`): for every `ε > 0`, there exist `c > 0` and `C_m, N₀ : ℕ` such that for all
`n ≥ N₀`, `k ≥ 1`, and `M ≥ C_m * n`, any randomized `k`-pass streaming algorithm using `b` bits of
space that achieves a `(1/2 + ε)`-approximation to Max-Cut with probability at least `0.99` on
streams of length at most `M` satisfies `c * n^{1/3} / k ≤ b`. -/
theorem maxCut_streaming_lower_bound_linear {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c > 0, ∃ C_m N₀ : ℕ, ∀ (n k M b : ℕ), N₀ ≤ n → 1 ≤ k → C_m * n ≤ M →
      ∀ {σ : Type*} (μ : Cslib.Streaming.MultiPass.Randomized σ (Edge (Fin n)) ℝ),
        μ.SpaceLE k M b →
        ApproximatesMaxCut μ k M (1 / 2 + ε) (1 / 100) →
        c * (n : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ≤ (b : ℝ) := by
  classical
  -- Reduce arbitrary `ε > 0` to `ε' = min ε (1 / 4) ∈ (0, 1 / 2)`
  set ε' : ℝ := min ε (1 / 4)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'14 : ε' ≤ 1 / 4 := min_le_right ε (1 / 4)
  have hε'1 : ε' < 1 := by linarith
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 4)
  set α : ℝ := 10 ^ (-(7 : ℤ))
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 / 4 := by norm_num [α]
  set K : ℕ := Nat.ceil (512 / (α * ε' ^ 2))
  have hK_ge : 512 / (α * ε' ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by
      have : α * ε' ^ 2 ≤ 1 := by
        have h1 : ε' ^ 2 ≤ 1 := by nlinarith
        exact (mul_le_mul_of_nonneg_left h1 hα0.le).trans
          (by rw [mul_one]; exact hα1.le.trans (by norm_num))
      rw [lt_div_iff₀ (by positivity)]; linarith) hK_ge
    exact_mod_cast this.le
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  obtain ⟨N_sep, hN_sep⟩ := separating_yes_no hα0 hα1 hε'0 hε'1 hK_ge
  obtain ⟨N_dihp, hN_dihp⟩ := dihp_communication_lower_bound hα0 hK1
  -- Choose `N₀` large enough for `m = n / 10^7`, `1/√n ≤ 1/10`, and `2 ≤ 10^{-10} n^{1/3} / K^2`
  let N_alg : ℕ := Nat.ceil ((2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2) ^ (3 : ℕ)) + 1
  let N₀ : ℕ := max (max N_sep N_dihp) (max (10 ^ 9) N_alg)
  refine ⟨10 ^ (-(10 : ℤ)) / (2 * (K : ℝ) ^ 3), by positivity, K, N₀,
    fun n k M b hn hk hM σ μ hμ happrox => ?_⟩
  have hn_sep : N_sep ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_dihp : N_dihp ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_big : 10 ^ 9 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_alg : N_alg ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set m : ℕ := n / 10 ^ 7
  have h107m : 10 ^ 7 * m ≤ n := Nat.mul_div_le n (10 ^ 7)
  have h2m : 2 * m ≤ n := by omega
  have hm_ub : (m : ℝ) ≤ α * (n : ℝ) := by
    have h1 : (10 ^ 7 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h107m
    have hαeq : α = (10 ^ 7 : ℝ)⁻¹ := by norm_num [α]
    rw [hαeq]; linarith
  have hm_lb : (α / 2) * (n : ℝ) ≤ (m : ℝ) := by
    have hdiv : n < 10 ^ 7 * (m + 1) := by
      have := Nat.div_add_mod n (10 ^ 7)
      have := Nat.mod_lt n (show 0 < 10 ^ 7 by norm_num)
      omega
    have hR : (n : ℝ) < (10 ^ 7 : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hdiv
    have hnR : (10 ^ 9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have hαeq : α = (10 ^ 7 : ℝ)⁻¹ := by norm_num [α]
    rw [hαeq]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity) hm_lb
  have : Nonempty (LabeledMatching (Fin n) m) :=
    nonempty_labeledMatching_of_le (Fin n) (by simpa using h2m)
  have : Nonempty {M' : Finset (Edge (Fin n)) // M' ∈ matchings (Fin n) m} := by
    obtain ⟨y₀⟩ := ‹Nonempty (LabeledMatching (Fin n) m)›
    exact ⟨⟨supp y₀.toFun, mem_matchings.mpr ⟨y₀.isMatching_supp, y₀.card_supp⟩⟩⟩
  -- Apply Lemma A.1 (`separating_yes_no`)
  have hsep := hN_sep n m hn_sep hm_lb hm_ub
  set k₀ : ℝ := (1 - ε' / 16) * ((K : ℝ) * (m : ℝ) / 2)
  have hk₀_pos : 0 < k₀ := by
    have : 0 < 1 - ε' / 16 := by linarith
    positivity
  have hgap : k₀ / (2 - ε') < (1 / 2 + ε') * k₀ := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 - ε')]
    have hprod : 1 < (1 / 2 + ε') * (2 - ε') := by nlinarith
    nlinarith
  have hno_sep : 1 - (Real.sqrt (n : ℝ))⁻¹ ≤
      ((distNo n m K).toOuterMeasure
        {y | (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε')}).toReal := hsep.1
  have hyes_sep : 1 - (Real.sqrt (n : ℝ))⁻¹ ≤
      ((distYes n m K).toOuterMeasure
        {y | k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)}).toReal := hsep.2
  -- Stream length bound for all DIHP instances
  have hm_len (y : Fin K → LabeledMatching (Fin n) m) :
      (dihpStream .neg y).length ≤ M := by
    have h1 : (dihpStream .neg y).length ≤ K * m := length_dihpStream_le (by decide) y
    have h2 : m ≤ n := by omega
    calc (dihpStream .neg y).length ≤ K * m := h1
      _ ≤ K * n := Nat.mul_le_mul_left K h2
      _ ≤ M := hM
  -- Construct public-coin NIH protocol `ν = μ.map simProt`
  let dec : ℝ → Bool := fun v => decide (k₀ / (2 - ε') < v)
  let simProt : Cslib.Streaming.MultiPass σ (Edge (Fin n)) ℝ →
      NIHProtocol (fun _ : Fin K => LabeledMatching (Fin n) m) Bool := fun A =>
    if h : A.SpaceLE k M b then
      toNIHProtocol A k M b h.choose hK1 (fun _ => matchingStream .neg) dec
    else
      NIHProtocol.output false
  let ν : RandNIHProtocol (fun _ : Fin K => LabeledMatching (Fin n) m) Bool := μ.map simProt
  have hν_cost : ν.CostLE ((k * K - 1) * b + 1) := by
    rw [RandNIHProtocol.costLE_iff]
    intro prot hprot
    obtain ⟨A, hAsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hprot
    have hAsp := hμ A hAsupp
    simp only [simProt, dite_eq_left hAsp]
    exact depth_toNIHProtocol_le A k M b hAsp.choose hK1 (fun _ => matchingStream .neg) dec
  have hsim_run (A : Cslib.Streaming.MultiPass σ (Edge (Fin n)) ℝ) (hAsupp : A ∈ μ.support)
      (y : Fin K → LabeledMatching (Fin n) m) :
      (simProt A).run y = dec (A.run k (dihpStream .neg y)) := by
    have hAsp := hμ A hAsupp
    simp only [simProt, dite_eq_left hAsp]
    have hfull : fullStream (fun _ : Fin K => matchingStream .neg) y = dihpStream .neg y :=
      (dihpStream_eq .neg y).symm
    rw [← hfull]
    exact run_toNIHProtocol A hk hAsp.choose_spec hK1 (fun _ => matchingStream .neg) dec
      (hfull.symm ▸ hm_len y)
  -- Per-instance correctness bounds
  have hprob_yes_good (y : Fin K → LabeledMatching (Fin n) m)
      (hy : k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)) :
      (99 / 100 : ℝ) ≤ (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal := by
    have hsub : {A | (simProt A).run y ≠ true} ∩ μ.support ⊆
        {A | ¬((1 / 2 + ε) * (maxCut (dihpStream .neg y) : ℝ) ≤ A.run k (dihpStream .neg y) ∧
          A.run k (dihpStream .neg y) ≤ (maxCut (dihpStream .neg y) : ℝ))} := by
      intro A ⟨hA, hAsupp⟩
      simp only [Set.mem_ofPred_eq] at hA ⊢
      intro ⟨hlb, _⟩
      apply hA
      rw [hsim_run A hAsupp y]
      simp only [dec, decide_eq_true_eq]
      have h1 : (1 / 2 + ε') * k₀ ≤ (1 / 2 + ε) * (maxCut (dihpStream .neg y) : ℝ) :=
        mul_le_mul (by linarith) hy hk₀_pos.le (by positivity)
      linarith
    have hfail_le : (μ.toOuterMeasure {A | (simProt A).run y ≠ true}).toReal ≤ 1 / 100 := by
      have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
        (PMF.toOuterMeasure_mono μ hsub)
      exact h1.trans ((approximatesMaxCut_iff.mp happrox) (dihpStream .neg y) (hm_len y))
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {A | (simProt A).run y = true}
    have hceq : ({A | (simProt A).run y = true}ᶜ : Set _) = {A | (simProt A).run y ≠ true} := by
      ext A; simp
    rw [hceq] at hcomp; linarith
  have hprob_no_good (y : Fin K → LabeledMatching (Fin n) m)
      (hy : (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε')) :
      (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal ≤ 1 / 100 := by
    have hsub : {A | (simProt A).run y = true} ∩ μ.support ⊆
        {A | ¬((1 / 2 + ε) * (maxCut (dihpStream .neg y) : ℝ) ≤ A.run k (dihpStream .neg y) ∧
          A.run k (dihpStream .neg y) ≤ (maxCut (dihpStream .neg y) : ℝ))} := by
      intro A ⟨hA, hAsupp⟩
      simp only [Set.mem_ofPred_eq] at hA ⊢
      rw [hsim_run A hAsupp y] at hA
      simp only [dec, decide_eq_true_eq] at hA
      intro ⟨_, hub⟩
      linarith
    have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (PMF.toOuterMeasure_mono μ hsub)
    exact h1.trans ((approximatesMaxCut_iff.mp happrox) (dihpStream .neg y) (hm_len y))
  -- Lower bound `randAdv (distYes n m K) (distNo n m K) ν ≥ 1 / 10`
  have hmap_bind (D : PMF (Fin K → LabeledMatching (Fin n) m)) :
      (ν.bind fun prot => D.map prot.run) = μ.bind fun A => D.map (simProt A).run := by
    simp only [ν, PMF.bind_map]; rfl
  have hfin_toReal (D : PMF (Fin K → LabeledMatching (Fin n) m))
      (S : Finset (Fin K → LabeledMatching (Fin n) m)) :
      (D.toOuterMeasure (S : Set _)).toReal = ∑ y ∈ S, (D y).toReal := by
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum fun y _ => PMF.apply_ne_top D y]
  have hsum_univ (D : PMF (Fin K → LabeledMatching (Fin n) m)) :
      ∑ y : Fin K → LabeledMatching (Fin n) m, (D y).toReal = 1 := by
    rw [← hfin_toReal D univ, Finset.coe_univ]
    have h1 : D.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
    rw [h1, ENNReal.toReal_one]
  -- YES acceptance probability ≥ (99/100) * (1 - 1/√n)
  have hp_yes : (99 / 100 : ℝ) * (1 - (Real.sqrt (n : ℝ))⁻¹) ≤
      ((ν.bind fun prot => (distYes n m K).map prot.run).toOuterMeasure {true}).toReal := by
    rw [hmap_bind, prob_true_map_bind_eq]
    set G_yes := univ.filter fun y : Fin K → LabeledMatching (Fin n) m =>
      k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)
    have hset_eq : (↑G_yes : Set (Fin K → LabeledMatching (Fin n) m)) =
        {y | k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)} := by
      ext y; simp [G_yes]
    calc (99 / 100 : ℝ) * (1 - (Real.sqrt (n : ℝ))⁻¹)
        ≤ (99 / 100 : ℝ) * ((distYes n m K).toOuterMeasure (↑G_yes : Set _)).toReal := by
          rw [hset_eq]; exact mul_le_mul_of_nonneg_left hyes_sep (by norm_num)
      _ = ∑ y ∈ G_yes, (distYes n m K y).toReal * (99 / 100 : ℝ) := by
          rw [hfin_toReal, Finset.mul_sum]
          refine sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y ∈ G_yes, (distYes n m K y).toReal *
            (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
            (hprob_yes_good y (mem_filter.mp hy).2) ENNReal.toReal_nonneg
      _ ≤ ∑ y : Fin K → LabeledMatching (Fin n) m, (distYes n m K y).toReal *
            (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  -- NO acceptance probability ≤ 1/100 + 1/√n
  have hp_no :
      ((ν.bind fun prot => (distNo n m K).map prot.run).toOuterMeasure {true}).toReal ≤
        (1 / 100 : ℝ) + (Real.sqrt (n : ℝ))⁻¹ := by
    rw [hmap_bind, prob_true_map_bind_eq]
    set G_no := univ.filter fun y : Fin K → LabeledMatching (Fin n) m =>
      (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε')
    have hset_eq : (↑G_no : Set (Fin K → LabeledMatching (Fin n) m)) =
        {y | (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε')} := by
      ext y; simp [G_no]
    have hsplit := (Finset.sum_filter_add_sum_filter_not univ
      (fun y : Fin K → LabeledMatching (Fin n) m =>
        (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε'))
      (fun y => (distNo n m K y).toReal *
        (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal)).symm
    rw [hsplit]
    have hpart1 : ∑ y ∈ G_no, (distNo n m K y).toReal *
          (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal ≤ 1 / 100 := by
      calc ∑ y ∈ G_no, (distNo n m K y).toReal *
              (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal
          ≤ ∑ y ∈ G_no, (distNo n m K y).toReal * (1 / 100 : ℝ) :=
            sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
              (hprob_no_good y (mem_filter.mp hy).2) ENNReal.toReal_nonneg
        _ = (1 / 100 : ℝ) * ∑ y ∈ G_no, (distNo n m K y).toReal := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun y _ => by ring
        _ ≤ (1 / 100 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [← hsum_univ (distNo n m K)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun _ _ _ => ENNReal.toReal_nonneg
        _ = 1 / 100 := mul_one _
    have hpart2 : ∑ y ∈ univ.filter (fun y : Fin K → LabeledMatching (Fin n) m =>
          ¬((maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε'))),
          (distNo n m K y).toReal *
            (μ.toOuterMeasure {A | (simProt A).run y = true}).toReal ≤
          (Real.sqrt (n : ℝ))⁻¹ := by
      have hbad_le : ∑ y ∈ univ.filter (fun y : Fin K → LabeledMatching (Fin n) m =>
            ¬((maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε'))),
            (distNo n m K y).toReal ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        have hsum_add := Finset.sum_filter_add_sum_filter_not univ
          (fun y : Fin K → LabeledMatching (Fin n) m =>
            (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε'))
          (fun y => (distNo n m K y).toReal)
        rw [hsum_univ (distNo n m K)] at hsum_add
        have hgood_ge : 1 - (Real.sqrt (n : ℝ))⁻¹ ≤ ∑ y ∈ G_no, (distNo n m K y).toReal := by
          rw [← hfin_toReal, hset_eq]; exact hno_sep
        linarith
      calc _ ≤ ∑ y ∈ univ.filter (fun y : Fin K → LabeledMatching (Fin n) m =>
              ¬((maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε'))),
              (distNo n m K y).toReal * 1 := by
            refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hle1 : μ.toOuterMeasure {A | (simProt A).run y = true} ≤ 1 :=
              Cslib.Probability.PMF.toOuterMeasure_le_one μ _
            exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans (by simp)
        _ = ∑ y ∈ univ.filter (fun y : Fin K → LabeledMatching (Fin n) m =>
              ¬((maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε'))),
              (distNo n m K y).toReal := by simp
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ := hbad_le
    linarith
  have hsqrt_ge : (10 ^ 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hnR : (10 ^ 9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have h1 : ((10 ^ 4 : ℝ)) ^ 2 ≤ (n : ℝ) := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hinv_sqrt : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hν_adv : (1 / 10 : ℝ) ≤ randAdv (distYes n m K) (distNo n m K) ν := by
    rw [randAdv_eq]
    have hdiff : (1 / 10 : ℝ) ≤
        ((ν.bind fun prot => (distYes n m K).map prot.run).toOuterMeasure {true}).toReal -
        ((ν.bind fun prot => (distNo n m K).map prot.run).toOuterMeasure {true}).toReal := by
      linarith
    exact hdiff.trans (le_abs_self _)
  -- Invoke Theorem 1.5 (`dihp_communication_lower_bound`)
  have hcomm := hN_dihp n m hn_dihp hm_lb h107m ν ((k * K - 1) * b + 1) hν_cost hν_adv
  -- Since `n ≥ N_alg`, `2 ≤ 10^{-10} n^{1/3} / K^2`, absorbing the additive `+ 1` bit
  have htwo_le : (2 : ℝ) ≤ 10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2 := by
    have hn_ge : (2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2) ^ (3 : ℕ) ≤ (n : ℝ) := by
      have h1 : (2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2) ^ (3 : ℕ) ≤
          (Nat.ceil ((2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2) ^ (3 : ℕ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2) ^ (3 : ℕ)) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil ((2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2) ^ (3 : ℕ)) ≤ n := by omega
        exact_mod_cast this
      exact h1.trans h2
    have hbase : 2 * (10 : ℝ) ^ (10 : ℕ) * (K : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      have h3 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one] at h1
      exact h1
    rw [le_div_iff₀ (by positivity)]
    have h10 : (10 : ℝ) ^ (-(10 : ℤ)) * (10 : ℝ) ^ (10 : ℕ) = 1 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℝ) ≤ 10 ^ (-(10 : ℤ)))]
  have hcast_le : (((k * K - 1) * b + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (K : ℝ) * (b : ℝ) + 1 := by
    have h1 : (k * K - 1) * b + 1 ≤ k * K * b + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right b (Nat.sub_le _ _)) 1
    have h2 : (((k * K - 1) * b + 1 : ℕ) : ℝ) ≤ ((k * K * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    simpa [Nat.cast_add, Nat.cast_mul] using h2
  have hhalf : (1 / 2 : ℝ) * (10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2) ≤
      (k : ℝ) * (K : ℝ) * (b : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hk_pos]
  have hmul : (10 ^ (-(10 : ℤ)) / (2 * (K : ℝ) ^ 3)) * (n : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) =
      (1 / 2 : ℝ) * (10 ^ (-(10 : ℤ)) * (n : ℝ) ^ (1 / 3 : ℝ) / (K : ℝ) ^ 2) := by
    field_simp
  have hle_mul : (10 ^ (-(10 : ℤ)) / (2 * (K : ℝ) ^ 3)) * (n : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ≤
      ((b : ℝ) * (k : ℝ)) * (K : ℝ) := by linarith
  exact le_of_mul_le_mul_right hle_mul hKpos

/-- **Theorem 1.1** (`introduction.tex:74-76`, `thm:main_into`): for every `ε > 0`, there exist
`c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, `k ≥ 1`, and `M ≥ n²`, any randomized `k`-pass
streaming algorithm with space `b` achieving a `(1/2 + ε)`-approximation to Max-Cut with error at
most `0.01` on streams of length at most `M` requires `c * n^{1/3} / k ≤ b` bits of space. -/
theorem maxCut_streaming_lower_bound {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (n k M b : ℕ), N₀ ≤ n → 1 ≤ k → n ^ 2 ≤ M →
      ∀ {σ : Type*} (μ : Cslib.Streaming.MultiPass.Randomized σ (Edge (Fin n)) ℝ),
        μ.SpaceLE k M b →
        ApproximatesMaxCut μ k M (1 / 2 + ε) (1 / 100) →
        c * (n : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ≤ (b : ℝ) := by
  obtain ⟨c, hc, C_m, N₀, h⟩ := maxCut_streaming_lower_bound_linear hε0
  refine ⟨c, hc, max N₀ C_m, fun n k M b hn hk hM σ μ hμ happrox => ?_⟩
  have hCm : C_m * n ≤ M :=
    (Nat.mul_le_mul_right n (le_trans (le_max_right _ _) hn)).trans (by simpa [sq] using hM)
  exact h n k M b (le_trans (le_max_left _ _) hn) hk hCm μ hμ happrox

end MaxCutLowerBound

/-! ### Reduction to Maximum Directed Cut and Theorem 1.2 (`introduction.tex:89-93`) -/

section MaxDiCutLowerBound

/-- Replace an undirected edge `{u, v}` on `Fin n` with both orientations `(u, v)` and `(v, u)`. -/
def bidirEdge {n : ℕ} (e : Edge (Fin n)) : List (DirEdge n) :=
  Sym2.lift
    ⟨fun u v =>
      if h : u < v then [⟨(u, v), ne_of_lt h⟩, ⟨(v, u), ne_of_gt h⟩]
      else if h' : v < u then [⟨(v, u), ne_of_lt h'⟩, ⟨(u, v), ne_of_gt h'⟩]
      else [],
      fun a b => by
        dsimp only
        by_cases h1 : a < b
        · have h2 : ¬(b < a) := not_lt_of_gt h1
          simp [h1, h2]
        · by_cases h2 : b < a
          · simp [h1, h2]
          · simp [h1, h2]⟩ e.1

theorem length_bidirEdge {n : ℕ} (e : Edge (Fin n)) : (bidirEdge e).length = 2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
    simp only [bidirEdge, Sym2.lift_mk]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h]
    · simp [not_lt_of_gt h, h]

/-- Replace every undirected edge in stream `s` with both directed orientations. -/
def bidirStream {n : ℕ} (s : List (Edge (Fin n))) : List (DirEdge n) :=
  s.flatMap bidirEdge

theorem length_bidirStream {n : ℕ} (s : List (Edge (Fin n))) :
    (bidirStream s).length = 2 * s.length := by
  induction s with
  | nil => simp [bidirStream]
  | cons e t ih =>
    simp only [bidirStream, List.flatMap_cons, List.length_append, List.length_cons,
      length_bidirEdge] at ih ⊢
    omega

/-- Every bipartition `x` cuts exactly the same number of directed edges in `bidirStream s` as
undirected edges in `s`. -/
theorem diCutValue_bidirStream {n : ℕ} (s : List (Edge (Fin n))) (x : Fin n → Bool) :
    diCutValue (bidirStream s) x = cutValue s x := by
  rw [diCutValue_eq, cutValue_eq]
  induction s with
  | nil => simp [bidirStream]
  | cons e t ih =>
    simp only [bidirStream, List.flatMap_cons, List.filter_append, List.length_append,
      List.filter_cons]
    have he_eq : ((bidirEdge e).filter fun d => !x d.1.1 && x d.1.2).length =
        if edgeCrosses x e = true then 1 else 0 := by
      rcases e with ⟨s', hs'⟩
      induction s' using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs'
        rw [edgeCrosses_mk]
        simp only [bidirEdge, Sym2.lift_mk]
        rcases lt_or_gt_of_ne hne with h | h
        · simp only [h, ↓reduceDIte, List.filter_cons, List.filter_nil]
          cases x u <;> cases x v <;> simp
        · simp only [not_lt_of_gt h, ↓reduceDIte, h, List.filter_cons, List.filter_nil]
          cases x u <;> cases x v <;> simp
    cases hc : edgeCrosses x e
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at he_eq
      rw [he_eq, zero_add]; exact ih
    · simp only [hc, ↓reduceIte] at he_eq
      rw [he_eq]
      simp only [↓reduceIte, List.length_cons]
      change 1 + ((bidirStream t).filter fun e => !x e.1.1 && x e.1.2).length = _
      rw [ih]
      omega

/-- Replacing every undirected edge with both directed orientations preserves the maximum cut
value (`introduction.tex:88-93`). -/
theorem maxDiCut_bidirStream {n : ℕ} (s : List (Edge (Fin n))) :
    maxDiCut (bidirStream s) = maxCut s := by
  rw [maxDiCut_eq, maxCut_eq]
  exact Finset.sup_congr rfl fun x _ => diCutValue_bidirStream s x

/-- Pull back a multi-pass streaming algorithm along a stream-expanding map `f : α' → List α`. -/
def multiPassFlatMap {σ α α' β : Type*} (f : α' → List α)
    (A : Cslib.Streaming.MultiPass σ α β) : Cslib.Streaming.MultiPass σ α' β where
  init := A.init
  update q a' := A.stateFrom q (f a')
  output := A.output
  endPass := A.endPass

private theorem stateFrom_multiPassFlatMap {σ α α' β : Type*} (f : α' → List α)
    (A : Cslib.Streaming.MultiPass σ α β) (q : σ) (s : List α') :
    (multiPassFlatMap f A).stateFrom q s = A.stateFrom q (s.flatMap f) := by
  induction s generalizing q with
  | nil => rfl
  | cons a t ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, multiPassFlatMap, List.flatMap_cons,
      Cslib.Streaming.Algorithm.stateFrom_append]
    exact ih _

private theorem passes_multiPassFlatMap {σ α α' β : Type*} (f : α' → List α)
    (A : Cslib.Streaming.MultiPass σ α β) (s : List α') (k : ℕ) :
    (multiPassFlatMap f A).passes s k = A.passes (s.flatMap f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Cslib.Streaming.MultiPass.passes_succ, Cslib.Streaming.MultiPass.passes_succ,
      Cslib.Streaming.MultiPass.pass, Cslib.Streaming.MultiPass.pass, ih,
      stateFrom_multiPassFlatMap]
    rfl

private theorem run_multiPassFlatMap {σ α α' β : Type*} (f : α' → List α)
    (A : Cslib.Streaming.MultiPass σ α β) (k : ℕ) (s : List α') :
    (multiPassFlatMap f A).run k s = A.run k (s.flatMap f) := by
  rw [Cslib.Streaming.MultiPass.run, Cslib.Streaming.MultiPass.run, passes_multiPassFlatMap]
  rfl

private theorem spaceLE_multiPassFlatMap {σ α α' β : Type*} {f : α' → List α} {c : ℕ}
    (hf : ∀ a', (f a').length ≤ c) {A : Cslib.Streaming.MultiPass σ α β} {k M b : ℕ}
    (hA : A.SpaceLE k (c * M) b) : (multiPassFlatMap f A).SpaceLE k M b := by
  obtain ⟨enc, henc⟩ := hA
  refine ⟨enc, henc.mono ?_⟩
  rintro q ⟨s, hs, r, hr, t, ht, rfl⟩
  rw [passes_multiPassFlatMap, stateFrom_multiPassFlatMap]
  have hlen : (s.flatMap f).length ≤ c * M := by
    have h1 : ∀ l : List α', (l.flatMap f).length ≤ c * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a u ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hf a
        nlinarith
    exact (h1 s).trans (Nat.mul_le_mul_left c hs)
  have hpref : t.flatMap f <+: s.flatMap f := by
    rcases ht with ⟨u, rfl⟩
    exact ⟨u.flatMap f, (List.flatMap_append ..).symm⟩
  exact A.stateFrom_mem_reachable hlen hr hpref

/-- **Theorem 1.2** (`introduction.tex:89-93`): for every `ε > 0`, there exist `c > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀`, `k ≥ 1`, and `M ≥ n²`, any randomized `k`-pass streaming algorithm with
space `b` achieving a `(1/2 + ε)`-approximation to Maximum Directed Cut with error at most `0.01` on
streams of length at most `M` requires `c * n^{1/3} / k ≤ b` bits of space. -/
theorem maxDiCut_streaming_lower_bound {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (n k M b : ℕ), N₀ ≤ n → 1 ≤ k → n ^ 2 ≤ M →
      ∀ {σ : Type*} (μ : Cslib.Streaming.MultiPass.Randomized σ (DirEdge n) ℝ),
        μ.SpaceLE k M b →
        ApproximatesMaxDiCut μ k M (1 / 2 + ε) (1 / 100) →
        c * (n : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) ≤ (b : ℝ) := by
  obtain ⟨c, hc, C_m, N₀, hcut⟩ := maxCut_streaming_lower_bound_linear hε0
  refine ⟨c, hc, max N₀ (2 * C_m), fun n k M b hn hk hM σ μ hμ happrox => ?_⟩
  have h2Cm : 2 * (C_m * n) ≤ M := by
    have h1 : 2 * C_m * n ≤ n * n := Nat.mul_le_mul_right n (le_trans (le_max_right _ _) hn)
    have h2 : n * n ≤ M := by simpa [sq] using hM
    rw [← mul_assoc]
    exact h1.trans h2
  let μ' : Cslib.Streaming.MultiPass.Randomized σ (Edge (Fin n)) ℝ :=
    μ.map (multiPassFlatMap bidirEdge)
  have hμ' : μ'.SpaceLE k (C_m * n) b := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA'
    exact spaceLE_multiPassFlatMap (fun e => le_of_eq (length_bidirEdge e))
      ((hμ A hA).mono le_rfl h2Cm)
  have happrox' : ApproximatesMaxCut μ' k (C_m * n) (1 / 2 + ε) (1 / 100) := by
    rw [approximatesMaxCut_iff]
    intro s hs
    simp only [μ', PMF.toOuterMeasure_map_apply]
    have hsub : multiPassFlatMap (σ := σ) bidirEdge ⁻¹'
        {A' | ¬((1 / 2 + ε) * (maxCut s : ℝ) ≤ A'.run k s ∧ A'.run k s ≤ (maxCut s : ℝ))} ⊆
        {A | ¬((1 / 2 + ε) * (maxDiCut (bidirStream s) : ℝ) ≤ A.run k (bidirStream s) ∧
          A.run k (bidirStream s) ≤ (maxDiCut (bidirStream s) : ℝ))} := by
      intro A hA
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, run_multiPassFlatMap] at hA ⊢
      rwa [maxDiCut_bidirStream]
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)
    have hlen : (bidirStream s).length ≤ M := by
      rw [length_bidirStream]; omega
    exact hmono.trans ((approximatesMaxDiCut_iff.mp happrox) (bidirStream s) hlen)
  exact hcut n k (C_m * n) b (le_trans (le_max_left _ _) hn) hk le_rfl μ' hμ' happrox'

end MaxDiCutLowerBound

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness certifying that `IsGlobalRect` and `IsRestriction` are
jointly satisfiable on a non-trivial domain (`n = 4`, `m = 1`, `K = 2`, `|R i| = 12`). -/
theorem nonvacuous_global_rectangle :
    ∃ (ζ : Fin 2 → SignedGraph (Fin 4)) (R : Fin 2 → Finset (LabeledMatching (Fin 4) 1)),
      IsGlobalRect ζ R ∧ (∀ i, IsRestriction 1 (ζ i)) ∧ (∀ i, 2 ≤ (R i).card) := by
  refine ⟨fun _ => zeroConstraint (Fin 4), fun _ => univ, ?_, ?_, ?_⟩
  · rw [isGlobalRect_iff]
    intro i
    rw [isGlobalSet_iff]
    refine ⟨by simp [restrictedSpace_zeroConstraint], fun z' hz' _ => ?_⟩
    rw [univ_inter, restrictedSpace_zeroConstraint, univ_inter, card_univ]
    have hpos : (0 : ℝ) < (Fintype.card (LabeledMatching (Fin 4) 1) : ℝ) := by
      have := nonempty_labeledMatching_of_le (Fin 4) (m := 1) (by norm_num)
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hle : ((restrictedSpace 1 z').card : ℝ) ≤
        (Fintype.card (LabeledMatching (Fin 4) 1) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((supp z').card - (supp (zeroConstraint (Fin 4))).card) :=
      one_le_pow₀ (by norm_num)
    rw [div_self hpos.ne', mul_one]
    exact (div_le_one (Nat.cast_pos.mpr hz'.card_pos)).mpr le_rfl |>.trans h1
  · intro _
    rw [isRestriction_iff_nonempty, restrictedSpace_zeroConstraint]
    have := nonempty_labeledMatching_of_le (Fin 4) (m := 1) (by norm_num)
    exact univ_nonempty
  · intro _
    rw [card_univ, card_labeledMatching]
    have hpos := card_matchings_pos (n := 4) (m := 1) (by norm_num)
    omega

/-- Exact stream-storing deterministic streaming algorithm for Max-Cut, certifying joint
satisfiability of `SpaceLE` and `ApproximatesMaxCut` on non-degenerate parameters. -/
private def exactMaxCutAlg (n M : ℕ) :
    Cslib.Streaming.MultiPass (List (Edge (Fin n))) (Edge (Fin n)) ℝ where
  init := []
  update q e := if q.length < M then q ++ [e] else q
  output q := (maxCut q : ℝ)
  endPass q := q

private theorem stateFrom_exactMaxCutAlg_nil {n M : ℕ} {s : List (Edge (Fin n))}
    (hs : s.length ≤ M) :
    (exactMaxCutAlg n M).stateFrom [] s = s := by
  have haux : ∀ (q t : List (Edge (Fin n))), q.length + t.length ≤ M →
      (exactMaxCutAlg n M).stateFrom q t = q ++ t := by
    intro q t
    induction t generalizing q with
    | nil => intro _; simp [Cslib.Streaming.Algorithm.stateFrom_nil]
    | cons e r ih =>
      intro hlen
      rw [Cslib.Streaming.Algorithm.stateFrom_cons]
      have hlt : q.length < M := by simp at hlen; omega
      have hupd : (exactMaxCutAlg n M).update q e = q ++ [e] := by
        simp [exactMaxCutAlg, hlt]
      rw [hupd, ih (q ++ [e]) (by simp at hlen ⊢; omega)]
      simp
  simpa using haux [] s (by simpa using hs)

/-- Unconditional non-degenerate witness certifying that `SpaceLE` and `ApproximatesMaxCut` are
jointly satisfiable for any `n, M : ℕ` (in particular any `n ≥ 2, M ≥ 1`) and `ε ≤ 1 / 2`
(with `k = 1`). -/
theorem nonvacuous_approximatesMaxCut (n M : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ∃ (b : ℕ) (μ : Cslib.Streaming.MultiPass.Randomized (List (Edge (Fin n))) (Edge (Fin n)) ℝ),
      μ.SpaceLE 1 M b ∧ ApproximatesMaxCut μ 1 M (1 / 2 + ε) (1 / 100) := by
  classical
  let A := exactMaxCutAlg n M
  -- Every reachable state is a list of length at most `M` over the finite type `Edge (Fin n)`
  let T : Finset (List (Edge (Fin n))) :=
    (range (M + 1)).biUnion fun len =>
      (univ : Finset (Fin len → Edge (Fin n))).image List.ofFn
  have hreach : A.reachable 1 M ⊆ (T : Set (List (Edge (Fin n)))) := by
    rintro q ⟨s, hs, r, hr, t, ht, rfl⟩
    have hr0 : r = 0 := by omega
    subst hr0
    have ht_len : t.length ≤ M := ht.length_le.trans hs
    rw [Cslib.Streaming.MultiPass.passes_zero]
    change (exactMaxCutAlg n M).stateFrom [] t ∈ (T : Set (List (Edge (Fin n))))
    rw [stateFrom_exactMaxCutAlg_nil ht_len]
    refine mem_coe.mpr (mem_biUnion.mpr ⟨t.length, mem_range.mpr (by omega),
      mem_image.mpr ⟨fun i => t.get i, mem_univ _, by simp⟩⟩)
  obtain ⟨b, hb⟩ := exists_nat_gt (T.card : ℕ)
  have hcard : T.card ≤ 2 ^ b := (le_of_lt hb).trans (le_of_lt Nat.lt_two_pow_self)
  obtain ⟨enc, henc⟩ := Cslib.Streaming.Algorithm.exists_injOn_of_subset_finset hreach hcard
  refine ⟨b, PMF.pure A, ?_, ?_⟩
  · intro A' hA'
    rw [(PMF.mem_support_pure_iff A A').mp hA']
    exact ⟨enc, henc⟩
  · rw [approximatesMaxCut_iff]
    intro s hs
    have hrun : A.run 1 s = (maxCut s : ℝ) := by
      simp only [Cslib.Streaming.MultiPass.run, Cslib.Streaming.MultiPass.passes_succ,
        Cslib.Streaming.MultiPass.passes_zero, Cslib.Streaming.MultiPass.pass]
      change (exactMaxCutAlg n M).output
        ((exactMaxCutAlg n M).endPass ((exactMaxCutAlg n M).stateFrom [] s)) = (maxCut s : ℝ)
      rw [stateFrom_exactMaxCutAlg_nil hs]
      rfl
    have hok : (1 / 2 + ε) * (maxCut s : ℝ) ≤ A.run 1 s ∧ A.run 1 s ≤ (maxCut s : ℝ) := by
      rw [hrun]
      exact ⟨by nlinarith [show (0 : ℝ) ≤ (maxCut s : ℝ) by positivity], le_rfl⟩
    have h0 : (PMF.pure A).toOuterMeasure
        {B | ¬((1 / 2 + ε) * (maxCut s : ℝ) ≤ B.run 1 s ∧ B.run 1 s ≤ (maxCut s : ℝ))} = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]
      have hnot : A ∉ {B : Cslib.Streaming.MultiPass (List (Edge (Fin n))) (Edge (Fin n)) ℝ |
          ¬((1 / 2 + ε) * (maxCut s : ℝ) ≤ B.run 1 s ∧ B.run 1 s ≤ (maxCut s : ℝ))} :=
        fun h => h hok
      exact Set.indicator_of_notMem hnot (fun _ => (1 : ENNReal))
    rw [h0, ENNReal.toReal_zero]
    norm_num

/-- Exact stream-storing deterministic streaming algorithm for Max-DiCut. -/
private def exactMaxDiCutAlg (n M : ℕ) :
    Cslib.Streaming.MultiPass (List (DirEdge n)) (DirEdge n) ℝ where
  init := []
  update q e := if q.length < M then q ++ [e] else q
  output q := (maxDiCut q : ℝ)
  endPass q := q

private theorem stateFrom_exactMaxDiCutAlg_nil {n M : ℕ} {s : List (DirEdge n)}
    (hs : s.length ≤ M) :
    (exactMaxDiCutAlg n M).stateFrom [] s = s := by
  have haux : ∀ (q t : List (DirEdge n)), q.length + t.length ≤ M →
      (exactMaxDiCutAlg n M).stateFrom q t = q ++ t := by
    intro q t
    induction t generalizing q with
    | nil => intro _; simp [Cslib.Streaming.Algorithm.stateFrom_nil]
    | cons e r ih =>
      intro hlen
      rw [Cslib.Streaming.Algorithm.stateFrom_cons]
      have hlt : q.length < M := by simp at hlen; omega
      have hupd : (exactMaxDiCutAlg n M).update q e = q ++ [e] := by
        simp [exactMaxDiCutAlg, hlt]
      rw [hupd, ih (q ++ [e]) (by simp at hlen ⊢; omega)]
      simp
  simpa using haux [] s (by simpa using hs)

/-- Unconditional non-degenerate witness certifying that `SpaceLE` and `ApproximatesMaxDiCut` are
jointly satisfiable for any `n, M : ℕ` (in particular any `n ≥ 2, M ≥ 1`) and `ε ≤ 1 / 2`
(with `k = 1`). -/
theorem nonvacuous_approximatesMaxDiCut (n M : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ∃ (b : ℕ) (μ : Cslib.Streaming.MultiPass.Randomized (List (DirEdge n)) (DirEdge n) ℝ),
      μ.SpaceLE 1 M b ∧ ApproximatesMaxDiCut μ 1 M (1 / 2 + ε) (1 / 100) := by
  classical
  let A := exactMaxDiCutAlg n M
  let T : Finset (List (DirEdge n)) :=
    (range (M + 1)).biUnion fun len =>
      (univ : Finset (Fin len → DirEdge n)).image List.ofFn
  have hreach : A.reachable 1 M ⊆ (T : Set (List (DirEdge n))) := by
    rintro q ⟨s, hs, r, hr, t, ht, rfl⟩
    have hr0 : r = 0 := by omega
    subst hr0
    have ht_len : t.length ≤ M := ht.length_le.trans hs
    rw [Cslib.Streaming.MultiPass.passes_zero]
    change (exactMaxDiCutAlg n M).stateFrom [] t ∈ (T : Set (List (DirEdge n)))
    rw [stateFrom_exactMaxDiCutAlg_nil ht_len]
    refine mem_coe.mpr (mem_biUnion.mpr ⟨t.length, mem_range.mpr (by omega),
      mem_image.mpr ⟨fun i => t.get i, mem_univ _, by simp⟩⟩)
  obtain ⟨b, hb⟩ := exists_nat_gt (T.card : ℕ)
  have hcard : T.card ≤ 2 ^ b := (le_of_lt hb).trans (le_of_lt Nat.lt_two_pow_self)
  obtain ⟨enc, henc⟩ := Cslib.Streaming.Algorithm.exists_injOn_of_subset_finset hreach hcard
  refine ⟨b, PMF.pure A, ?_, ?_⟩
  · intro A' hA'
    rw [(PMF.mem_support_pure_iff A A').mp hA']
    exact ⟨enc, henc⟩
  · rw [approximatesMaxDiCut_iff]
    intro s hs
    have hrun : A.run 1 s = (maxDiCut s : ℝ) := by
      simp only [Cslib.Streaming.MultiPass.run, Cslib.Streaming.MultiPass.passes_succ,
        Cslib.Streaming.MultiPass.passes_zero, Cslib.Streaming.MultiPass.pass]
      change (exactMaxDiCutAlg n M).output
        ((exactMaxDiCutAlg n M).endPass ((exactMaxDiCutAlg n M).stateFrom [] s)) = (maxDiCut s : ℝ)
      rw [stateFrom_exactMaxDiCutAlg_nil hs]
      rfl
    have hok : (1 / 2 + ε) * (maxDiCut s : ℝ) ≤ A.run 1 s ∧ A.run 1 s ≤ (maxDiCut s : ℝ) := by
      rw [hrun]
      exact ⟨by nlinarith [show (0 : ℝ) ≤ (maxDiCut s : ℝ) by positivity], le_rfl⟩
    have h0 : (PMF.pure A).toOuterMeasure
        {B | ¬((1 / 2 + ε) * (maxDiCut s : ℝ) ≤ B.run 1 s ∧ B.run 1 s ≤ (maxDiCut s : ℝ))} = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]
      have hnot : A ∉ {B : Cslib.Streaming.MultiPass (List (DirEdge n)) (DirEdge n) ℝ |
          ¬((1 / 2 + ε) * (maxDiCut s : ℝ) ≤ B.run 1 s ∧ B.run 1 s ≤ (maxDiCut s : ℝ))} :=
        fun h => h hok
      exact Set.indicator_of_notMem hnot (fun _ => (1 : ENNReal))
    rw [h0, ENNReal.toReal_zero]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2503_23404
