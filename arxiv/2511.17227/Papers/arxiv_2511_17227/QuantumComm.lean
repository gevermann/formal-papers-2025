module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical, Quantum, and Hybrid Communication Protocols

Formalization of Sections 2.1–2.3 (`contents/prelim.tex`) of arXiv:2511.17227:
- Alternating deterministic classical communication protocols `DetProtocol X Y c` and their
  disjoint rectangle partition `X × Y = ⨆_{m ∈ {0, 1}^c} R_m`;
- Entanglement-assisted quantum communication protocols `QuantumProtocol U V t` in the
  Lee–Shraibman / Yao 1-qubit channel model (`H_A ⊗ C ⊗ H_B`), quantum communication complexity
  `entangledQCC F ε` (`Q^*_ε(F)`), and sub-rectangle monotonicity;
- Hybrid classical-quantum communication protocols `HybridProtocol X Y c q` and
  **Proposition 2.7 (`prop:qcc_on_rectangle`)**: `Q^*_ε(F_m) ≤ q` for every transcript `m`.

The generalized discrepancy lower bound (**Theorem 2.6 (`thm:discrepancy_bound`)**) is proved in
`Papers.arxiv_2511_17227.DiscrepancyBound`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix

/-! ### Classical alternating deterministic communication protocols (Section 2.1) -/

/-- A `c`-bit alternating deterministic classical communication protocol between Alice (`X`) and
Bob (`Y`). In round `i : Fin c`, Alice speaks when `i.1 % 2 = 0` (odd 1-indexed round) and Bob
speaks when `i.1 % 2 = 1` (even 1-indexed round). -/
structure DetProtocol (X Y : Type*) (c : ℕ) where
  /-- Alice's message bit in round `i` given the previous `i` bits of transcript. -/
  aliceMsg : (i : Fin c) → BitString i.1 → X → Bool
  /-- Bob's message bit in round `i` given the previous `i` bits of transcript. -/
  bobMsg : (i : Fin c) → BitString i.1 → Y → Bool

namespace DetProtocol

/-- Prefix of a bit string of length `c` up to index `k ≤ c`. -/
@[expose] def takePrefix {c k : ℕ} (hk : k ≤ c) (m : BitString c) : BitString k :=
  fun j => m ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Compute the first `k` bits (`k ≤ c`) of the transcript on input `(x, y)`. -/
@[expose] def transcriptPrefix {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c) (x : X) (y : Y) :
    (k : ℕ) → k ≤ c → BitString k
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := P.transcriptPrefix x y k (Nat.le_of_succ_le hk)
    let bit := if k % 2 = 0 then P.aliceMsg ⟨k, hk⟩ prev x else P.bobMsg ⟨k, hk⟩ prev y
    Fin.snoc prev bit

theorem transcriptPrefix_zero {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c) (x : X) (y : Y) :
    P.transcriptPrefix x y 0 (Nat.zero_le c) = Fin.elim0 := rfl

theorem transcriptPrefix_succ {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c) (x : X) (y : Y)
    {k : ℕ} (hk : k + 1 ≤ c) :
    P.transcriptPrefix x y (k + 1) hk =
      let prev := P.transcriptPrefix x y k (Nat.le_of_succ_le hk)
      let bit := if k % 2 = 0 then P.aliceMsg ⟨k, hk⟩ prev x else P.bobMsg ⟨k, hk⟩ prev y
      Fin.snoc prev bit := rfl

/-- Full `c`-bit transcript of `P` on input `(x, y)`. -/
@[expose] def transcript {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c) (x : X) (y : Y) :
    BitString c :=
  P.transcriptPrefix x y c le_rfl

theorem transcriptPrefix_takePrefix {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c)
    (x : X) (y : Y) {k j : ℕ} (hjk : j ≤ k) (hk : k ≤ c) :
    takePrefix hjk (P.transcriptPrefix x y k hk) = P.transcriptPrefix x y j (hjk.trans hk) := by
  induction k generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    funext i; exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · funext i; rfl
    · have hjle : j ≤ k := Nat.lt_succ_iff.mp hlt
      have h1 : takePrefix hjk (P.transcriptPrefix x y (k + 1) hk) =
          takePrefix hjle (P.transcriptPrefix x y k (Nat.le_of_succ_le hk)) := by
        funext i
        simp only [takePrefix, transcriptPrefix]
        have hilt : i.1 < k := lt_of_lt_of_le i.2 hjle
        change Fin.snoc (α := fun _ => Bool) (P.transcriptPrefix x y k (Nat.le_of_succ_le hk)) _
          (Fin.castSucc ⟨i.1, hilt⟩) = _
        rw [Fin.snoc_castSucc]
      rw [h1, ih hjle (Nat.le_of_succ_le hk)]

theorem transcript_apply {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c)
    (x : X) (y : Y) (i : Fin c) :
    P.transcript x y i =
      if i.1 % 2 = 0 then P.aliceMsg i (takePrefix i.2.le (P.transcript x y)) x
      else P.bobMsg i (takePrefix i.2.le (P.transcript x y)) y := by
  have htake : takePrefix (Nat.succ_le_of_lt i.2) (P.transcript x y) =
      P.transcriptPrefix x y (i.1 + 1) (Nat.succ_le_of_lt i.2) :=
    P.transcriptPrefix_takePrefix x y (Nat.succ_le_of_lt i.2) le_rfl
  have hlast : P.transcript x y i =
      (P.transcriptPrefix x y (i.1 + 1) (Nat.succ_le_of_lt i.2)) (Fin.last i.1) := by
    rw [← htake]; rfl
  rw [hlast]
  simp only [transcriptPrefix, Fin.snoc_last]
  rw [← P.transcriptPrefix_takePrefix x y i.2.le le_rfl]
  rfl

/-- Alice's side `𝒳_m` of the rectangle associated to transcript `m ∈ {0, 1}^c`. -/
@[expose] def rectAlice {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c) (m : BitString c) : Set X :=
  {x | ∀ i : Fin c, i.1 % 2 = 0 → P.aliceMsg i (takePrefix i.2.le m) x = m i}

/-- Bob's side `𝒴_m` of the rectangle associated to transcript `m ∈ {0, 1}^c`. -/
@[expose] def rectBob {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c) (m : BitString c) : Set Y :=
  {y | ∀ i : Fin c, i.1 % 2 = 1 → P.bobMsg i (takePrefix i.2.le m) y = m i}

/-- Finset version of Alice's rectangle side `𝒳_m` for finite `X`. -/
@[expose] def rectAliceFinset {X Y : Type*} [Fintype X] {c : ℕ} (P : DetProtocol X Y c)
    (m : BitString c) : Finset X :=
  Finset.univ.filter fun x => ∀ i : Fin c, i.1 % 2 = 0 → P.aliceMsg i (takePrefix i.2.le m) x = m i

/-- Finset version of Bob's rectangle side `𝒴_m` for finite `Y`. -/
@[expose] def rectBobFinset {X Y : Type*} [Fintype Y] {c : ℕ} (P : DetProtocol X Y c)
    (m : BitString c) : Finset Y :=
  Finset.univ.filter fun y => ∀ i : Fin c, i.1 % 2 = 1 → P.bobMsg i (takePrefix i.2.le m) y = m i

theorem mem_rectAliceFinset {X Y : Type*} [Fintype X] {c : ℕ} (P : DetProtocol X Y c)
    (m : BitString c) (x : X) : x ∈ P.rectAliceFinset m ↔ x ∈ P.rectAlice m := by
  simp [rectAliceFinset, rectAlice]

theorem mem_rectBobFinset {X Y : Type*} [Fintype Y] {c : ℕ} (P : DetProtocol X Y c)
    (m : BitString c) (y : Y) : y ∈ P.rectBobFinset m ↔ y ∈ P.rectBob m := by
  simp [rectBobFinset, rectBob]

/-- **Rectangle partition characterization (`contents/prelim.tex:123-124`)**: input `(x, y)` yields
transcript `m` if and only if `x ∈ 𝒳_m` and `y ∈ 𝒴_m`. -/
theorem transcript_eq_iff {X Y : Type*} {c : ℕ} (P : DetProtocol X Y c)
    (x : X) (y : Y) (m : BitString c) :
    P.transcript x y = m ↔ x ∈ P.rectAlice m ∧ y ∈ P.rectBob m := by
  constructor
  · rintro rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h := P.transcript_apply x y i
      simp only [hi, ↓reduceIte] at h
      exact h.symm
    · have h := P.transcript_apply x y i
      have hne : i.1 % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h
      exact h.symm
  · rintro ⟨hx, hy⟩
    -- Prove by strong induction on `i.1` that `P.transcript x y i = m i`.
    have hstep : ∀ k (hk : k < c), P.transcript x y ⟨k, hk⟩ = m ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        have hpref : takePrefix (Nat.le_of_lt hk) (P.transcript x y) =
            takePrefix (Nat.le_of_lt hk) m := by
          funext j
          exact ih j.1 j.2 (lt_trans j.2 hk)
        rw [P.transcript_apply x y ⟨k, hk⟩, hpref]
        by_cases hpar : k % 2 = 0
        · simp only [hpar, ↓reduceIte]
          exact hx ⟨k, hk⟩ hpar
        · have hodd : k % 2 = 1 := by omega
          simp only [hpar, ↓reduceIte]
          exact hy ⟨k, hk⟩ hodd
    funext i
    exact hstep i.1 i.2

end DetProtocol

/-! ### Entanglement-assisted quantum communication protocols (Section 2.2) -/

/-- A `t`-round entanglement-assisted quantum communication protocol between Alice (`U`) and Bob
(`V`) over a 1-qubit channel `C = ℂ²`, following Yao [Yao93] and Lee–Shraibman [LS09]
(`contents/prelim.tex:135-160`).

Alice's workspace is `H_A = ℂ^{U × Fin dim}` and Bob's is `H_B = ℂ^{V × Fin dim}`. Starting from
the shared entangled state `∑_w α_w |u, w⟩_{H_A} |0⟩_C |v, w⟩_{H_B}` (`∑_w |α_w|² = 1`), Alice and
Bob alternate applying unitary transformations on `H_A ⊗ C` (even 0-indexed rounds) and `C ⊗ H_B`
(odd 0-indexed rounds). At the end, projecting onto `H_A ⊗ |1⟩_C ⊗ H_B` outputs `-1` with
probability `p²` and `+1` with probability `1 - p²`. -/
structure QuantumProtocol (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (t : ℕ) where
  /-- Dimension of each party's private workspace register (including prior entanglement). -/
  dim : ℕ
  /-- Amplitudes `α_w` of the prior entangled state `∑_w α_w |u, w⟩ |0⟩ |v, w⟩`. -/
  ent : Fin dim → ℂ
  /-- Normalization `∑_w |α_w|² = 1`. -/
  ent_norm : ∑ w : Fin dim, ‖ent w‖ ^ 2 = 1
  /-- Alice's unitary `U_r` on `H_A ⊗ C` for each round `r` (used when `r.1 % 2 = 0`). -/
  aliceU : Fin t → Matrix ((U × Fin dim) × Bool) ((U × Fin dim) × Bool) ℂ
  /-- Unitarity of Alice's transformations (`U_r U_rᴴ = I`). -/
  aliceU_unitary : ∀ r, aliceU r * (aliceU r)ᴴ = 1
  /-- Bob's unitary `V_r` on `C ⊗ H_B` for each round `r` (used when `r.1 % 2 = 1`). -/
  bobU : Fin t → Matrix (Bool × (V × Fin dim)) (Bool × (V × Fin dim)) ℂ
  /-- Unitarity of Bob's transformations (`V_r V_rᴴ = I`). -/
  bobU_unitary : ∀ r, bobU r * (bobU r)ᴴ = 1

namespace QuantumProtocol

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Apply a unitary matrix on `H_A ⊗ C` tensored with `I_{H_B}` to a joint state vector. -/
@[expose] def applyAlice {d : ℕ} (M : Matrix ((U × Fin d) × Bool) ((U × Fin d) × Bool) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) : (U × Fin d) × Bool × (V × Fin d) → ℂ :=
  fun (a, c, b) => ∑ a' : U × Fin d, ∑ c' : Bool, M (a, c) (a', c') * ψ (a', c', b)

omit [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem applyAlice_apply {d : ℕ} (M : Matrix ((U × Fin d) × Bool) ((U × Fin d) × Bool) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) (a : U × Fin d) (c : Bool) (b : V × Fin d) :
    applyAlice M ψ (a, c, b) = ∑ a' : U × Fin d, ∑ c' : Bool, M (a, c) (a', c') * ψ (a', c', b) :=
  rfl

/-- Apply `I_{H_A}` tensored with a unitary matrix on `C ⊗ H_B` to a joint state vector. -/
@[expose] def applyBob {d : ℕ} (M : Matrix (Bool × (V × Fin d)) (Bool × (V × Fin d)) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) : (U × Fin d) × Bool × (V × Fin d) → ℂ :=
  fun (a, c, b) => ∑ c' : Bool, ∑ b' : V × Fin d, M (c, b) (c', b') * ψ (a, c', b')

omit [Fintype U] [DecidableEq U] [DecidableEq V] in
theorem applyBob_apply {d : ℕ} (M : Matrix (Bool × (V × Fin d)) (Bool × (V × Fin d)) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) (a : U × Fin d) (c : Bool) (b : V × Fin d) :
    applyBob M ψ (a, c, b) = ∑ c' : Bool, ∑ b' : V × Fin d, M (c, b) (c', b') * ψ (a, c', b') :=
  rfl

/-- Initial entangled state `∑_w α_w |u, w⟩_{H_A} |0⟩_C |v, w⟩_{H_B}` on input `(u, v)`. -/
@[expose] def initState {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ :=
  fun (a, c, b) => if a.1 = u ∧ b.1 = v ∧ a.2 = b.2 ∧ c = false then P.ent a.2 else 0

theorem initState_apply {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V)
    (a : U × Fin P.dim) (c : Bool) (b : V × Fin P.dim) :
    P.initState u v (a, c, b) =
      if a.1 = u ∧ b.1 = v ∧ a.2 = b.2 ∧ c = false then P.ent a.2 else 0 := rfl

/-- Joint state after the first `r` rounds (`r ≤ t`) on input `(u, v)`. -/
@[expose] def stateAfter {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    (r : ℕ) → r ≤ t → ((U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ)
  | 0, _ => P.initState u v
  | r + 1, hr =>
    let prev := P.stateAfter u v r (Nat.le_of_succ_le hr)
    if r % 2 = 0 then applyAlice (P.aliceU ⟨r, hr⟩) prev
    else applyBob (P.bobU ⟨r, hr⟩) prev

theorem stateAfter_zero {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    P.stateAfter u v 0 (Nat.zero_le t) = P.initState u v := rfl

theorem stateAfter_succ {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V)
    {r : ℕ} (hr : r + 1 ≤ t) :
    P.stateAfter u v (r + 1) hr =
      let prev := P.stateAfter u v r (Nat.le_of_succ_le hr)
      if r % 2 = 0 then applyAlice (P.aliceU ⟨r, hr⟩) prev
      else applyBob (P.bobU ⟨r, hr⟩) prev := rfl

/-- Final state after all `t` rounds on input `(u, v)`. -/
@[expose] def finalState {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ :=
  P.stateAfter u v t le_rfl

theorem finalState_eq {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    P.finalState u v = P.stateAfter u v t le_rfl := rfl

/-- Probability `p²` of outputting `-1` (projecting the final state onto `H_A ⊗ |1⟩_C ⊗ H_B`). -/
@[expose] noncomputable def negProb {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) : ℝ :=
  ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, true, b)‖ ^ 2

theorem negProb_eq_sum {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    P.negProb u v =
      ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, true, b)‖ ^ 2 := rfl

theorem negProb_nonneg {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    0 ≤ P.negProb u v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sum_norm_sq_applyAlice {U' V' : Type*} [Fintype U'] [Fintype V']
    [DecidableEq U'] {d : ℕ}
    {M : Matrix ((U' × Fin d) × Bool) ((U' × Fin d) × Bool) ℂ} (hM : M * Mᴴ = 1)
    (ψ : (U' × Fin d) × Bool × (V' × Fin d) → ℂ) :
    ∑ p, ‖applyAlice M ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2 := by
  have hM' : Mᴴ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hM
  have hC : (∑ p, starRingEnd ℂ (applyAlice M ψ p) * applyAlice M ψ p) =
      ∑ p, starRingEnd ℂ (ψ p) * ψ p := by
    have hfix (b : V' × Fin d) :
        (∑ a : U' × Fin d, ∑ c : Bool,
          starRingEnd ℂ (applyAlice M ψ (a, c, b)) * applyAlice M ψ (a, c, b)) =
        ∑ a : U' × Fin d, ∑ c : Bool, starRingEnd ℂ (ψ (a, c, b)) * ψ (a, c, b) := by
      let z : (U' × Fin d) × Bool → ℂ := fun ac => ψ (ac.1, ac.2, b)
      have hlhs : (∑ a : U' × Fin d, ∑ c : Bool,
            starRingEnd ℂ (applyAlice M ψ (a, c, b)) * applyAlice M ψ (a, c, b)) =
          ∑ ac : (U' × Fin d) × Bool, starRingEnd ℂ ((M *ᵥ z) ac) * (M *ᵥ z) ac := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        have hmv : applyAlice M ψ (a, c, b) = (M *ᵥ z) (a, c) := by
          rw [applyAlice, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type (f := fun i : (U' × Fin d) × Bool => M (a, c) i * z i)]
        rw [hmv]
      have hrhs : (∑ a : U' × Fin d, ∑ c : Bool, starRingEnd ℂ (ψ (a, c, b)) * ψ (a, c, b)) =
          ∑ ac : (U' × Fin d) × Bool, starRingEnd ℂ (z ac) * z ac :=
        (Fintype.sum_prod_type (fun ac : (U' × Fin d) × Bool => starRingEnd ℂ (z ac) * z ac)).symm
      rw [hlhs, hrhs]
      calc ∑ ac, starRingEnd ℂ ((M *ᵥ z) ac) * (M *ᵥ z) ac
          = ∑ ac, (∑ x, starRingEnd ℂ (z x) * Mᴴ x ac) * (∑ y, M ac y * z y) := by
            refine Finset.sum_congr rfl fun ac _ => ?_
            simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
              Complex.star_def, mul_comm]
        _ = ∑ x, ∑ y, starRingEnd ℂ (z x) * (∑ ac, Mᴴ x ac * M ac y) * z y := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ac _ => by ring
        _ = ∑ x, starRingEnd ℂ (z x) * z x := by
            simp only [← Matrix.mul_apply, hM', Matrix.one_apply, mul_ite, mul_one, mul_zero,
              ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hreord (f : (U' × Fin d) × Bool × (V' × Fin d) → ℂ) :
        ∑ p, f p = ∑ b : V' × Fin d, ∑ a : U' × Fin d, ∑ c : Bool, f (a, c, b) := by
      rw [Fintype.sum_prod_type]
      conv_lhs => enter [2, a]; rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hreord, hreord]
    exact Finset.sum_congr rfl fun b _ => hfix b
  have hre := congrArg Complex.re hC
  have hterm (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.re_sum, hterm] using hre

private theorem sum_norm_sq_applyBob {U' V' : Type*} [Fintype U'] [Fintype V']
    [DecidableEq V'] {d : ℕ}
    {M : Matrix (Bool × (V' × Fin d)) (Bool × (V' × Fin d)) ℂ} (hM : M * Mᴴ = 1)
    (ψ : (U' × Fin d) × Bool × (V' × Fin d) → ℂ) :
    ∑ p, ‖applyBob M ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2 := by
  have hM' : Mᴴ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hM
  have hC : (∑ p, starRingEnd ℂ (applyBob M ψ p) * applyBob M ψ p) =
      ∑ p, starRingEnd ℂ (ψ p) * ψ p := by
    rw [Fintype.sum_prod_type (f := fun p => starRingEnd ℂ (applyBob M ψ p) * applyBob M ψ p),
      Fintype.sum_prod_type (f := fun p => starRingEnd ℂ (ψ p) * ψ p)]
    refine Finset.sum_congr rfl fun a _ => ?_
    let z : Bool × (V' × Fin d) → ℂ := fun cb => ψ (a, cb)
    have hmv (cb : Bool × (V' × Fin d)) : applyBob M ψ (a, cb) = (M *ᵥ z) cb := by
      rw [applyBob, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [hmv]
    calc ∑ cb, starRingEnd ℂ ((M *ᵥ z) cb) * (M *ᵥ z) cb
        = ∑ cb, (∑ x, starRingEnd ℂ (z x) * Mᴴ x cb) * (∑ y, M cb y * z y) := by
          refine Finset.sum_congr rfl fun cb _ => ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
            Complex.star_def, mul_comm]
      _ = ∑ x, ∑ y, starRingEnd ℂ (z x) * (∑ cb, Mᴴ x cb * M cb y) * z y := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun cb _ => by ring
      _ = ∑ x, starRingEnd ℂ (z x) * z x := by
          simp only [← Matrix.mul_apply, hM', Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hre := congrArg Complex.re hC
  have hterm (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.re_sum, hterm] using hre

theorem sum_norm_sq_stateAfter {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V)
    (r : ℕ) (hr : r ≤ t) :
    ∑ p, ‖P.stateAfter u v r hr p‖ ^ 2 = 1 := by
  induction r with
  | zero =>
    simp only [stateAfter, initState, Fintype.sum_prod_type, Fintype.sum_bool]
    have hzero : ∀ (u' : U) (w : Fin P.dim) (v' : V) (w' : Fin P.dim),
        ‖if u' = u ∧ v' = v ∧ w = w' ∧ true = false then P.ent w else 0‖ ^ 2 = 0 := by
      intros; simp
    simp only [hzero, Finset.sum_const_zero, zero_add]
    calc ∑ u' : U, ∑ w : Fin P.dim, ∑ v' : V, ∑ w' : Fin P.dim,
          ‖if u' = u ∧ v' = v ∧ w = w' ∧ True then P.ent w else 0‖ ^ 2
        = ∑ w : Fin P.dim, ‖P.ent w‖ ^ 2 := by
          rw [Finset.sum_eq_single u]
          · refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_eq_single v]
            · rw [Finset.sum_eq_single w]
              · simp
              · intro w' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro v' _ hne
              exact Finset.sum_eq_zero fun w' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := P.ent_norm
  | succ r ih =>
    simp only [stateAfter]
    split_ifs
    · rw [sum_norm_sq_applyAlice (P.aliceU_unitary _), ih (Nat.le_of_succ_le hr)]
    · rw [sum_norm_sq_applyBob (P.bobU_unitary _), ih (Nat.le_of_succ_le hr)]

theorem negProb_le_one {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V) :
    P.negProb u v ≤ 1 := by
  have h1 := P.sum_norm_sq_stateAfter u v t le_rfl
  rw [Fintype.sum_prod_type] at h1
  have hsplit : ∑ a : U × Fin P.dim, ∑ cb : Bool × (V × Fin P.dim), ‖P.finalState u v (a, cb)‖ ^ 2 =
      (∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, false, b)‖ ^ 2) +
      P.negProb u v := by
    rw [negProb, add_comm]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  have hnn :
      0 ≤ ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖P.finalState u v (a, false, b)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ∑ a : U × Fin P.dim,
      ∑ cb : Bool × (V × Fin P.dim), ‖P.finalState u v (a, cb)‖ ^ 2 = 1 at h1
  linarith

/-- A quantum protocol computes `F : U → V → ℝ` (taking values in `{±1}`) with error `ε` when on
every input `(u, v)` it outputs `F u v` with probability at least `1 - ε`. -/
@[expose] def Computes {t : ℕ} (P : QuantumProtocol U V t) (F : U → V → ℝ) (ε : ℝ) : Prop :=
  ∀ u v, (F u v = -1 → 1 - ε ≤ P.negProb u v) ∧ (F u v = 1 → P.negProb u v ≤ ε)

theorem Computes.abs_expected_sub_le {t : ℕ} {P : QuantumProtocol U V t}
    {F : U → V → ℝ} {ε : ℝ} (hF : ∀ u v, F u v = 1 ∨ F u v = -1) (hP : P.Computes F ε)
    (u : U) (v : V) :
    |(1 - 2 * P.negProb u v) - F u v| ≤ 2 * ε := by
  have h0 := P.negProb_nonneg u v
  have h1 := P.negProb_le_one u v
  rcases hF u v with hv | hv
  · have hle := (hP u v).2 hv
    rw [hv, abs_le]; constructor <;> linarith
  · have hge := (hP u v).1 hv
    rw [hv, abs_le]; constructor <;> linarith

/-- Entanglement-assisted quantum communication complexity `Q^*_ε(F)` (`contents/prelim.tex:160`):
the least number of 1-qubit rounds of an entanglement-assisted quantum protocol computing `F` with
error `ε` (using `WithTop ℕ` or `ℕ`; we prove below that every `{±1}`-valued function on finite
sets has a finite-round zero-error protocol, so `sInf` in `ℕ` is attained). -/
noncomputable def entangledQCC (F : U → V → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | ∃ P : QuantumProtocol U V t, P.Computes F ε}

private theorem perm_matrix_unitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0) *
      (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0)ᴴ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp [eq_comm]
  · intro z _ hz
    have : x ≠ σ z := fun h => hz (by rw [h, σ.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trivial exact protocol for any function on finite `U, V` (Alice sends her input bit-by-bit in
`2 * ⌈log₂ |U|⌉` rounds, then Bob writes `decide (F u v = -1)` into the channel in 1 round):
this ensures `{t | ∃ P, P.Computes F ε}` is always nonempty for `ε ≥ 0`. -/
theorem exists_quantumProtocol_exact (F : U → V → ℝ) :
    ∃ (t : ℕ) (P : QuantumProtocol U V t), P.Computes F 0 := by
  classical
  -- Encode `U` into `k = Nat.clog 2 (Fintype.card U)` bits, send them in `2 * k` rounds,
  -- then Bob sets channel bit `c := decide (F u v = -1)` in round `2 * k + 1` (odd index!).
  let k : ℕ := Nat.clog 2 (Fintype.card U)
  have hcard : Fintype.card U ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  let enc : U ↪ BitString k :=
    (Fintype.equivFin U).toEmbedding.trans
      ⟨fun i j => i.1.testBit j.1, by
        intro a b hab
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro m
        by_cases hm : m < k
        · exact congrFun hab ⟨m, hm⟩
        · have ha : a.1 < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le a.2 hcard)
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
          have hb : b.1 < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le b.2 hcard)
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
          rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]⟩
  -- Workspace type `W = BitString k`, encoded as `Fin (2^k)` via `eW`.
  let W := BitString k
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let w₀ : Fin (Fintype.card W) := eW (fun _ => false)
  -- Alice's unitary at round `r`: if `r = 2 * j` (`j < k`), XOR `enc u j` into channel bit `c`.
  let alicePerm (r : Fin (2 * k + 2)) : Equiv.Perm ((U × Fin (Fintype.card W)) × Bool) :=
    if h : r.1 / 2 < k then
      { toFun := fun ((u, w), c) => ((u, w), c ^^ enc u ⟨r.1 / 2, h⟩)
        invFun := fun ((u, w), c) => ((u, w), c ^^ enc u ⟨r.1 / 2, h⟩)
        left_inv := fun ((u, w), c) => by simp
        right_inv := fun ((u, w), c) => by simp }
    else Equiv.refl _
  -- Bob's unitary at round `r`:
  -- * if `r = 2 * j + 1` (`j < k`), swap channel bit `c` into coordinate `j` of Bob's `W` register;
  -- * if `r = 2 * k + 1`, when `∃ u, enc u = eW.symm w`, XOR `decide (F u v = -1)` into `c`.
  let bobPerm (r : Fin (2 * k + 2)) : Equiv.Perm (Bool × (V × Fin (Fintype.card W))) :=
    if h : r.1 / 2 < k then
      let j : Fin k := ⟨r.1 / 2, h⟩
      { toFun := fun (c, (v, w)) =>
          let bits := eW.symm w
          (bits j, (v, eW (Function.update bits j c)))
        invFun := fun (c, (v, w)) =>
          let bits := eW.symm w
          (bits j, (v, eW (Function.update bits j c)))
        left_inv := fun (c, (v, w)) => by
          ext
          · simp
          · rfl
          · simp [Function.update_idem, Function.update_eq_self]
        right_inv := fun (c, (v, w)) => by
          ext
          · simp
          · rfl
          · simp [Function.update_idem, Function.update_eq_self] }
    else
      { toFun := fun (c, (v, w)) =>
          let out : Bool :=
            if h : ∃ u : U, enc u = eW.symm w then decide (F h.choose v = -1) else false
          (c ^^ out, (v, w))
        invFun := fun (c, (v, w)) =>
          let out : Bool :=
            if h : ∃ u : U, enc u = eW.symm w then decide (F h.choose v = -1) else false
          (c ^^ out, (v, w))
        left_inv := fun (c, (v, w)) => by simp
        right_inv := fun (c, (v, w)) => by simp }
  let P : QuantumProtocol U V (2 * k + 2) :=
    { dim := Fintype.card W
      ent := fun w => if w = w₀ then 1 else 0
      ent_norm := by rw [Finset.sum_eq_single w₀] <;> simp
      aliceU := fun r => Matrix.of fun x y => if x = alicePerm r y then 1 else 0
      aliceU_unitary := fun r => perm_matrix_unitary (alicePerm r)
      bobU := fun r => Matrix.of fun x y => if x = bobPerm r y then 1 else 0
      bobU_unitary := fun r => perm_matrix_unitary (bobPerm r) }
  -- Track the basis state after `2 * j` rounds (`j ≤ k`): channel is `false`, Bob's `W` holds
  -- the first `j` bits of `enc u`.
  let prefixBits (u : U) (j : ℕ) : W := fun idx => if idx.1 < j then enc u idx else false
  have happlyA (r : Fin (2 * k + 2)) (a₀ : U × Fin P.dim) (c₀ : Bool) (b₀ : V × Fin P.dim) :
      applyAlice (P.aliceU r) (fun p => if p = (a₀, c₀, b₀) then 1 else 0) =
        fun p => if p = ((alicePerm r (a₀, c₀)).1, (alicePerm r (a₀, c₀)).2, b₀) then 1 else 0 := by
    funext ⟨a, c, b⟩
    simp only [applyAlice, P, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single c₀]
      · by_cases hb : b = b₀
        · subst hb
          simp only [Prod.mk.injEq, and_true, ↓reduceIte]
          by_cases h : (a, c) = alicePerm r (a₀, c₀)
          · obtain ⟨ha, hc⟩ := Prod.mk.inj h
            simp [ha, hc]
          · have h' : ¬(a = (alicePerm r (a₀, c₀)).1 ∧ c = (alicePerm r (a₀, c₀)).2) :=
              fun ⟨ha, hc⟩ => h (Prod.ext ha hc)
            simp [h, h']
        · simp [hb]
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  have happlyB (r : Fin (2 * k + 2)) (a₀ : U × Fin P.dim) (c₀ : Bool) (b₀ : V × Fin P.dim) :
      applyBob (P.bobU r) (fun p => if p = (a₀, c₀, b₀) then 1 else 0) =
        fun p => if p = (a₀, (bobPerm r (c₀, b₀)).1, (bobPerm r (c₀, b₀)).2) then 1 else 0 := by
    funext ⟨a, c, b⟩
    simp only [applyBob, P, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single b₀]
      · by_cases ha : a = a₀
        · subst ha
          simp only [Prod.mk.injEq, true_and, ↓reduceIte]
          by_cases h : (c, b) = bobPerm r (c₀, b₀)
          · obtain ⟨hc, hb⟩ := Prod.mk.inj h
            simp [hc, hb]
          · have h' : ¬(c = (bobPerm r (c₀, b₀)).1 ∧ b = (bobPerm r (c₀, b₀)).2) :=
              fun ⟨hc, hb⟩ => h (Prod.ext hc hb)
            simp [h, h']
        · simp [ha]
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hloop (u : U) (v : V) : ∀ (j : ℕ) (hj : j ≤ k),
      P.stateAfter u v (2 * j) (by omega) =
        fun p => if p = ((u, w₀), false, (v, eW (prefixBits u j))) then 1 else 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      funext ⟨a, c, b⟩
      have hp0 : prefixBits u 0 = fun _ => false := funext fun _ => by simp [prefixBits]
      simp only [stateAfter, initState, P, hp0, w₀]
      by_cases h : (a, c, b) = ((u, eW fun _ => false), false, (v, eW fun _ => false))
      · rcases Prod.mk.inj h with ⟨rfl, rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso; apply h
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only at h1 h2
          rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
          subst h2; rfl
        · rfl
        · rfl
    | succ j ih =>
      intro hj
      have hjlt : j < k := by omega
      have hstep1 : P.stateAfter u v (2 * j + 1) (by omega) =
          fun p => if p = ((u, w₀), enc u ⟨j, hjlt⟩, (v, eW (prefixBits u j))) then 1 else 0 := by
        rw [stateAfter]
        simp only [show 2 * j % 2 = 0 by omega, ↓reduceIte, ih (by omega)]
        rw [happlyA]
        have hdiv : (2 * j) / 2 = j := by omega
        funext p
        simp only [alicePerm, hdiv, hjlt, ↓reduceDIte, Equiv.coe_fn_mk, Bool.false_xor]
      have hstep2 : P.stateAfter u v (2 * j + 2) (by omega) =
          fun p => if p = ((u, w₀), false, (v, eW (prefixBits u (j + 1)))) then 1 else 0 := by
        rw [stateAfter]
        simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte, hstep1]
        rw [happlyB]
        have hdiv : (2 * j + 1) / 2 = j := by omega
        have hbit : prefixBits u j ⟨j, hjlt⟩ = false := by simp [prefixBits]
        have hupd : Function.update (prefixBits u j) ⟨j, hjlt⟩ (enc u ⟨j, hjlt⟩) =
            prefixBits u (j + 1) := by
          funext idx
          by_cases hidx : idx = ⟨j, hjlt⟩
          · subst hidx; simp [prefixBits]
          · have hne : idx.1 ≠ j := fun h => hidx (Fin.ext h)
            simp only [Function.update_of_ne hidx, prefixBits]
            have hiff : idx.1 < j ↔ idx.1 < j + 1 := by omega
            simp [hiff]
        funext p
        simp only [bobPerm, hdiv, hjlt, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
          hbit, hupd]
      exact hstep2
  -- Evaluate the final state after round `2 * k` (Alice no-op) and `2 * k + 1` (Bob computes `F`).
  refine ⟨2 * k + 2, P, fun u v => ?_⟩
  have h2k := hloop u v k le_rfl
  have hfull : prefixBits u k = enc u := funext fun idx => by simp [prefixBits, idx.2]
  rw [hfull] at h2k
  have h2k1 : P.stateAfter u v (2 * k + 1) (by omega) =
      fun p => if p = ((u, w₀), false, (v, eW (enc u))) then 1 else 0 := by
    rw [stateAfter]
    simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte, h2k]
    rw [happlyA]
    funext p
    simp only [alicePerm, show ¬ (2 * k) / 2 < k by omega, ↓reduceDIte, Equiv.refl_apply]
  have hfin : P.finalState u v =
      fun p => if p = ((u, w₀), decide (F u v = -1), (v, eW (enc u))) then 1 else 0 := by
    unfold finalState
    rw [stateAfter]
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, h2k1]
    rw [happlyB]
    have hndiv : ¬ (2 * k + 1) / 2 < k := by omega
    have hex : ∃ u' : U, enc u' = enc u := ⟨u, rfl⟩
    have hch : hex.choose = u := enc.injective hex.choose_spec
    funext p
    simp only [bobPerm, hndiv, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hex, hch,
      Bool.false_xor]
  have hprob : P.negProb u v = if F u v = -1 then 1 else 0 := by
    unfold negProb
    rw [hfin]
    by_cases hneg : F u v = -1
    · simp only [hneg, decide_true, ↓reduceIte]
      rw [Finset.sum_eq_single (u, w₀)]
      · rw [Finset.sum_eq_single (v, eW (enc u))]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hneg]
  rw [hprob]
  constructor
  · intro h; simp [h]
  · intro h
    have hne : F u v ≠ -1 := by linarith
    simp [hne]

theorem entangledQCC_le {t : ℕ} {P : QuantumProtocol U V t} {F : U → V → ℝ} {ε : ℝ}
    (hP : P.Computes F ε) : entangledQCC F ε ≤ t :=
  Nat.sInf_le ⟨P, hP⟩

theorem exists_quantumProtocol_eq_entangledQCC {F : U → V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P : QuantumProtocol U V (entangledQCC F ε), P.Computes F ε := by
  have hne : {t : ℕ | ∃ P : QuantumProtocol U V t, P.Computes F ε}.Nonempty := by
    obtain ⟨t, P, hP⟩ := exists_quantumProtocol_exact F
    exact ⟨t, P, fun u v => ⟨fun h => by linarith [(hP u v).1 h],
      fun h => by linarith [(hP u v).2 h]⟩⟩
  exact Nat.sInf_mem hne

/-- Restrict a `t`-round quantum protocol on `U × V` to embedded sub-rectangles `U' ↪ U`,
`V' ↪ V` without increasing communication cost or changing any output probability. -/
theorem exists_restrict_quantumProtocol {U' V' : Type*} [Fintype U'] [Fintype V']
    [DecidableEq U'] [DecidableEq V'] (ιU : U' ↪ U) (ιV : V' ↪ V) {t : ℕ}
    (P : QuantumProtocol U V t) :
    ∃ P' : QuantumProtocol U' V' t, ∀ u' v', P'.negProb u' v' = P.negProb (ιU u') (ιV v') := by
  classical
  -- Handle empty `U'` or `V'` trivially.
  by_cases hU' : IsEmpty U'
  · refine ⟨⟨1, fun _ => 1, by simp, fun _ => 1, fun _ => by simp, fun _ => 1, fun _ => by simp⟩,
      fun u' => hU'.elim u'⟩
  by_cases hV' : IsEmpty V'
  · refine ⟨⟨1, fun _ => 1, by simp, fun _ => 1, fun _ => by simp, fun _ => 1, fun _ => by simp⟩,
      fun _ v' => hV'.elim v'⟩
  have : Nonempty U' := not_isEmpty_iff.mp hU'
  have : Nonempty V' := not_isEmpty_iff.mp hV'
  let u₀ : U := ιU (Classical.arbitrary U')
  let v₀ : V := ιV (Classical.arbitrary V')
  -- Workspace `W' = U × V × Fin P.dim`, indexed by `Fin (Fintype.card W')`.
  let W' := U × V × Fin P.dim
  let eW : W' ≃ Fin (Fintype.card W') := Fintype.equivFin W'
  -- Local swap permutations `swapA` on `U' × W'` and `swapB` on `V' × W'`.
  let swapA : Equiv.Perm (U' × Fin (Fintype.card W')) :=
    { toFun := fun p =>
        (p.1, eW (Equiv.swap u₀ (ιU p.1) (eW.symm p.2).1, (eW.symm p.2).2.1, (eW.symm p.2).2.2))
      invFun := fun p =>
        (p.1, eW (Equiv.swap u₀ (ιU p.1) (eW.symm p.2).1, (eW.symm p.2).2.1, (eW.symm p.2).2.2))
      left_inv := fun (u', w') => by
        simp only [Equiv.symm_apply_apply, Equiv.swap_apply_self, Prod.mk.eta,
          Equiv.apply_symm_apply]
      right_inv := fun (u', w') => by
        simp only [Equiv.symm_apply_apply, Equiv.swap_apply_self, Prod.mk.eta,
          Equiv.apply_symm_apply] }
  let swapB : Equiv.Perm (V' × Fin (Fintype.card W')) :=
    { toFun := fun p =>
        (p.1, eW ((eW.symm p.2).1, Equiv.swap v₀ (ιV p.1) (eW.symm p.2).2.1, (eW.symm p.2).2.2))
      invFun := fun p =>
        (p.1, eW ((eW.symm p.2).1, Equiv.swap v₀ (ιV p.1) (eW.symm p.2).2.1, (eW.symm p.2).2.2))
      left_inv := fun (v', w') => by
        simp only [Equiv.symm_apply_apply, Equiv.swap_apply_self, Prod.mk.eta,
          Equiv.apply_symm_apply]
      right_inv := fun (v', w') => by
        simp only [Equiv.symm_apply_apply, Equiv.swap_apply_self, Prod.mk.eta,
          Equiv.apply_symm_apply] }
  -- Lift `P.aliceU r` to `(U' × Fin |W'|) × Bool` acting on `(U, Fin P.dim, Bool)`.
  let liftA (r : Fin t) :
      Matrix ((U' × Fin (Fintype.card W')) × Bool) ((U' × Fin (Fintype.card W')) × Bool) ℂ :=
    Matrix.of fun ((u₁', w₁'), c₁) ((u₂', w₂'), c₂) =>
      if u₁' = u₂' ∧ (eW.symm w₁').2.1 = (eW.symm w₂').2.1 then
        P.aliceU r (((eW.symm w₁').1, (eW.symm w₁').2.2), c₁)
          (((eW.symm w₂').1, (eW.symm w₂').2.2), c₂)
      else 0
  let liftB (r : Fin t) :
      Matrix (Bool × (V' × Fin (Fintype.card W'))) (Bool × (V' × Fin (Fintype.card W'))) ℂ :=
    Matrix.of fun (c₁, (v₁', w₁')) (c₂, (v₂', w₂')) =>
      if v₁' = v₂' ∧ (eW.symm w₁').1 = (eW.symm w₂').1 then
        P.bobU r (c₁, ((eW.symm w₁').2.1, (eW.symm w₁').2.2))
          (c₂, ((eW.symm w₂').2.1, (eW.symm w₂').2.2))
      else 0
  let swapAMat :
      Matrix ((U' × Fin (Fintype.card W')) × Bool) ((U' × Fin (Fintype.card W')) × Bool) ℂ :=
    Matrix.of fun (a₁, c₁) (a₂, c₂) => if a₁ = swapA a₂ ∧ c₁ = c₂ then 1 else 0
  let swapBMat :
      Matrix (Bool × (V' × Fin (Fintype.card W'))) (Bool × (V' × Fin (Fintype.card W'))) ℂ :=
    Matrix.of fun (c₁, b₁) (c₂, b₂) => if c₁ = c₂ ∧ b₁ = swapB b₂ then 1 else 0
  have hliftA_unit (r : Fin t) : liftA r * (liftA r)ᴴ = 1 := by
    ext ⟨⟨u₁', w₁'⟩, c₁⟩ ⟨⟨u₂', w₂'⟩, c₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, liftA,
      Matrix.of_apply, Matrix.one_apply]
    rcases he1 : eW.symm w₁' with ⟨u₁, v₁, w₁⟩
    rcases he2 : eW.symm w₂' with ⟨u₂, v₂, w₂⟩
    by_cases hsame : u₁' = u₂' ∧ v₁ = v₂
    · rcases hsame with ⟨rfl, rfl⟩
      have hsum : (∑ x : (U' × Fin (Fintype.card W')) × Bool,
          (if u₁' = x.1.1 ∧ v₁ = (eW.symm x.1.2).2.1 then
              P.aliceU r ((u₁, w₁), c₁) (((eW.symm x.1.2).1, (eW.symm x.1.2).2.2), x.2) else 0) *
          starRingEnd ℂ (if u₁' = x.1.1 ∧ v₁ = (eW.symm x.1.2).2.1 then
              P.aliceU r ((u₂, w₂), c₂) (((eW.symm x.1.2).1, (eW.symm x.1.2).2.2), x.2) else 0)) =
          (P.aliceU r * (P.aliceU r)ᴴ) ((u₁, w₁), c₁) ((u₂, w₂), c₂) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u₁']
        · rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl)]
          simp only [Equiv.symm_apply_apply, true_and]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hswap (u : U) :
              (∑ v : V, ∑ w : Fin P.dim, ∑ c : Bool,
                (if v₁ = v then P.aliceU r ((u₁, w₁), c₁) ((u, w), c) else 0) *
                  starRingEnd ℂ (if v₁ = v then P.aliceU r ((u₂, w₂), c₂) ((u, w), c) else 0)) =
              ∑ w : Fin P.dim, ∑ c : Bool,
                P.aliceU r ((u₁, w₁), c₁) ((u, w), c) *
                  starRingEnd ℂ (P.aliceU r ((u₂, w₂), c₂) ((u, w), c)) := by
            rw [Finset.sum_eq_single v₁]
            · simp
            · intro v _ hv; simp [Ne.symm hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hswap]
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hu']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, P.aliceU_unitary r, Matrix.one_apply]
      have heq_iff : (((u₁, w₁), c₁) = ((u₂, w₂), c₂)) ↔ (((u₁', w₁'), c₁) = ((u₁', w₂'), c₂)) := by
        simp only [Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨eW.symm.injective (by rw [he1, he2]), rfl⟩
        · rintro ⟨rfl, rfl⟩
          rw [he1] at he2
          obtain ⟨rfl, hvw⟩ := Prod.mk.inj he2
          obtain ⟨-, rfl⟩ := Prod.mk.inj hvw
          exact ⟨⟨rfl, rfl⟩, rfl⟩
      simp [heq_iff]
    · have hne : ((u₁', w₁'), c₁) ≠ ((u₂', w₂'), c₂) := by
        intro h
        obtain ⟨⟨rfl, rfl⟩, -⟩ := Prod.mk.inj h
        rw [he1] at he2
        obtain ⟨-, hvw⟩ := Prod.mk.inj he2
        exact hsame ⟨rfl, (Prod.mk.inj hvw).1⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : u₁' = x.1.1 ∧ v₁ = (eW.symm x.1.2).2.1
      · have h2 : ¬(u₂' = x.1.1 ∧ v₂ = (eW.symm x.1.2).2.1) := fun h2 =>
          hsame ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hliftB_unit (r : Fin t) : liftB r * (liftB r)ᴴ = 1 := by
    ext ⟨c₁, ⟨v₁', w₁'⟩⟩ ⟨c₂, ⟨v₂', w₂'⟩⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, liftB,
      Matrix.of_apply, Matrix.one_apply]
    rcases he1 : eW.symm w₁' with ⟨u₁, v₁, w₁⟩
    rcases he2 : eW.symm w₂' with ⟨u₂, v₂, w₂⟩
    by_cases hsame : v₁' = v₂' ∧ u₁ = u₂
    · rcases hsame with ⟨rfl, rfl⟩
      have hsum : (∑ x : Bool × (V' × Fin (Fintype.card W')),
          (if v₁' = x.2.1 ∧ u₁ = (eW.symm x.2.2).1 then
              P.bobU r (c₁, (v₁, w₁)) (x.1, ((eW.symm x.2.2).2.1, (eW.symm x.2.2).2.2)) else 0) *
          starRingEnd ℂ (if v₁' = x.2.1 ∧ u₁ = (eW.symm x.2.2).1 then
              P.bobU r (c₂, (v₂, w₂)) (x.1, ((eW.symm x.2.2).2.1, (eW.symm x.2.2).2.2)) else 0)) =
          (P.bobU r * (P.bobU r)ᴴ) (c₁, (v₁, w₁)) (c₂, (v₂, w₂)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hinner (c : Bool) :
            (∑ v' : V', ∑ w' : Fin (Fintype.card W'),
              (if v₁' = v' ∧ u₁ = (eW.symm w').1 then
                P.bobU r (c₁, (v₁, w₁)) (c, ((eW.symm w').2.1, (eW.symm w').2.2)) else 0) *
              starRingEnd ℂ (if v₁' = v' ∧ u₁ = (eW.symm w').1 then
                P.bobU r (c₂, (v₂, w₂)) (c, ((eW.symm w').2.1, (eW.symm w').2.2)) else 0)) =
            ∑ v : V, ∑ w : Fin P.dim,
              P.bobU r (c₁, (v₁, w₁)) (c, (v, w)) *
                starRingEnd ℂ (P.bobU r (c₂, (v₂, w₂)) (c, (v, w))) := by
          rw [Finset.sum_eq_single v₁']
          · rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type]
            rw [Finset.sum_eq_single u₁]
            · simp [Fintype.sum_prod_type]
            · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v' _ hv'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hv']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [hsum, P.bobU_unitary r, Matrix.one_apply]
      have heq_iff : ((c₁, (v₁, w₁)) = (c₂, (v₂, w₂))) ↔ ((c₁, (v₁', w₁')) = (c₂, (v₁', w₂'))) := by
        simp only [Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, eW.symm.injective (by rw [he1, he2])⟩
        · rintro ⟨rfl, rfl⟩
          rw [he1] at he2
          obtain ⟨-, hvw⟩ := Prod.mk.inj he2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvw
          exact ⟨rfl, rfl, rfl⟩
      simp [heq_iff]
    · have hne : (c₁, (v₁', w₁')) ≠ (c₂, (v₂', w₂')) := by
        intro h
        obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj h
        rw [he1] at he2
        exact hsame ⟨rfl, (Prod.mk.inj he2).1⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : v₁' = x.2.1 ∧ u₁ = (eW.symm x.2.2).1
      · have h2 : ¬(v₂' = x.2.1 ∧ u₂ = (eW.symm x.2.2).1) := fun h2 =>
          hsame ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hswapA_unit : swapAMat * swapAMatᴴ = 1 := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapAMat, Matrix.of_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (swapA.symm a₁, c₁)]
    · simp [eq_comm]
    · intro x _ hx
      have : ¬(a₁ = swapA x.1 ∧ c₁ = x.2) := fun ⟨ha, hc⟩ =>
        hx (Prod.ext (by rw [ha, swapA.symm_apply_apply]) hc.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hswapB_unit : swapBMat * swapBMatᴴ = 1 := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapBMat, Matrix.of_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (c₁, swapB.symm b₁)]
    · simp [eq_comm]
    · intro x _ hx
      have : ¬(c₁ = x.1 ∧ b₁ = swapB x.2) := fun ⟨hc, hb⟩ =>
        hx (Prod.ext hc.symm (by rw [hb, swapB.symm_apply_apply]))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  let P' : QuantumProtocol U' V' t :=
    { dim := Fintype.card W'
      ent := fun w' =>
        if (eW.symm w').1 = u₀ ∧ (eW.symm w').2.1 = v₀ then P.ent (eW.symm w').2.2 else 0
      ent_norm := by
        rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl)]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single v₀]
          · simpa using P.ent_norm
          · intro v _ hv; exact Finset.sum_eq_zero fun _ _ => by simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      aliceU := fun r => if r.1 = 0 then liftA r * swapAMat else liftA r
      aliceU_unitary := fun r => by
        split_ifs
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc swapAMat, hswapA_unit, Matrix.one_mul, hliftA_unit r]
        · exact hliftA_unit r
      bobU := fun r => if r.1 = 1 then liftB r * swapBMat else liftB r
      bobU_unitary := fun r => by
        split_ifs
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc swapBMat, hswapB_unit, Matrix.one_mul, hliftB_unit r]
        · exact hliftB_unit r }
  -- Helper embedding of a state of `P` into `P'` with auxiliary coordinates fixed.
  let embed (u' : U') (v' : V') (vTag : V) (ψ : (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ) :
      (U' × Fin P'.dim) × Bool × (V' × Fin P'.dim) → ℂ :=
    fun ((x', wA'), c, (y', wB')) =>
      if x' = u' ∧ (eW.symm wA').2.1 = v₀ ∧ y' = v' ∧ (eW.symm wB').1 = u₀ then
        ψ (((eW.symm wA').1, (eW.symm wA').2.2), c,
          (if vTag = v₀ then Equiv.swap v₀ (ιV v') (eW.symm wB').2.1 else (eW.symm wB').2.1,
            (eW.symm wB').2.2))
      else 0
  have happlySwapA (ψ : (U' × Fin P'.dim) × Bool × (V' × Fin P'.dim) → ℂ) (a c b) :
      applyAlice swapAMat ψ (a, c, b) = ψ (swapA.symm a, c, b) := by
    simp only [applyAlice, swapAMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (swapA.symm a)]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => by
        have : a ≠ swapA a' := fun h => ha' (by rw [h, swapA.symm_apply_apply])
        simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have happlySwapB (ψ : (U' × Fin P'.dim) × Bool × (V' × Fin P'.dim) → ℂ) (a c b) :
      applyBob swapBMat ψ (a, c, b) = ψ (a, c, swapB.symm b) := by
    simp only [applyBob, swapBMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (swapB.symm b)]
      · simp
      · intro b' _ hb'
        have : b ≠ swapB b' := fun h => hb' (by rw [h, swapB.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  have happlyAlice_mul (M N : Matrix ((U' × Fin P'.dim) × Bool) ((U' × Fin P'.dim) × Bool) ℂ)
      (ψ : (U' × Fin P'.dim) × Bool × (V' × Fin P'.dim) → ℂ) :
      applyAlice (M * N) ψ = applyAlice M (applyAlice N ψ) := by
    funext ⟨a, c, b⟩
    simp only [applyAlice, Matrix.mul_apply]
    have hlhs : (∑ a' : U' × Fin P'.dim, ∑ c' : Bool,
          (∑ x : (U' × Fin P'.dim) × Bool, M (a, c) x * N x (a', c')) * ψ (a', c', b)) =
        ∑ a' : U' × Fin P'.dim, ∑ c' : Bool, ∑ a₂ : U' × Fin P'.dim, ∑ c₂ : Bool,
          M (a, c) (a₂, c₂) * N (a₂, c₂) (a', c') * ψ (a', c', b) := by
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_mul _ _ _
    rw [hlhs]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, c']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => enter [2, a']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring
  have happlyBob_mul (M N : Matrix (Bool × (V' × Fin P'.dim)) (Bool × (V' × Fin P'.dim)) ℂ)
      (ψ : (U' × Fin P'.dim) × Bool × (V' × Fin P'.dim) → ℂ) :
      applyBob (M * N) ψ = applyBob M (applyBob N ψ) := by
    funext ⟨a, c, b⟩
    simp only [applyBob, Matrix.mul_apply]
    have hlhs : (∑ c' : Bool, ∑ b' : V' × Fin P'.dim,
          (∑ x : Bool × (V' × Fin P'.dim), M (c, b) x * N x (c', b')) * ψ (a, c', b')) =
        ∑ c' : Bool, ∑ b' : V' × Fin P'.dim, ∑ c₂ : Bool, ∑ b₂ : V' × Fin P'.dim,
          M (c, b) (c₂, b₂) * N (c₂, b₂) (c', b') * ψ (a, c', b') := by
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c₂ _ => Finset.sum_mul _ _ _
    rw [hlhs]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, b']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => enter [2, c']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ => by ring
  have hliftA_embed (u' : U') (v' : V') (vTag : V) (r : Fin t)
      (ψ : (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ) :
      applyAlice (liftA r) (embed u' v' vTag ψ) = embed u' v' vTag (applyAlice (P.aliceU r) ψ) := by
    funext ⟨⟨x', wA'⟩, c, ⟨y', wB'⟩⟩
    rcases heA : eW.symm wA' with ⟨uA, vA, wA⟩
    rcases heB : eW.symm wB' with ⟨uB, vB, wB⟩
    simp only [applyAlice, liftA, Matrix.of_apply, embed, heA, heB]
    by_cases hcond : x' = u' ∧ vA = v₀ ∧ y' = v' ∧ uB = u₀
    · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
      simp only [true_and, ↓reduceIte, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x']
      · rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, true_and]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro v _ hv; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hz']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun c' _ => ?_
      by_cases h1 : x' = a'.1 ∧ vA = (eW.symm a'.2).2.1
      · have h2 : ¬(a'.1 = u' ∧ (eW.symm a'.2).2.1 = v₀ ∧ y' = v' ∧ uB = u₀) := fun h2 =>
          hcond ⟨h1.1.trans h2.1, h1.2.trans h2.2.1, h2.2.2.1, h2.2.2.2⟩
        simp [h1, h2]
      · simp [h1]
  have hliftB_embed (u' : U') (v' : V') (r : Fin t)
      (ψ : (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ) :
      applyBob (liftB r) (embed u' v' (ιV v') ψ) =
        embed u' v' (ιV v') (applyBob (P.bobU r) ψ) := by
    have htriv (vB : V) : (if ιV v' = v₀ then Equiv.swap v₀ (ιV v') vB else vB) = vB := by
      split_ifs with h
      · rw [h, Equiv.swap_self]; rfl
      · rfl
    funext ⟨⟨x', wA'⟩, c, ⟨y', wB'⟩⟩
    rcases heA : eW.symm wA' with ⟨uA, vA, wA⟩
    rcases heB : eW.symm wB' with ⟨uB, vB, wB⟩
    simp only [applyBob, liftB, Matrix.of_apply, embed, heA, heB, htriv]
    by_cases hcond : x' = u' ∧ vA = v₀ ∧ y' = v' ∧ uB = u₀
    · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
      simp only [true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y']
      · rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u₀]
        · simp [Fintype.sum_prod_type]
        · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z' _ hz'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun b' _ => ?_
      by_cases h1 : y' = b'.1 ∧ uB = (eW.symm b'.2).1
      · have h2 : ¬(x' = u' ∧ vA = v₀ ∧ b'.1 = v' ∧ (eW.symm b'.2).1 = u₀) := fun h2 =>
          hcond ⟨h2.1, h2.2.1, h1.1.trans h2.2.2.1, h1.2.trans h2.2.2.2⟩
        simp [h1, h2]
      · simp [h1]
  -- Track `P'.stateAfter u' v' r hr` for `r = 0`, `r = 1`, and `r ≥ 2`.
  have hstate (u' : U') (v' : V') : ∀ (r : ℕ) (hr : r ≤ t),
      (r = 0 → P'.stateAfter u' v' r hr =
        fun p => embed u' v' v₀ (P.stateAfter (ιU u') (ιV v') r hr) (swapA p.1, p.2.1, p.2.2)) ∧
      (r = 1 → P'.stateAfter u' v' r hr =
        embed u' v' v₀ (P.stateAfter (ιU u') (ιV v') r hr)) ∧
      (2 ≤ r → P'.stateAfter u' v' r hr =
        embed u' v' (ιV v') (P.stateAfter (ιU u') (ιV v') r hr)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
      funext ⟨⟨x', wA'⟩, c, ⟨y', wB'⟩⟩
      rcases heA : eW.symm wA' with ⟨uA, vA, wA⟩
      rcases heB : eW.symm wB' with ⟨uB, vB, wB⟩
      simp only [stateAfter, initState, P', embed, swapA, Equiv.coe_fn_mk, heA, heB,
        Equiv.symm_apply_apply, ↓reduceIte]
      by_cases hcond : x' = u' ∧ vA = v₀ ∧ y' = v' ∧ uB = u₀
      · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
        have hswapU : Equiv.swap u₀ (ιU x') uA = ιU x' ↔ uA = u₀ := by
          constructor
          · intro h
            have := congrArg (Equiv.swap u₀ (ιU x')) h
            simpa using this
          · rintro rfl; exact Equiv.swap_apply_left _ _
        have hswapV : Equiv.swap v₀ (ιV y') vB = ιV y' ↔ vB = v₀ := by
          constructor
          · intro h
            have := congrArg (Equiv.swap v₀ (ιV y')) h
            simpa using this
          · rintro rfl; exact Equiv.swap_apply_left _ _
        have hw_eq : wA' = wB' ↔ uA = u₀ ∧ vB = v₀ ∧ wA = wB := by
          constructor
          · rintro rfl
            rw [heA] at heB
            obtain ⟨rfl, hvw⟩ := Prod.mk.inj heB
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvw
            exact ⟨rfl, rfl, rfl⟩
          · rintro ⟨rfl, rfl, rfl⟩
            exact eW.symm.injective (by rw [heA, heB])
        simp only [true_and, hswapU, hswapV, hw_eq]
        by_cases h1 : uA = u₀ ∧ vB = v₀ ∧ wA = wB ∧ c = false
        · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; simp
        · split_ifs with ha hb <;> first | rfl | (exfalso; apply h1; tauto)
      · simp only [hcond, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso; apply hcond
          rcases h1 with ⟨rfl, rfl, hw, rfl⟩
          rw [hw, heB] at heA
          obtain ⟨rfl, hvw⟩ := Prod.mk.inj heA
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvw
          exact ⟨rfl, h2.2, rfl, h2.1⟩
        · rfl
        · rfl
    | succ r ih =>
      intro hr
      obtain ⟨ih0, ih1, ih2⟩ := ih (Nat.le_of_succ_le hr)
      refine ⟨fun h => by omega, fun h1 => ?_, fun h2 => ?_⟩
      · obtain rfl : r = 0 := by omega
        have h0 := ih0 rfl
        have hswap_step : applyAlice swapAMat (P'.stateAfter u' v' 0 (Nat.le_of_succ_le hr)) =
            embed u' v' v₀ (P.stateAfter (ιU u') (ιV v') 0 (Nat.le_of_succ_le hr)) := by
          funext ⟨a, c, b⟩
          rw [happlySwapA, h0]
          simp
        conv_lhs => rw [stateAfter]
        conv_rhs => rw [stateAfter]
        simp only [Nat.zero_mod, ↓reduceIte]
        change applyAlice (liftA ⟨0, hr⟩ * swapAMat) _ = _
        rw [happlyAlice_mul, hswap_step]
        exact hliftA_embed u' v' v₀ ⟨0, hr⟩ _
      · rcases Nat.eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | hgt
        · -- `r = 1`, so `r + 1 = 2`: Bob applies `liftB 1 * swapBMat`!
          have h1' := ih1 rfl
          have hswap_step : applyBob swapBMat (P'.stateAfter u' v' 1 (Nat.le_of_succ_le hr)) =
              embed u' v' (ιV v') (P.stateAfter (ιU u') (ιV v') 1 (Nat.le_of_succ_le hr)) := by
            funext ⟨⟨x', wA'⟩, c, ⟨y', wB'⟩⟩
            rw [happlySwapB, h1']
            rcases heA : eW.symm wA' with ⟨uA, vA, wA⟩
            rcases heB : eW.symm wB' with ⟨uB, vB, wB⟩
            have hsymm : swapB.symm (y', wB') = (y', eW (uB, Equiv.swap v₀ (ιV y') vB, wB)) := by
              simp [swapB, heB]
            rw [hsymm]
            simp only [embed, heA, heB, Equiv.symm_apply_apply, ↓reduceIte]
            by_cases hcond : x' = u' ∧ vA = v₀ ∧ y' = v' ∧ uB = u₀
            · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
              simp only [true_and, ↓reduceIte, Equiv.swap_apply_self]
              by_cases hvv : ιV y' = v₀
              · simp [hvv]
              · simp [hvv]
            · simp [hcond]
          conv_lhs => rw [stateAfter]
          conv_rhs => rw [stateAfter]
          simp only [show (1 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte]
          change applyBob (liftB ⟨1, hr⟩ * swapBMat) _ = _
          rw [happlyBob_mul, hswap_step]
          exact hliftB_embed u' v' ⟨1, hr⟩ _
        · -- `r ≥ 2`: no swaps!
          have hr2 : 2 ≤ r := by omega
          have hprev := ih2 hr2
          simp only [stateAfter, P', show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceIte, hprev]
          split_ifs
          · exact hliftA_embed u' v' (ιV v') ⟨r, hr⟩ _
          · exact hliftB_embed u' v' ⟨r, hr⟩ _
  -- Compute `negProb` for all `t` (`t = 0`, `t = 1`, `t ≥ 2`)!
  refine ⟨P', fun u' v' => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hstate u' v' t le_rfl
  have hnorm_embed (vTag : V) (ψ : (U × Fin P.dim) × Bool × (V × Fin P.dim) → ℂ) :
      (∑ a' : U' × Fin P'.dim, ∑ b' : V' × Fin P'.dim, ‖embed u' v' vTag ψ (a', true, b')‖ ^ 2) =
      ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim, ‖ψ (a, true, b)‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u']
    · rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hA : ∀ f : U → V → Fin P.dim → ℝ,
          (∑ u : U, ∑ v : V, ∑ w : Fin P.dim, if v = v₀ then f u v w else 0) =
          ∑ u : U, ∑ w : Fin P.dim, f u v₀ w := fun f =>
        Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hinner (uA : U) (vA : V) (wA : Fin P.dim) :
          (∑ y' : V', ∑ wB' : Fin P'.dim,
            ‖embed u' v' vTag ψ ((u', eW (uA, vA, wA)), true, (y', wB'))‖ ^ 2) =
          if vA = v₀ then
            ∑ vB : V, ∑ wB : Fin P.dim, ‖ψ ((uA, wA), true, (vB, wB))‖ ^ 2
          else 0 := by
        split_ifs with hvA
        · subst hvA
          rw [Finset.sum_eq_single v']
          · rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type,
              Finset.sum_eq_single u₀]
            · simp only [embed, Equiv.symm_apply_apply, true_and, ↓reduceIte, Fintype.sum_prod_type]
              by_cases htag : vTag = v₀
              · simp only [htag, ↓reduceIte]
                exact Fintype.sum_equiv (Equiv.swap v₀ (ιV v')) _ _ fun _ => rfl
              · simp [htag]
            · intro uB _ huB; exact Finset.sum_eq_zero fun _ _ => by simp [embed, huB]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [embed, hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [embed, hvA]
      simp_rw [hinner]
      rw [hA]
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [embed, hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold negProb finalState
  rcases t with _ | _ | t
  · -- `t = 0`: both sides are `0` since `c = false` on initial state.
    rw [h0 rfl]
    have hsum : (∑ a' : U' × Fin P'.dim, ∑ b' : V' × Fin P'.dim,
        ‖embed u' v' v₀ (P.stateAfter (ιU u') (ιV v') 0 le_rfl) (swapA a', true, b')‖ ^ 2) =
      ∑ a' : U' × Fin P'.dim, ∑ b' : V' × Fin P'.dim,
        ‖embed u' v' v₀ (P.stateAfter (ιU u') (ιV v') 0 le_rfl) (a', true, b')‖ ^ 2 :=
      Fintype.sum_equiv swapA _ _ fun _ => rfl
    rw [hsum, hnorm_embed]
  · rw [h1 rfl, hnorm_embed]
  · rw [h2 (by omega), hnorm_embed]

/-- Monotonicity of `Q^*_ε` under restricting inputs to a sub-rectangle `U' × V' ⊆ U × V`. -/
theorem entangledQCC_restrict_le {U' V' : Type*} [Fintype U'] [Fintype V']
    [DecidableEq U'] [DecidableEq V'] (ιU : U' ↪ U) (ιV : V' ↪ V)
    {F : U → V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    entangledQCC (fun u' v' => F (ιU u') (ιV v')) ε ≤ entangledQCC F ε := by
  obtain ⟨P, hP⟩ := exists_quantumProtocol_eq_entangledQCC (F := F) hε
  obtain ⟨P', hP'⟩ := exists_restrict_quantumProtocol ιU ιV P
  refine entangledQCC_le (P := P') fun u' v' => ?_
  rw [hP' u' v']
  exact hP (ιU u') (ιV v')

end QuantumProtocol

/-! ### Hybrid classical-quantum communication protocols (Section 2.3) -/

/-- A hybrid classical-quantum communication protocol `𝒫(c, q)` (`contents/prelim.tex:179-195`):
a `c`-bit deterministic classical phase followed by a `q`-qubit entanglement-assisted quantum
phase (which may depend on the classical transcript `m ∈ {0, 1}^c`). -/
structure HybridProtocol (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (c q : ℕ) where
  /-- Phase 1: `c`-bit alternating deterministic classical protocol. -/
  classical : DetProtocol X Y c
  /-- Phase 2: `q`-qubit entanglement-assisted quantum protocol for each transcript `m`. -/
  quantum : BitString c → QuantumProtocol X Y q

namespace HybridProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Output `-1` probability of the hybrid protocol on input `(x, y)`. -/
@[expose] noncomputable def negProb {c q : ℕ} (H : HybridProtocol X Y c q) (x : X) (y : Y) : ℝ :=
  (H.quantum (H.classical.transcript x y)).negProb x y

/-- A hybrid protocol computes `F : X → Y → ℝ` (taking values in `{±1}`) with error `ε` when it
outputs `F x y` with probability at least `1 - ε` on every input `(x, y)`. -/
@[expose] def Computes {c q : ℕ} (H : HybridProtocol X Y c q) (F : X → Y → ℝ) (ε : ℝ) : Prop :=
  ∀ x y, (F x y = -1 → 1 - ε ≤ H.negProb x y) ∧ (F x y = 1 → H.negProb x y ≤ ε)

/-- **Proposition 2.7 (`prop:qcc_on_rectangle`)**: If a hybrid protocol `𝒫(c, q)` computes `F`
with error `ε`, then for every transcript `m ∈ {0, 1}^c`, the entanglement-assisted quantum
communication complexity of `F` restricted to the transcript rectangle `R_m = 𝒳_m × 𝒴_m` is at
most `q`. -/
theorem qcc_on_rectangle {c q : ℕ} {H : HybridProtocol X Y c q} {F : X → Y → ℝ} {ε : ℝ}
    (hH : H.Computes F ε) (m : BitString c) :
    QuantumProtocol.entangledQCC
      (fun (x : ↥(H.classical.rectAliceFinset m))
           (y : ↥(H.classical.rectBobFinset m)) => F x.1 y.1) ε ≤ q := by
  let ιX : ↥(H.classical.rectAliceFinset m) ↪ X := Function.Embedding.subtype _
  let ιY : ↥(H.classical.rectBobFinset m) ↪ Y := Function.Embedding.subtype _
  obtain ⟨P', hP'⟩ := QuantumProtocol.exists_restrict_quantumProtocol ιX ιY (H.quantum m)
  refine QuantumProtocol.entangledQCC_le (P := P') fun x y => ?_
  have htr : H.classical.transcript x.1 y.1 = m :=
    (H.classical.transcript_eq_iff x.1 y.1 m).mpr
      ⟨(H.classical.mem_rectAliceFinset m x.1).mp x.2,
       (H.classical.mem_rectBobFinset m y.1).mp y.2⟩
  have hprob : P'.negProb x y = H.negProb x.1 y.1 := by
    rw [hP' x y, negProb, htr]
    rfl
  rw [hprob]
  exact hH x.1 y.1

end HybridProtocol

end Papers.arxiv_2511_17227
