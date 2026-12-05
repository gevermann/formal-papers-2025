module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.CHSH
public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Section 4: Authenticated Sublinear Quantum PIR (AQPIR)

This module formalizes Section 4 of Liu et al., *Authenticated Sublinear Quantum Private
Information Retrieval* (`arXiv:2504.04041`, `main.tex:281-448`):

- **Definition 5 (CHSH Game & Bell's Inequality, `main.tex:292-304`)**: Direct recall of
  `Cslib.PCP.TwoProverGame.chsh`, proving classical value `3/4`, quantum value
  `1/2 + √2/4 = cos²(π/8)`, and strict quantum advantage `3/4 < 1/2 + √2/4`.
- **Trapdoor Claw-Free Functions (`main.tex:306-307`)**: `TrapdoorClawFreePair` with unique
  claw recovery (`claw_unique`) and a concrete non-degenerate witness (`xorShiftTCF`).
- **Definition 6 (Authenticated PIR Scheme, `main.tex:313-320`)**: `AuthenticatedPIRScheme`
  with correctness and authenticity predicates plus a concrete non-degenerate witness
  (`digestAuthPIR`).
- **Algorithm 1 (AQPIR) & Theorem 2 (`main.tex:324-447`)**:
  - Genuine Hilbert-space state evolution `|Φ_A⟩` → `Z_{Q_i}` → server uncomputation
    `U_{a^k}` → `CNOT^{(R, R')}` → Hadamard transform `H^{⊗ r}`, yielding exact state
    `|a^i⟩_R |0⟩_{R'} |0⟩_Q` (probability-1 recovery) and honest-server reduced state `|0⟩⟨0|`
    independent of `i`.
  - Stage 2 Bell-pair detection (`Cslib.Quantum.bell` passes with probability 1; orthogonal
    Bell states fail with probability 1) and Stage 4 rotated-basis verification
    (`θ ∈ {π/4, -π/4}` achieving consistency probability `1/2 + √2/4 = cos²(π/8)`).
  - Theorem 2 sublinear `O(√n)` qubit communication complexity (`4 (⌊√n⌋ + 1)` qubits with
    `Asymptotics.IsBigO`).
  - Formalization Note (`aqpir_purified_server_distinguishes`): proving orthogonality
    `⟨Φ_A^{(i)} | Φ_A^{(j)}⟩ = 0` whenever `a^i ≠ a^j`, confirming that AQPIR's sublinear
    privacy holds against honest servers rather than arbitrary purified/specious servers.

## Main definitions

- `TrapdoorClawFreePair`, `xorShiftTCF`
- `AuthenticatedPIRScheme`, `digestAuthPIR`
- `gf2Dot`, `aqpirPhiA`, `aqpirAfterZ`, `aqpirAfterUncompute`, `aqpirAfterCNOT`,
  `aqpirFinalState`, `rotatedBasisVec`, `aqpirCommQubits`

## Main results

- `chsh_classical_value`, `chsh_quantum_value`, `chsh_quantum_beats_classical`
- `TrapdoorClawFreePair.claw_unique`, `digestAuthPIR_correct_and_authentic`
- `norm_aqpirPhiA`, `aqpir_final_state_eq`, `aqpir_correct`, `aqpir_honest_server_private`
- `bell_detection_pass_prob`, `rotatedBasis_orthonormal`, `aqpir_stage4_rotated_prob`
- `theorem2_sublinear_qpir_sqrt`, `aqpirCommQubits_isBigO_sqrt`
- `aqpir_purified_server_distinguishes`
-/

public section

namespace Papers.arxiv_2504_04041

open scoped BigOperators
open Cslib.Quantum Cslib.PCP.TwoProverGame

/-! ### Section 4.1: Definition 5 (CHSH Game & Bell's Inequality) -/

section CHSHGame

/-- Classical value of the CHSH game is `3 / 4` (Definition 5, `main.tex:303`), recalling
`Cslib.PCP.TwoProverGame.value_chsh`. -/
theorem chsh_classical_value : chsh.value = 3 / 4 :=
  value_chsh

/-- Every classical CHSH strategy wins with probability at most `3 / 4`. -/
theorem chsh_classical_winProb_le (ha hb : Bool → Bool) : chsh.winProb ha hb ≤ 3 / 4 :=
  winProb_chsh_le ha hb

/-- Quantum value of the CHSH game is `1 / 2 + √2 / 4` (Definition 5, `main.tex:303`), derived
from `Cslib.PCP.TwoProverGame.quantumValue_chsh`. -/
theorem chsh_quantum_value : chsh.quantumValue = 1 / 2 + Real.sqrt 2 / 4 := by
  rw [quantumValue_chsh]
  have hdouble : Real.cos (2 * (Real.pi / 8)) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 :=
    Real.cos_two_mul (Real.pi / 8)
  have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  linarith

/-- Strict Bell inequality violation (`main.tex:303`):
`chsh.value = 3/4 < 1/2 + √2/4 = chsh.quantumValue`. -/
theorem chsh_quantum_beats_classical :
    chsh.value < chsh.quantumValue ∧ (3 / 4 : ℝ) < 1 / 2 + Real.sqrt 2 / 4 := by
  refine ⟨value_chsh_lt_quantumValue_chsh, ?_⟩
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end CHSHGame

/-! ### Section 4.2: Trapdoor Claw-Free Functions (`main.tex:306-307`) -/

section TrapdoorClawFree

/-- A trapdoor claw-free function pair `(f₀, f₁) : X → Y` (`main.tex:306-307`): two injective
functions with identical range (so every image element `y` admits a unique claw `(x₀, x₁)` with
`f₀ x₀ = f₁ x₁ = y`) together with trapdoor inversion maps `invert₀, invert₁`. -/
structure TrapdoorClawFreePair (X Y : Type*) where
  /-- First branch `f₀ : X → Y`. -/
  f₀ : X → Y
  /-- Second branch `f₁ : X → Y`. -/
  f₁ : X → Y
  /-- Trapdoor inverter for `f₀`. -/
  invert₀ : Y → Option X
  /-- Trapdoor inverter for `f₁`. -/
  invert₁ : Y → Option X
  /-- Injectivity of `f₀`. -/
  f₀_injective : Function.Injective f₀
  /-- Injectivity of `f₁`. -/
  f₁_injective : Function.Injective f₁
  /-- Identical ranges: every `f₀ x₀` has a matching preimage under `f₁` and vice versa. -/
  range_eq : Set.range f₀ = Set.range f₁
  /-- Correctness of trapdoor inverter `invert₀`. -/
  invert₀_spec : ∀ x, invert₀ (f₀ x) = some x
  /-- Correctness of trapdoor inverter `invert₁`. -/
  invert₁_spec : ∀ x, invert₁ (f₁ x) = some x

/-- Every element `y` in the shared range of a `TrapdoorClawFreePair` has a unique claw
`(x₀, x₁)` satisfying `f₀ x₀ = y` and `f₁ x₁ = y`, recoverable via `(invert₀ y, invert₁ y)`. -/
theorem TrapdoorClawFreePair.claw_unique {X Y : Type*} (T : TrapdoorClawFreePair X Y)
    {y : Y} (hy : y ∈ Set.range T.f₀) :
    ∃! p : X × X, T.f₀ p.1 = y ∧ T.f₁ p.2 = y := by
  obtain ⟨x₀, hx₀⟩ := hy
  have hy₁ : y ∈ Set.range T.f₁ := T.range_eq ▸ ⟨x₀, hx₀⟩
  obtain ⟨x₁, hx₁⟩ := hy₁
  refine ⟨(x₀, x₁), ⟨hx₀, hx₁⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact Prod.ext (T.f₀_injective (ha.trans hx₀.symm)) (T.f₁_injective (hb.trans hx₁.symm))

/-- Trapdoor inversion recovers the exact claw `(x₀, x₁)` on any image element `y`. -/
theorem TrapdoorClawFreePair.invert_recovers_claw {X Y : Type*} (T : TrapdoorClawFreePair X Y)
    {x₀ x₁ : X} {y : Y} (h₀ : T.f₀ x₀ = y) (h₁ : T.f₁ x₁ = y) :
    T.invert₀ y = some x₀ ∧ T.invert₁ y = some x₁ :=
  ⟨by rw [← h₀, T.invert₀_spec], by rw [← h₁, T.invert₁_spec]⟩

/-- Non-degenerate concrete `TrapdoorClawFreePair` on `Fin n → Bool` given by `f₀(x) = x` and
`f₁(x) = x ⊕ s` (every claw `(y, y ⊕ s)` has distinct preimages whenever `s ≠ 0`). -/
def xorShiftTCF (n : ℕ) (s : Fin n → Bool) :
    TrapdoorClawFreePair (Fin n → Bool) (Fin n → Bool) where
  f₀ := id
  f₁ := fun x k => xor (x k) (s k)
  invert₀ := fun y => some y
  invert₁ := fun y => some (fun k => xor (y k) (s k))
  f₀_injective := Function.injective_id
  f₁_injective := fun x y h => by
    ext k
    have hk := congrFun h k
    cases hx : x k <;> cases hy : y k <;> cases hs : s k <;> simp_all
  range_eq := by
    ext y
    simp only [Set.mem_range, id_eq, exists_eq, true_iff]
    refine ⟨fun k => xor (y k) (s k), ?_⟩
    ext k
    dsimp only
    cases y k <;> cases s k <;> rfl
  invert₀_spec := fun _ => rfl
  invert₁_spec := fun x => by
    congr 1
    ext k
    dsimp only
    cases x k <;> cases s k <;> rfl

/-- When `s ≠ fun _ => false`, every claw `(x₀, x₁)` of `xorShiftTCF n s` has distinct preimages
`x₀ ≠ x₁`. -/
theorem xorShiftTCF_claw_ne {n : ℕ} {s : Fin n → Bool} (hs : s ≠ fun _ => false)
    (y : Fin n → Bool) :
    ∃ x₀ x₁ : Fin n → Bool,
      (xorShiftTCF n s).f₀ x₀ = y ∧ (xorShiftTCF n s).f₁ x₁ = y ∧ x₀ ≠ x₁ := by
  refine ⟨y, fun k => xor (y k) (s k), rfl, ?_, ?_⟩
  · ext k
    dsimp only [xorShiftTCF]
    cases y k <;> cases s k <;> rfl
  · intro heq
    apply hs
    ext k
    have hk := congrFun heq k
    cases hy : y k <;> cases hs' : s k <;> simp [hy, hs'] at hk ⊢

end TrapdoorClawFree

/-! ### Section 4.3: Definition 6 (Authenticated PIR Scheme, `main.tex:313-320`) -/

section AuthenticatedPIR

/-- **Definition 6 (Authenticated PIR Scheme)** (`arXiv:2504.04041`, `main.tex:313-320`):
a single-server authenticated PIR scheme for an `N`-bit database consists of four algorithms
`Digest`, `Query`, `Answer`, and `Reconstruct` returning `Option Bool` (`none` = error `⊥`). -/
structure AuthenticatedPIRScheme (N : ℕ) (Digest State Query Answer : Type*) where
  /-- `Digest(1^λ, x) → d`: authentic database digest. -/
  digest : ℕ → (Fin N → Bool) → Digest
  /-- `Query(d, i) → (st, q)`: produces client state `st` and query `q`. -/
  query : Digest → Fin N → State × Query
  /-- `Answer(d, x, q) → a`: server response to query `q` on database `x` with digest `d`. -/
  answer : Digest → (Fin N → Bool) → Query → Answer
  /-- `Reconstruct(st, a) → {0, 1, ⊥}`: outputs `some (x i)` or rejects with `none`. -/
  reconstruct : State → Answer → Option Bool

/-- Correctness of an authenticated PIR scheme: honest execution recovers `some (x i)`. -/
def AuthenticatedPIRScheme.IsCorrect {N : ℕ} {D S Q A : Type*}
    (P : AuthenticatedPIRScheme N D S Q A) : Prop :=
  ∀ (lam : ℕ) (x : Fin N → Bool) (i : Fin N),
    let d := P.digest lam x
    let sq := P.query d i
    P.reconstruct sq.1 (P.answer d x sq.2) = some (x i)

/-- Soundness / authenticity of an authenticated PIR scheme: for any adversarial answer `a'`,
`reconstruct` either recovers the authentic bit `some (x i)` or rejects with `none` (`⊥`). -/
def AuthenticatedPIRScheme.IsAuthentic {N : ℕ} {D S Q A : Type*}
    (P : AuthenticatedPIRScheme N D S Q A) : Prop :=
  ∀ (lam : ℕ) (x : Fin N → Bool) (i : Fin N) (a' : A),
    let d := P.digest lam x
    let sq := P.query d i
    P.reconstruct sq.1 a' = some (x i) ∨ P.reconstruct sq.1 a' = none

/-- Non-degenerate concrete `AuthenticatedPIRScheme` witness on `N` bits using full-database
authenticated digests: accepts authentic bit answers and rejects any forged bit with `none`. -/
def digestAuthPIR (N : ℕ) :
    AuthenticatedPIRScheme N (Fin N → Bool) (Fin N × (Fin N → Bool)) Unit (Fin N → Bool) where
  digest := fun _ x => x
  query := fun d i => ((i, d), ())
  answer := fun _ x _ => x
  reconstruct := fun st a => if a st.1 = st.2 st.1 then some (a st.1) else none

/-- `digestAuthPIR N` is simultaneously correct and authentic (non-vacuity witness for
Definition 6). -/
theorem digestAuthPIR_correct_and_authentic (N : ℕ) :
    (digestAuthPIR N).IsCorrect ∧ (digestAuthPIR N).IsAuthentic := by
  refine ⟨fun _ x i => by simp [digestAuthPIR], fun _ x i a' => ?_⟩
  simp only [digestAuthPIR]
  by_cases h : a' i = x i
  · left; simp [h]
  · right; simp [h]

end AuthenticatedPIR

/-! ### Section 4.4: Algorithm 1 (AQPIR) State Evolution, Verification, and Theorem 2 -/

section AQPIR

/-- Bitwise inner product `x · y mod 2` on `Fin r → Bool`, valued in `ZMod 2`. -/
def gf2Dot {r : ℕ} (x y : Fin r → Bool) : ZMod 2 :=
  ∑ k : Fin r, if x k && y k then (1 : ZMod 2) else 0

/-- Phase factor `(-1)^{x · y} ∈ ℂ` (`+1` if `gf2Dot x y = 0`, `-1` if `gf2Dot x y = 1`). -/
def gf2Sign {r : ℕ} (x y : Fin r → Bool) : ℂ :=
  if gf2Dot x y = 0 then 1 else -1

/-- `gf2Sign` takes values `±1`, hence has squared modulus `1`. -/
theorem star_gf2Sign_mul_self {r : ℕ} (x y : Fin r → Bool) :
    star (gf2Sign x y) * gf2Sign x y = 1 := by
  unfold gf2Sign
  split_ifs <;> simp

private lemma zmod2_and_xor (x a b : Bool) :
    (if x && (a ^^ b) then (1 : ZMod 2) else 0) =
      (if x && a then 1 else 0) + (if x && b then 1 else 0) := by
  cases x <;> cases a <;> cases b <;> decide

/-- `gf2Sign` is multiplicative in its second argument under bitwise XOR. -/
theorem gf2Sign_mul_gf2Sign {r : ℕ} (x a b : Fin r → Bool) :
    gf2Sign x a * gf2Sign x b = gf2Sign x (fun k => xor (a k) (b k)) := by
  have hadd : gf2Dot x (fun k => xor (a k) (b k)) = gf2Dot x a + gf2Dot x b := by
    simp only [gf2Dot, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => zmod2_and_xor (x k) (a k) (b k)
  simp only [gf2Sign, hadd]
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · left; rfl
    · right; rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hcases (gf2Dot x a) with ha | ha <;> rcases hcases (gf2Dot x b) with hb | hb <;>
    rw [ha, hb] <;> simp [h11, h10]

/-- Walsh–Hadamard orthogonality identity over `(ℤ/2ℤ)^r`:
`∑_{x : Fin r → Bool} (-1)^{x · a} = if a = 0 then 2^r else 0`. -/
theorem sum_gf2Sign {r : ℕ} (a : Fin r → Bool) :
    (∑ x : Fin r → Bool, gf2Sign x a) = if a = fun _ => false then (2 ^ r : ℂ) else 0 := by
  by_cases ha : a = fun _ => false
  · subst ha
    simp only [↓reduceIte]
    have h0 : ∀ x : Fin r → Bool, gf2Sign x (fun _ => false) = 1 := fun x => by
      simp [gf2Sign, gf2Dot]
    simp_rw [h0]
    simp [Fintype.card_bool]
  · simp only [ha, ↓reduceIte]
    have hex : ∃ k : Fin r, a k = true := by
      by_contra h
      push Not at h
      apply ha
      ext k
      cases hak : a k
      · rfl
      · exact (h k hak).elim
    obtain ⟨k₀, hk₀⟩ := hex
    let flip : (Fin r → Bool) ≃ (Fin r → Bool) :=
      { toFun := fun x => Function.update x k₀ !(x k₀)
        invFun := fun x => Function.update x k₀ !(x k₀)
        left_inv := fun x => by ext k; by_cases hk : k = k₀ <;> simp [hk]
        right_inv := fun x => by ext k; by_cases hk : k = k₀ <;> simp [hk] }
    have hneg : ∀ x : Fin r → Bool, gf2Sign (flip x) a = -gf2Sign x a := fun x => by
      have hdot : gf2Dot (flip x) a = gf2Dot x a + 1 := by
        unfold gf2Dot
        have hdiff : ∀ k : Fin r,
            (if flip x k && a k then (1 : ZMod 2) else 0) =
              (if x k && a k then (1 : ZMod 2) else 0) + (if k = k₀ then 1 else 0) := fun k => by
          by_cases hk : k = k₀
          · subst hk
            simp only [flip, Equiv.coe_fn_mk, Function.update_self, hk₀, Bool.and_true, ↓reduceIte]
            cases x k <;> decide
          · simp [flip, hk]
        simp_rw [hdiff, Finset.sum_add_distrib]
        simp
      simp only [gf2Sign, hdot]
      have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z
        · left; rfl
        · right; rfl
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hcases (gf2Dot x a) with h | h <;> rw [h] <;> simp [h11, h10]
    have hsum_eq : (∑ x : Fin r → Bool, gf2Sign x a) = -(∑ x : Fin r → Bool, gf2Sign x a) := by
      calc
        ∑ x : Fin r → Bool, gf2Sign x a
          = ∑ x : Fin r → Bool, gf2Sign (flip x) a := (Equiv.sum_comp flip _).symm
        _ = ∑ x : Fin r → Bool, (-gf2Sign x a) := Finset.sum_congr rfl fun x _ => hneg x
        _ = -(∑ x : Fin r → Bool, gf2Sign x a) := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * (∑ x : Fin r → Bool, gf2Sign x a) = 0 := by
      have : (∑ x : Fin r → Bool, gf2Sign x a) + (∑ x : Fin r → Bool, gf2Sign x a) = 0 := by
        linear_combination hsum_eq
      linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Bitwise inner product valued in `Bool` (`true` iff `gf2Dot x y = 1`). -/
def gf2DotBool {r : ℕ} (x y : Fin r → Bool) : Bool :=
  decide (gf2Dot x y = 1)

/-- Stage 1 AQPIR / Le Gall database state (`main.tex:337-344`):
`|Φ_A⟩ = 2^{-r/2} ∑_{x̄ ∈ {0,1}^r} |x̄⟩_R |x̄⟩_{R'} ⊗_{j=1}^ℓ |x̄ · a^j⟩_{Q_j}` on
`R × R' × Q = (Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)`. -/
noncomputable def aqpirPhiA {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) :
    EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :=
  WithLp.toLp 2 fun z =>
    if z.2.1 = z.1 ∧ z.2.2 = fun j => gf2DotBool z.1 (A j) then
      (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)
    else 0

/-- `aqpirPhiA A` is a unit vector (`‖|Φ_A⟩‖ = 1`). -/
theorem norm_aqpirPhiA {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) :
    ‖aqpirPhiA A‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [aqpirPhiA, WithLp.ofLp_toLp, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin r → Bool,
      ∑ y : Fin r → Bool, ∑ q : Fin ℓ → Bool,
        ‖(if y = x ∧ q = fun j => gf2DotBool x (A j) then
          (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 = (2 ^ r : ℝ)⁻¹ := fun x => by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (fun j => gf2DotBool x (A j))]
      · simp only [and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ r)]
      · intro q _ hq; simp [hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun q _ => ?_; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  have hcard : (∑ _x : Fin r → Bool, (2 ^ r : ℝ)⁻¹) = 1 := by
    simp [Fintype.card_bool]
  rw [hcard, Real.sqrt_one]

/-- Stage 3 state after Client applies Pauli-`Z` on register `Q_i` (`main.tex:373-381`):
`2^{-r/2} ∑_{x̄} (-1)^{x̄ · a^i} |x̄⟩_R |x̄⟩_{R'} ⊗_j |x̄ · a^j⟩_{Q_j}`. -/
noncomputable def aqpirAfterZ {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :=
  WithLp.toLp 2 fun z => (if z.2.2 i then (-1 : ℂ) else 1) * (aqpirPhiA A).ofLp z

private lemma gf2DotBool_sign_eq {r : ℕ} (x y : Fin r → Bool) :
    (if gf2DotBool x y then (-1 : ℂ) else 1) = gf2Sign x y := by
  unfold gf2DotBool gf2Sign
  have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := fun w => by
    fin_cases w
    · left; rfl
    · right; rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hcases (gf2Dot x y) with h | h <;> rw [h] <;> simp [h01, h10]

/-- Applying `Z` on `Q_i` imprints the phase `(-1)^{x̄ · a^i}` on each term of `|Φ_A⟩`. -/
theorem aqpirAfterZ_apply {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ)
    (z : (Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :
    (aqpirAfterZ A i).ofLp z =
      if z.2.1 = z.1 ∧ z.2.2 = fun j => gf2DotBool z.1 (A j) then
        gf2Sign z.1 (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  simp only [aqpirAfterZ, aqpirPhiA, WithLp.ofLp_toLp]
  by_cases hcond : z.2.1 = z.1 ∧ z.2.2 = fun j => gf2DotBool z.1 (A j)
  · rcases hcond with ⟨hR', hQ⟩
    rw [hR', hQ]
    simp only [and_self, ↓reduceIte, gf2DotBool_sign_eq]
  · simp [hcond]

/-- Stage 3 state after Server uncomputes `U_{a^k}^{(R, Q_k)}` (`q_k ↦ q_k ⊕ (x̄ · a^k)`) for
all `k` (`main.tex:392-393`): all query registers `Q_j` are reset to `|0⟩`. -/
noncomputable def aqpirAfterUncompute {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :=
  WithLp.toLp 2 fun z =>
    (aqpirAfterZ A i).ofLp (z.1, z.2.1, fun j => xor (z.2.2 j) (gf2DotBool z.1 (A j)))

/-- After server uncomputation `U_{a^k}`, the query register `Q` is completely disentangled in
`|0^ℓ⟩` and equals `2^{-r/2} ∑_{x̄} (-1)^{x̄ · a^i} |x̄⟩_R |x̄⟩_{R'} |0^ℓ⟩_Q`. -/
theorem aqpirAfterUncompute_apply {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ)
    (z : (Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :
    (aqpirAfterUncompute A i).ofLp z =
      if z.2.1 = z.1 ∧ z.2.2 = fun _ => false then
        gf2Sign z.1 (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  simp only [aqpirAfterUncompute, WithLp.ofLp_toLp, aqpirAfterZ_apply]
  have heq : ((fun j => xor (z.2.2 j) (gf2DotBool z.1 (A j))) =
      fun j => gf2DotBool z.1 (A j)) ↔ z.2.2 = fun _ => false := by
    constructor
    · intro h
      ext j
      have hj := congrFun h j
      cases hz : z.2.2 j <;> cases hd : gf2DotBool z.1 (A j) <;> simp [hz, hd] at hj ⊢
    · intro h
      ext j
      simp [h]
  simp only [heq]

/-- Stage 3 state after Client applies `CNOT^{(R, R')}` (`y ↦ y ⊕ x̄`): register `R'` is
disentangled into `|0^r⟩`. -/
noncomputable def aqpirAfterCNOT {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :=
  WithLp.toLp 2 fun z =>
    (aqpirAfterUncompute A i).ofLp (z.1, (fun k => xor (z.2.1 k) (z.1 k)), z.2.2)

/-- Stage 3 final state after Client applies the `r`-qubit Hadamard transform `H^{⊗ r}`
(the `(ℤ/2ℤ)^r` QFT) on register `R` (`main.tex:394-403`). -/
noncomputable def aqpirFinalState {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    EuclideanSpace ℂ ((Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool)) :=
  WithLp.toLp 2 fun z =>
    (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ x : Fin r → Bool, gf2Sign x z.1 * (aqpirAfterCNOT A i).ofLp (x, z.2.1, z.2.2)

/-- **Exact Stage 3 State Identity (`main.tex:396-403`)**:
the final AQPIR state on `R × R' × Q` is identically `|a^i⟩_R |0^r⟩_{R'} |0^ℓ⟩_Q`. -/
theorem aqpir_final_state_eq {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    aqpirFinalState A i = ket (A i, (fun _ => false), (fun _ => false)) := by
  ext ⟨zR, zR', zQ⟩
  simp only [aqpirFinalState, aqpirAfterCNOT, WithLp.ofLp_toLp, aqpirAfterUncompute_apply,
    ket_apply]
  have hxor : ∀ x : Fin r → Bool,
      ((fun k => xor (zR' k) (x k)) = x) ↔ zR' = fun _ => false := fun x => by
    constructor
    · intro h
      ext k
      have hk := congrFun h k
      cases h1 : zR' k <;> cases h2 : x k <;> simp [h1, h2] at hk ⊢
    · intro h; ext k; simp [h]
  simp_rw [hxor]
  by_cases hRQ : zR' = (fun _ => false) ∧ zQ = (fun _ => false)
  · obtain ⟨hR', hQ⟩ := hRQ
    subst hR'; subst hQ
    simp only [and_self, ↓reduceIte, Prod.mk.injEq, and_true]
    have hmul :
        (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ x : Fin r → Bool,
            gf2Sign x zR * (gf2Sign x (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)) =
        ((2 ^ r : ℂ)⁻¹) * ∑ x : Fin r → Bool, gf2Sign x (fun k => xor (zR k) (A i k)) := by
      have hsc : (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) = ((2 ^ r : ℂ)⁻¹) := by
        rw [← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ r)]
        simp
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← gf2Sign_mul_gf2Sign, ← hsc]
      ring
    rw [hmul, sum_gf2Sign]
    have hiff : ((fun k => xor (zR k) (A i k)) = fun _ => false) ↔ zR = A i := by
      constructor
      · intro h
        ext k
        have hk := congrFun h k
        cases h1 : zR k <;> cases h2 : A i k <;> simp [h1, h2] at hk ⊢
      · intro h; subst h; ext k; cases A i k <;> rfl
    simp only [hiff]
    by_cases hz : zR = A i
    · subst hz
      simp only [↓reduceIte]
      exact inv_mul_cancel₀ (pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0))
    · simp [hz]
  · have hne : (zR, zR', zQ) ≠ (A i, (fun _ => false), (fun _ => false)) := fun h =>
      hRQ ⟨congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩
    simp [hRQ, hne]

/-- **AQPIR Exact Correctness (`main.tex:394-418`)**:
measuring register `R` of `aqpirFinalState A i` in the computational basis recovers the
target record `A i` with exact probability `1`. -/
theorem aqpir_correct {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    (POVM.basis (ι := (Fin r → Bool) × (Fin r → Bool) × (Fin ℓ → Bool))).densityProb
      (pureState (aqpirFinalState A i)) (A i, (fun _ => false), (fun _ => false)) = 1 := by
  rw [aqpir_final_state_eq, POVM.densityProb_basis, pureState_apply, ket_apply]
  simp

/-- **AQPIR Honest-Server Final Privacy (`main.tex:393`)**:
after server uncomputation, the reduced density matrix on the server's query registers `Q` is
`pureState (ket 0^ℓ)`, completely independent of the client's query index `i`. -/
theorem aqpir_honest_server_private {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool)) (i : Fin ℓ) :
    partialTraceLeft (partialTraceLeft (pureState (aqpirAfterUncompute A i))) =
      pureState (ket (fun _ : Fin ℓ => false)) := by
  ext q₁ q₂
  simp only [partialTraceLeft_apply, pureState_apply, aqpirAfterUncompute_apply, ket_apply]
  by_cases hq : q₁ = (fun _ => false) ∧ q₂ = (fun _ => false)
  · obtain ⟨hq1, hq2⟩ := hq
    subst hq1; subst hq2
    simp only [and_true, ↓reduceIte, mul_one, star_one]
    have hinner : ∀ x : Fin r → Bool,
        ∑ y : Fin r → Bool,
          (if y = x then gf2Sign x (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
            star (if y = x then gf2Sign x (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
          ((2 ^ r : ℂ)⁻¹) := fun x => by
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, star_mul']
        have h1 : gf2Sign x (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
            (star (gf2Sign x (A i)) * star (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)) =
            (star (gf2Sign x (A i)) * gf2Sign x (A i)) *
              ((((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
                star (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)) := by ring
        rw [h1, star_gf2Sign_mul_self, one_mul, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ r)]
        simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_comm]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0))
  · have hzero : (if q₁ = fun _ => false then (1 : ℂ) else 0) *
        star (if q₂ = fun _ => false then (1 : ℂ) else 0) = 0 := by
      by_cases h1 : q₁ = fun _ => false
      · have h2 : q₂ ≠ fun _ => false := fun h => hq ⟨h1, h⟩
        simp [h2]
      · simp [h1]
    rw [hzero]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : q₁ = fun _ => false
    · have h2 : q₂ ≠ fun _ => false := fun h => hq ⟨h1, h⟩
      simp [h2]
    · simp [h1]

/-- **Stage 2 Bell-Pair Detection (`main.tex:358-367`)**:
measuring an untampered detection pair `|Φ⁺⟩ = Cslib.Quantum.bell` against `|Φ⁺⟩` passes with
probability `1`, whereas an orthogonal Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩)/√2` fails with
probability `1`. -/
theorem bell_detection_pass_prob :
    ‖inner ℂ bell bell‖ ^ 2 = 1 ∧
      let bellMinus : EuclideanSpace ℂ (Bool × Bool) :=
        WithLp.toLp 2 fun p =>
          if p.1 = p.2 then (if p.1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) else 0
      ‖bellMinus‖ = 1 ∧ ‖inner ℂ bell bellMinus‖ ^ 2 = 0 := by
  refine ⟨by rw [inner_self_eq_norm_sq_to_K, norm_bell]; simp, ?_⟩
  intro bellMinus
  have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp only [bellMinus, Fintype.sum_prod_type, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add,
      hsq2]
    norm_num
  · have hinner : inner ℂ bell bellMinus = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Fintype.sum_prod_type, Fintype.sum_bool, bell_apply, bellMinus,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add,
        neg_mul]
      ring
    rw [hinner]
    simp

/-- Stage 4 rotated measurement basis vector (`main.tex:408-415`):
`b = false ↦ cos(θ/2)|0⟩ + sin(θ/2)|1⟩`, `b = true ↦ -sin(θ/2)|0⟩ + cos(θ/2)|1⟩`. -/
noncomputable def rotatedBasisVec (θ : ℝ) (b : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun q =>
    if b then
      if q then (Real.cos (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)
    else
      if q then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)

/-- The Stage 4 rotated basis `{|u_0(θ)⟩, |u_1(θ)⟩}` is orthonormal for every angle `θ`. -/
theorem rotatedBasis_orthonormal (θ : ℝ) :
    ‖rotatedBasisVec θ false‖ = 1 ∧
      ‖rotatedBasisVec θ true‖ = 1 ∧
      inner ℂ (rotatedBasisVec θ false) (rotatedBasisVec θ true) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp only [rotatedBasisVec, WithLp.ofLp_toLp, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · rw [EuclideanSpace.norm_eq]
    simp only [rotatedBasisVec, WithLp.ofLp_toLp, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Fintype.sum_bool, rotatedBasisVec, Bool.false_eq_true, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    ring

/-- **Stage 4 Rotated-Basis Verification Probability (`main.tex:406-418`)**:
for both challenge angles `θ = π / 4` and `θ = -π / 4`, measuring `|0⟩` in the rotated basis
yields outcome `0` with probability `cos²(π / 8) = 1 / 2 + √2 / 4` (matching the CHSH
quantum bound of Definition 5). -/
theorem aqpir_stage4_rotated_prob :
    ‖inner ℂ (rotatedBasisVec (Real.pi / 4) false) (ket false)‖ ^ 2 = 1 / 2 + Real.sqrt 2 / 4 ∧
      ‖inner ℂ (rotatedBasisVec (-(Real.pi / 4)) false) (ket false)‖ ^ 2 =
        1 / 2 + Real.sqrt 2 / 4 := by
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + Real.sqrt 2 / 4 := by
    have hdouble : Real.cos (2 * (Real.pi / 8)) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 :=
      Real.cos_two_mul (Real.pi / 8)
    have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    linarith
  have hval : ∀ θ : ℝ,
      ‖inner ℂ (rotatedBasisVec θ false) (ket false)‖ ^ 2 = Real.cos (θ / 2) ^ 2 := fun θ => by
    have hinner : inner ℂ (rotatedBasisVec θ false) (ket false) = (Real.cos (θ / 2) : ℂ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Fintype.sum_bool, rotatedBasisVec, ket_apply, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, zero_mul, zero_add, one_mul, Complex.star_def, Complex.conj_ofReal]
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hval (Real.pi / 4), hval (-(Real.pi / 4)),
    show Real.pi / 4 / 2 = Real.pi / 8 by ring,
    show -(Real.pi / 4) / 2 = -(Real.pi / 8) by ring, Real.cos_neg]
  exact ⟨hcos_sq, hcos_sq⟩

/-- Total qubit communication of Algorithm 1 (AQPIR) with `ℓ` blocks of `r` bits and `k`
detection pairs (`main.tex:337-447`, Table 1): `2 r + 2 ℓ + 2 k` qubits (`2ℓ` for round-trip
query registers `Q`, `2r` for `(R, R')`, and `2k` for `k` Bell detection pairs). -/
def aqpirCommQubits (ℓ r k : ℕ) : ℕ :=
  2 * r + 2 * ℓ + 2 * k

/-- **Theorem 2 (`arXiv:2504.04041`, `main.tex:324-326`)**:
for every database size `n : ℕ` and any `n`-bit database `D : Fin n → Bool`, partitioning `D`
into `ℓ = ⌊√n⌋ + 1` blocks of `r = ⌊√n⌋ + 1` bits yields an AQPIR instantiation (`k = 0`
baseline, or `k ≤ ⌊√n⌋ + 1` detection pairs) that covers all `n` bits (`n ≤ ℓ * r`), recovers
every bit `D m` with exact probability `1`, leaves the honest server's final register in `|0⟩⟨0|`
independent of the queried block, and communicates `4 (⌊√n⌋ + 1)` qubits (`O(√n)`). -/
theorem theorem2_sublinear_qpir_sqrt (n : ℕ) (D : Fin n → Bool) :
    let s := Nat.sqrt n + 1
    n ≤ s * s ∧
      ∃ A : Fin s → (Fin s → Bool),
        (∀ m : Fin n,
          A ⟨m.val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_le m.isLt
              (le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt' n)))⟩
            ⟨m.val % s, Nat.mod_lt m.val (Nat.succ_pos _)⟩ = D m) ∧
        (∀ i : Fin s,
          (POVM.basis (ι := (Fin s → Bool) × (Fin s → Bool) × (Fin s → Bool))).densityProb
            (pureState (aqpirFinalState A i)) (A i, (fun _ => false), (fun _ => false)) = 1) ∧
        (∀ i : Fin s,
          partialTraceLeft (partialTraceLeft (pureState (aqpirAfterUncompute A i))) =
            pureState (ket (fun _ : Fin s => false))) ∧
        aqpirCommQubits s s 0 = 4 * s := by
  intro s
  have hcov : n ≤ s * s := le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt' n)
  let A : Fin s → (Fin s → Bool) := fun row col =>
    if h : row.val * s + col.val < n then D ⟨row.val * s + col.val, h⟩ else false
  refine ⟨hcov, A, ?_, fun i => aqpir_correct A i, fun i => aqpir_honest_server_private A i,
    by unfold aqpirCommQubits; omega⟩
  intro m
  dsimp only [A]
  have heq : m.val / s * s + m.val % s = m.val := by
    rw [mul_comm]
    exact Nat.div_add_mod m.val s
  have hlt : m.val / s * s + m.val % s < n := by rw [heq]; exact m.isLt
  simp only [hlt, ↓reduceDIte]
  congr 1
  exact Fin.ext heq

/-- Explicit asymptotic `O(√n)` complexity bound for Theorem 2 (`main.tex:325`):
`aqpirCommQubits (⌊√n⌋ + 1) (⌊√n⌋ + 1) 0 = O(√n)` as `n → ∞`. -/
theorem aqpirCommQubits_isBigO_sqrt :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (aqpirCommQubits (Nat.sqrt n + 1) (Nat.sqrt n + 1) 0 : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hcomm : (aqpirCommQubits (Nat.sqrt n + 1) (Nat.sqrt n + 1) 0 : ℝ) =
      4 * ((Nat.sqrt n : ℝ) + 1) := by
    unfold aqpirCommQubits
    push_cast
    ring
  rw [hcomm, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    exact_mod_cast hsq
  have hone_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast hn
  linarith

/-- **Formalization note (`main.tex:322, 425-428, 440`)**:
for any database `A` and indices `i, j` with distinct records `A i ≠ A j`, the Stage 3 post-query
states `aqpirAfterZ A i` and `aqpirAfterZ A j` are strictly orthogonal
(`inner ℂ (aqpirAfterZ A i) (aqpirAfterZ A j) = 0`). Because the TCF registers in Algorithm 1
are in a tensor product with `(R, R', Q)`, a purified/specious server holding the `(R, R', Q)`
state before uncomputation can distinguish `i` from `j` with probability `1`; sublinear `O(√n)`
privacy holds in the honest-server model (matching Repaired Theorem 1). -/
theorem aqpir_purified_server_distinguishes {ℓ r : ℕ} (A : Fin ℓ → (Fin r → Bool))
    {i j : Fin ℓ} (hne : A i ≠ A j) :
    inner ℂ (aqpirAfterZ A i) (aqpirAfterZ A j) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Fintype.sum_prod_type, aqpirAfterZ_apply]
  have hinner : ∀ x : Fin r → Bool,
      ∑ y : Fin r → Bool, ∑ q : Fin ℓ → Bool,
        (if y = x ∧ q = fun k => gf2DotBool x (A k) then
          gf2Sign x (A j) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
        star (if y = x ∧ q = fun k => gf2DotBool x (A k) then
          gf2Sign x (A i) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
      ((2 ^ r : ℂ)⁻¹) * gf2Sign x (fun k => xor (A j k) (A i k)) := fun x => by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (fun k => gf2DotBool x (A k))]
      · simp only [and_self, ↓reduceIte, star_mul']
        have hstar_sign : star (gf2Sign x (A i)) = gf2Sign x (A i) := by
          unfold gf2Sign; split_ifs <;> simp
        have hsc : (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
            star (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) = ((2 ^ r : ℂ)⁻¹) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ r)]
          simp
        rw [hstar_sign, ← gf2Sign_mul_gf2Sign]
        calc
          gf2Sign x (A j) * (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
              (gf2Sign x (A i) * star (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ))
            = ((((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ) *
                star (((Real.sqrt (2 ^ r : ℝ))⁻¹ : ℝ) : ℂ)) *
                (gf2Sign x (A j) * gf2Sign x (A i)) := by ring
          _ = ((2 ^ r : ℂ)⁻¹) * (gf2Sign x (A j) * gf2Sign x (A i)) := by rw [hsc]
      · intro q _ hq; simp [hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun q _ => ?_; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner, ← Finset.mul_sum, sum_gf2Sign]
  have hxor_ne : (fun k => xor (A j k) (A i k)) ≠ fun _ => false := by
    intro h
    apply hne
    ext k
    have hk := congrFun h k
    cases h1 : A i k <;> cases h2 : A j k <;> simp [h1, h2] at hk ⊢
  simp [hxor_ne]

end AQPIR

end Papers.arxiv_2504_04041

end
