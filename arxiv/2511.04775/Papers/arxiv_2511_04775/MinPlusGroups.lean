module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.MinPlus
public import Papers.arxiv_2511_04775.MinPlusGroupsBase
public import Papers.arxiv_2511_04775.RectMatMul
import Cslib.Probability.PMF
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Group-Bounded-Difference $(\min, +)$-Product (Lemma 3.4)

Formalizes **Lemma 3.4** (`lem:minplusgroups`, `main.tex:508-618`) of Jin–Kirkpatrick–Stawarz–
Williams (`arXiv:2511.04775`): given `A ∈ ℤ^{(hd) × s}` and `B ∈ ℤ^{s × (hd)}` with entries in
`[-U, U]` and within-group differences bounded by `L ≥ 1` across `h` contiguous groups of size `d`,
computes `minPlusMulInt A B` via a randomized prime-modulus false-positive subtraction algorithm
with high probability (`≥ 1 - 1 / (h + 1)^c`) and worst-case cost
$\widetilde{O}((c+1)(h^2 s + q L \cdot \mathrm{MM}(hd, s, hd) + h^2 L \cdot
\mathrm{MM}(d, \lceil s/q \rceil, d)) \cdot \mathrm{polylog}(U))$.

## Main definitions

* `Papers.arxiv_2511_04775.numPrimeRounds`: number of independent prime rounds for failure
  exponent `c_fail`.
* `Papers.arxiv_2511_04775.minPlusGroupsProg`: randomized multi-round prime-modulus
  $(\min, +)$-product program (`lem:minplusgroups`).

## Main results

* `Papers.arxiv_2511_04775.lem_minplusgroups`: Lemma 3.4 (`lem:minplusgroups`), proving both
  worst-case cost on every sample path and exact recovery with probability
  `≥ 1 - 1 / (h + 1)^c_fail`.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Finset

/-! ### Deterministic single-prime and multi-round programs for Lemma 3.4 -/

section GroupsCore

/-- Offset `off : Fin 7` mapped to `r ∈ {-3, -2, -1, 0, 1, 2, 3}`. -/
private def offToInt (off : Fin 7) : ℤ := (off.val : ℤ) - 3

/-- False-positive list `F_{î, ĵ, off}` for a prime `p`. -/
private def falsePosList {h s : ℕ} (A' : Matrix (Fin h) (Fin s) ℤ)
    (B' : Matrix (Fin s) (Fin h) ℤ) (C' : Matrix (Fin h) (Fin h) ℤ)
    (p : ℕ) (ih jh : Fin h) (off : Fin 7) : List (Fin s) :=
  (List.finRange s).filter fun k =>
    let target := C' ih jh + offToInt off
    decide (A' ih k + B' k jh ≠ target ∧ (p : ℤ) ∣ (A' ih k + B' k jh - target))

/-- Single-prime deterministic capped false-positive subtraction pass:
returns `(passedBlock, blockResult)` where `passedBlock ih jh = true` iff every false-positive list
`F_{î, ĵ, off}` has length at most `cap := max 1 ((s + q - 1) / q)`. -/
private noncomputable def singlePrimePassProg (h d s L q p : ℕ)
    (hd : 1 ≤ d) (hp : 1 ≤ p)
    (A' : Matrix (Fin h) (Fin s) ℤ) (B' : Matrix (Fin s) (Fin h) ℤ)
    (C' : Matrix (Fin h) (Fin h) ℤ)
    (A'' : Fin (h * d) → Fin s → Fin (4 * L))
    (B'' : Fin s → Fin (h * d) → Fin (4 * L)) :
    MatrixProg (h * d) s (h * d)
      ((Fin h → Fin h → Bool) × Matrix (Fin (h * d)) (Fin (h * d)) ℤ) := do
  let cap := max 1 ((s + q - 1) / q)
  let Ax : Fin (h * d) → Fin s → Fin p := fun i k =>
    ⟨(A' (grpIdx i) k % (p : ℤ)).toNat, by
      have h0 : 0 ≤ A' (grpIdx i) k % (p : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : A' (grpIdx i) k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  let Bx : Fin s → Fin (h * d) → Fin p := fun k j =>
    ⟨(B' k (grpIdx j) % (p : ℤ)).toNat, by
      have h0 : 0 ≤ B' k (grpIdx j) % (p : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : B' k (grpIdx j) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  let fullCoeffs ← bivarPolyMulProg (h * d) s (h * d) p (4 * L) Ax A'' Bx B''
  MatrixProg.charge (8 * h * h * s + 1)
  let fpLists : Fin h → Fin h → Fin 7 → List (Fin s) :=
    fun ih jh off => falsePosList A' B' C' p ih jh off
  let blockOk : Fin h → Fin h → Bool := fun ih jh =>
    (List.finRange 7).all fun off => decide ((fpLists ih jh off).length ≤ cap)
  let blockPairs : List (Fin h × Fin h) :=
    (List.finRange h).flatMap fun ih => (List.finRange h).map fun jh => (ih, jh)
  let fpBlockRes ← runMatrixProgList (blockPairs.map fun ij =>
    if blockOk ij.1 ij.2 then
      runMatrixProgList ((List.finRange 7).map fun off =>
        let fl := fpLists ij.1 ij.2 off
        let Afp : Fin d → Fin cap → Option ℕ := fun il idx =>
          (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il) k).val
        let Bfp : Fin cap → Fin d → Option ℕ := fun idx jl =>
          (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl)).val
        polyEvalMulProg d cap d (4 * L) Afp Bfp)
    else
      pure [])
  let recover : Fin (h * d) → Fin (h * d) → ℤ := fun i j =>
    let ih := grpIdx i
    let jh := grpIdx j
    let il := locIdx hd i
    let jl := locIdx hd j
    let fpForBlock := fpBlockRes.getD (ih.val * h + jh.val) []
    let cand : Fin 7 × Fin (4 * L) → WithTop ℤ := fun ot =>
      let off := ot.1
      let ty := ot.2
      let rx : Fin p := ⟨((C' ih jh + offToInt off) % (p : ℤ)).toNat, by
        have h0 : 0 ≤ (C' ih jh + offToInt off) % (p : ℤ) := Int.emod_nonneg _ (by omega)
        have h1 : (C' ih jh + offToInt off) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
        omega⟩
      let fpVal := (fpForBlock.getD off.val (fun _ _ _ => 0)) il jl ty
      if fullCoeffs i j rx ty ≠ fpVal then
        (((L : ℤ) * (C' ih jh + offToInt off) + (ty.val : ℤ) : ℤ) : WithTop ℤ)
      else ⊤
    match (Finset.univ : Finset (Fin 7 × Fin (4 * L))).inf cand with
    | ⊤ => (L : ℤ) * C' ih jh
    | (z : ℤ) => z
  MatrixProg.charge (30 * h * d * h * d * L + 1)
  pure (blockOk, Matrix.of recover)

/-- Deterministic multi-round program taking an explicit tuple of primes `ps : Fin R → ℕ`. -/
private noncomputable def multiRoundGroupsProg (h d s L q R : ℕ) (ps : Fin R → ℕ) :
    MatrixProg (h * d) s (h * d) (Matrix (Fin (h * d)) (Fin (h * d)) ℤ) := do
  let Atop ← readMatrixA (h * d) s (h * d)
  let Btop ← readMatrixB (h * d) s (h * d)
  if hpos : 1 ≤ h ∧ 1 ≤ d ∧ 1 ≤ s ∧ 1 ≤ L ∧ ∀ r : Fin R, 1 ≤ ps r then
    let hd := hpos.2.1
    let hs := hpos.2.2.1
    let hL := hpos.2.2.2.1
    let hps := hpos.2.2.2.2
    let hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let A : Matrix (Fin (h * d)) (Fin s) ℤ := Matrix.of fun i k =>
      match Atop i k with | ⊤ => 0 | (z : ℤ) => z
    let B : Matrix (Fin s) (Fin (h * d)) ℤ := Matrix.of fun k j =>
      match Btop k j with | ⊤ => 0 | (z : ℤ) => z
    let A' : Matrix (Fin h) (Fin s) ℤ := Matrix.of fun ih k =>
      (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih t) k) / (L : ℤ)
    let B' : Matrix (Fin s) (Fin h) ℤ := Matrix.of fun k jh =>
      (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh t)) / (L : ℤ)
    let C' : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun ih jh =>
      Finset.univ.inf' hne_s fun k : Fin s => A' ih k + B' k jh
    let A'' : Fin (h * d) → Fin s → Fin (4 * L) := fun i k =>
      let v := (A i k - (L : ℤ) * A' (grpIdx i) k).toNat
      ⟨min v (4 * L - 1), by omega⟩
    let B'' : Fin s → Fin (h * d) → Fin (4 * L) := fun k j =>
      let v := (B k j - (L : ℤ) * B' k (grpIdx j)).toNat
      ⟨min v (4 * L - 1), by omega⟩
    MatrixProg.charge (4 * h * d * s + 2 * h * h * s + 1)
    let rounds ← runMatrixProgList ((List.finRange R).map fun r =>
      singlePrimePassProg h d s L q (ps r) hd (hps r) A' B' C' A'' B'')
    pure (Matrix.of fun i j =>
      let ih := grpIdx i
      let jh := grpIdx j
      match rounds.find? fun pair => pair.1 ih jh with
      | some pair => pair.2 i j
      | none => (L : ℤ) * C' ih jh)
  else
    pure 0

/-- Number of independent prime rounds for failure exponent `c_fail`:
`R = (c_fail + 3) * (Nat.log 2 (h + 2) + 1) + 2`. -/
@[expose] def numPrimeRounds (h c_fail : ℕ) : ℕ :=
  (c_fail + 3) * (Nat.log 2 (h + 2) + 1) + 2

/-- Upper bound characterizing `numPrimeRounds h c_fail`. -/
theorem numPrimeRounds_le (h c_fail : ℕ) :
    numPrimeRounds h c_fail ≤ (c_fail + 3) * (Nat.log 2 (h + 2) + 1) + 2 := le_rfl

/-- Randomized group-bounded-difference $(\min, +)$-product program (`lem:minplusgroups`,
`main.tex:508-618`): samples `numPrimeRounds h c_fail` independent primes uniformly from
`primeWindowSet q U` and executes `multiRoundGroupsProg`. -/
noncomputable def minPlusGroupsProg (h d s L q U c_fail : ℕ) :
    RandMatrixProg (h * d) s (h * d) (Matrix (Fin (h * d)) (Fin (h * d)) ℤ) :=
  let R := numPrimeRounds h c_fail
  let Q := primeWindowSet q U
  let Ω : Finset (Fin R → ℕ) := Fintype.piFinset fun _ : Fin R => Q
  have hΩ : Ω.Nonempty := Fintype.piFinset_nonempty.mpr fun _ => primeWindowSet_nonempty q U
  (Cslib.Probability.PMF.uniformOfFinset Ω hΩ).map (fun ps => multiRoundGroupsProg h d s L q R ps)

end GroupsCore

/-! ### Correctness of a passing block and worst-case cost bound -/

section CorrectnessAndCost

private theorem singlePrimePassProg_block_exact {h d s L q p : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hL : 1 ≤ L) (hp7 : 7 ≤ p)
    (A : Matrix (Fin (h * d)) (Fin s) ℤ) (B : Matrix (Fin s) (Fin (h * d)) ℤ)
    (hdiffA : ∀ (i i' : Fin (h * d)) (k : Fin s),
      i.val / d = i'.val / d → |A i k - A i' k| ≤ L)
    (hdiffB : ∀ (k : Fin s) (j j' : Fin (h * d)),
      j.val / d = j'.val / d → |B k j - B k j'| ≤ L) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    let hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let A' : Matrix (Fin h) (Fin s) ℤ := Matrix.of fun ih k =>
      (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih t) k) / (L : ℤ)
    let B' : Matrix (Fin s) (Fin h) ℤ := Matrix.of fun k jh =>
      (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh t)) / (L : ℤ)
    let C' : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun ih jh =>
      Finset.univ.inf' hne_s fun k : Fin s => A' ih k + B' k jh
    let A'' : Fin (h * d) → Fin s → Fin (4 * L) := fun i k =>
      ⟨min (A i k - (L : ℤ) * A' (grpIdx i) k).toNat (4 * L - 1), by omega⟩
    let B'' : Fin s → Fin (h * d) → Fin (4 * L) := fun k j =>
      ⟨min (B k j - (L : ℤ) * B' k (grpIdx j)).toNat (4 * L - 1), by omega⟩
    let res := (singlePrimePassProg h d s L q p hd (by omega) A' B' C' A'' B'').eval
      (matrixOracle (A.map WithTop.some) (B.map WithTop.some))
    (∀ ih jh, res.1 ih jh = true ↔
      ∀ off : Fin 7, (falsePosList A' B' C' p ih jh off).length ≤ max 1 ((s + q - 1) / q)) ∧
    (∀ i j, res.1 (grpIdx i) (grpIdx j) = true → res.2 i j = minPlusMulInt A B i j) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  set A' : Matrix (Fin h) (Fin s) ℤ := Matrix.of fun ih k =>
    (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih t) k) / (L : ℤ)
  set B' : Matrix (Fin s) (Fin h) ℤ := Matrix.of fun k jh =>
    (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh t)) / (L : ℤ)
  set C' : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun ih jh =>
    Finset.univ.inf' hne_s fun k : Fin s => A' ih k + B' k jh
  set A'' : Fin (h * d) → Fin s → Fin (4 * L) := fun i k =>
    ⟨min (A i k - (L : ℤ) * A' (grpIdx i) k).toNat (4 * L - 1), by omega⟩
  set B'' : Fin s → Fin (h * d) → Fin (4 * L) := fun k j =>
    ⟨min (B k j - (L : ℤ) * B' k (grpIdx j)).toNat (4 * L - 1), by omega⟩
  set Atop := A.map WithTop.some
  set Btop := B.map WithTop.some
  have hA''_eq : ∀ i k, ((A'' i k).val : ℤ) = A i k - (L : ℤ) * A' (grpIdx i) k ∧
      (A'' i k).val < 2 * L := by
    intro i k
    set ih := grpIdx i
    set mA := Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih t) k
    have hmA_le : mA ≤ A i k := by
      have := Finset.inf'_le (f := fun t : Fin d => A (flatIdx ih t) k)
        (Finset.mem_univ (locIdx hd i))
      rwa [flatIdx_grpIdx_locIdx hd i] at this
    obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_eq_inf' hne_d (fun t : Fin d => A (flatIdx ih t) k)
    have hdiv_eq : (L : ℤ) * (mA / (L : ℤ)) + mA % (L : ℤ) = mA :=
      Int.mul_ediv_add_emod mA (L : ℤ)
    have hmod_ge : 0 ≤ mA % (L : ℤ) := Int.emod_nonneg mA (by omega)
    have hmod_lt : mA % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos mA (by omega)
    have hgrp_eq : i.val / d = (flatIdx ih t0).val / d := by
      have := congrArg Fin.val (grpIdx_flatIdx hd ih t0)
      simpa [ih, grpIdx_val] using this.symm
    have hdiff := hdiffA i (flatIdx ih t0) k hgrp_eq
    have hle_diff : A i k - mA ≤ L := by
      have hmA_eq : mA = A (flatIdx ih t0) k := ht0
      rw [hmA_eq]
      exact (le_abs_self _).trans hdiff
    have hA'_def : A' ih k = mA / (L : ℤ) := rfl
    have hrange0 : 0 ≤ A i k - (L : ℤ) * A' ih k := by rw [hA'_def]; omega
    have hrange1 : A i k - (L : ℤ) * A' ih k < 2 * (L : ℤ) := by rw [hA'_def]; omega
    dsimp only [A'']
    have hmin : min (A i k - (L : ℤ) * A' ih k).toNat (4 * L - 1) =
        (A i k - (L : ℤ) * A' ih k).toNat := by omega
    rw [hmin]
    exact ⟨by omega, by omega⟩
  have hB''_eq : ∀ k j, ((B'' k j).val : ℤ) = B k j - (L : ℤ) * B' k (grpIdx j) ∧
      (B'' k j).val < 2 * L := by
    intro k j
    set jh := grpIdx j
    set mB := Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh t)
    have hmB_le : mB ≤ B k j := by
      have := Finset.inf'_le (f := fun t : Fin d => B k (flatIdx jh t))
        (Finset.mem_univ (locIdx hd j))
      rwa [flatIdx_grpIdx_locIdx hd j] at this
    obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_eq_inf' hne_d (fun t : Fin d => B k (flatIdx jh t))
    have hdiv_eq : (L : ℤ) * (mB / (L : ℤ)) + mB % (L : ℤ) = mB :=
      Int.mul_ediv_add_emod mB (L : ℤ)
    have hmod_ge : 0 ≤ mB % (L : ℤ) := Int.emod_nonneg mB (by omega)
    have hmod_lt : mB % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos mB (by omega)
    have hgrp_eq : j.val / d = (flatIdx jh t0).val / d := by
      have := congrArg Fin.val (grpIdx_flatIdx hd jh t0)
      simpa [jh, grpIdx_val] using this.symm
    have hdiff := hdiffB k j (flatIdx jh t0) hgrp_eq
    have hle_diff : B k j - mB ≤ L := by
      have hmB_eq : mB = B k (flatIdx jh t0) := ht0
      rw [hmB_eq]
      exact (le_abs_self _).trans hdiff
    have hB'_def : B' k jh = mB / (L : ℤ) := rfl
    have hrange0 : 0 ≤ B k j - (L : ℤ) * B' k jh := by rw [hB'_def]; omega
    have hrange1 : B k j - (L : ℤ) * B' k jh < 2 * (L : ℤ) := by rw [hB'_def]; omega
    dsimp only [B'']
    have hmin : min (B k j - (L : ℤ) * B' k jh).toNat (4 * L - 1) =
        (B k j - (L : ℤ) * B' k jh).toNat := by omega
    rw [hmin]
    exact ⟨by omega, by omega⟩
  have hboundY : ∀ i k j, (A'' i k).val + (B'' k j).val < 4 * L := fun i k j => by
    have h1 := (hA''_eq i k).2; have h2 := (hB''_eq k j).2; omega
  set cap := max 1 ((s + q - 1) / q)
  set blockOk : Fin h → Fin h → Bool := fun ih jh =>
    (List.finRange 7).all fun off => decide ((falsePosList A' B' C' p ih jh off).length ≤ cap)
  have hok_iff : ∀ ih jh, blockOk ih jh = true ↔
      ∀ off : Fin 7, (falsePosList A' B' C' p ih jh off).length ≤ cap := by
    intro ih jh
    simp only [blockOk, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  have hfst_eq : ((singlePrimePassProg h d s L q p hd (by omega) A' B' C' A'' B'').eval
      (matrixOracle Atop Btop)).1 = blockOk := by
    simp only [singlePrimePassProg, FreeM.eval_bind, FreeM.eval_pure, blockOk, cap]
  constructor
  · intro ih jh
    rw [hfst_eq]
    exact hok_iff ih jh
  · intro i j hok
    set ih := grpIdx i
    set jh := grpIdx j
    set il := locIdx hd i
    set jl := locIdx hd j
    have hok_ij : blockOk ih jh = true := by
      have h1 : ((singlePrimePassProg h d s L q p hd (by omega) A' B' C' A'' B'').eval
          (matrixOracle Atop Btop)).1 ih jh = true := hok
      rwa [hfst_eq] at h1
    have hcap_all : ∀ off : Fin 7, (falsePosList A' B' C' p ih jh off).length ≤ cap :=
      (hok_iff ih jh).mp hok_ij
    set Ax : Fin (h * d) → Fin s → Fin p := fun i' k =>
      ⟨(A' (grpIdx i') k % (p : ℤ)).toNat, by
        have h0 := Int.emod_nonneg (A' (grpIdx i') k) (by omega : (p : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos (A' (grpIdx i') k) (by omega : (0 : ℤ) < p)
        omega⟩
    set Bx : Fin s → Fin (h * d) → Fin p := fun k j' =>
      ⟨(B' k (grpIdx j') % (p : ℤ)).toNat, by
        have h0 := Int.emod_nonneg (B' k (grpIdx j')) (by omega : (p : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos (B' k (grpIdx j')) (by omega : (0 : ℤ) < p)
        omega⟩
    set fullC := (bivarPolyMulProg (n₁ := h * d) (n₂ := s) (n₃ := h * d)
      (h * d) s (h * d) p (4 * L) Ax A'' Bx B'').eval (matrixOracle Atop Btop)
    have hdiff_nonzero : ∀ (off : Fin 7) (ty : Fin (4 * L)),
        let rx : Fin p := ⟨((C' ih jh + offToInt off) % (p : ℤ)).toNat, by
          have h0 := Int.emod_nonneg (C' ih jh + offToInt off) (by omega : (p : ℤ) ≠ 0)
          have h1 := Int.emod_lt_of_pos (C' ih jh + offToInt off) (by omega : (0 : ℤ) < p)
          omega⟩
        let fl := falsePosList A' B' C' p ih jh off
        let Afp : Fin d → Fin cap → Option ℕ := fun il' idx =>
          (fl[idx.val]?).map fun k => (A'' (flatIdx ih il') k).val
        let Bfp : Fin cap → Fin d → Option ℕ := fun idx jl' =>
          (fl[idx.val]?).map fun k => (B'' k (flatIdx jh jl')).val
        let fpVal := (polyEvalMulProg (n₁ := h * d) (n₂ := s) (n₃ := h * d)
          d cap d (4 * L) Afp Bfp).eval (matrixOracle Atop Btop) il jl ty
        (fullC i j rx ty ≠ fpVal) ↔
          ∃ k : Fin s, A' ih k + B' k jh = C' ih jh + offToInt off ∧
            (A'' i k).val + (B'' k j).val = ty.val := by
      intro off ty rx fl Afp Bfp fpVal
      have hfull := eval_bivarPolyMulProg Atop Btop (by omega) (by omega) Ax A'' Bx B''
        hboundY i j rx ty
      have hfp_bound : ∀ il' idx jl' a b, Afp il' idx = some a → Bfp idx jl' = some b →
          a + b < 4 * L := by
        intro il' idx jl' a b ha hb
        obtain ⟨k1, hk1, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨k2, hk2, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hk : k1 = k2 := Option.some.inj (hk1.symm.trans hk2)
        subst hk
        exact hboundY _ k1 _
      have hfp := eval_polyEvalMulProg Atop Btop (by omega) Afp Bfp hfp_bound il jl ty
      set S_full : Finset (Fin s) := Finset.univ.filter fun k : Fin s =>
        ((Ax i k).val + (Bx k j).val) % p = rx.val ∧ (A'' i k).val + (B'' k j).val = ty.val
      set S_fp_idx : Finset (Fin cap) := Finset.univ.filter fun idx : Fin cap =>
        (Afp il idx).bind (fun a => (Bfp idx jl).map (fun b => a + b)) = some ty.val
      set S_fp_k : Finset (Fin s) := Finset.univ.filter fun k : Fin s =>
        k ∈ fl ∧ (A'' i k).val + (B'' k j).val = ty.val
      have hcard_fp : S_fp_idx.card = S_fp_k.card := by
        have hfl_nodup : fl.Nodup := List.Nodup.filter _ (List.nodup_finRange s)
        have hfl_len : fl.length ≤ cap := hcap_all off
        refine Finset.card_bij (fun idx _ =>
          match fl[idx.val]? with | some k => k | none => ⟨0, hs⟩) ?_ ?_ ?_
        · intro idx hidx
          simp only [S_fp_idx, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.bind_eq_some_iff, Option.map_eq_some_iff] at hidx
          obtain ⟨a, ha, b, hb, hab⟩ := hidx
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ha
          obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hb
          have : k = k' := Option.some.inj (hk.symm.trans hk')
          subst this
          simp only [hk, S_fp_k, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨List.mem_of_getElem? hk, ?_⟩
          simpa [ih, il, jh, jl, flatIdx_grpIdx_locIdx] using hab
        · intro idx1 h1 idx2 h2 heq
          simp only [S_fp_idx, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1 h2
          obtain ⟨a1, ha1, _⟩ := h1
          obtain ⟨a2, ha2, _⟩ := h2
          obtain ⟨k1, hk1, _⟩ := Option.map_eq_some_iff.mp ha1
          obtain ⟨k2, hk2, _⟩ := Option.map_eq_some_iff.mp ha2
          simp only [hk1, hk2] at heq
          subst heq
          have hlt1 : idx1.val < fl.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hk1
            cases hk1
          have hlt2 : idx2.val < fl.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hk2
            cases hk2
          rw [List.getElem?_eq_getElem hlt1] at hk1
          rw [List.getElem?_eq_getElem hlt2] at hk2
          have hget : fl[idx1.val] = fl[idx2.val] :=
            (Option.some.inj hk1).trans (Option.some.inj hk2).symm
          have hval := (List.Nodup.getElem_inj_iff hfl_nodup).mp hget
          exact Fin.ext hval
        · intro k hk
          simp only [S_fp_k, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hk.1
          refine ⟨⟨m, by omega⟩, ?_, ?_⟩
          · simp only [S_fp_idx, Finset.mem_filter, Finset.mem_univ, true_and,
              Option.bind_eq_some_iff, Option.map_eq_some_iff]
            refine ⟨(A'' i k).val, ?_, (B'' k j).val, ?_, hk.2⟩
            · dsimp only [Afp]
              rw [List.getElem?_eq_getElem hm_lt, hm_eq, Option.map_some,
                flatIdx_grpIdx_locIdx hd i]
            · dsimp only [Bfp]
              rw [List.getElem?_eq_getElem hm_lt, hm_eq, Option.map_some,
                flatIdx_grpIdx_locIdx hd j]
          · simp [List.getElem?_eq_getElem hm_lt, hm_eq]
      have hmod_iff : ∀ k : Fin s,
          ((Ax i k).val + (Bx k j).val) % p = rx.val ↔
            (p : ℤ) ∣ (A' ih k + B' k jh - (C' ih jh + offToInt off)) := by
        intro k
        have hAx : ((Ax i k).val : ℤ) = A' ih k % (p : ℤ) := by
          dsimp only [Ax, ih]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hBx : ((Bx k j).val : ℤ) = B' k jh % (p : ℤ) := by
          dsimp only [Bx, jh]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hrx : ((rx.val : ℤ)) = (C' ih jh + offToInt off) % (p : ℤ) := by
          dsimp only [rx]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hZ : ((((Ax i k).val + (Bx k j).val) % p : ℕ) : ℤ) =
            (A' ih k + B' k jh) % (p : ℤ) := by
          rw [Int.natCast_emod, Nat.cast_add, hAx, hBx]
          simp [Int.add_emod]
        constructor
        · intro heq
          have heqZ : (A' ih k + B' k jh) % (p : ℤ) = (C' ih jh + offToInt off) % (p : ℤ) := by
            rw [← hZ, ← hrx, heq]
          exact (Int.modEq_iff_dvd.mp heqZ.symm)
        · intro hdvd
          have hmeq : (C' ih jh + offToInt off) % (p : ℤ) = (A' ih k + B' k jh) % (p : ℤ) :=
            Int.modEq_iff_dvd.mpr hdvd
          have heqZ : ((((Ax i k).val + (Bx k j).val) % p : ℕ) : ℤ) = (rx.val : ℤ) := by
            rw [hZ, hrx, hmeq]
          exact_mod_cast heqZ
      have hsub : S_fp_k ⊆ S_full := by
        intro k hk
        simp only [S_fp_k, S_full, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hmem : k ∈ falsePosList A' B' C' p ih jh off := hk.1
        simp only [falsePosList, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hmem
        exact ⟨(hmod_iff k).mpr hmem.2, hk.2⟩
      have hne_iff : fullC i j rx ty ≠ fpVal ↔ (S_full \ S_fp_k).Nonempty := by
        rw [show fullC i j rx ty = (S_full.card : ℂ) from hfull,
          show fpVal = (S_fp_idx.card : ℂ) from hfp, hcard_fp, ne_eq, Nat.cast_inj]
        constructor
        · intro hne
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hne (congrArg Finset.card (Finset.Subset.antisymm hemp hsub))
        · intro hne heq
          have hzero : (S_full \ S_fp_k).card = 0 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, heq, Nat.sub_self]
          exact (Finset.card_pos.mpr hne).ne' hzero
      rw [hne_iff]
      constructor
      · rintro ⟨k, hk⟩
        rw [Finset.mem_sdiff] at hk
        simp only [S_full, S_fp_k, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hdvd := (hmod_iff k).mp hk.1.1
        have hnot_fp : k ∉ fl := fun hmem => hk.2 ⟨hmem, hk.1.2⟩
        simp only [fl, falsePosList, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, not_and] at hnot_fp
        have heq : A' ih k + B' k jh = C' ih jh + offToInt off := by
          by_contra hne
          exact hnot_fp hne hdvd
        exact ⟨k, heq, hk.1.2⟩
      · rintro ⟨k, heq, hty⟩
        refine ⟨k, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hmod_iff k).mpr ?_, hty⟩
          rw [heq, sub_self]; exact dvd_zero _
        · simp only [S_fp_k, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hmem
          simp only [fl, falsePosList, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hmem
          exact absurd heq hmem.1
    have hfpBlock_get : ∀ off : Fin 7,
        let blockPairs := (List.finRange h).flatMap fun a => (List.finRange h).map fun b => (a, b)
        let fpBlockRes := (runMatrixProgList (blockPairs.map fun ij =>
          if blockOk ij.1 ij.2 then
            runMatrixProgList ((List.finRange 7).map fun off' =>
              let fl := falsePosList A' B' C' p ij.1 ij.2 off'
              polyEvalMulProg d cap d (4 * L)
                (fun il' idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il') k).val)
                (fun idx jl' => (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl')).val))
          else pure [])).eval (matrixOracle Atop Btop)
        ((fpBlockRes.getD (ih.val * h + jh.val) []).getD off.val (fun _ _ _ => 0)) il jl =
          (polyEvalMulProg (n₁ := h * d) (n₂ := s) (n₃ := h * d) d cap d (4 * L)
            (fun il' idx => ((falsePosList A' B' C' p ih jh off)[idx.val]?).map fun k =>
              (A'' (flatIdx ih il') k).val)
            (fun idx jl' => ((falsePosList A' B' C' p ih jh off)[idx.val]?).map fun k =>
              (B'' k (flatIdx jh jl')).val)).eval (matrixOracle Atop Btop) il jl := by
      intro off
      have hidx := getElem_flatMap_finRange ih jh
      simp only [eval_runMatrixProgList, List.map_map, List.getD_eq_getElem?_getD,
        List.getElem?_map, hidx.2, Option.map_some, Option.getD_some, Function.comp_apply,
        hok_ij, ↓reduceIte, List.getElem?_eq_getElem (by simp : off.val < (List.finRange 7).length),
        List.getElem_finRange, Fin.cast_mk, Fin.eta]
    set c_true : ℤ := minPlusMulInt A B i j
    set cand : Fin 7 × Fin (4 * L) → WithTop ℤ := fun ot =>
      let rx : Fin p := ⟨((C' ih jh + offToInt ot.1) % (p : ℤ)).toNat, by
        have h0 := Int.emod_nonneg (C' ih jh + offToInt ot.1) (by omega : (p : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos (C' ih jh + offToInt ot.1) (by omega : (0 : ℤ) < p)
        omega⟩
      let fl := falsePosList A' B' C' p ih jh ot.1
      let fpVal := (polyEvalMulProg (n₁ := h * d) (n₂ := s) (n₃ := h * d) d cap d (4 * L)
        (fun il' idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ih il') k).val)
        (fun idx jl' => (fl[idx.val]?).map fun k => (B'' k (flatIdx jh jl')).val)).eval
        (matrixOracle Atop Btop) il jl ot.2
      if fullC i j rx ot.2 ≠ fpVal then
        (((L : ℤ) * (C' ih jh + offToInt ot.1) + (ot.2.val : ℤ) : ℤ) : WithTop ℤ)
      else ⊤
    have hinf_eq :
        (Finset.univ : Finset (Fin 7 × Fin (4 * L))).inf cand = (c_true : WithTop ℤ) := by
      apply le_antisymm
      · obtain ⟨k_w, hk_w⟩ := exists_minPlusMulInt_eq A B i j
        have hC_ge : (L : ℤ) * C' ih jh ≤ c_true := by
          have h1 : C' ih jh ≤ A' ih k_w + B' k_w jh :=
            Finset.inf'_le (f := fun k => A' ih k + B' k jh) (Finset.mem_univ k_w)
          have hA1 := (hA''_eq i k_w).1
          have hB1 := (hB''_eq k_w j).1
          have : A i k_w + B k_w j = (L : ℤ) * (A' ih k_w + B' k_w jh) +
              ((A'' i k_w).val : ℤ) + ((B'' k_w j).val : ℤ) := by dsimp only [ih, jh]; linarith
          nlinarith
        have hC_lt : c_true < (L : ℤ) * C' ih jh + 4 * (L : ℤ) := by
          obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' hne_s (fun k => A' ih k + B' k jh)
          have hle := minPlusMulInt_le A B i k0 j
          have hA1 := (hA''_eq i k0).1; have hA2 := (hA''_eq i k0).2
          have hB1 := (hB''_eq k0 j).1; have hB2 := (hB''_eq k0 j).2
          have hC0 : C' ih jh = A' ih k0 + B' k0 jh := hk0
          have : A i k0 + B k0 j = (L : ℤ) * C' ih jh +
              ((A'' i k0).val : ℤ) + ((B'' k0 j).val : ℤ) := by
            rw [hC0]; dsimp only [ih, jh]; linarith
          dsimp only [c_true]
          omega
        set r_w : ℤ := A' ih k_w + B' k_w jh - C' ih jh
        have hr_bounds : -3 ≤ r_w ∧ r_w ≤ 3 := by
          have hA1 := (hA''_eq i k_w).1; have hA2 := (hA''_eq i k_w).2
          have hB1 := (hB''_eq k_w j).1; have hB2 := (hB''_eq k_w j).2
          have hdecomp : (L : ℤ) * r_w =
              (c_true - (L : ℤ) * C' ih jh) -
                (((A'' i k_w).val : ℤ) + ((B'' k_w j).val : ℤ)) := by
            dsimp only [r_w, c_true, ih, jh]; linarith
          have hlo : -4 * (L : ℤ) < (L : ℤ) * r_w := by omega
          have hhi : (L : ℤ) * r_w < 4 * (L : ℤ) := by omega
          have hLpos : (0 : ℤ) < L := by exact_mod_cast hL
          constructor <;> nlinarith
        let off_w : Fin 7 := ⟨(r_w + 3).toNat, by omega⟩
        let ty_w : Fin (4 * L) := ⟨(A'' i k_w).val + (B'' k_w j).val, hboundY i k_w j⟩
        have hoff_w : offToInt off_w = r_w := by dsimp only [offToInt, off_w]; omega
        have hne_w := (hdiff_nonzero off_w ty_w).mpr
          ⟨k_w, by dsimp only [r_w] at hoff_w; linarith, rfl⟩
        refine (Finset.inf_le (Finset.mem_univ (off_w, ty_w))).trans ?_
        dsimp only [cand]
        rw [ite_eq_left hne_w]
        apply le_of_eq
        congr 1
        have hA1 := (hA''_eq i k_w).1
        have hB1 := (hB''_eq k_w j).1
        dsimp only [c_true, ty_w]
        rw [hoff_w]
        dsimp only [r_w, ih, jh]
        push_cast
        linarith
      · rw [Finset.le_inf_iff]
        intro ot _
        dsimp only [cand]
        split_ifs with hne
        · obtain ⟨k, hkeq, hty⟩ := (hdiff_nonzero ot.1 ot.2).mp hne
          have hle := minPlusMulInt_le A B i k j
          have hA1 := (hA''_eq i k).1
          have hB1 := (hB''_eq k j).1
          have hsum : A i k + B k j = (L : ℤ) * (C' ih jh + offToInt ot.1) + (ot.2.val : ℤ) := by
            have htyZ : ((A'' i k).val : ℤ) + ((B'' k j).val : ℤ) = (ot.2.val : ℤ) := by
              exact_mod_cast hty
            have hmul : (L : ℤ) * (C' ih jh + offToInt ot.1) =
                (L : ℤ) * A' ih k + (L : ℤ) * B' k jh := by
              rw [← hkeq, mul_add]
            dsimp only [ih, jh] at hmul ⊢
            linarith
          exact WithTop.coe_le_coe.mpr (by dsimp only [c_true]; linarith)
        · exact le_top
    have heval : ((singlePrimePassProg h d s L q p hd (by omega) A' B' C' A'' B'').eval
        (matrixOracle Atop Btop)).2 i j =
        match (Finset.univ : Finset (Fin 7 × Fin (4 * L))).inf cand with
        | ⊤ => (L : ℤ) * C' ih jh
        | (z : ℤ) => z := by
      simp only [singlePrimePassProg, FreeM.eval_bind, FreeM.eval_pure, Matrix.of_apply]
      congr 1
      refine Finset.inf_congr rfl fun ot _ => ?_
      dsimp only [cand]
      have hfp_eq := congrFun (hfpBlock_get ot.1) ot.2
      change (if fullC i j _ ot.2 ≠ _ then _ else ⊤) = _
      rw [hfp_eq]
    rw [heval, hinf_eq]

private theorem singlePrimePassProg_cost_le {h d s L q p : ℕ}
    (hh : 1 ≤ h) (hd : 1 ≤ d) (hs : 1 ≤ s) (hL : 1 ≤ L) (hp : 1 ≤ p)
    (Atop : Matrix (Fin (h * d)) (Fin s) (WithTop ℤ))
    (Btop : Matrix (Fin s) (Fin (h * d)) (WithTop ℤ))
    (A' : Matrix (Fin h) (Fin s) ℤ) (B' : Matrix (Fin s) (Fin h) ℤ)
    (C' : Matrix (Fin h) (Fin h) ℤ)
    (A'' : Fin (h * d) → Fin s → Fin (4 * L))
    (B'' : Fin s → Fin (h * d) → Fin (4 * L)) :
    let cap := max 1 ((s + q - 1) / q)
    (singlePrimePassProg h d s L q p hd hp A' B' C' A'' B'').cost
      (matrixOracle Atop Btop) matrixWeight ≤
      10 * h * h * s +
      200 * p * L * (Nat.log 2 (4 * p * L + 2) + 1) * rectMatMulSize ℂ (h * d) s (h * d) +
      200 * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * rectMatMulSize ℂ d cap d := by
  set cap := max 1 ((s + q - 1) / q)
  have hhd : 1 ≤ h * d := Nat.mul_pos hh hd
  have hcap1 : 1 ≤ cap := le_max_left _ _
  have hio_big := io_le_five_mul_rectMatMulSize (K := ℂ) hhd hs hhd
  have hio_sm := io_le_five_mul_rectMatMulSize (K := ℂ) hd hcap1 hd
  set R_big := rectMatMulSize ℂ (h * d) s (h * d)
  set R_sm := rectMatMulSize ℂ d cap d
  simp only [singlePrimePassProg, FreeM.cost_bind, FreeM.cost_pure, cost_bivarPolyMulProg,
    cost_matrixCharge, cost_runMatrixProgList, List.map_map, add_zero]
  set blockPairs := (List.finRange h).flatMap fun a => (List.finRange h).map fun b => (a, b)
  have hlen_bp : blockPairs.length = h * h := by
    simp only [blockPairs, List.length_flatMap, List.length_map, List.length_finRange]
    have hrep : (List.finRange h).map (fun _ : Fin h => h) = List.replicate h h := by
      apply List.ext_getElem (by simp)
      intro _ _ _; simp
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hper_block : ∀ ij : Fin h × Fin h,
      ((if ((List.finRange 7).all fun off =>
          decide ((falsePosList A' B' C' p ij.1 ij.2 off).length ≤ cap)) then
          runMatrixProgList ((List.finRange 7).map fun off =>
            let fl := falsePosList A' B' C' p ij.1 ij.2 off
            polyEvalMulProg d cap d (4 * L)
              (fun il idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il) k).val)
              (fun idx jl => (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl)).val))
        else pure []).cost (matrixOracle Atop Btop) matrixWeight) ≤
      7 * (4 * L * R_sm + 4 * L * (d * cap + cap * d + d * d) * (Nat.log 2 (4 * L + 2) + 1)) := by
    intro ij
    split_ifs
    · simp only [cost_runMatrixProgList, List.map_map]
      have hrep : (List.finRange 7).map
          ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘ fun off =>
            let fl := falsePosList A' B' C' p ij.1 ij.2 off
            polyEvalMulProg d cap d (4 * L)
              (fun il idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il) k).val)
              (fun idx jl => (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl)).val)) =
          List.replicate 7 (4 * L * R_sm +
            4 * L * (d * cap + cap * d + d * d) * (Nat.log 2 (4 * L + 2) + 1)) := by
        apply List.ext_getElem (by simp)
        intro idx _ _
        simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
        exact cost_polyEvalMulProg Atop Btop _ _
      rw [hrep, List.sum_replicate, smul_eq_mul]
    · simp
  have hsum_blocks : (blockPairs.map
      ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘
      fun ij => if ((List.finRange 7).all fun off =>
          decide ((falsePosList A' B' C' p ij.1 ij.2 off).length ≤ cap)) then
          runMatrixProgList ((List.finRange 7).map fun off =>
            let fl := falsePosList A' B' C' p ij.1 ij.2 off
            polyEvalMulProg d cap d (4 * L)
              (fun il idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il) k).val)
              (fun idx jl => (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl)).val))
        else pure [])).sum ≤
      h * h * (7 * (4 * L * R_sm +
        4 * L * (d * cap + cap * d + d * d) * (Nat.log 2 (4 * L + 2) + 1))) := by
    have hle_list : ∀ (l : List (Fin h × Fin h)) (f : Fin h × Fin h → ℕ) (B : ℕ),
        (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
      intro l f B hf
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hx := hf x List.mem_cons_self
        have hxs := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
        omega
    have h1 := hle_list blockPairs _ _ fun x _ => hper_block x
    rwa [hlen_bp] at h1
  set lgBig := Nat.log 2 (4 * p * L + 2) + 1
  set lgSm := Nat.log 2 (4 * L + 2) + 1
  set X := p * L * lgBig * R_big
  set Y := h * h * L * lgSm * R_sm
  set Z := h * h * s
  have hlgBig1 : 1 ≤ lgBig := Nat.succ_pos _
  have hlgSm1 : 1 ≤ lgSm := Nat.succ_pos _
  have hlgEq : Nat.log 2 (p * (4 * L) + 2) + 1 = lgBig := by
    dsimp only [lgBig]; congr 2; ring
  have hRbig_ge : h * d * (h * d) ≤ 5 * R_big := by omega
  have h1 : p * (4 * L) * R_big ≤ 4 * X := by
    dsimp only [X]
    calc p * (4 * L) * R_big = 4 * (p * L * 1 * R_big) := by ring
      _ ≤ 4 * (p * L * lgBig * R_big) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right R_big (Nat.mul_le_mul_left (p * L) hlgBig1))
  have h2 : p * (4 * L) * (h * d * s + s * (h * d) + h * d * (h * d)) *
      (Nat.log 2 (p * (4 * L) + 2) + 1) ≤ 20 * X := by
    rw [hlgEq]
    dsimp only [X]
    calc p * (4 * L) * (h * d * s + s * (h * d) + h * d * (h * d)) * lgBig
        ≤ p * (4 * L) * (5 * R_big) * lgBig :=
          Nat.mul_le_mul_right lgBig (Nat.mul_le_mul_left (p * (4 * L)) hio_big)
      _ = 20 * (p * L * lgBig * R_big) := by ring
  have h3 : 30 * h * d * h * d * L + 1 ≤ 151 * X := by
    have hRbig1 : 1 ≤ R_big := by nlinarith
    have h30 : 30 * h * d * h * d * L ≤ 150 * L * R_big := by
      have : 30 * h * d * h * d * L = 30 * L * (h * d * (h * d)) := by ring
      rw [this]
      calc 30 * L * (h * d * (h * d)) ≤ 30 * L * (5 * R_big) :=
            Nat.mul_le_mul_left (30 * L) hRbig_ge
        _ = 150 * L * R_big := by ring
    have h150 : 150 * L * R_big ≤ 150 * X := by
      have : 1 ≤ p * lgBig := Nat.mul_pos hp hlgBig1
      dsimp only [X]
      calc 150 * L * R_big = 1 * (150 * L * R_big) := by ring
        _ ≤ (p * lgBig) * (150 * L * R_big) := Nat.mul_le_mul_right _ this
        _ = 150 * (p * L * lgBig * R_big) := by ring
    have h1le : 1 ≤ X := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hL) hlgBig1) hRbig1
    omega
  have h4 : h * h * (7 * (4 * L * R_sm + 4 * L * (d * cap + cap * d + d * d) * lgSm)) ≤
      200 * Y := by
    set W := L * lgSm * R_sm
    have ha : 4 * L * R_sm ≤ 4 * W := by
      dsimp only [W]
      calc 4 * L * R_sm = 4 * (L * 1 * R_sm) := by ring
        _ ≤ 4 * (L * lgSm * R_sm) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right R_sm (Nat.mul_le_mul_left L hlgSm1))
    have hb : 4 * L * (d * cap + cap * d + d * d) * lgSm ≤ 20 * W := by
      dsimp only [W]
      calc 4 * L * (d * cap + cap * d + d * d) * lgSm
          ≤ 4 * L * (5 * R_sm) * lgSm :=
            Nat.mul_le_mul_right lgSm (Nat.mul_le_mul_left (4 * L) hio_sm)
        _ = 20 * (L * lgSm * R_sm) := by ring
    have h7 : 7 * (4 * L * R_sm + 4 * L * (d * cap + cap * d + d * d) * lgSm) ≤ 168 * W := by
      omega
    calc h * h * (7 * (4 * L * R_sm + 4 * L * (d * cap + cap * d + d * d) * lgSm))
        ≤ h * h * (168 * W) := Nat.mul_le_mul_left (h * h) h7
      _ = 168 * Y := by dsimp only [Y, W]; ring
      _ ≤ 200 * Y := by omega
  have h5 : 8 * h * h * s + 1 ≤ 10 * Z := by
    have h8 : 8 * h * h * s = 8 * Z := by dsimp only [Z]; ring
    have h1Z : 1 ≤ Z := Nat.mul_pos (Nat.mul_pos hh hh) hs
    omega
  have hsum_blocks' : (blockPairs.map
      ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘
      fun ij => if ((List.finRange 7).all fun off =>
          decide ((falsePosList A' B' C' p ij.1 ij.2 off).length ≤ cap)) then
          runMatrixProgList ((List.finRange 7).map fun off =>
            let fl := falsePosList A' B' C' p ij.1 ij.2 off
            polyEvalMulProg d cap d (4 * L)
              (fun il idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il) k).val)
              (fun idx jl => (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl)).val))
        else pure [])).sum ≤ 200 * Y := hsum_blocks.trans h4
  have hgoal_eq : 10 * h * h * s + 200 * p * L * (Nat.log 2 (4 * p * L + 2) + 1) * R_big +
      200 * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * R_sm = 10 * Z + 200 * X + 200 * Y := by
    dsimp only [X, Y, Z, lgBig, lgSm]; ring
  change (p * (4 * L) * R_big + p * (4 * L) * (h * d * s + s * (h * d) + h * d * (h * d)) *
      (Nat.log 2 (p * (4 * L) + 2) + 1)) +
      ((8 * h * h * s + 1) +
        ((blockPairs.map ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘
          fun ij => if ((List.finRange 7).all fun off =>
              decide ((falsePosList A' B' C' p ij.1 ij.2 off).length ≤ cap)) then
              runMatrixProgList ((List.finRange 7).map fun off =>
                let fl := falsePosList A' B' C' p ij.1 ij.2 off
                polyEvalMulProg d cap d (4 * L)
                  (fun il idx => (fl[idx.val]?).map fun k => (A'' (flatIdx ij.1 il) k).val)
                  (fun idx jl => (fl[idx.val]?).map fun k => (B'' k (flatIdx ij.2 jl)).val))
            else pure [])).sum + (30 * h * d * h * d * L + 1))) ≤
      10 * h * h * s + 200 * p * L * (Nat.log 2 (4 * p * L + 2) + 1) * R_big +
        200 * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * R_sm
  rw [hgoal_eq]
  omega

/-- Markov bound on the number of primes `p ∈ primeWindowSet q U` that fail the false-positive cap
for a fixed block pair `(ih, jh)`. -/
private theorem card_badPrimes_le_half {h d s L q U : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (A : Matrix (Fin (h * d)) (Fin s) ℤ) (B : Matrix (Fin s) (Fin (h * d)) ℤ)
    (hUA : ∀ i k, |A i k| ≤ U) (hUB : ∀ k j, |B k j| ≤ U)
    (ih jh : Fin h) :
    let hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let A' : Matrix (Fin h) (Fin s) ℤ := Matrix.of fun ih' k =>
      (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih' t) k) / (L : ℤ)
    let B' : Matrix (Fin s) (Fin h) ℤ := Matrix.of fun k jh' =>
      (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh' t)) / (L : ℤ)
    let C' : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun ih' jh' =>
      Finset.univ.inf' hne_s fun k : Fin s => A' ih' k + B' k jh'
    let Q := primeWindowSet q U
    let cap := max 1 ((s + q - 1) / q)
    2 * (Q.filter fun p => ∃ off : Fin 7, cap < (falsePosList A' B' C' p ih jh off).length).card ≤
      Q.card := by
  classical
  set hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  set A' : Matrix (Fin h) (Fin s) ℤ := Matrix.of fun ih' k =>
    (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih' t) k) / (L : ℤ)
  set B' : Matrix (Fin s) (Fin h) ℤ := Matrix.of fun k jh' =>
    (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh' t)) / (L : ℤ)
  set C' : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun ih' jh' =>
    Finset.univ.inf' hne_s fun k : Fin s => A' ih' k + B' k jh'
  set Q := primeWindowSet q U
  set cap := max 1 ((s + q - 1) / q)
  set Bad := Q.filter fun p => ∃ off : Fin 7, cap < (falsePosList A' B' C' p ih jh off).length
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (primeWindowSet_mem_spec hp).1
  have hA'_abs : ∀ ih' k, |A' ih' k| ≤ U := by
    intro ih' k
    obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_eq_inf' hne_d (fun t : Fin d => A (flatIdx ih' t) k)
    have hU := hUA (flatIdx ih' t0) k
    have hval : A' ih' k = A (flatIdx ih' t0) k / (L : ℤ) := by
      change (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih' t) k) / (L : ℤ) = _
      rw [ht0]
    rw [hval]
    have h1 : (L : ℤ) * (A (flatIdx ih' t0) k / (L : ℤ)) + A (flatIdx ih' t0) k % (L : ℤ) =
        A (flatIdx ih' t0) k := Int.mul_ediv_add_emod _ _
    have h2 := Int.emod_nonneg (A (flatIdx ih' t0) k) (by omega : (L : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (A (flatIdx ih' t0) k) (by omega : (0 : ℤ) < L)
    have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hL
    have habs := abs_le.mp hU
    rw [abs_le]
    constructor <;> nlinarith
  have hB'_abs : ∀ k jh', |B' k jh'| ≤ U := by
    intro k jh'
    obtain ⟨t0, -, ht0⟩ := Finset.exists_mem_eq_inf' hne_d (fun t : Fin d => B k (flatIdx jh' t))
    have hU := hUB k (flatIdx jh' t0)
    have hval : B' k jh' = B k (flatIdx jh' t0) / (L : ℤ) := by
      change (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh' t)) / (L : ℤ) = _
      rw [ht0]
    rw [hval]
    have h1 : (L : ℤ) * (B k (flatIdx jh' t0) / (L : ℤ)) + B k (flatIdx jh' t0) % (L : ℤ) =
        B k (flatIdx jh' t0) := Int.mul_ediv_add_emod _ _
    have h2 := Int.emod_nonneg (B k (flatIdx jh' t0)) (by omega : (L : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (B k (flatIdx jh' t0)) (by omega : (0 : ℤ) < L)
    have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hL
    have habs := abs_le.mp hU
    rw [abs_le]
    constructor <;> nlinarith
  have hC'_abs : |C' ih jh| ≤ 2 * (U : ℤ) := by
    obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' hne_s (fun k => A' ih k + B' k jh)
    have h1 := abs_le.mp (hA'_abs ih k0)
    have h2 := abs_le.mp (hB'_abs k0 jh)
    have hval : C' ih jh = A' ih k0 + B' k0 jh := hk0
    rw [hval, abs_le]
    omega
  set B_log := Nat.log 2 (4 * U + 10) + 1
  have hdouble : ∑ p ∈ Q, ∑ off : Fin 7, (falsePosList A' B' C' p ih jh off).length ≤
      7 * s * B_log := by
    have hlen_card : ∀ (p : ℕ) (off : Fin 7),
        (falsePosList A' B' C' p ih jh off).length =
          (Finset.univ.filter fun k : Fin s =>
            A' ih k + B' k jh ≠ C' ih jh + offToInt off ∧
            (p : ℤ) ∣ (A' ih k + B' k jh - (C' ih jh + offToInt off))).card := by
      intro p off
      have hnd : (falsePosList A' B' C' p ih jh off).Nodup :=
        List.Nodup.filter _ (List.nodup_finRange s)
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext k
      simp [falsePosList]
    simp_rw [hlen_card, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ off : Fin 7, ∑ p ∈ Q, ∑ k : Fin s,
            (if A' ih k + B' k jh ≠ C' ih jh + offToInt off ∧
                (p : ℤ) ∣ (A' ih k + B' k jh - (C' ih jh + offToInt off)) then 1 else 0)
        = ∑ off : Fin 7, ∑ k : Fin s,
            (Q.filter fun (p : ℕ) =>
              A' ih k + B' k jh ≠ C' ih jh + offToInt off ∧
              (p : ℤ) ∣ (A' ih k + B' k jh - (C' ih jh + offToInt off))).card := by
          refine Finset.sum_congr rfl fun off _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _off : Fin 7, ∑ _k : Fin s, B_log := by
          refine Finset.sum_le_sum fun off _ => Finset.sum_le_sum fun k _ => ?_
          by_cases hne : A' ih k + B' k jh = C' ih jh + offToInt off
          · simp [hne]
          · set diff : ℤ := A' ih k + B' k jh - (C' ih jh + offToInt off)
            have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne
            have hfilt : (Q.filter fun (p : ℕ) =>
                A' ih k + B' k jh ≠ C' ih jh + offToInt off ∧ (p : ℤ) ∣ diff) =
                (Q.filter fun (p : ℕ) => (p : ℤ) ∣ diff) := by
              ext p; simp [hne]
            rw [hfilt]
            have hcoll := Nat.card_filter_prime_dvd_le_log hQprime hdiff_ne
            have hnatabs : diff.natAbs ≤ 4 * U + 10 := by
              have h1 := abs_le.mp (hA'_abs ih k)
              have h2 := abs_le.mp (hB'_abs k jh)
              have h3 := abs_le.mp hC'_abs
              have h4 : -3 ≤ offToInt off ∧ offToInt off ≤ 3 := by
                dsimp only [offToInt]; omega
              have habs : |diff| ≤ 4 * (U : ℤ) + 10 := by
                dsimp only [diff]; rw [abs_le]; omega
              omega
            exact hcoll.trans ((Nat.log_mono_right hnatabs).trans (Nat.le_succ _))
      _ = 7 * s * B_log := by simp [Finset.sum_const, Fintype.card_fin]; ring
  have hmarkov : Bad.card * (cap + 1) ≤ 7 * s * B_log := by
    calc Bad.card * (cap + 1)
        = ∑ _p ∈ Bad, (cap + 1) := by simp [Finset.sum_const]
      _ ≤ ∑ p ∈ Bad, ∑ off : Fin 7, (falsePosList A' B' C' p ih jh off).length := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨_, off0, hoff0⟩ := Finset.mem_filter.mp hp
          have hle := Finset.single_le_sum (f := fun off : Fin 7 =>
            (falsePosList A' B' C' p ih jh off).length) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ off0)
          omega
      _ ≤ ∑ p ∈ Q, ∑ off : Fin 7, (falsePosList A' B' C' p ih jh off).length :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ Q)
      _ ≤ 7 * s * B_log := hdouble
  have hs_le : s ≤ q * cap := by
    have h1 : (s + q - 1) / q ≤ cap := le_max_right _ _
    have h2 : s ≤ q * ((s + q - 1) / q) := by
      have hdiv := Nat.div_add_mod (s + q - 1) q
      have hmod : (s + q - 1) % q < q := Nat.mod_lt _ hq
      omega
    exact h2.trans (Nat.mul_le_mul_left q h1)
  have hBad_le : Bad.card ≤ 7 * q * B_log := by
    have hmul : Bad.card * (cap + 1) ≤ (7 * q * B_log) * (cap + 1) := by
      calc Bad.card * (cap + 1) ≤ 7 * s * B_log := hmarkov
        _ ≤ 7 * (q * cap) * B_log := Nat.mul_le_mul_right B_log (Nat.mul_le_mul_left 7 hs_le)
        _ = (7 * q * B_log) * cap := by ring
        _ ≤ (7 * q * B_log) * (cap + 1) := Nat.mul_le_mul_left _ (Nat.le_succ cap)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos cap)
  have hQ_ge : 14 * q * B_log ≤ Q.card := primeWindowSet_card_ge q U
  have h2Bad : 2 * Bad.card ≤ 14 * q * B_log := by
    calc 2 * Bad.card ≤ 2 * (7 * q * B_log) := Nat.mul_le_mul_left 2 hBad_le
      _ = 14 * q * B_log := by ring
  exact h2Bad.trans hQ_ge

/-- **Lemma 3.4** (`lem:minplusgroups`, `main.tex:508-618`):
for `h, d, s, L, q ≥ 1`, entry bound `U`, and failure exponent `c_fail`, given integer matrices
`A ∈ ℤ^{(hd) × s}` and `B ∈ ℤ^{s × (hd)}` with entries in `[-U, U]` and within-group differences
bounded by `L`, the randomized program `minPlusGroupsProg h d s L q U c_fail`:
1. computes `minPlusMulInt A B` **exactly** with probability at least
   `1 - 1 / ((h + 1 : ℕ) : ℝ) ^ c_fail`, and
2. on **every** program `prog` in its support, has worst-case cost bounded by
   $\widetilde{O}((c_{\mathrm{fail}} + 1) \cdot (h^2 s + q L \cdot \mathrm{MM}(hd, s, hd) +
   h^2 L \cdot \mathrm{MM}(d, \lceil s / q \rceil, d)) \cdot \mathrm{polylog}(U, h, L, q))$. -/
theorem lem_minplusgroups {h d s L q U c_fail : ℕ}
    (hh : 1 ≤ h) (hd : 1 ≤ d) (hs : 1 ≤ s) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (A : Matrix (Fin (h * d)) (Fin s) ℤ) (B : Matrix (Fin s) (Fin (h * d)) ℤ)
    (hUA : ∀ i k, |A i k| ≤ U) (hUB : ∀ k j, |B k j| ≤ U)
    (hdiffA : ∀ (i i' : Fin (h * d)) (k : Fin s),
      i.val / d = i'.val / d → |A i k - A i' k| ≤ L)
    (hdiffB : ∀ (k : Fin s) (j j' : Fin (h * d)),
      j.val / d = j'.val / d → |B k j - B k j'| ≤ L) :
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    let P : PMF (MatrixProg (h * d) s (h * d) (Matrix (Fin (h * d)) (Fin (h * d)) ℤ)) :=
      minPlusGroupsProg h d s L q U c_fail
    let R := numPrimeRounds h c_fail
    let pMax := 2 * primeWindowHalf q U
    let cap := max 1 ((s + q - 1) / q)
    (1 - 1 / ((h + 1 : ℕ) : ℝ) ^ c_fail ≤
      (PMF.map (fun prog => prog.eval (matrixOracle (A.map WithTop.some) (B.map WithTop.some))) P
        (minPlusMulInt A B)).toReal) ∧
    (∀ prog ∈ P.support,
      prog.cost (matrixOracle (A.map WithTop.some) (B.map WithTop.some)) matrixWeight ≤
        (10 * R + 6) * h * h * s +
        (200 * R * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) + 40) *
          rectMatMulSize ℂ (h * d) s (h * d) +
        200 * R * h * h * L * (Nat.log 2 (4 * L + 2) + 1) *
          rectMatMulSize ℂ d cap d) := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set R := numPrimeRounds h c_fail
  set Q := primeWindowSet q U
  set Ω : Finset (Fin R → ℕ) := Fintype.piFinset fun _ : Fin R => Q
  have hΩ_ne : Ω.Nonempty := Fintype.piFinset_nonempty.mpr fun _ => primeWindowSet_nonempty q U
  set Atop := A.map WithTop.some
  set Btop := B.map WithTop.some
  set pMax := 2 * primeWindowHalf q U
  set cap := max 1 ((s + q - 1) / q)
  set hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  set A' : Matrix (Fin h) (Fin s) ℤ := Matrix.of fun ih k =>
    (Finset.univ.inf' hne_d fun t : Fin d => A (flatIdx ih t) k) / (L : ℤ)
  set B' : Matrix (Fin s) (Fin h) ℤ := Matrix.of fun k jh =>
    (Finset.univ.inf' hne_d fun t : Fin d => B k (flatIdx jh t)) / (L : ℤ)
  set C' : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun ih jh =>
    Finset.univ.inf' hne_s fun k : Fin s => A' ih k + B' k jh
  set A'' : Fin (h * d) → Fin s → Fin (4 * L) := fun i k =>
    ⟨min (A i k - (L : ℤ) * A' (grpIdx i) k).toNat (4 * L - 1), by omega⟩
  set B'' : Fin s → Fin (h * d) → Fin (4 * L) := fun k j =>
    ⟨min (B k j - (L : ℤ) * B' k (grpIdx j)).toNat (4 * L - 1), by omega⟩
  set Good : Finset (Fin R → ℕ) := Ω.filter fun ps =>
    ∀ ih jh : Fin h, ∃ r : Fin R, ∀ off : Fin 7,
      (falsePosList A' B' C' (ps r) ih jh off).length ≤ cap
  have hGood_exact : ∀ ps ∈ Good,
      (multiRoundGroupsProg h d s L q R ps).eval (matrixOracle Atop Btop) = minPlusMulInt A B := by
    intro ps hps_good
    obtain ⟨hps_Ω, hgood⟩ := Finset.mem_filter.mp hps_good
    have hps_mem : ∀ r : Fin R, ps r ∈ Q := Fintype.mem_piFinset.mp hps_Ω
    have hps7 : ∀ r : Fin R, 7 ≤ ps r := fun r => (primeWindowSet_mem_spec (hps_mem r)).2.1
    have hpos : 1 ≤ h ∧ 1 ≤ d ∧ 1 ≤ s ∧ 1 ≤ L ∧ ∀ r : Fin R, 1 ≤ ps r :=
      ⟨hh, hd, hs, hL, fun r => by have := hps7 r; omega⟩
    ext i j
    set ih := grpIdx i
    set jh := grpIdx j
    set rounds := (List.finRange R).map ((fun prog => prog.eval (matrixOracle Atop Btop)) ∘ fun r =>
      singlePrimePassProg h d s L q (ps r) hd (by have := hps7 r; omega) A' B' C' A'' B'')
    have hgoal_eq : (multiRoundGroupsProg h d s L q R ps).eval (matrixOracle Atop Btop) i j =
        match rounds.find? fun pair => pair.1 ih jh with
        | some pair => pair.2 i j
        | none => (L : ℤ) * C' ih jh := by
      simp only [multiRoundGroupsProg, FreeM.eval_bind, FreeM.eval_pure, eval_readMatrixA,
        eval_readMatrixB, dite_eq_left hpos, eval_runMatrixProgList,
        List.map_map, Matrix.of_apply]
      rfl
    rw [hgoal_eq]
    obtain ⟨r0, hr0⟩ := hgood ih jh
    have hex_round : ∃ pair ∈ rounds, pair.1 ih jh = true := by
      have hspec0 := singlePrimePassProg_block_exact (q := q) hd hs hL (hps7 r0) A B hdiffA hdiffB
      refine ⟨(singlePrimePassProg h d s L q (ps r0) hd (by have := hps7 r0; omega)
          A' B' C' A'' B'').eval (matrixOracle Atop Btop), ?_, (hspec0.1 ih jh).mpr hr0⟩
      exact List.mem_map.mpr ⟨r0, List.mem_finRange r0, rfl⟩
    obtain ⟨pair, hpair_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_round)
    have hpair_mem : pair ∈ rounds := List.mem_of_find?_eq_some hpair_find
    have hpair_ok : pair.1 ih jh = true :=
      List.find?_some (p := fun pair : (Fin h → Fin h → Bool) ×
        Matrix (Fin (h * d)) (Fin (h * d)) ℤ => pair.1 ih jh) hpair_find
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hpair_mem
    rw [hpair_find]
    have hspec := singlePrimePassProg_block_exact (q := q) hd hs hL (hps7 r) A B hdiffA hdiffB
    exact hspec.2 i j hpair_ok
  have hBad_count : 2 ^ R * (Ω \ Good).card ≤ h * h * Ω.card := by
    have hΩ_card : Ω.card = Q.card ^ R := by
      simp [Ω, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
    have hsub : Ω \ Good ⊆
        (Finset.univ : Finset (Fin h × Fin h)).biUnion fun ij =>
          Fintype.piFinset fun _ : Fin R =>
            Q.filter fun p => ∃ off : Fin 7,
              cap < (falsePosList A' B' C' p ij.1 ij.2 off).length := by
      intro ps hps
      rw [Finset.mem_sdiff] at hps
      have hps_Ω : ps ∈ Ω := hps.1
      have hnot : ¬ ∀ ih jh : Fin h, ∃ r : Fin R, ∀ off : Fin 7,
          (falsePosList A' B' C' (ps r) ih jh off).length ≤ cap := by
        intro hgood
        exact hps.2 (Finset.mem_filter.mpr ⟨hps_Ω, hgood⟩)
      push Not at hnot
      obtain ⟨ih, jh, hfail⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨(ih, jh), Finset.mem_univ _, ?_⟩
      refine Fintype.mem_piFinset.mpr fun r => ?_
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hps_Ω r, hfail r⟩
    have hle_sum : (Ω \ Good).card ≤
        ∑ ij : Fin h × Fin h,
          (Fintype.piFinset fun _ : Fin R =>
            Q.filter fun p =>
              ∃ off : Fin 7, cap < (falsePosList A' B' C' p ij.1 ij.2 off).length).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [hΩ_card]
    calc 2 ^ R * (Ω \ Good).card
        ≤ 2 ^ R * ∑ ij : Fin h × Fin h,
            (Fintype.piFinset fun _ : Fin R =>
              Q.filter fun p =>
                ∃ off : Fin 7, cap < (falsePosList A' B' C' p ij.1 ij.2 off).length).card :=
          Nat.mul_le_mul_left _ hle_sum
      _ = ∑ ij : Fin h × Fin h,
            (2 * (Q.filter fun p =>
              ∃ off : Fin 7, cap < (falsePosList A' B' C' p ij.1 ij.2 off).length).card) ^ R := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ij _ => ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.mul_pow]
      _ ≤ ∑ _ij : Fin h × Fin h, Q.card ^ R := by
          refine Finset.sum_le_sum fun ij _ => ?_
          exact Nat.pow_le_pow_left
            (card_badPrimes_le_half hd hs hL hq A B hUA hUB ij.1 ij.2) R
      _ = h * h * Q.card ^ R := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  constructor
  · have hprob_ge : ((Good.card : ENNReal) / (Ω.card : ENNReal)) ≤
        (PMF.map (fun prog => prog.eval (matrixOracle Atop Btop))
          (minPlusGroupsProg h d s L q U c_fail) (minPlusMulInt A B)) := by
      dsimp only [minPlusGroupsProg]
      rw [PMF.map_comp, PMF.map_apply]
      calc ((Good.card : ENNReal) / (Ω.card : ENNReal))
          = ∑ ps ∈ Good, (Ω.card : ENNReal)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ = ∑ ps ∈ Good,
              (if minPlusMulInt A B =
                  (multiRoundGroupsProg h d s L q R ps).eval (matrixOracle Atop Btop) then
                Cslib.Probability.PMF.uniformOfFinset Ω hΩ_ne ps else 0) := by
            refine Finset.sum_congr rfl fun ps hps => ?_
            have hΩ_ps : ps ∈ Ω := (Finset.mem_filter.mp hps).1
            rw [ite_eq_left (hGood_exact ps hps).symm, Cslib.Probability.PMF.uniformOfFinset_apply,
              ite_eq_left hΩ_ps]
        _ ≤ ∑' ps : Fin R → ℕ,
              (if minPlusMulInt A B =
                  (multiRoundGroupsProg h d s L q R ps).eval (matrixOracle Atop Btop) then
                Cslib.Probability.PMF.uniformOfFinset Ω hΩ_ne ps else 0) :=
            sum_le_tsum Good
        _ = _ := by
            refine tsum_congr fun ps => ?_
            by_cases h : minPlusMulInt A B =
                (multiRoundGroupsProg h d s L q R ps).eval (matrixOracle Atop Btop)
            · simp [h, Ω, R, Q]
            · simp [h, R]
    have hprob_le1 : (PMF.map (fun prog => prog.eval (matrixOracle Atop Btop))
        (minPlusGroupsProg h d s L q U c_fail) (minPlusMulInt A B)) ≤ 1 := PMF.coe_le_one _ _
    have hprob_ne_top : (PMF.map (fun prog => prog.eval (matrixOracle Atop Btop))
        (minPlusGroupsProg h d s L q U c_fail) (minPlusMulInt A B)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hprob_le1
    have htoReal : ((Good.card : ℝ) / (Ω.card : ℝ)) ≤
        (PMF.map (fun prog => prog.eval (matrixOracle Atop Btop))
          (minPlusGroupsProg h d s L q U c_fail) (minPlusMulInt A B)).toReal := by
      have h1 := ENNReal.toReal_mono hprob_ne_top hprob_ge
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h1
      exact h1
    have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hΩ_ne
    have hGood_sub : Good.card + (Ω \ Good).card = Ω.card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Ω)
    have h2R_ge : (h + 1) ^ (c_fail + 2) ≤ 2 ^ R := by
      have hbase : h + 1 < 2 ^ (Nat.log 2 (h + 2) + 1) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (h + 2)
        omega
      calc (h + 1) ^ (c_fail + 2)
          ≤ (2 ^ (Nat.log 2 (h + 2) + 1)) ^ (c_fail + 2) := Nat.pow_le_pow_left hbase.le _
        _ = 2 ^ ((Nat.log 2 (h + 2) + 1) * (c_fail + 2)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by
            dsimp only [R, numPrimeRounds]
            have : (Nat.log 2 (h + 2) + 1) * (c_fail + 2) =
                (c_fail + 2) * (Nat.log 2 (h + 2) + 1) := mul_comm _ _
            nlinarith)
    have hfail_nat : (h + 1) ^ c_fail * (Ω \ Good).card ≤ Ω.card := by
      have hhh : h * h ≤ (h + 1) ^ 2 := by nlinarith
      have hmul : (h + 1) ^ c_fail * (h + 1) ^ 2 = (h + 1) ^ (c_fail + 2) := (pow_add _ _ _).symm
      have h1 : (h + 1) ^ (c_fail + 2) * (Ω \ Good).card ≤ 2 ^ R * (Ω \ Good).card :=
        Nat.mul_le_mul_right _ h2R_ge
      have h2 : (h + 1) ^ c_fail * (Ω \ Good).card * (h + 1) ^ 2 ≤ Ω.card * (h + 1) ^ 2 := by
        calc (h + 1) ^ c_fail * (Ω \ Good).card * (h + 1) ^ 2
            = (h + 1) ^ (c_fail + 2) * (Ω \ Good).card := by rw [← hmul]; ring
          _ ≤ 2 ^ R * (Ω \ Good).card := h1
          _ ≤ h * h * Ω.card := hBad_count
          _ ≤ (h + 1) ^ 2 * Ω.card := Nat.mul_le_mul_right _ hhh
          _ = Ω.card * (h + 1) ^ 2 := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    have hfailR : ((Ω \ Good).card : ℝ) / (Ω.card : ℝ) ≤ 1 / ((h + 1 : ℕ) : ℝ) ^ c_fail := by
      have hhp : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) ^ c_fail := by positivity
      rw [div_le_div_iff₀ hΩ_pos hhp, one_mul, mul_comm]
      exact_mod_cast hfail_nat
    have hgoodR : (Good.card : ℝ) / (Ω.card : ℝ) = 1 - ((Ω \ Good).card : ℝ) / (Ω.card : ℝ) := by
      have hcast : (Good.card : ℝ) + ((Ω \ Good).card : ℝ) = (Ω.card : ℝ) := by
        exact_mod_cast hGood_sub
      field_simp
      linarith
    linarith
  · intro prog hprog
    dsimp only [minPlusGroupsProg] at hprog
    rw [PMF.mem_support_map_iff] at hprog
    obtain ⟨ps, hps_supp, rfl⟩ := hprog
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hps_supp
    have hps_mem : ∀ r : Fin R, ps r ∈ Q := Fintype.mem_piFinset.mp hps_supp
    have hps7 : ∀ r : Fin R, 7 ≤ ps r := fun r => (primeWindowSet_mem_spec (hps_mem r)).2.1
    have hps_lt : ∀ r : Fin R, ps r ≤ pMax := fun r => (primeWindowSet_mem_spec (hps_mem r)).2.2.le
    have hpos : 1 ≤ h ∧ 1 ≤ d ∧ 1 ≤ s ∧ 1 ≤ L ∧ ∀ r : Fin R, 1 ≤ ps r :=
      ⟨hh, hd, hs, hL, fun r => by have := hps7 r; omega⟩
    change (multiRoundGroupsProg h d s L q R ps).cost (matrixOracle Atop Btop) matrixWeight ≤ _
    simp only [multiRoundGroupsProg, FreeM.cost_bind, FreeM.cost_pure, cost_readMatrixA,
      cost_readMatrixB, eval_readMatrixA, eval_readMatrixB, dite_eq_left hpos, cost_matrixCharge,
      cost_runMatrixProgList, List.map_map, add_zero]
    have hhd : 1 ≤ h * d := Nat.mul_pos hh hd
    have hio_big := io_le_five_mul_rectMatMulSize (K := ℂ) hhd hs hhd
    set R_big := rectMatMulSize ℂ (h * d) s (h * d)
    set R_sm := rectMatMulSize ℂ d cap d
    have hper_round : ∀ r : Fin R,
        (singlePrimePassProg h d s L q (ps r) hd (by have := hps7 r; omega)
          A' B' C' A'' B'').cost (matrixOracle Atop Btop) matrixWeight ≤
        10 * h * h * s +
        200 * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) * R_big +
        200 * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * R_sm := by
      intro r
      have h1 := singlePrimePassProg_cost_le (q := q) (p := ps r) hh hd hs hL
        (by have := hps7 r; omega) Atop Btop A' B' C' A'' B''
      have hp_le := hps_lt r
      have hlog_le : Nat.log 2 (4 * ps r * L + 2) + 1 ≤ Nat.log 2 (4 * pMax * L + 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by nlinarith)) 1
      have hmul : 200 * ps r * L * (Nat.log 2 (4 * ps r * L + 2) + 1) * R_big ≤
          200 * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) * R_big := by
        refine Nat.mul_le_mul_right R_big ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 200 hp_le)) hlog_le
      exact h1.trans (Nat.add_le_add_right (Nat.add_le_add_left hmul _) _)
    have hsum_rounds : ((List.finRange R).map
        ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘ fun r =>
          singlePrimePassProg h d s L q (ps r) hd (by have := hps7 r; omega)
            A' B' C' A'' B'')).sum ≤
        R * (10 * h * h * s +
          200 * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) * R_big +
          200 * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * R_sm) := by
      have hle_list : ∀ (l : List (Fin R)) (f : Fin R → ℕ) (B : ℕ),
          (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
        intro l f B hf
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have hx := hf x List.mem_cons_self
          have hxs := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
          omega
      have h1 := hle_list (List.finRange R) _ _ fun r _ => hper_round r
      rw [List.length_finRange] at h1
      exact h1
    change h * d * s + (s * (h * d) + ((4 * h * d * s + 2 * h * h * s + 1) +
        ((List.finRange R).map
          ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘ fun r =>
            singlePrimePassProg h d s L q (ps r) hd (by have := hps7 r; omega)
              A' B' C' A'' B'')).sum)) ≤ _
    have hpre : h * d * s + s * (h * d) + (4 * h * d * s + 2 * h * h * s + 1) ≤
        6 * h * h * s + 40 * R_big := by
      have h4hds : h * d * s + s * (h * d) + 4 * h * d * s ≤ 6 * (h * d * s) := by ring_nf; omega
      have h6hds : 6 * (h * d * s) ≤ 30 * R_big := by omega
      have h1_le : 1 ≤ h * h * s := by nlinarith
      have h6 : 6 * h * h * s = 2 * h * h * s + 4 * (h * h * s) := by ring
      omega
    have hring1 : R * (10 * h * h * s +
        200 * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) * R_big +
        200 * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * R_sm) =
        10 * R * h * h * s +
        200 * R * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) * R_big +
        200 * R * h * h * L * (Nat.log 2 (4 * L + 2) + 1) * R_sm := by ring
    have hring2 : (10 * R + 6) * h * h * s = 10 * R * h * h * s + 6 * h * h * s := by ring
    have hring3 : (200 * R * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) + 40) * R_big =
        200 * R * pMax * L * (Nat.log 2 (4 * pMax * L + 2) + 1) * R_big + 40 * R_big := by ring
    omega

end CorrectnessAndCost

end Papers.arxiv_2511_04775
