module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.InterlacingUnitary

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Unbalanced and Balanced Quantum Weak Coin Flipping

Compiles any valid Explicit Point Game (`exists_epg`) via the exact interlacing step unitaries
(`exists_moveUnitary`) into a finite-round two-party quantum weak coin flipping protocol
(`CFProtocol`) equipped with explicit Kitaev dual SDP certificates (`KitaevDualAlice`,
`KitaevDualBob`). This proves Mochon's and Chailloux–Kerenidis's optimal unbalanced weak coin
flipping theorem (`exists_unbalanced_wcf`) and balanced weak coin flipping (`exists_balanced_wcf`)
unconditionally under standard Lean axioms.

## Main results

* `exists_unbalanced_wcf`: for every bias `z ∈ (0, 1)` and `ε > 0`, there exists a `z`-complete
  `CFProtocol` with `cfAliceCheatingProb P false ≤ z + ε` and
  `cfBobCheatingProb P true ≤ 1 - z + ε`.
* `exists_balanced_wcf`: specialization at `z = 1 / 2`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators Kronecker ComplexOrder MatrixOrder
open Matrix Cslib.Quantum

/-! ### Part 1: Multi-Step Party Wire, Lift, Copy/Uncompute, and Controlled Move Primitives -/

/-- Party register for an `N`-step EPG on a size-`M` grid: untouched grid branch `Fin M`, active
core `CoreWire M`, and `N` dedicated 1-step sink banks `Fin N × CoreWire M`. -/
public abbrev PartyWire (M N : ℕ) := Fin M ⊕ CoreWire M ⊕ (Fin N × CoreWire M)

/-- Message register `Fin (M + 1)`: `0` is the default idle state and `r.succ` encodes
`r : Fin M`. -/
public abbrev MsgWire (M : ℕ) := Fin (M + 1)

/-- Diagonal dual eigenvalue function on `PartyWire M N` at protocol step `t` (`0 ≤ t ≤ N`). -/
@[expose] public def partyDiag {M : ℕ} (T : Fin M → ℝ) (N : ℕ) (δ M_big : ℝ) (t : ℕ) :
    PartyWire M N → ℝ
  | .inl r => T r + ((N - t : ℕ) : ℝ) * δ
  | .inr (.inl (.inl r)) => T r + ((N - t : ℕ) : ℝ) * δ
  | .inr (.inl (.inr 0)) => ((N - t : ℕ) : ℝ) * δ
  | .inr (.inl (.inr 1)) => M_big
  | .inr (.inr (k, _)) => if t ≤ k.1 then M_big else 0

public lemma partyDiag_inl {M : ℕ} (T : Fin M → ℝ) (N : ℕ) (δ M_big : ℝ) (t : ℕ) (r : Fin M) :
    partyDiag T N δ M_big t (.inl r) = T r + ((N - t : ℕ) : ℝ) * δ := rfl

public lemma partyDiag_antitone {M : ℕ} {T : Fin M → ℝ} {N : ℕ} {δ M_big : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M_big) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (w : PartyWire M N) :
    partyDiag T N δ M_big t₂ w ≤ partyDiag T N δ M_big t₁ w := by
  rcases w with r | (r | d) | ⟨k, c⟩
  · simp only [partyDiag]
    have hle : ((N - t₂ : ℕ) : ℝ) ≤ ((N - t₁ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left ht N
    nlinarith
  · simp only [partyDiag]
    have hle : ((N - t₂ : ℕ) : ℝ) ≤ ((N - t₁ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_left ht N
    nlinarith
  · fin_cases d
    · simp only [partyDiag]
      have hle : ((N - t₂ : ℕ) : ℝ) ≤ ((N - t₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left ht N
      exact mul_le_mul_of_nonneg_right hle hδ
    · simp only [partyDiag]; exact le_rfl
  · simp only [partyDiag]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact hM
    · exact le_rfl

public lemma partyDiag_nonneg {M : ℕ} {T : Fin M → ℝ} (hT : ∀ r, 0 < T r)
    {N : ℕ} {δ M_big : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M_big) (t : ℕ) (w : PartyWire M N) :
    0 ≤ partyDiag T N δ M_big t w := by
  rcases w with r | (r | d) | ⟨k, c⟩
  · simp only [partyDiag]; linarith [hT r, mul_nonneg (Nat.cast_nonneg (N - t)) hδ]
  · simp only [partyDiag]; linarith [hT r, mul_nonneg (Nat.cast_nonneg (N - t)) hδ]
  · fin_cases d
    · simp only [partyDiag]; exact mul_nonneg (Nat.cast_nonneg (N - t)) hδ
    · simp only [partyDiag]; exact hM
  · simp only [partyDiag]; split_ifs <;> [exact hM; exact le_rfl]

public lemma posSemidef_diagonal_ofReal {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have := Fintype.ofFinite ι
  have hH : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, Ne.symm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => ?_)
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h1 : star (v i) * ((d i : ℂ) * v i) = (((d i : ℝ) * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def]
    calc (starRingEnd ℂ) (v i) * ((d i : ℂ) * v i)
        = (d i : ℂ) * (v i * (starRingEnd ℂ) (v i)) := by ring
      _ = (d i : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = _ := by push_cast; rfl
  rw [h1]
  exact_mod_cast mul_nonneg (hd i) (sq_nonneg _)

public lemma posSemidef_sub_diagonal {ι : Type*} [Finite ι] [DecidableEq ι]
    {d₁ d₂ : ι → ℝ} (h : ∀ i, d₂ i ≤ d₁ i) :
    (Matrix.diagonal (fun i => (d₁ i : ℂ)) - Matrix.diagonal (fun i => (d₂ i : ℂ))).PosSemidef := by
  have heq : Matrix.diagonal (fun i => (d₁ i : ℂ)) - Matrix.diagonal (fun i => (d₂ i : ℂ)) =
      Matrix.diagonal (fun i => ((d₁ i - d₂ i : ℝ) : ℂ)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact posSemidef_diagonal_ofReal (fun i => sub_nonneg.mpr (h i))

/-- Split `PartyWire M N` into the active `LocalWire M` (using sink bank `t`) and the remaining
sink banks `{k : Fin N // k ≠ t} × CoreWire M`. -/
@[expose] public def splitWire {M N : ℕ} (t : Fin N) :
    PartyWire M N ≃ LocalWire M ⊕ ({k : Fin N // k ≠ t} × CoreWire M) where
  toFun
    | .inl r => .inl (.inl r)
    | .inr (.inl c) => .inl (.inr (.inl c))
    | .inr (.inr (k, c)) =>
        if h : k = t then .inl (.inr (.inr c)) else .inr (⟨k, h⟩, c)
  invFun
    | .inl (.inl r) => .inl r
    | .inl (.inr (.inl c)) => .inr (.inl c)
    | .inl (.inr (.inr c)) => .inr (.inr (t, c))
    | .inr (⟨k, _⟩, c) => .inr (.inr (k, c))
  left_inv := by
    rintro (r | c | ⟨k, c⟩)
    · rfl
    · rfl
    · dsimp only; split_ifs with h <;> simp [h]
  right_inv := by
    rintro ((r | c | c) | ⟨⟨k, hk⟩, c⟩)
    · rfl
    · rfl
    · simp
    · simp [hk]

/-- Lift a `LocalWire M` matrix `V` to `PartyWire M N`, using sink bank `t` and acting as the
identity on all other sink banks `k ≠ t`. -/
@[expose] public noncomputable def liftWire {M N : ℕ} (t : Fin N)
    (V : Matrix (LocalWire M) (LocalWire M) ℂ) : Matrix (PartyWire M N) (PartyWire M N) ℂ :=
  (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ)).reindex
    (splitWire t).symm (splitWire t).symm

public lemma liftWire_mem_unitaryGroup {M N : ℕ} (t : Fin N)
    {V : Matrix (LocalWire M) (LocalWire M) ℂ} (hV : V ∈ unitaryGroup (LocalWire M) ℂ) :
    liftWire t V ∈ unitaryGroup (PartyWire M N) ℂ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff']
  have hblk : (Matrix.fromBlocks V 0 0
      (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) ({k : Fin N // k ≠ t} × CoreWire M) ℂ))ᴴ *
      Matrix.fromBlocks V 0 0
        (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) ({k : Fin N // k ≠ t} × CoreWire M) ℂ) =
      1 := by
    rw [Matrix.fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      Matrix.fromBlocks_multiply, hVV]
    simp [Matrix.fromBlocks_one]
  ext w₁ w₂
  simp only [liftWire, Matrix.mul_apply, reindex_apply, submatrix_apply, Matrix.one_apply]
  have hsum := (splitWire t).sum_comp (fun x =>
    star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
      x (splitWire t w₁)) *
    (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
      x (splitWire t w₂))
  have h1 := congr_fun (congr_fun hblk (splitWire t w₁)) (splitWire t w₂)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h1
  change (∑ x : PartyWire M N,
    star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
      (splitWire t x) (splitWire t w₁)) *
    (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
      (splitWire t x) (splitWire t w₂)) = if w₁ = w₂ then 1 else 0
  rw [hsum, h1]
  by_cases h : w₁ = w₂
  · subst h; simp
  · simp [h, (splitWire t).injective.ne h]

public lemma liftWire_psd {M N : ℕ} {T : Fin M → ℝ} {δ M_big : ℝ}
    (hM : 0 ≤ M_big) (t : Fin N) {V : Matrix (LocalWire M) (LocalWire M) ℂ}
    (hVpsd : (Matrix.diagonal (fun w =>
        (localDiagNext T (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ M_big w : ℂ)) -
      Vᴴ * Matrix.diagonal (fun w =>
        (localDiagPrev T (((N - 1 - t.1 : ℕ) : ℝ) * δ) M_big w : ℂ)) * V).PosSemidef) :
    (Matrix.diagonal (fun w => (partyDiag T N δ M_big t.1 w : ℂ)) -
      (liftWire t V)ᴴ * Matrix.diagonal (fun w => (partyDiag T N δ M_big (t.1 + 1) w : ℂ)) *
        liftWire t V).PosSemidef := by
  let s : ℝ := ((N - 1 - t.1 : ℕ) : ℝ) * δ
  have hN_eq : ((N - t.1 : ℕ) : ℝ) * δ = s + δ := by
    dsimp only [s]
    have hnat : N - t.1 = (N - 1 - t.1) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]; ring
  have hN1_eq : ((N - (t.1 + 1) : ℕ) : ℝ) * δ = s := by
    dsimp only [s]
    have hnat : N - (t.1 + 1) = N - 1 - t.1 := by omega
    rw [hnat]
  have hdiag_t : ∀ w : LocalWire M,
      partyDiag T N δ M_big t.1 ((splitWire t).symm (.inl w)) = localDiagNext T s δ M_big w := by
    rintro (r | (r | d) | c)
    · simp only [splitWire, Equiv.coe_fn_symm_mk, partyDiag, localDiagNext_inl, hN_eq]; ring
    · simp only [splitWire, Equiv.coe_fn_symm_mk, partyDiag, localDiagNext_core_inl, hN_eq]; ring
    · fin_cases d
      · simp only [splitWire, Equiv.coe_fn_symm_mk, Fin.zero_eta, partyDiag,
          localDiagNext_core_zero, hN_eq]
      · simp [splitWire, partyDiag, localDiagNext_core_one]
    · simp [splitWire, partyDiag, localDiagNext_sink]
  have hdiag_t1 : ∀ w : LocalWire M,
      partyDiag T N δ M_big (t.1 + 1) ((splitWire t).symm (.inl w)) =
        localDiagPrev T s M_big w := by
    rintro (r | (r | d) | c)
    · simp only [splitWire, Equiv.coe_fn_symm_mk, partyDiag, localDiagPrev_inl, hN1_eq]
    · simp only [splitWire, Equiv.coe_fn_symm_mk, partyDiag, localDiagPrev_core_inl, hN1_eq]
    · fin_cases d
      · simp only [splitWire, Equiv.coe_fn_symm_mk, Fin.zero_eta, partyDiag,
          localDiagPrev_core_zero, hN1_eq]
      · simp [splitWire, partyDiag, localDiagPrev_core_one]
    · simp [splitWire, partyDiag, localDiagPrev_sink]
  let dRest : ({k : Fin N // k ≠ t} × CoreWire M) → ℝ := fun p =>
    partyDiag T N δ M_big t.1 ((splitWire t).symm (.inr p)) -
    partyDiag T N δ M_big (t.1 + 1) ((splitWire t).symm (.inr p))
  have hdRest_nn : ∀ p, 0 ≤ dRest p := fun ⟨⟨k, hk⟩, c⟩ => by
    dsimp only [dRest, splitWire, Equiv.coe_fn_symm_mk, partyDiag]
    split_ifs <;> linarith
  let blkA := Matrix.diagonal (fun w => (localDiagNext T s δ M_big w : ℂ)) -
    Vᴴ * Matrix.diagonal (fun w => (localDiagPrev T s M_big w : ℂ)) * V
  let blkB := Matrix.diagonal (fun p => (dRest p : ℂ))
  have hblkA_psd : blkA.PosSemidef := hVpsd
  have hblkB_psd : blkB.PosSemidef := posSemidef_diagonal_ofReal hdRest_nn
  have hblk_psd : (Matrix.fromBlocks blkA 0 0 blkB).PosSemidef := by
    have hH : (Matrix.fromBlocks blkA 0 0 blkB).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, conjTranspose_zero,
        hblkA_psd.1.eq, hblkB_psd.1.eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => ?_)
    have hq : star v ⬝ᵥ ((Matrix.fromBlocks blkA 0 0 blkB) *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (blkA *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (blkB *ᵥ (v ∘ Sum.inr)) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]
    rw [hq]
    exact add_nonneg (hVpsd.dotProduct_mulVec_nonneg _)
      ((posSemidef_diagonal_ofReal hdRest_nn).dotProduct_mulVec_nonneg _)
  have hsub := hblk_psd.submatrix (splitWire t)
  convert hsub using 1
  ext w₁ w₂
  simp only [Matrix.sub_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.diagonal_apply, liftWire, reindex_apply, Equiv.symm_symm]
  have hcol : ∀ x : PartyWire M N,
      (∑ y : PartyWire M N,
        star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
          (splitWire t y) (splitWire t w₁)) *
        (if y = x then (partyDiag T N δ M_big (t.1 + 1) y : ℂ) else 0)) =
      star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
        (splitWire t x) (splitWire t w₁)) * (partyDiag T N δ M_big (t.1 + 1) x : ℂ) := fun x => by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hcol]
  have hsum2 : (∑ x : PartyWire M N,
      star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
        (splitWire t x) (splitWire t w₁)) *
      (partyDiag T N δ M_big (t.1 + 1) x : ℂ) *
      (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
        (splitWire t x) (splitWire t w₂)) =
      ∑ u : LocalWire M ⊕ ({k : Fin N // k ≠ t} × CoreWire M),
        star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
          u (splitWire t w₁)) *
        (partyDiag T N δ M_big (t.1 + 1) ((splitWire t).symm u) : ℂ) *
        (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
          u (splitWire t w₂) := by
    have hcomp := (splitWire t).sum_comp (fun u =>
      star ((Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
        u (splitWire t w₁)) *
      (partyDiag T N δ M_big (t.1 + 1) ((splitWire t).symm u) : ℂ) *
      (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
        u (splitWire t w₂))
    simpa only [Equiv.symm_apply_apply] using hcomp
  rw [hsum2, Fintype.sum_sum_type]
  cases hw1 : splitWire t w₁ with
  | inl a₁ =>
    cases hw2 : splitWire t w₂ with
    | inl a₂ =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        star_zero, zero_mul, Finset.sum_const_zero, add_zero, blkA, Matrix.sub_apply,
        Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have heq12 : (w₁ = w₂) ↔ (a₁ = a₂) := by
        constructor
        · intro h; subst h; exact Sum.inl.inj (hw1.symm.trans hw2)
        · intro h; subst h; exact (splitWire t).injective (hw1.trans hw2.symm)
      have hdt : partyDiag T N δ M_big t.1 w₁ = localDiagNext T s δ M_big a₁ := by
        have hw1' : w₁ = (splitWire t).symm (.inl a₁) := by rw [← hw1, Equiv.symm_apply_apply]
        rw [hw1']; exact hdiag_t a₁
      simp only [heq12, hdt, hdiag_t1]
    | inr b₂ =>
      have hne : w₁ ≠ w₂ := fun h => by rw [h, hw2] at hw1; cases hw1
      simp [hne]
  | inr b₁ =>
    cases hw2 : splitWire t w₂ with
    | inl a₂ =>
      have hne : w₁ ≠ w₂ := fun h => by rw [h, hw2] at hw1; cases hw1
      simp [hne]
    | inr b₂ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        star_zero, zero_mul, Finset.sum_const_zero, zero_add, blkB, Matrix.diagonal_apply,
        Matrix.one_apply]
      have heq12 : (w₁ = w₂) ↔ (b₁ = b₂) := by
        constructor
        · intro h; subst h; exact Sum.inr.inj (hw1.symm.trans hw2)
        · intro h; subst h; exact (splitWire t).injective (hw1.trans hw2.symm)
      rw [Finset.sum_eq_single b₁]
      · simp only [ite_true, star_one, one_mul, heq12]
        by_cases hb : b₁ = b₂
        · subst hb
          have hw1' : w₁ = (splitWire t).symm (.inr b₁) := by rw [← hw1, Equiv.symm_apply_apply]
          simp [dRest, hw1']
        · simp [hb]
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma liftWire_mulVec_branch {M N : ℕ} (t : Fin N)
    {V : Matrix (LocalWire M) (LocalWire M) ℂ} {μ₁ μ₂ : Fin M → ℝ}
    (hV : V *ᵥ branchAmp μ₁ = branchAmp μ₂) :
    let emb : (Fin M → ℝ) → PartyWire M N → ℂ := fun μ w =>
      match w with | .inl r => (Real.sqrt (μ r) : ℂ) | .inr _ => 0
    liftWire t V *ᵥ emb μ₁ = emb μ₂ := by
  intro emb
  ext w
  simp only [mulVec, dotProduct, liftWire, reindex_apply, submatrix_apply, Equiv.symm_symm]
  have hsum := (splitWire t).sum_comp (fun u =>
    (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
      (splitWire t w) u * emb μ₁ ((splitWire t).symm u))
  have heq : (∑ x : PartyWire M N,
      (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
        (splitWire t w) (splitWire t x) * emb μ₁ x) =
      ∑ u : LocalWire M ⊕ ({k : Fin N // k ≠ t} × CoreWire M),
        (Matrix.fromBlocks V 0 0 (1 : Matrix ({k : Fin N // k ≠ t} × CoreWire M) _ ℂ))
          (splitWire t w) u * emb μ₁ ((splitWire t).symm u) := by
    simpa only [Equiv.symm_apply_apply] using hsum
  rw [heq, Fintype.sum_sum_type]
  have h1 : ∀ a : LocalWire M, emb μ₁ ((splitWire t).symm (.inl a)) = branchAmp μ₁ a := by
    rintro (r | c | c) <;> rfl
  have h2 : ∀ b : {k : Fin N // k ≠ t} × CoreWire M, emb μ₁ ((splitWire t).symm (.inr b)) = 0 := by
    rintro ⟨⟨k, _⟩, c⟩; rfl
  simp_rw [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
  cases hw : splitWire t w with
  | inl a =>
    simp only [Matrix.fromBlocks_apply₁₁]
    have hrow := congr_fun hV a
    simp only [mulVec, dotProduct] at hrow
    rw [hrow]
    rcases a with r | c | c
    · have : w = .inl r := (splitWire t).injective (by simpa [splitWire] using hw)
      rw [this]; rfl
    · have : w = .inr (.inl c) := (splitWire t).injective (by simpa [splitWire] using hw)
      rw [this]; rfl
    · have : w = .inr (.inr (t, c)) := (splitWire t).injective (by simpa [splitWire] using hw)
      rw [this]; rfl
  | inr b =>
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
    rcases b with ⟨⟨k, hk⟩, c⟩
    have : w = .inr (.inr (k, c)) := (splitWire t).injective (by simpa [splitWire, hk] using hw)
    rw [this]

/-- Extract grid coordinate (`r.succ`) from untouched branch `.inl r`, else `0`. -/
@[expose] public def wireCoord {M N : ℕ} : PartyWire M N → MsgWire M
  | .inl r => r.succ
  | .inr _ => 0

public lemma wireCoord_inl {M N : ℕ} (r : Fin M) : wireCoord (N := N) (.inl r) = r.succ := rfl

public lemma wireCoord_inr {M N : ℕ} (x : CoreWire M ⊕ (Fin N × CoreWire M)) :
    wireCoord (M := M) (N := N) (.inr x) = 0 := rfl

/-- Coherent copy permutation on `PartyWire M N × MsgWire M` (`(w, m) ↦ (w, m + wireCoord w)`). -/
@[expose] public def copyPermA {M N : ℕ} : Equiv.Perm (PartyWire M N × MsgWire M) where
  toFun p := (p.1, p.2 + wireCoord p.1)
  invFun p := (p.1, p.2 - wireCoord p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

public lemma copyPermA_apply {M N : ℕ} (p : PartyWire M N × MsgWire M) :
    copyPermA p = (p.1, p.2 + wireCoord p.1) := rfl

public lemma copyPermA_symm_apply {M N : ℕ} (p : PartyWire M N × MsgWire M) :
    copyPermA.symm p = (p.1, p.2 - wireCoord p.1) := rfl

/-- Coherent copy permutation on `MsgWire M × PartyWire M N` (`(m, w) ↦ (m + wireCoord w, w)`). -/
@[expose] public def copyPermB {M N : ℕ} : Equiv.Perm (MsgWire M × PartyWire M N) where
  toFun p := (p.1 + wireCoord p.2, p.2)
  invFun p := (p.1 - wireCoord p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

public lemma copyPermB_apply {M N : ℕ} (p : MsgWire M × PartyWire M N) :
    copyPermB p = (p.1 + wireCoord p.2, p.2) := rfl

public lemma copyPermB_symm_apply {M N : ℕ} (p : MsgWire M × PartyWire M N) :
    copyPermB.symm p = (p.1 - wireCoord p.2, p.2) := rfl

/-- Permutation unitary matrix `U_{x, y} = δ_{x, σ y}` for any finite bijection `σ`. -/
@[expose] public noncomputable def permMat {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix ι ι ℂ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

public lemma permMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : permMat σ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [permMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ x)]
  · by_cases h : x = y
    · subst h; simp
    · simp [h, σ.injective.ne h]
  · intro z _ hz; simp [hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma permMat_apply_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (v : ι → ℂ) (x : ι) :
    (permMat σ *ᵥ v) x = v (σ.symm x) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp
  · intro y _ hy
    have hne : x ≠ σ y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma copyPermA_conj_diag {M N : ℕ} (σ : Equiv.Perm (PartyWire M N × MsgWire M))
    (hfix : ∀ p, (σ p).1 = p.1) (D : PartyWire M N → ℝ) :
    (permMat σ)ᴴ * (Matrix.diagonal (fun w => (D w : ℂ)) ⊗ₖ (1 : Matrix (MsgWire M) _ ℂ)) *
      permMat σ = Matrix.diagonal (fun w => (D w : ℂ)) ⊗ₖ (1 : Matrix (MsgWire M) _ ℂ) := by
  ext ⟨w₁, m₁⟩ ⟨w₂, m₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, permMat, Matrix.of_apply, kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ (w₂, m₂))]
  · simp only [ite_true, mul_one]
    rw [Finset.sum_eq_single (σ (w₁, m₁))]
    · simp only [ite_true, star_one, one_mul, hfix]
      by_cases hw : w₁ = w₂
      · subst hw
        have hm : (σ (w₁, m₁)).2 = (σ (w₁, m₂)).2 ↔ m₁ = m₂ := by
          constructor
          · intro h
            have heq : σ (w₁, m₁) = σ (w₁, m₂) := Prod.ext (by rw [hfix, hfix]) h
            exact (Prod.mk.inj (σ.injective heq)).2
          · intro h; rw [h]
        simp [hm]
      · simp [hw]
    · intro p _ hp; simp [hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma copyPermB_conj_diag {M N : ℕ} (σ : Equiv.Perm (MsgWire M × PartyWire M N))
    (hfix : ∀ p, (σ p).2 = p.2) (D : PartyWire M N → ℝ) :
    (permMat σ)ᴴ * ((1 : Matrix (MsgWire M) _ ℂ) ⊗ₖ Matrix.diagonal (fun w => (D w : ℂ))) *
      permMat σ = (1 : Matrix (MsgWire M) _ ℂ) ⊗ₖ Matrix.diagonal (fun w => (D w : ℂ)) := by
  ext ⟨m₁, w₁⟩ ⟨m₂, w₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, permMat, Matrix.of_apply, kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ (m₂, w₂))]
  · simp only [ite_true, mul_one]
    rw [Finset.sum_eq_single (σ (m₁, w₁))]
    · simp only [ite_true, star_one, one_mul, hfix]
      by_cases hw : w₁ = w₂
      · subst hw
        have hm : (σ (m₁, w₁)).1 = (σ (m₂, w₁)).1 ↔ m₁ = m₂ := by
          constructor
          · intro h
            have heq : σ (m₁, w₁) = σ (m₂, w₁) := Prod.ext h (by rw [hfix, hfix])
            exact (Prod.mk.inj (σ.injective heq)).1
          · intro h; rw [h]
        simp [hm]
      · simp [hw]
    · intro p _ hp; simp [hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Controlled unitary on `PartyWire M N × MsgWire M`: applies `W` when `m = ln.succ`, else `1`. -/
@[expose] public noncomputable def ctrlMoveA {M N : ℕ} (ln : Fin M)
    (W : Matrix (PartyWire M N) (PartyWire M N) ℂ) :
    Matrix (PartyWire M N × MsgWire M) (PartyWire M N × MsgWire M) ℂ :=
  Matrix.of fun ⟨w₁, m₁⟩ ⟨w₂, m₂⟩ =>
    if m₁ = m₂ then if m₁ = ln.succ then W w₁ w₂ else if w₁ = w₂ then 1 else 0 else 0

public lemma ctrlMoveA_apply {M N : ℕ} (ln : Fin M)
    (W : Matrix (PartyWire M N) (PartyWire M N) ℂ) (w₁ w₂ : PartyWire M N) (m₁ m₂ : MsgWire M) :
    ctrlMoveA ln W (w₁, m₁) (w₂, m₂) =
      if m₁ = m₂ then if m₁ = ln.succ then W w₁ w₂ else if w₁ = w₂ then 1 else 0 else 0 := rfl

/-- Controlled unitary on `MsgWire M × PartyWire M N`: applies `W` when `m = ln.succ`, else `1`. -/
@[expose] public noncomputable def ctrlMoveB {M N : ℕ} (ln : Fin M)
    (W : Matrix (PartyWire M N) (PartyWire M N) ℂ) :
    Matrix (MsgWire M × PartyWire M N) (MsgWire M × PartyWire M N) ℂ :=
  Matrix.of fun ⟨m₁, w₁⟩ ⟨m₂, w₂⟩ =>
    if m₁ = m₂ then if m₁ = ln.succ then W w₁ w₂ else if w₁ = w₂ then 1 else 0 else 0

public lemma ctrlMoveB_apply {M N : ℕ} (ln : Fin M)
    (W : Matrix (PartyWire M N) (PartyWire M N) ℂ) (m₁ m₂ : MsgWire M) (w₁ w₂ : PartyWire M N) :
    ctrlMoveB ln W (m₁, w₁) (m₂, w₂) =
      if m₁ = m₂ then if m₁ = ln.succ then W w₁ w₂ else if w₁ = w₂ then 1 else 0 else 0 := rfl

public lemma ctrlMoveA_mem_unitaryGroup {M N : ℕ} (ln : Fin M)
    {W : Matrix (PartyWire M N) (PartyWire M N) ℂ} (hW : W ∈ unitaryGroup (PartyWire M N) ℂ) :
    ctrlMoveA ln W ∈ unitaryGroup (PartyWire M N × MsgWire M) ℂ := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨w₁, m₁⟩ ⟨w₂, m₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, ctrlMoveA,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m₁]
  · by_cases hm : m₁ = m₂
    · subst hm; simp only [ite_true, Prod.mk.injEq, and_true]
      by_cases hln : m₁ = ln.succ
      · simp only [hln, ite_true]
        have := congr_fun (congr_fun hWW w₁) w₂
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
      · simp only [hln, ite_false]
        rw [Finset.sum_eq_single w₁]
        · by_cases hw : w₁ = w₂ <;> simp [hw]
        · intro w _ hw; simp [hw]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · simp [hm]
  · intro m _ hm'; exact Finset.sum_eq_zero (fun w _ => by simp [hm'])
  · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma ctrlMoveB_mem_unitaryGroup {M N : ℕ} (ln : Fin M)
    {W : Matrix (PartyWire M N) (PartyWire M N) ℂ} (hW : W ∈ unitaryGroup (PartyWire M N) ℂ) :
    ctrlMoveB ln W ∈ unitaryGroup (MsgWire M × PartyWire M N) ℂ := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨m₁, w₁⟩ ⟨m₂, w₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, ctrlMoveB,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m₁]
  · by_cases hm : m₁ = m₂
    · subst hm; simp only [ite_true, Prod.mk.injEq, true_and]
      by_cases hln : m₁ = ln.succ
      · simp only [hln, ite_true]
        have := congr_fun (congr_fun hWW w₁) w₂
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
      · simp only [hln, ite_false]
        rw [Finset.sum_eq_single w₁]
        · by_cases hw : w₁ = w₂ <;> simp [hw]
        · intro w _ hw; simp [hw]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · simp [hm]
  · intro m _ hm'; exact Finset.sum_eq_zero (fun w _ => by simp [hm'])
  · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma ctrlMoveA_psd {M N : ℕ} (ln : Fin M)
    {W : Matrix (PartyWire M N) (PartyWire M N) ℂ} {D₁ D₂ : PartyWire M N → ℝ}
    (hmono : ∀ w, D₂ w ≤ D₁ w)
    (hW : (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
      Wᴴ * Matrix.diagonal (fun w => (D₂ w : ℂ)) * W).PosSemidef) :
    ((Matrix.diagonal (fun w => (D₁ w : ℂ)) ⊗ₖ (1 : Matrix (MsgWire M) _ ℂ)) -
      (ctrlMoveA ln W)ᴴ *
        (Matrix.diagonal (fun w => (D₂ w : ℂ)) ⊗ₖ (1 : Matrix (MsgWire M) _ ℂ)) *
        ctrlMoveA ln W).PosSemidef := by
  set X := (Matrix.diagonal (fun w => (D₁ w : ℂ)) ⊗ₖ (1 : Matrix (MsgWire M) _ ℂ)) -
    (ctrlMoveA ln W)ᴴ *
      (Matrix.diagonal (fun w => (D₂ w : ℂ)) ⊗ₖ (1 : Matrix (MsgWire M) _ ℂ)) *
      ctrlMoveA ln W
  have hX_ent : ∀ (w₁ w₂ : PartyWire M N) (m₁ m₂ : MsgWire M),
      X (w₁, m₁) (w₂, m₂) = if m₁ = m₂ then
        if m₁ = ln.succ then
          (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
            Wᴴ * Matrix.diagonal (fun w => (D₂ w : ℂ)) * W) w₁ w₂
        else (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
          Matrix.diagonal (fun w => (D₂ w : ℂ))) w₁ w₂
      else 0 := by
    intro w₁ w₂ m₁ m₂
    dsimp only [X]
    simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, ctrlMoveA, Matrix.of_apply,
      kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ w m, (∑ x : PartyWire M N, ∑ y : MsgWire M,
          star (if y = m₁ then if y = ln.succ then W x w₁ else if x = w₁ then 1 else 0 else 0) *
          ((if x = w then (D₂ x : ℂ) else 0) * if y = m then 1 else 0)) =
        if m = m₁ then
          star (if m = ln.succ then W w w₁ else if w = w₁ then 1 else 0) * (D₂ w : ℂ)
        else 0 := fun w m => by
      rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single m]
        · by_cases hm : m = m₁ <;> simp [hm]
        · intro y _ hy; simp [hy]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => by simp [hx])
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.sum_eq_single m₁]
    · by_cases hm : m₁ = m₂
      · subst hm; simp only [ite_true, mul_one]
        by_cases hln : m₁ = ln.succ
        · simp only [hln, ite_true]
          congr 1
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.sum_eq_single w]
          · simp
          · intro x _ hx; simp [hx]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        · simp only [hln, ite_false]
          congr 1
          rw [Finset.sum_eq_single w₁]
          · by_cases hw : w₁ = w₂ <;> simp [hw]
          · intro w _ hw; simp [hw]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · simp [hm]
    · intro m _ hm'; exact Finset.sum_eq_zero (fun w _ => by simp [hm'])
    · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  have hH : X.IsHermitian := by
    ext ⟨w₁, m₁⟩ ⟨w₂, m₂⟩
    simp only [conjTranspose_apply, hX_ent]
    by_cases hm : m₁ = m₂
    · subst hm; simp only [ite_true]
      split_ifs
      · simpa [conjTranspose_apply] using congr_fun (congr_fun hW.1.eq w₁) w₂
      · have hsub := congr_fun (congr_fun (posSemidef_sub_diagonal hmono).1.eq w₁) w₂
        simpa only [conjTranspose_apply, Matrix.sub_apply, map_sub] using hsub
    · simp [hm, Ne.symm hm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => ?_)
  have hq : star v ⬝ᵥ (X *ᵥ v) = ∑ m : MsgWire M,
      let vm : PartyWire M N → ℂ := fun w => v (w, m)
      if m = ln.succ then
        star vm ⬝ᵥ ((Matrix.diagonal (fun w => (D₁ w : ℂ)) -
          Wᴴ * Matrix.diagonal (fun w => (D₂ w : ℂ)) * W) *ᵥ vm)
      else
        star vm ⬝ᵥ ((Matrix.diagonal (fun w => (D₁ w : ℂ)) -
          Matrix.diagonal (fun w => (D₂ w : ℂ))) *ᵥ vm) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, hX_ent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    have hcollapse : ∀ w₁ : PartyWire M N,
        (∑ w₂ : PartyWire M N, ∑ m₂ : MsgWire M,
          (if m₁ = m₂ then if m₁ = ln.succ then
            (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
              Wᴴ * Matrix.diagonal (fun w => (D₂ w : ℂ)) * W) w₁ w₂
          else (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
            Matrix.diagonal (fun w => (D₂ w : ℂ))) w₁ w₂ else 0) * v (w₂, m₂)) =
        ∑ w₂ : PartyWire M N,
          (if m₁ = ln.succ then
            (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
              Wᴴ * Matrix.diagonal (fun w => (D₂ w : ℂ)) * W) w₁ w₂
          else (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
            Matrix.diagonal (fun w => (D₂ w : ℂ))) w₁ w₂) * v (w₂, m₁) := fun w₁ =>
      Finset.sum_congr rfl (fun w₂ _ => by
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro m₂ _ hm₂; simp [Ne.symm hm₂]
        · intro hm; exact (hm (Finset.mem_univ _)).elim)
    simp_rw [hcollapse]
    split_ifs <;> rfl
  rw [hq]
  refine Finset.sum_nonneg (fun m _ => ?_)
  split_ifs
  · exact hW.dotProduct_mulVec_nonneg _
  · exact (posSemidef_sub_diagonal hmono).dotProduct_mulVec_nonneg _

public lemma ctrlMoveB_psd {M N : ℕ} (ln : Fin M)
    {W : Matrix (PartyWire M N) (PartyWire M N) ℂ} {D₁ D₂ : PartyWire M N → ℝ}
    (hmono : ∀ w, D₂ w ≤ D₁ w)
    (hW : (Matrix.diagonal (fun w => (D₁ w : ℂ)) -
      Wᴴ * Matrix.diagonal (fun w => (D₂ w : ℂ)) * W).PosSemidef) :
    (((1 : Matrix (MsgWire M) _ ℂ) ⊗ₖ Matrix.diagonal (fun w => (D₁ w : ℂ))) -
      (ctrlMoveB ln W)ᴴ *
        ((1 : Matrix (MsgWire M) _ ℂ) ⊗ₖ Matrix.diagonal (fun w => (D₂ w : ℂ))) *
        ctrlMoveB ln W).PosSemidef := by
  let e : (MsgWire M × PartyWire M N) ≃ (PartyWire M N × MsgWire M) := Equiv.prodComm _ _
  have hsub := (ctrlMoveA_psd ln hmono hW).submatrix e
  convert hsub using 1
  ext ⟨m₁, w₁⟩ ⟨m₂, w₂⟩
  simp only [Matrix.sub_apply, submatrix_apply, e, Equiv.prodComm_apply, Prod.swap_prod_mk,
    kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.mul_apply,
    conjTranspose_apply, ctrlMoveA, ctrlMoveB, Matrix.of_apply, Fintype.sum_prod_type]
  congr 1
  · ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun w _ => ?_))
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m' _ => Finset.sum_congr rfl (fun w' _ => by ring))


end Papers.arxiv_2507_04015
