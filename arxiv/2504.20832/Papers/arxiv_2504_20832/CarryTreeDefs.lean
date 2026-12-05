module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.DynamicToffoli
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Draper Carry-Lookahead Arithmetic and 1D Dynamic Tree Construction

This module defines the bitwise carry-lookahead arithmetic (`rippleCarry`, `intProp`, `intGen`),
proves binary addition and Draper's uncomputation identity, and constructs the `4 * Nat.log 2 m`
block-disjoint parallel Toffoli rounds (`pRoundList`, `gRoundList`, `cRoundList`,
`carryTreeCoreDynamic`, `carryTreeCoreInvDynamic`) on a stride-`s` 1D dynamic line (`s ≥ 4`) for
Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`, Section 2.4 & Appendix A.4).

## Main definitions

* `rippleCarry`, `intProp`, `intGen`, `extBits`: ripple carry and half-open interval propagate and
  generate bits.
* `DynamicLineCircuit.seqList`: sequential composition of a list of dynamic circuits.
* `DisjointToffoliLayer`, `carryTreeLayers`, `layersPerm`, `carryTreeCoreDynamic`,
  `carryTreeCoreInvDynamic`: forward and exact inverse logarithmic-depth 1D dynamic carry trees.

## Main results

* `intGen_zero_eq_rippleCarry`, `bitsEquivZMod_add_eq`, `rippleCarry_not_sum_eq`.
* `carryTreeCoreDynamic_depth_le`, `carryTreeCoreInvDynamic_depth_le`.
* `carryTreeCoreDynamic_implementsUnitary`, `carryTreeCoreInvDynamic_implementsUnitary`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Bitwise Carry-Lookahead Arithmetic -/

/-- Standard ripple carry into bit `k` when adding `b` and `c`. -/
@[expose] def rippleCarry (b c : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => (b k && c k) || ((b k ^^ c k) && rippleCarry b c k)

theorem rippleCarry_zero (b c : ℕ → Bool) : rippleCarry b c 0 = false := by rfl

/-- Interval propagate bit `P[i, j)`: all propagate bits in `[i, j)` are `true`. -/
@[expose] def intProp (p : ℕ → Bool) (i j : ℕ) : Bool :=
  decide (∀ k ∈ Finset.Ico i j, p k = true)

/-- Interval generate bit `G[i, j)`: some bit `k ∈ [i, j)` generates a carry that propagates across
`[k + 1, j)`. -/
@[expose] def intGen (g p : ℕ → Bool) (i j : ℕ) : Bool :=
  decide (∃ k ∈ Finset.Ico i j, g k = true ∧ intProp p (k + 1) j = true)

theorem intProp_eq_true_iff (p : ℕ → Bool) (i j : ℕ) :
    intProp p i j = true ↔ ∀ k, i ≤ k → k < j → p k = true := by
  simp [intProp, Finset.mem_Ico]

theorem intProp_self (p : ℕ → Bool) (i : ℕ) : intProp p i i = true := by
  rw [intProp_eq_true_iff]; intro k h1 h2; omega

theorem intProp_succ (p : ℕ → Bool) (i : ℕ) : intProp p i (i + 1) = p i := by
  apply Bool.eq_iff_iff.mpr
  rw [intProp_eq_true_iff]
  constructor
  · intro h; exact h i le_rfl (by omega)
  · intro h k h1 h2
    have hk : k = i := by omega
    subst hk; exact h

theorem intProp_add (p : ℕ → Bool) {i m j : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    intProp p i j = (intProp p i m && intProp p m j) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, intProp_eq_true_iff, intProp_eq_true_iff, intProp_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun k h1 h2 => h k h1 (by omega), fun k h1 h2 => h k (by omega) h2⟩
  · rintro ⟨h1, h2⟩ k hk1 hk2
    by_cases hkm : k < m
    · exact h1 k hk1 hkm
    · exact h2 k (by omega) hk2

theorem intGen_eq_true_iff (g p : ℕ → Bool) (i j : ℕ) :
    intGen g p i j = true ↔ ∃ k, i ≤ k ∧ k < j ∧ g k = true ∧ intProp p (k + 1) j = true := by
  simp [intGen, Finset.mem_Ico, and_assoc]

theorem intGen_self (g p : ℕ → Bool) (i : ℕ) : intGen g p i i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [intGen_eq_true_iff] at h
  rcases h with ⟨k, h1, h2, _⟩; omega

theorem intGen_succ (g p : ℕ → Bool) (i : ℕ) : intGen g p i (i + 1) = g i := by
  apply Bool.eq_iff_iff.mpr
  rw [intGen_eq_true_iff]
  constructor
  · rintro ⟨k, h1, h2, hgk, _⟩
    have hk : k = i := by omega
    subst hk; exact hgk
  · intro hgi; exact ⟨i, le_rfl, by omega, hgi, intProp_self p (i + 1)⟩

theorem intGen_add_or (g p : ℕ → Bool) {i m j : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    intGen g p i j = (intGen g p m j || (intGen g p i m && intProp p m j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, Bool.and_eq_true, intGen_eq_true_iff, intGen_eq_true_iff,
    intGen_eq_true_iff]
  constructor
  · rintro ⟨k, hik, hkj, hgk, hpk⟩
    by_cases hkm : k < m
    · right
      rw [intProp_add p (show k + 1 ≤ m by omega) hmj, Bool.and_eq_true] at hpk
      exact ⟨⟨k, hik, hkm, hgk, hpk.1⟩, hpk.2⟩
    · left; exact ⟨k, by omega, hkj, hgk, hpk⟩
  · rintro (⟨k, hmk, hkj, hgk, hpk⟩ | ⟨⟨k, hik, hkm, hgk, hpk1⟩, hpk2⟩)
    · exact ⟨k, by omega, hkj, hgk, hpk⟩
    · refine ⟨k, hik, by omega, hgk, ?_⟩
      rw [intProp_add p (show k + 1 ≤ m by omega) hmj, Bool.and_eq_true]
      exact ⟨hpk1, hpk2⟩

theorem intGen_and_intProp_eq_false (g p : ℕ → Bool) (hdisj : ∀ k, (g k && p k) = false)
    (i j : ℕ) : (intGen g p i j && intProp p i j) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Bool.and_eq_true, intGen_eq_true_iff, intProp_eq_true_iff] at h
  rcases h with ⟨⟨k, hik, hkj, hgk, _⟩, hp⟩
  have hpk := hp k hik hkj
  have h0 := hdisj k
  rw [hgk, hpk] at h0
  exact Bool.false_ne_true h0.symm

theorem intGen_add_xor (g p : ℕ → Bool) (hdisj : ∀ k, (g k && p k) = false)
    {i m j : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    intGen g p i j = (intGen g p m j ^^ (intGen g p i m && intProp p m j)) := by
  rw [intGen_add_or g p him hmj]
  have hno := intGen_and_intProp_eq_false g p hdisj m j
  cases hg2 : intGen g p m j <;> cases hg1 : intGen g p i m <;> cases hp2 : intProp p m j
  all_goals simp_all

theorem intGen_zero_eq_rippleCarry (b c : ℕ → Bool) (k : ℕ) :
    intGen (fun i => b i && c i) (fun i => b i ^^ c i) 0 k = rippleCarry b c k := by
  induction k with
  | zero => exact intGen_self _ _ 0
  | succ k ih =>
    rw [intGen_add_or _ _ (Nat.zero_le k) (Nat.le_succ k), intGen_succ, intProp_succ, ih,
      rippleCarry, Bool.and_comm (b k ^^ c k)]

theorem rippleCarry_not_sum_eq (b c : ℕ → Bool) (k : ℕ) :
    rippleCarry (fun i => !(b i ^^ c i ^^ rippleCarry b c i)) c k = rippleCarry b c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rippleCarry, ih]
    cases b k <;> cases c k <;> cases rippleCarry b c k <;> decide

private theorem sum_bits_add_carry (b c : ℕ → Bool) (k : ℕ) :
    (∑ i ∈ Finset.range k, (b i).toNat * 2 ^ i) + (∑ i ∈ Finset.range k, (c i).toNat * 2 ^ i) =
      (∑ i ∈ Finset.range k, (b i ^^ c i ^^ rippleCarry b c i).toNat * 2 ^ i) +
        (rippleCarry b c k).toNat * 2 ^ k := by
  induction k with
  | zero => simp [rippleCarry]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hbit : (b k).toNat + (c k).toNat + (rippleCarry b c k).toNat =
        (b k ^^ c k ^^ rippleCarry b c k).toNat + 2 * (rippleCarry b c (k + 1)).toNat := by
      simp only [rippleCarry]
      cases b k <;> cases c k <;> cases rippleCarry b c k <;> decide
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    calc (∑ i ∈ Finset.range k, (b i).toNat * 2 ^ i) + (b k).toNat * 2 ^ k +
          ((∑ i ∈ Finset.range k, (c i).toNat * 2 ^ i) + (c k).toNat * 2 ^ k)
        = (∑ i ∈ Finset.range k, (b i).toNat * 2 ^ i) +
          (∑ i ∈ Finset.range k, (c i).toNat * 2 ^ i) +
          ((b k).toNat + (c k).toNat) * 2 ^ k := by ring
      _ = (∑ i ∈ Finset.range k, (b i ^^ c i ^^ rippleCarry b c i).toNat * 2 ^ i) +
          ((b k).toNat + (c k).toNat + (rippleCarry b c k).toNat) * 2 ^ k := by rw [ih]; ring
      _ = _ := by rw [hbit, hpow]; ring

/-- Extending a finite `n`-bit string by `false` above `n`. -/
@[expose] def extBits {n : ℕ} (x : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n then x ⟨k, h⟩ else false

theorem extBits_apply {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    extBits x k = if h : k < n then x ⟨k, h⟩ else false := by rfl

theorem extBits_of_lt {n : ℕ} (x : Fin n → Bool) {k : ℕ} (hk : k < n) :
    extBits x k = x ⟨k, hk⟩ :=
  dite_eq_left hk

theorem bitsEquivZMod_add_eq {n : ℕ} (b c : Fin n → Bool) :
    bitsEquivZMod n (fun i => b i ^^ c i ^^ rippleCarry (extBits b) (extBits c) i.val) =
      bitsEquivZMod n b + bitsEquivZMod n c := by
  have hsum_eq : ∀ f : Fin n → Bool,
      ∑ i : Fin n, (f i).toNat * 2 ^ i.val =
        ∑ i ∈ Finset.range n, (extBits f i).toNat * 2 ^ i := fun f => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (extBits f i).toNat * 2 ^ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [extBits, i.isLt]
  have hnat := sum_bits_add_carry (extBits b) (extBits c) n
  have hs : ∑ i : Fin n, (b i ^^ c i ^^ rippleCarry (extBits b) (extBits c) i.val).toNat *
        2 ^ i.val =
      ∑ i ∈ Finset.range n,
        (extBits b i ^^ extBits c i ^^ rippleCarry (extBits b) (extBits c) i).toNat * 2 ^ i := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (extBits b i ^^ extBits c i ^^ rippleCarry (extBits b) (extBits c) i).toNat *
        2 ^ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [extBits, i.isLt]
  have hcast : ∀ x : Fin n → Bool,
      (bitsEquivZMod n x : ZMod (2 ^ n)) = ((∑ i : Fin n, (x i).toNat * 2 ^ i.val : ℕ) : ZMod _) :=
    fun x => by rw [← val_bitsEquivZMod_eq_sum, ZMod.natCast_zmod_val]
  rw [hcast, hcast, hcast, ← Nat.cast_add, hs, hsum_eq b, hsum_eq c, hnat, Nat.cast_add,
    Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

/-! ### Dynamic Circuit Helpers: Lists, Permutations, and Ancilla Monotonicity -/

namespace DynamicLineCircuit

/-- Sequential composition of a list of dynamic circuits, executed from head to tail. -/
@[expose] def seqList {W : ℕ} : List (DynamicLineCircuit W) → DynamicLineCircuit W
  | [] => ofLineCircuit []
  | C :: rest => C.seq (seqList rest)

theorem seqList_nil {W : ℕ} : seqList ([] : List (DynamicLineCircuit W)) = ofLineCircuit [] := by
  rfl

theorem seqList_cons {W : ℕ} (C : DynamicLineCircuit W) (rest : List (DynamicLineCircuit W)) :
    seqList (C :: rest) = C.seq (seqList rest) := by rfl

theorem depth_seqList_le {W : ℕ} (cs : List (DynamicLineCircuit W)) (d : ℕ)
    (hd : ∀ C ∈ cs, C.depth ≤ d) :
    (seqList cs).depth ≤ cs.length * d := by
  induction cs with
  | nil => simp [seqList, depth_ofLineCircuit, LineCircuit.depth_nil]
  | cons C rest ih =>
    simp only [seqList, depth_seq, List.length_cons]
    have h1 := hd C List.mem_cons_self
    have h2 := ih fun x hx => hd x (List.mem_cons_of_mem _ hx)
    calc C.depth + (seqList rest).depth ≤ d + rest.length * d := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * d := by ring

theorem implementsUnitary_ofLineCircuit_nil {W : ℕ} (anc : Finset (Fin W)) :
    (ofLineCircuit ([] : LineCircuit W)).ImplementsUnitary anc 1 := by
  simpa only [LineCircuit.matrix_nil] using implementsUnitary_ofLineCircuit anc []

theorem ImplementsUnitary.mono_anc {W : ℕ} {C : DynamicLineCircuit W}
    {anc₁ anc₂ : Finset (Fin W)} (hsub : anc₁ ⊆ anc₂)
    {U : unitaryGroup (Fin W → Bool) ℂ} (h : C.ImplementsUnitary anc₁ U) :
    C.ImplementsUnitary anc₂ U := by
  rw [implementsUnitary_iff] at h ⊢
  intro E _ _ ρ hρ
  apply h E ρ
  rw [supportedOnAncZero_iff] at hρ ⊢
  intro p q hpq
  exact hρ p q (hpq.imp (fun ⟨a, ha, h'⟩ => ⟨a, hsub ha, h'⟩)
    (fun ⟨a, ha, h'⟩ => ⟨a, hsub ha, h'⟩))

theorem ImplementsUnitary.congr_on_ancZero {W : ℕ} {C : DynamicLineCircuit W}
    {anc : Finset (Fin W)} {U V : unitaryGroup (Fin W → Bool) ℂ}
    (h : C.ImplementsUnitary anc U)
    (heq : ∀ y x : Fin W → Bool, (∀ a ∈ anc, x a = false) →
      (U : Matrix _ _ ℂ) y x = (V : Matrix _ _ ℂ) y x) :
    C.ImplementsUnitary anc V := by
  rw [implementsUnitary_iff] at h ⊢
  intro E _ _ ρ hρ
  rw [h E ρ hρ]
  rw [supportedOnAncZero_iff] at hρ
  ext ⟨y₁, e₁⟩ ⟨y₂, e₂⟩
  simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : ∀ a ∈ anc, t.1 a = false
  · by_cases hr : ∀ a ∈ anc, r.1 a = false
    · rw [heq y₁ t.1 ht, heq y₂ r.1 hr]
    · push Not at hr; obtain ⟨a, ha, hrt⟩ := hr
      rw [hρ t r (Or.inr ⟨a, ha, Bool.eq_true_of_not_eq_false hrt⟩)]; ring
  · push Not at ht; obtain ⟨a, ha, htt⟩ := ht
    rw [hρ t r (Or.inl ⟨a, ha, Bool.eq_true_of_not_eq_false htt⟩)]; ring

theorem implementsUnitary_seqList {W : ℕ} (anc : Finset (Fin W))
    (ps : List (DynamicLineCircuit W × unitaryGroup (Fin W → Bool) ℂ))
    (himp : ∀ p ∈ ps, p.1.ImplementsUnitary anc p.2)
    (hpres : ∀ p ∈ ps, PreservesAncZero anc p.2) :
    (seqList (ps.map Prod.fst)).ImplementsUnitary anc
      (ps.foldr (fun p acc => acc * p.2) 1) := by
  induction ps with
  | nil =>
    simp only [List.map_nil, seqList, List.foldr_nil]
    exact implementsUnitary_ofLineCircuit_nil anc
  | cons p rest ih =>
    simp only [List.map_cons, seqList, List.foldr_cons]
    exact (himp p List.mem_cons_self).seq (hpres p List.mem_cons_self)
      (ih (fun q hq => himp q (List.mem_cons_of_mem _ hq))
        (fun q hq => hpres q (List.mem_cons_of_mem _ hq)))

end DynamicLineCircuit

theorem permUnitary_mul_permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ₂ σ₁ : Equiv.Perm ι) :
    permUnitary σ₂ * permUnitary σ₁ = permUnitary (σ₁.trans σ₂) := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, permUnitary_apply, Finset.sum_eq_single (σ₁ x)]
  · rw [permUnitary_apply, permUnitary_apply, ite_eq_left rfl, mul_one]; rfl
  · intro z _ hz; rw [permUnitary_apply σ₁ z x, ite_eq_right hz, mul_zero]
  · simp

theorem permUnitary_refl {ι : Type*} [Fintype ι] [DecidableEq ι] :
    permUnitary (Equiv.refl ι) = 1 := by
  apply Subtype.ext; ext y x
  rw [permUnitary_apply, Submonoid.coe_one, Matrix.one_apply]; rfl

theorem preservesAncZero_permUnitary {W : ℕ} (anc : Finset (Fin W))
    (σ : Equiv.Perm (Fin W → Bool))
    (hfix : ∀ x, (∀ a ∈ anc, x a = false) → ∀ a ∈ anc, σ x a = false) :
    DynamicLineCircuit.PreservesAncZero anc (permUnitary σ) := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [permUnitary_apply, ite_eq_right]
  intro h; subst h; rw [hfix x hx a ha] at hya; exact Bool.false_ne_true hya

/-- Classical permutation corresponding to a `BlockToffoliSpec`. -/
@[expose] def BlockToffoliSpec.perm {n s : ℕ} (T : BlockToffoliSpec n s) :
    Equiv.Perm (Fin (s * n) → Bool) :=
  let c₁ := BlockToffoliSpec.wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
    (by have := T.hr₁; omega)
  let c₂ := BlockToffoliSpec.wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
    (by have := T.hr₂; omega)
  let t := BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
    (by have := T.hr₃; omega)
  let h1t : c₁ ≠ t := BlockToffoliSpec.wire_ne _ _ _ _ T.h13
  let h2t : c₂ ≠ t := BlockToffoliSpec.wire_ne _ _ _ _ T.h23
  { toFun := fun x => Function.update x t (x t ^^ (x c₁ && x c₂))
    invFun := fun x => Function.update x t (x t ^^ (x c₁ && x c₂))
    left_inv := fun x => by
      funext q
      by_cases hqt : q = t
      · subst hqt; simp [Function.update_self, Function.update_of_ne, h1t, h2t]
      · simp [Function.update_of_ne, hqt]
    right_inv := fun x => by
      funext q
      by_cases hqt : q = t
      · subst hqt; simp [Function.update_self, Function.update_of_ne, h1t, h2t]
      · simp [Function.update_of_ne, hqt] }

theorem BlockToffoliSpec.unitary_eq_permUnitary {n s : ℕ} (T : BlockToffoliSpec n s) :
    T.unitary = permUnitary T.perm := by
  apply Subtype.ext; ext y x
  rw [BlockToffoliSpec.unitary_apply, permUnitary_apply]; rfl

theorem BlockToffoliSpec.perm_involutive {n s : ℕ} (T : BlockToffoliSpec n s)
    (x : Fin (s * n) → Bool) : T.perm (T.perm x) = x :=
  T.perm.left_inv x

theorem BlockToffoliSpec.perm_apply_of_ne {n s : ℕ} (T : BlockToffoliSpec n s)
    (x : Fin (s * n) → Bool) {q : Fin (s * n)}
    (hne : q ≠ BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
      (by have := T.hr₃; omega)) :
    T.perm x q = x q := by
  simp [BlockToffoliSpec.perm, Function.update_of_ne hne]

theorem BlockToffoliSpec.perm_apply_target {n s : ℕ} (T : BlockToffoliSpec n s)
    (x : Fin (s * n) → Bool) :
    T.perm x (BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
        (by have := T.hr₃; omega)) =
      (x (BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
          (by have := T.hr₃; omega)) ^^
        (x (BlockToffoliSpec.wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
            (by have := T.hr₁; omega)) &&
         x (BlockToffoliSpec.wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
            (by have := T.hr₂; omega)))) := by
  simp [BlockToffoliSpec.perm]

/-- Permutation of a list of `BlockToffoliSpec`s executed head-to-tail. -/
@[expose] def toffoliListPerm {n s : ℕ} :
    List (BlockToffoliSpec n s) → Equiv.Perm (Fin (s * n) → Bool)
  | [] => Equiv.refl _
  | T :: rest => T.perm.trans (toffoliListPerm rest)

theorem toffoliListPerm_nil {n s : ℕ} :
    toffoliListPerm ([] : List (BlockToffoliSpec n s)) = Equiv.refl _ := by rfl

theorem toffoliListPerm_cons {n s : ℕ} (T : BlockToffoliSpec n s)
    (rest : List (BlockToffoliSpec n s)) :
    toffoliListPerm (T :: rest) = T.perm.trans (toffoliListPerm rest) := by rfl

theorem foldr_unitary_eq_permUnitary {n s : ℕ} (ts : List (BlockToffoliSpec n s)) :
    ts.foldr (fun T acc => acc * T.unitary) 1 = permUnitary (toffoliListPerm ts) := by
  induction ts with
  | nil => simp [toffoliListPerm, permUnitary_refl]
  | cons T rest ih =>
    rw [List.foldr_cons, ih, BlockToffoliSpec.unitary_eq_permUnitary, toffoliListPerm,
      permUnitary_mul_permUnitary]

private theorem toffoliPerm_comm_of_disjoint {n s : ℕ} {T₁ T₂ : BlockToffoliSpec n s}
    (hdisj : T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo) (x : Fin (s * n) → Bool) :
    T₁.perm (T₂.perm x) = T₂.perm (T₁.perm x) := by
  have hne : ∀ (a₁ r₁ a₂ r₂ : ℕ) (ha₁ : T₁.lo ≤ a₁ ∧ a₁ ≤ T₁.hi) (ha₂ : T₂.lo ≤ a₂ ∧ a₂ ≤ T₂.hi)
      (hb₁ : a₁ < n) (hr₁ : r₁ < s) (hb₂ : a₂ < n) (hr₂ : r₂ < s),
      BlockToffoliSpec.wire a₁ r₁ hb₁ hr₁ ≠ BlockToffoliSpec.wire a₂ r₂ hb₂ hr₂ := by
    intro a₁ r₁ a₂ r₂ ha₁ ha₂ hb₁ hr₁ hb₂ hr₂
    exact BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
      have := congrArg Prod.fst h; omega
  have ht12 := hne T₁.k₃ T₁.r₃ T₂.k₃ T₂.r₃ T₁.hk₃ T₂.hk₃
    (by have := T₁.hk₃.2; have := T₁.hhi; omega) (by have := T₁.hr₃; omega)
    (by have := T₂.hk₃.2; have := T₂.hhi; omega) (by have := T₂.hr₃; omega)
  have hc1_t2 := hne T₁.k₁ T₁.r₁ T₂.k₃ T₂.r₃ T₁.hk₁ T₂.hk₃
    (by have := T₁.hk₁.2; have := T₁.hhi; omega) (by have := T₁.hr₁; omega)
    (by have := T₂.hk₃.2; have := T₂.hhi; omega) (by have := T₂.hr₃; omega)
  have hc2_t2 := hne T₁.k₂ T₁.r₂ T₂.k₃ T₂.r₃ T₁.hk₂ T₂.hk₃
    (by have := T₁.hk₂.2; have := T₁.hhi; omega) (by have := T₁.hr₂; omega)
    (by have := T₂.hk₃.2; have := T₂.hhi; omega) (by have := T₂.hr₃; omega)
  have hc1'_t1 := hne T₁.k₃ T₁.r₃ T₂.k₁ T₂.r₁ T₁.hk₃ T₂.hk₁
    (by have := T₁.hk₃.2; have := T₁.hhi; omega) (by have := T₁.hr₃; omega)
    (by have := T₂.hk₁.2; have := T₂.hhi; omega) (by have := T₂.hr₁; omega)
  have hc2'_t1 := hne T₁.k₃ T₁.r₃ T₂.k₂ T₂.r₂ T₁.hk₃ T₂.hk₂
    (by have := T₁.hk₃.2; have := T₁.hhi; omega) (by have := T₁.hr₃; omega)
    (by have := T₂.hk₂.2; have := T₂.hhi; omega) (by have := T₂.hr₂; omega)
  funext q
  simp only [BlockToffoliSpec.perm, Equiv.coe_fn_mk]
  by_cases hq1 : q = BlockToffoliSpec.wire T₁.k₃ T₁.r₃ (by have := T₁.hk₃.2; have := T₁.hhi; omega)
      (by have := T₁.hr₃; omega)
  · subst hq1
    simp [Function.update_self, Function.update_of_ne, ht12, hc1_t2, hc2_t2]
  · by_cases hq2 : q = BlockToffoliSpec.wire T₂.k₃ T₂.r₃
        (by have := T₂.hk₃.2; have := T₂.hhi; omega) (by have := T₂.hr₃; omega)
    · subst hq2
      simp [Function.update_self, Function.update_of_ne, ht12.symm, hc1'_t1.symm, hc2'_t1.symm]
    · simp [Function.update_of_ne, hq1, hq2]

theorem toffoliListPerm_involutive {n s : ℕ} (ts : List (BlockToffoliSpec n s))
    (hdisj : ts.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo)
    (x : Fin (s * n) → Bool) :
    toffoliListPerm ts (toffoliListPerm ts x) = x := by
  induction ts generalizing x with
  | nil => rfl
  | cons T rest ih =>
    have hcons := List.pairwise_cons.mp hdisj
    have hcomm : ∀ (l : List (BlockToffoliSpec n s)),
        (∀ T' ∈ l, T.hi < T'.lo ∨ T'.hi < T.lo) →
        ∀ z, toffoliListPerm l (T.perm z) = T.perm (toffoliListPerm l z) := by
      intro l hl
      induction l with
      | nil => intro z; rfl
      | cons T' rs ihr =>
        intro z
        simp only [toffoliListPerm, Equiv.trans_apply]
        rw [toffoliPerm_comm_of_disjoint (hl T' List.mem_cons_self).symm z,
          ihr (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
    simp only [toffoliListPerm, Equiv.trans_apply]
    rw [hcomm rest hcons.1, ih hcons.2, T.perm_involutive]

theorem toffoliListPerm_apply_of_forall_ne {n s : ℕ} (ts : List (BlockToffoliSpec n s))
    (x : Fin (s * n) → Bool) (q : Fin (s * n))
    (hne : ∀ T ∈ ts, q ≠ BlockToffoliSpec.wire T.k₃ T.r₃
      (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega)) :
    toffoliListPerm ts x q = x q := by
  induction ts generalizing x with
  | nil => rfl
  | cons T rest ih =>
    simp only [toffoliListPerm, Equiv.trans_apply]
    rw [ih (T.perm x) (fun T' hT' => hne T' (List.mem_cons_of_mem _ hT')),
      T.perm_apply_of_ne x (hne T List.mem_cons_self)]

theorem toffoliListPerm_apply_mem_target {n s : ℕ} (ts : List (BlockToffoliSpec n s))
    (hdisj : ts.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo)
    {T : BlockToffoliSpec n s} (hT : T ∈ ts) (x : Fin (s * n) → Bool) :
    toffoliListPerm ts x
        (BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
          (by have := T.hr₃; omega)) =
      (x (BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
          (by have := T.hr₃; omega)) ^^
        (x (BlockToffoliSpec.wire T.k₁ T.r₁ (by have := T.hk₁.2; have := T.hhi; omega)
            (by have := T.hr₁; omega)) &&
         x (BlockToffoliSpec.wire T.k₂ T.r₂ (by have := T.hk₂.2; have := T.hhi; omega)
            (by have := T.hr₂; omega)))) := by
  induction ts generalizing x with
  | nil => simp at hT
  | cons T' rest ih =>
    have hcons := List.pairwise_cons.mp hdisj
    simp only [toffoliListPerm, Equiv.trans_apply]
    rcases List.mem_cons.mp hT with rfl | hrest
    · rw [toffoliListPerm_apply_of_forall_ne rest (T.perm x) _ fun U hU =>
        BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
          have := congrArg Prod.fst h; have := hcons.1 U hU; have := T.hk₃; have := U.hk₃; omega,
        T.perm_apply_target]
    · have hsep := hcons.1 T hrest
      have hne_wire : ∀ (a r : ℕ) (ha : T.lo ≤ a ∧ a ≤ T.hi) (han : a < n) (hrs : r < s),
          BlockToffoliSpec.wire a r han hrs ≠
            BlockToffoliSpec.wire T'.k₃ T'.r₃ (by have := T'.hk₃.2; have := T'.hhi; omega)
              (by have := T'.hr₃; omega) := fun a r ha han hrs =>
        BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
          have := congrArg Prod.fst h; have := T'.hk₃; omega
      rw [ih hcons.2 hrest (T'.perm x),
        T'.perm_apply_of_ne x (hne_wire T.k₃ T.r₃ T.hk₃ _ _),
        T'.perm_apply_of_ne x (hne_wire T.k₁ T.r₁ T.hk₁ _ _),
        T'.perm_apply_of_ne x (hne_wire T.k₂ T.r₂ T.hk₂ _ _)]

/-! ### Draper Carry-Lookahead Tree Rounds (`P`, `G`, `C`, `P⁻¹`) -/

theorem two_pow_eq_two_mul {t : ℕ} (ht : 1 ≤ t) : 2 ^ t = 2 * 2 ^ (t - 1) := by
  cases t with
  | zero => omega
  | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_comm]

/-- Block index where multi-bit propagate node `P[q * 2^t, (q + 1) * 2^t)` (`t ≥ 1`) is stored
in register `rX`. -/
@[expose] def pNodeBlock (t q : ℕ) : ℕ :=
  (2 * q + 1) * 2 ^ (t - 1)

theorem pNodeBlock_inj {t₁ q₁ t₂ q₂ : ℕ} (ht1 : 1 ≤ t₁) (ht2 : 1 ≤ t₂)
    (heq : pNodeBlock t₁ q₁ = pNodeBlock t₂ q₂) : t₁ = t₂ ∧ q₁ = q₂ := by
  dsimp only [pNodeBlock] at heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hmul : 2 ^ (t₂ - 1) = 2 ^ (t₁ - 1) * 2 ^ (t₂ - t₁) := by
      rw [← pow_add]; congr 1; omega
    rw [hmul, ← mul_assoc, mul_comm (2 * q₂ + 1) (2 ^ (t₁ - 1)), mul_assoc] at heq
    have hcancel : 2 * q₁ + 1 = (2 * q₂ + 1) * 2 ^ (t₂ - t₁) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
        (by rw [heq, mul_comm (2 ^ (t₁ - 1)), mul_assoc])
    have heven : 2 ∣ 2 ^ (t₂ - t₁) := by
      rw [two_pow_eq_two_mul (by omega)]; exact dvd_mul_right 2 _
    obtain ⟨c, hc⟩ := heven
    have hmod1 : (2 * q₁ + 1) % 2 = 1 := by omega
    have hmod2 : ((2 * q₂ + 1) * (2 * c)) % 2 = 0 := by
      have : (2 * q₂ + 1) * (2 * c) = 2 * ((2 * q₂ + 1) * c) := by ring
      rw [this, Nat.mul_mod_right]
    rw [hc] at hcancel
    rw [hcancel] at hmod1
    omega
  · have hcancel : 2 * q₁ + 1 = 2 * q₂ + 1 :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) heq
    exact ⟨rfl, by omega⟩
  · exfalso
    have hmul : 2 ^ (t₁ - 1) = 2 ^ (t₂ - 1) * 2 ^ (t₁ - t₂) := by
      rw [← pow_add]; congr 1; omega
    rw [hmul, ← mul_assoc, mul_comm (2 * q₁ + 1) (2 ^ (t₂ - 1)), mul_assoc] at heq
    have hcancel : (2 * q₁ + 1) * 2 ^ (t₁ - t₂) = 2 * q₂ + 1 :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
        (by rw [← heq, mul_comm (2 ^ (t₂ - 1)), mul_assoc])
    have heven : 2 ∣ 2 ^ (t₁ - t₂) := by
      rw [two_pow_eq_two_mul (by omega)]; exact dvd_mul_right 2 _
    obtain ⟨c, hc⟩ := heven
    have hmod1 : (2 * q₂ + 1) % 2 = 1 := by omega
    have hmod2 : ((2 * q₁ + 1) * (2 * c)) % 2 = 0 := by
      have : (2 * q₁ + 1) * (2 * c) = 2 * ((2 * q₁ + 1) * c) := by ring
      rw [this, Nat.mul_mod_right]
    rw [hc] at hcancel
    rw [← hcancel] at hmod1
    omega

/-- `(block, offset)` holding `P[q * 2^t, (q + 1) * 2^t)`: `(q, rP)` for `t = 0`, and
`(pNodeBlock t q, rX)` for `t ≥ 1`. -/
@[expose] def pWireLoc (rP rX t q : ℕ) : ℕ × ℕ :=
  if t = 0 then (q, rP) else (pNodeBlock t q, rX)

theorem pWireLoc_zero (rP rX q : ℕ) : pWireLoc rP rX 0 q = (q, rP) := by rfl

theorem pWireLoc_of_ne_zero (rP rX : ℕ) {t : ℕ} (ht : t ≠ 0) (q : ℕ) :
    pWireLoc rP rX t q = (pNodeBlock t q, rX) := by
  simp [pWireLoc, ht]

theorem pWireLoc_snd_eq_or (rP rX t q : ℕ) :
    (pWireLoc rP rX t q).2 = rP ∨ (pWireLoc rP rX t q).2 = rX := by
  dsimp only [pWireLoc]; split_ifs <;> simp

theorem pWireLoc_snd_lt {s : ℕ} {rP rX : ℕ} (hP : rP + 1 < s) (hX : rX + 1 < s) (t q : ℕ) :
    (pWireLoc rP rX t q).2 < s := by
  dsimp only [pWireLoc]; split_ifs <;> dsimp only <;> omega

theorem pNodeBlock_bounds {t q m : ℕ} (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    q * 2 ^ t ≤ pNodeBlock t q ∧ pNodeBlock t q < (q + 1) * 2 ^ t ∧ pNodeBlock t q < m := by
  have h2 := two_pow_eq_two_mul ht
  have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  dsimp only [pNodeBlock]
  rw [h2] at hq ⊢
  refine ⟨?_, ?_, ?_⟩
  · calc q * (2 * 2 ^ (t - 1)) = 2 * q * 2 ^ (t - 1) := by ring
      _ ≤ (2 * q + 1) * 2 ^ (t - 1) := Nat.mul_le_mul_right _ (by omega)
  · calc (2 * q + 1) * 2 ^ (t - 1) < (2 * q + 2) * 2 ^ (t - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = (q + 1) * (2 * 2 ^ (t - 1)) := by ring
  · have : (2 * q + 1) * 2 ^ (t - 1) < (q + 1) * (2 * 2 ^ (t - 1)) := by
      calc (2 * q + 1) * 2 ^ (t - 1) < (2 * q + 2) * 2 ^ (t - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = (q + 1) * (2 * 2 ^ (t - 1)) := by ring
    omega

theorem pWireLoc_fst_lt {n m : ℕ} (hm : m ≤ n) (rP rX t q : ℕ) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pWireLoc rP rX t q).1 < n := by
  dsimp only [pWireLoc]; split_ifs with ht0
  · subst ht0; simp at hq; omega
  · exact lt_of_lt_of_le (pNodeBlock_bounds (by omega) hq).2.2 hm

theorem BlockToffoliSpec.wire_eq_of_eq {n s : ℕ} {k₁ r₁ k₂ r₂ : ℕ}
    {hk₁ : k₁ < n} {hr₁ : r₁ < s} {hk₂ : k₂ < n} {hr₂ : r₂ < s}
    (hk : k₁ = k₂) (hr : r₁ = r₂) :
    BlockToffoliSpec.wire k₁ r₁ hk₁ hr₁ = BlockToffoliSpec.wire k₂ r₂ hk₂ hr₂ := by
  apply Fin.ext; simp only [BlockToffoliSpec.wire_val, hk, hr]

theorem wire_pWireLoc_zero {n s m : ℕ} (hm : m ≤ n) {rP rX : ℕ}
    (hP : rP + 1 < s) (hX : rX + 1 < s) (q : ℕ) (hq : (q + 1) * 2 ^ 0 ≤ m) :
    BlockToffoliSpec.wire (n := n) (s := s) (pWireLoc rP rX 0 q).1 (pWireLoc rP rX 0 q).2
      (pWireLoc_fst_lt hm rP rX 0 q hq) (pWireLoc_snd_lt hP hX 0 q) =
    BlockToffoliSpec.wire q rP (by simp at hq; omega) (by omega) :=
  BlockToffoliSpec.wire_eq_of_eq (congrArg Prod.fst (pWireLoc_zero rP rX q))
    (congrArg Prod.snd (pWireLoc_zero rP rX q))

theorem wire_pWireLoc_of_ne_zero {n s m : ℕ} (hm : m ≤ n) {rP rX : ℕ}
    (hP : rP + 1 < s) (hX : rX + 1 < s) {t : ℕ} (ht : t ≠ 0) (q : ℕ)
    (hq : (q + 1) * 2 ^ t ≤ m) :
    BlockToffoliSpec.wire (n := n) (s := s) (pWireLoc rP rX t q).1 (pWireLoc rP rX t q).2
      (pWireLoc_fst_lt hm rP rX t q hq) (pWireLoc_snd_lt hP hX t q) =
    BlockToffoliSpec.wire (pNodeBlock t q) rX
      (lt_of_lt_of_le (pNodeBlock_bounds (by omega) hq).2.2 hm) (by omega) :=
  BlockToffoliSpec.wire_eq_of_eq (congrArg Prod.fst (pWireLoc_of_ne_zero rP rX ht q))
    (congrArg Prod.snd (pWireLoc_of_ne_zero rP rX ht q))

/-- Single `P`-round Toffoli spec at level `t ≥ 1`, node `q` with `(q + 1) * 2 ^ t ≤ m ≤ n`. -/
@[expose] def pRoundSpec {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hPX : rP ≠ rX)
    (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) : BlockToffoliSpec n s :=
  let loc1 := pWireLoc rP rX (t - 1) (2 * q)
  let loc2 := pWireLoc rP rX (t - 1) (2 * q + 1)
  let k3 := pNodeBlock t q
  have hpow := two_pow_eq_two_mul ht
  have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  have hlo_le : q * 2 ^ t ≤ (q + 1) * 2 ^ t - 1 := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
    have : q * 2 ^ t + 2 ^ t = (q + 1) * 2 ^ t := by ring
    omega
  { k₁ := loc1.1
    r₁ := loc1.2
    k₂ := loc2.1
    r₂ := loc2.2
    k₃ := k3
    r₃ := rX
    lo := q * 2 ^ t
    hi := (q + 1) * 2 ^ t - 1
    hk₁ := by
      dsimp only [loc1, pWireLoc]
      split_ifs with ht1
      · have hteq : t = 1 := by omega
        subst hteq; simp; omega
      · have hb := pNodeBlock_bounds (t := t - 1) (q := 2 * q) (m := m) (by omega) (by
          calc (2 * q + 1) * 2 ^ (t - 1) ≤ (2 * q + 2) * 2 ^ (t - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            _ = (q + 1) * 2 ^ t := by rw [hpow]; ring
            _ ≤ m := hq)
        have h1 : 2 * q * 2 ^ (t - 1) = q * 2 ^ t := by rw [hpow]; ring
        have h2 : (2 * q + 1) * 2 ^ (t - 1) < (q + 1) * 2 ^ t := by
          have : (q + 1) * 2 ^ t = (2 * q + 2) * 2 ^ (t - 1) := by rw [hpow]; ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        dsimp only; omega
    hk₂ := by
      dsimp only [loc2, pWireLoc]
      split_ifs with ht1
      · have hteq : t = 1 := by omega
        subst hteq; simp; omega
      · have hb := pNodeBlock_bounds (t := t - 1) (q := 2 * q + 1) (m := m) (by omega) (by
          calc (2 * q + 1 + 1) * 2 ^ (t - 1) = (q + 1) * 2 ^ t := by rw [hpow]; ring
            _ ≤ m := hq)
        have h1 : q * 2 ^ t ≤ (2 * q + 1) * 2 ^ (t - 1) := by
          have : q * 2 ^ t = 2 * q * 2 ^ (t - 1) := by rw [hpow]; ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * q + 1 + 1) * 2 ^ (t - 1) = (q + 1) * 2 ^ t := by rw [hpow]; ring
        dsimp only; omega
    hk₃ := by
      have hb := pNodeBlock_bounds ht hq
      dsimp only [k3]; omega
    hhi := by
      have : 1 ≤ (q + 1) * 2 ^ t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      omega
    hr₁ := by dsimp only [loc1, pWireLoc]; split_ifs <;> dsimp only <;> omega
    hr₂ := by dsimp only [loc2, pWireLoc]; split_ifs <;> dsimp only <;> omega
    hr₃ := hX
    horder := by
      dsimp only [loc1, loc2, k3, pWireLoc, pNodeBlock]
      split_ifs with ht1
      · left; have hteq : t = 1 := by omega
        subst hteq; simp
      · right
        have h2 := two_pow_eq_two_mul (t := t - 1) (by omega)
        have hpos2 : 0 < 2 ^ (t - 1 - 1) := Nat.pow_pos (by decide)
        dsimp only; rw [h2]
        constructor
        · calc (2 * (2 * q) + 1) * 2 ^ (t - 1 - 1) < (4 * q + 2) * 2 ^ (t - 1 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) hpos2
            _ = (2 * q + 1) * (2 * 2 ^ (t - 1 - 1)) := by ring
        · calc (2 * q + 1) * (2 * 2 ^ (t - 1 - 1)) = (4 * q + 2) * 2 ^ (t - 1 - 1) := by ring
            _ < (2 * (2 * q + 1) + 1) * 2 ^ (t - 1 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) hpos2
    h12 := by
      dsimp only [loc1, loc2, pWireLoc, pNodeBlock]
      split_ifs with ht1
      · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
      · intro h; have := congrArg Prod.fst h; dsimp only at this
        have := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) this; omega
    h13 := by
      dsimp only [loc1, k3, pWireLoc, pNodeBlock]
      split_ifs with ht1
      · intro h; exact hPX (congrArg Prod.snd h)
      · intro h
        have h2 := two_pow_eq_two_mul (t := t - 1) (by omega)
        have hf := congrArg Prod.fst h; dsimp only at hf; rw [h2] at hf
        have hcancel : 2 * (2 * q) + 1 = (2 * q + 1) * 2 :=
          Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
            (by rw [hf]; ring)
        omega
    h23 := by
      dsimp only [loc2, k3, pWireLoc, pNodeBlock]
      split_ifs with ht1
      · intro h; exact hPX (congrArg Prod.snd h)
      · intro h
        have h2 := two_pow_eq_two_mul (t := t - 1) (by omega)
        have hf := congrArg Prod.fst h; dsimp only at hf; rw [h2] at hf
        have hcancel : 2 * (2 * q + 1) + 1 = (2 * q + 1) * 2 :=
          Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
            (by rw [hf]; ring)
        omega }

theorem pRoundSpec_k₁ {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hPX : rP ≠ rX) (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pRoundSpec hm rP rX hP hX hPX t q ht hq).k₁ = (pWireLoc rP rX (t - 1) (2 * q)).1 := by rfl

theorem pRoundSpec_r₁ {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hPX : rP ≠ rX) (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pRoundSpec hm rP rX hP hX hPX t q ht hq).r₁ = (pWireLoc rP rX (t - 1) (2 * q)).2 := by rfl

theorem pRoundSpec_k₂ {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hPX : rP ≠ rX) (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pRoundSpec hm rP rX hP hX hPX t q ht hq).k₂ = (pWireLoc rP rX (t - 1) (2 * q + 1)).1 := by
  rfl

theorem pRoundSpec_r₂ {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hPX : rP ≠ rX) (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pRoundSpec hm rP rX hP hX hPX t q ht hq).r₂ = (pWireLoc rP rX (t - 1) (2 * q + 1)).2 := by
  rfl

theorem pRoundSpec_k₃ {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hPX : rP ≠ rX) (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pRoundSpec hm rP rX hP hX hPX t q ht hq).k₃ = pNodeBlock t q := by rfl

theorem pRoundSpec_r₃ {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hPX : rP ≠ rX) (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (pRoundSpec hm rP rX hP hX hPX t q ht hq).r₃ = rX := by rfl

/-- Single `G`-round Toffoli spec at level `t ≥ 1`, node `q` with `(q + 1) * 2 ^ t ≤ m ≤ n`. -/
@[expose] def gRoundSpec {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (t q : ℕ) (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) : BlockToffoliSpec n s :=
  let mid := (2 * q + 1) * 2 ^ (t - 1)
  let hi1 := (q + 1) * 2 ^ t
  let loc2 := pWireLoc rP rX (t - 1) (2 * q + 1)
  have hpow := two_pow_eq_two_mul ht
  have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  have hmid_pos : 1 ≤ mid := Nat.mul_pos (by omega) hpos
  have hmid_lt : mid < hi1 := by
    dsimp only [mid, hi1]; rw [hpow]
    calc (2 * q + 1) * 2 ^ (t - 1) < (2 * q + 2) * 2 ^ (t - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = (q + 1) * (2 * 2 ^ (t - 1)) := by ring
  { k₁ := mid - 1
    r₁ := rG
    k₂ := loc2.1
    r₂ := loc2.2
    k₃ := hi1 - 1
    r₃ := rG
    lo := q * 2 ^ t
    hi := hi1 - 1
    hk₁ := by
      have hlo : q * 2 ^ t < mid := by
        dsimp only [mid]; rw [hpow]
        calc q * (2 * 2 ^ (t - 1)) = 2 * q * 2 ^ (t - 1) := by ring
          _ < (2 * q + 1) * 2 ^ (t - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      omega
    hk₂ := by
      dsimp only [loc2, pWireLoc]
      split_ifs with ht1
      · have hteq : t = 1 := by omega
        subst hteq; dsimp only [hi1]; omega
      · have hb := pNodeBlock_bounds (t := t - 1) (q := 2 * q + 1) (m := m) (by omega) (by
          calc (2 * q + 1 + 1) * 2 ^ (t - 1) = (q + 1) * 2 ^ t := by rw [hpow]; ring
            _ ≤ m := hq)
        have h1 : q * 2 ^ t ≤ (2 * q + 1) * 2 ^ (t - 1) := by
          have : q * 2 ^ t = 2 * q * 2 ^ (t - 1) := by rw [hpow]; ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * q + 1 + 1) * 2 ^ (t - 1) = hi1 := by dsimp only [hi1]; rw [hpow]; ring
        dsimp only; omega
    hk₃ := by
      have hlt : q * 2 ^ t < hi1 := by
        dsimp only [hi1]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      omega
    hhi := by omega
    hr₁ := hG
    hr₂ := by dsimp only [loc2, pWireLoc]; split_ifs <;> dsimp only <;> omega
    hr₃ := hG
    horder := by
      left
      dsimp only [loc2, pWireLoc]
      split_ifs with ht1
      · have hteq : t = 1 := by omega
        subst hteq; dsimp only [mid, hi1]; omega
      · have hb := pNodeBlock_bounds (t := t - 1) (q := 2 * q + 1) (m := m) (by omega) (by
          calc (2 * q + 1 + 1) * 2 ^ (t - 1) = (q + 1) * 2 ^ t := by rw [hpow]; ring
            _ ≤ m := hq)
        have h2 : (2 * q + 1 + 1) * 2 ^ (t - 1) = hi1 := by dsimp only [hi1]; rw [hpow]; ring
        dsimp only at hb ⊢; dsimp only [mid]; omega
    h12 := by
      dsimp only [loc2, pWireLoc]; split_ifs <;> intro h
      · exact hGP (congrArg Prod.snd h)
      · exact hGX (congrArg Prod.snd h)
    h13 := by intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    h23 := by
      dsimp only [loc2, pWireLoc]; split_ifs <;> intro h
      · exact hGP.symm (congrArg Prod.snd h)
      · exact hGX.symm (congrArg Prod.snd h) }

theorem gRoundSpec_k₁ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (gRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq).k₁ = (2 * q + 1) * 2 ^ (t - 1) - 1 := by
  rfl

theorem gRoundSpec_r₁ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (gRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq).r₁ = rG := by rfl

theorem gRoundSpec_k₂ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (gRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq).k₂ =
      (pWireLoc rP rX (t - 1) (2 * q + 1)).1 := by rfl

theorem gRoundSpec_r₂ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (gRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq).r₂ =
      (pWireLoc rP rX (t - 1) (2 * q + 1)).2 := by rfl

theorem gRoundSpec_k₃ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (gRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq).k₃ = (q + 1) * 2 ^ t - 1 := by rfl

theorem gRoundSpec_r₃ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq : (q + 1) * 2 ^ t ≤ m) :
    (gRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq).r₃ = rG := by rfl

/-- Single `C`-round Toffoli spec at level `t ≥ 1`, node `q ≥ 1` with
`(2 * q + 1) * 2 ^ (t - 1) ≤ m ≤ n`. -/
@[expose] def cRoundSpec {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (t q : ℕ) (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    BlockToffoliSpec n s :=
  let prev := 2 * q * 2 ^ (t - 1)
  let curr := (2 * q + 1) * 2 ^ (t - 1)
  let loc2 := pWireLoc rP rX (t - 1) (2 * q)
  have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  have hprev_pos : 1 ≤ prev := Nat.mul_pos (by omega) hpos
  have hprev_lt : prev < curr := Nat.mul_lt_mul_of_pos_right (by omega) hpos
  { k₁ := prev - 1
    r₁ := rG
    k₂ := loc2.1
    r₂ := loc2.2
    k₃ := curr - 1
    r₃ := rG
    lo := prev - 1
    hi := curr - 1
    hk₁ := ⟨le_rfl, by omega⟩
    hk₂ := by
      dsimp only [loc2, pWireLoc]
      split_ifs with ht1
      · have hteq : t = 1 := by omega
        subst hteq; dsimp only [prev, curr]; omega
      · have hb := pNodeBlock_bounds (t := t - 1) (q := 2 * q) (m := m) (by omega) hqm
        dsimp only [prev, curr]; omega
    hk₃ := ⟨by omega, le_rfl⟩
    hhi := by omega
    hr₁ := hG
    hr₂ := by dsimp only [loc2, pWireLoc]; split_ifs <;> dsimp only <;> omega
    hr₃ := hG
    horder := by
      left
      dsimp only [loc2, pWireLoc]
      split_ifs with ht1
      · have hteq : t = 1 := by omega
        subst hteq; dsimp only [prev, curr]; omega
      · have hb := pNodeBlock_bounds (t := t - 1) (q := 2 * q) (m := m) (by omega) hqm
        dsimp only [prev, curr]; omega
    h12 := by
      dsimp only [loc2, pWireLoc]; split_ifs <;> intro h
      · exact hGP (congrArg Prod.snd h)
      · exact hGX (congrArg Prod.snd h)
    h13 := by intro h; have := congrArg Prod.fst h; dsimp only at this; omega
    h23 := by
      dsimp only [loc2, pWireLoc]; split_ifs <;> intro h
      · exact hGP.symm (congrArg Prod.snd h)
      · exact hGX.symm (congrArg Prod.snd h) }

theorem cRoundSpec_k₁ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    (cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm).k₁ =
      2 * q * 2 ^ (t - 1) - 1 := by rfl

theorem cRoundSpec_r₁ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    (cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm).r₁ = rG := by rfl

theorem cRoundSpec_k₂ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    (cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm).k₂ =
      (pWireLoc rP rX (t - 1) (2 * q)).1 := by rfl

theorem cRoundSpec_r₂ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    (cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm).r₂ =
      (pWireLoc rP rX (t - 1) (2 * q)).2 := by rfl

theorem cRoundSpec_k₃ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    (cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm).k₃ =
      (2 * q + 1) * 2 ^ (t - 1) - 1 := by rfl

theorem cRoundSpec_r₃ {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ) (hG : rG + 1 < s)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX) (t q : ℕ)
    (ht : 1 ≤ t) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m) :
    (cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm).r₃ = rG := by rfl

/-- List of `P`-round Toffoli specs at level `t ≥ 1`. -/
@[expose] def pRoundList {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hPX : rP ≠ rX)
    (t : ℕ) (ht : 1 ≤ t) : List (BlockToffoliSpec n s) :=
  (List.finRange (m / 2 ^ t)).map fun q =>
    pRoundSpec hm rP rX hP hX hPX t q.val ht (by
      have h1 : q.val + 1 ≤ m / 2 ^ t := q.isLt
      exact (Nat.mul_le_mul_right (2 ^ t) h1).trans (Nat.div_mul_le_self m (2 ^ t)))

/-- List of `G`-round Toffoli specs at level `t ≥ 1`. -/
@[expose] def gRoundList {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (t : ℕ) (ht : 1 ≤ t) : List (BlockToffoliSpec n s) :=
  (List.finRange (m / 2 ^ t)).map fun q =>
    gRoundSpec hm rG rP rX hG hP hX hGP hGX t q.val ht (by
      have h1 : q.val + 1 ≤ m / 2 ^ t := q.isLt
      exact (Nat.mul_le_mul_right (2 ^ t) h1).trans (Nat.div_mul_le_self m (2 ^ t)))

/-- List of `C`-round Toffoli specs at level `t ≥ 1`. -/
@[expose] def cRoundList {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (t : ℕ) (ht : 1 ≤ t) : List (BlockToffoliSpec n s) :=
  let count := if m < 2 ^ (t - 1) then 0 else (m - 2 ^ (t - 1)) / 2 ^ t
  (List.finRange count).map fun idx =>
    cRoundSpec hm rG rP rX hG hP hX hGP hGX t (idx.val + 1) ht (by omega) (by
      have hpow := two_pow_eq_two_mul ht
      have hnotlt : ¬ m < 2 ^ (t - 1) := by
        intro hlt; have := idx.isLt; simp [count, hlt] at this
      have hidx : idx.val + 1 ≤ (m - 2 ^ (t - 1)) / 2 ^ t := by
        have := idx.isLt; simpa [count, hnotlt] using this
      have hmul := (Nat.mul_le_mul_right (2 ^ t) hidx).trans
        (Nat.div_mul_le_self (m - 2 ^ (t - 1)) (2 ^ t))
      have hcal : (2 * (idx.val + 1) + 1) * 2 ^ (t - 1) =
          (idx.val + 1) * 2 ^ t + 2 ^ (t - 1) := by rw [hpow]; ring
      omega)

theorem mem_cRoundList_imp {n s m : ℕ} {hm : m ≤ n} {rG rP rX : ℕ}
    {hG : rG + 1 < s} {hP : rP + 1 < s} {hX : rX + 1 < s} {hGP : rG ≠ rP} {hGX : rG ≠ rX}
    {t : ℕ} {ht : 1 ≤ t} {T : BlockToffoliSpec n s}
    (hT : T ∈ cRoundList hm rG rP rX hG hP hX hGP hGX t ht) :
    ∃ (q : ℕ) (hq1 : 1 ≤ q) (hqm : (2 * q + 1) * 2 ^ (t - 1) ≤ m),
      T = cRoundSpec hm rG rP rX hG hP hX hGP hGX t q ht hq1 hqm := by
  unfold cRoundList at hT
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hT
  exact ⟨idx.val + 1, by omega, _, rfl⟩

private theorem pairwise_lt_finRange (N : ℕ) :
    (List.finRange N).Pairwise fun a b => a.val < b.val := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

theorem pRoundList_disjoint {n s m : ℕ} (hm : m ≤ n) (rP rX : ℕ)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hPX : rP ≠ rX) (t : ℕ) (ht : 1 ≤ t) :
    (pRoundList hm rP rX hP hX hPX t ht).Pairwise
      fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo := by
  unfold pRoundList; rw [List.pairwise_map]
  refine (pairwise_lt_finRange _).imp fun {a b} hab => Or.inl ?_
  dsimp only [pRoundSpec]
  have h1 : (a.val + 1) * 2 ^ t ≤ b.val * 2 ^ t := Nat.mul_le_mul_right _ hab
  have hpos : 1 ≤ (a.val + 1) * 2 ^ t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  omega

theorem gRoundList_disjoint {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (t : ℕ) (ht : 1 ≤ t) :
    (gRoundList hm rG rP rX hG hP hX hGP hGX t ht).Pairwise
      fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo := by
  unfold gRoundList; rw [List.pairwise_map]
  refine (pairwise_lt_finRange _).imp fun {a b} hab => Or.inl ?_
  dsimp only [gRoundSpec]
  have h1 : (a.val + 1) * 2 ^ t ≤ b.val * 2 ^ t := Nat.mul_le_mul_right _ hab
  have hpos : 1 ≤ (a.val + 1) * 2 ^ t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  omega

theorem cRoundList_disjoint {n s m : ℕ} (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s) (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (t : ℕ) (ht : 1 ≤ t) :
    (cRoundList hm rG rP rX hG hP hX hGP hGX t ht).Pairwise
      fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo := by
  unfold cRoundList; dsimp only; rw [List.pairwise_map]
  refine (pairwise_lt_finRange _).imp fun {a b} hab => Or.inl ?_
  dsimp only [cRoundSpec]
  have hpos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
  have hlt : (2 * (a.val + 1) + 1) * 2 ^ (t - 1) < 2 * (b.val + 1) * 2 ^ (t - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have hge : 1 ≤ (2 * (a.val + 1) + 1) * 2 ^ (t - 1) := Nat.mul_pos (by omega) hpos
  omega

/-- Bundled block-disjoint Toffoli layer for building multi-round Draper circuits. -/
structure DisjointToffoliLayer (n s : ℕ) where
  /-- List of pairwise block-disjoint Toffoli specifications in this layer. -/
  specs : List (BlockToffoliSpec n s)
  disj : specs.Pairwise fun T₁ T₂ => T₁.hi < T₂.lo ∨ T₂.hi < T₁.lo

/-- The `4 * Nat.log 2 m` layers of the forward Draper carry tree:
`P(1..L)`, `G(1..L)`, `C(L..1)`, `P(L..1)`. -/
@[expose] def carryTreeLayers {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) :
    List (DisjointToffoliLayer n s) :=
  let L := Nat.log 2 m
  let pUp : List (DisjointToffoliLayer n s) :=
    (List.finRange L).map fun t =>
      ⟨pRoundList hm rP rX hP hX hPX (t.val + 1) (by omega),
       pRoundList_disjoint hm rP rX hP hX hPX (t.val + 1) (by omega)⟩
  let gUp : List (DisjointToffoliLayer n s) :=
    (List.finRange L).map fun t =>
      ⟨gRoundList hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega),
       gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega)⟩
  let cDown : List (DisjointToffoliLayer n s) :=
    (List.finRange L).reverse.map fun t =>
      ⟨cRoundList hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega),
       cRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega)⟩
  pUp ++ gUp ++ cDown ++ pUp.reverse

/-- Permutation of a list of disjoint Toffoli layers executed head-to-tail. -/
@[expose] def layersPerm {n s : ℕ} :
    List (DisjointToffoliLayer n s) → Equiv.Perm (Fin (s * n) → Bool)
  | [] => Equiv.refl _
  | L :: rest => (toffoliListPerm L.specs).trans (layersPerm rest)

theorem layersPerm_nil {n s : ℕ} :
    layersPerm ([] : List (DisjointToffoliLayer n s)) = Equiv.refl _ := by rfl

theorem layersPerm_cons {n s : ℕ} (L : DisjointToffoliLayer n s)
    (rest : List (DisjointToffoliLayer n s)) :
    layersPerm (L :: rest) = (toffoliListPerm L.specs).trans (layersPerm rest) := by rfl

theorem layersPerm_singleton {n s : ℕ} (L : DisjointToffoliLayer n s) :
    layersPerm [L] = toffoliListPerm L.specs := by
  apply Equiv.ext; intro x; simp only [layersPerm, Equiv.trans_apply, Equiv.refl_apply]

theorem layersPerm_append {n s : ℕ} (l₁ l₂ : List (DisjointToffoliLayer n s)) :
    layersPerm (l₁ ++ l₂) = (layersPerm l₁).trans (layersPerm l₂) := by
  induction l₁ with
  | nil => apply Equiv.ext; intro x; rfl
  | cons L rest ih =>
    apply Equiv.ext; intro x; simp only [List.cons_append, layersPerm, Equiv.trans_apply, ih]

theorem layersPerm_reverse {n s : ℕ} (ls : List (DisjointToffoliLayer n s)) :
    layersPerm ls.reverse = (layersPerm ls).symm := by
  induction ls with
  | nil => apply Equiv.ext; intro x; rfl
  | cons L rest ih =>
    rw [List.reverse_cons, layersPerm_append, ih]
    apply Equiv.ext; intro x
    simp only [layersPerm, Equiv.trans_apply, Equiv.refl_apply, Equiv.symm_trans_apply]
    have hinv : (toffoliListPerm L.specs).symm = toffoliListPerm L.specs := by
      apply Equiv.ext; intro z
      exact (Equiv.symm_apply_eq _).mpr (toffoliListPerm_involutive L.specs L.disj z).symm
    rw [hinv]

/-- Forward Draper carry-lookahead tree compiled to a 1D `DynamicLineCircuit (s * n)`. -/
noncomputable def carryTreeCoreDynamic {n s : ℕ} (hs : 4 ≤ s) (m : ℕ) (hm : m ≤ n)
    (rG rP rX : ℕ) (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) : DynamicLineCircuit (s * n) :=
  DynamicLineCircuit.seqList
    ((carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX).map fun L =>
      parallelToffoliLayer (by omega) L.specs L.disj)

/-- Exact inverse Draper carry-lookahead tree compiled to a 1D `DynamicLineCircuit (s * n)` by
reversing the list of self-inverse `parallelToffoliLayer` rounds. -/
noncomputable def carryTreeCoreInvDynamic {n s : ℕ} (hs : 4 ≤ s) (m : ℕ) (hm : m ≤ n)
    (rG rP rX : ℕ) (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) : DynamicLineCircuit (s * n) :=
  DynamicLineCircuit.seqList
    ((carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX).reverse.map fun L =>
      parallelToffoliLayer (by omega) L.specs L.disj)

private theorem length_carryTreeLayers {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) :
    (carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX).length = 4 * Nat.log 2 m := by
  unfold carryTreeLayers; dsimp only
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_finRange]
  ring

theorem carryTreeCoreDynamic_depth_le {n s : ℕ} (hs : 4 ≤ s) (m : ℕ) (hm : m ≤ n)
    (rG rP rX : ℕ) (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) :
    (carryTreeCoreDynamic hs m hm rG rP rX hG hP hX hGP hGX hPX).depth ≤
      4 * Nat.log 2 m * (88 * s + 27) := by
  unfold carryTreeCoreDynamic
  have h := DynamicLineCircuit.depth_seqList_le
    ((carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX).map fun L =>
      parallelToffoliLayer (by omega) L.specs L.disj) (88 * s + 27) fun C hC => by
    obtain ⟨L, _, rfl⟩ := List.mem_map.mp hC
    exact parallelToffoliLayer_depth_le (by omega) L.specs L.disj
  simpa [List.length_map, length_carryTreeLayers] using h

theorem carryTreeCoreInvDynamic_depth_le {n s : ℕ} (hs : 4 ≤ s) (m : ℕ) (hm : m ≤ n)
    (rG rP rX : ℕ) (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) :
    (carryTreeCoreInvDynamic hs m hm rG rP rX hG hP hX hGP hGX hPX).depth ≤
      4 * Nat.log 2 m * (88 * s + 27) := by
  unfold carryTreeCoreInvDynamic
  have h := DynamicLineCircuit.depth_seqList_le
    ((carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX).reverse.map fun L =>
      parallelToffoliLayer (by omega) L.specs L.disj) (88 * s + 27) fun C hC => by
    obtain ⟨L, _, rfl⟩ := List.mem_map.mp hC
    exact parallelToffoliLayer_depth_le (by omega) L.specs L.disj
  simpa [List.length_map, List.length_reverse, length_carryTreeLayers] using h

private theorem seqList_layers_implementsUnitary {n s : ℕ} (hs : 3 ≤ s)
    (ls : List (DisjointToffoliLayer n s)) :
    (DynamicLineCircuit.seqList
      (ls.map fun L => parallelToffoliLayer hs L.specs L.disj)).ImplementsUnitary
      (busAncSet s n (by omega)) (permUnitary (layersPerm ls)) := by
  have h := DynamicLineCircuit.implementsUnitary_seqList (busAncSet s n (by omega))
    (ls.map fun L =>
      (parallelToffoliLayer hs L.specs L.disj, permUnitary (toffoliListPerm L.specs)))
    (fun p hp => by
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
      rw [← foldr_unitary_eq_permUnitary]
      exact parallelToffoliLayer_implementsUnitary hs L.specs L.disj)
    (fun p hp => by
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
      rw [← foldr_unitary_eq_permUnitary]
      exact parallelToffoliLayer_preservesAncZero hs L.specs)
  have hfold : ∀ (l : List (DisjointToffoliLayer n s)),
      (l.map fun L => (parallelToffoliLayer hs L.specs L.disj,
        permUnitary (toffoliListPerm L.specs))).foldr (fun p acc => acc * p.2) 1 =
      permUnitary (layersPerm l) := by
    intro l
    induction l with
    | nil => simp [layersPerm, permUnitary_refl]
    | cons L rest ih =>
      rw [List.map_cons, List.foldr_cons, ih, layersPerm, permUnitary_mul_permUnitary]
  have hmap : (ls.map fun L => (parallelToffoliLayer hs L.specs L.disj,
      permUnitary (toffoliListPerm L.specs))).map Prod.fst =
      ls.map fun L => parallelToffoliLayer hs L.specs L.disj := by
    rw [List.map_map]; rfl
  rw [hmap, hfold ls] at h
  exact h

theorem carryTreeCoreDynamic_implementsUnitary {n s : ℕ} (hs : 4 ≤ s) (m : ℕ) (hm : m ≤ n)
    (rG rP rX : ℕ) (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) :
    (carryTreeCoreDynamic hs m hm rG rP rX hG hP hX hGP hGX hPX).ImplementsUnitary
      (busAncSet s n (by omega))
      (permUnitary (layersPerm (carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX))) :=
  seqList_layers_implementsUnitary (by omega) _

theorem carryTreeCoreInvDynamic_implementsUnitary {n s : ℕ} (hs : 4 ≤ s) (m : ℕ) (hm : m ≤ n)
    (rG rP rX : ℕ) (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX) :
    (carryTreeCoreInvDynamic hs m hm rG rP rX hG hP hX hGP hGX hPX).ImplementsUnitary
      (busAncSet s n (by omega))
      (permUnitary (layersPerm (carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX)).symm) := by
  rw [← layersPerm_reverse]
  exact seqList_layers_implementsUnitary (by omega) _

theorem layersPerm_preserves_busAnc {n s : ℕ} (hs : 3 ≤ s)
    (ls : List (DisjointToffoliLayer n s)) (x : Fin (s * n) → Bool)
    (a : Fin (s * n)) (ha : a ∈ busAncSet s n (by omega)) :
    layersPerm ls x a = x a := by
  rw [mem_busAncSet_iff] at ha
  obtain ⟨k, rfl⟩ := ha
  induction ls generalizing x with
  | nil => rfl
  | cons L rest ih =>
    simp only [layersPerm, Equiv.trans_apply]
    rw [ih, toffoliListPerm_apply_of_forall_ne L.specs x _ fun T _ =>
      BlockToffoliSpec.wire_ne (n := n) (s := s) k.isLt (by omega)
        (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) fun h => by
        have := congrArg Prod.snd h; have := T.hr₃; omega]

end Papers.arxiv_2504_20832
