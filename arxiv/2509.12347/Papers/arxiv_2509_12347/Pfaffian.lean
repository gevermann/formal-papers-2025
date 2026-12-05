module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pfaffian and Division-Free Alternating-Clow Dynamic Program

This module defines the Pfaffian (`eq:Pfaffdef`, `main.tex:459`) of an `n × n` alternating
(skew-symmetric with zero diagonal) matrix over an arbitrary commutative ring `R`, and proves its
exact equality with Rote's division-free alternating-clow dynamic program (`clowPfaffian`), which
underlies both the polynomial-size division-free arithmetic circuit (`prop:Pfaffian`,
`main.tex:467-470`, constructed in `PfaffianCircuit.lean`) and the `O*(2^p)` evaluation over the
squarefree ring in `ModulatorAlgorithm.lean`.

## Main definitions

* `Papers.arxiv_2509_12347.IsAlternating`: alternating (skew-symmetric with zero diagonal)
  matrix predicate, valid in every characteristic.
* `Papers.arxiv_2509_12347.pfaffianEven`, `Papers.arxiv_2509_12347.pfaffian`: canonical
  Pfaffian over `TauCeti.PerfectMatching (Fin (2 * m))` (and `0` for odd dimension).
* `Papers.arxiv_2509_12347.clowDP`, `Papers.arxiv_2509_12347.clowPfaffianEven`,
  `Papers.arxiv_2509_12347.clowPfaffian`: Rote's division-free `O(m^4)` alternating-clow DP.

## Main results

* `Papers.arxiv_2509_12347.pfaffianEven_map`, `Papers.arxiv_2509_12347.pfaffian_map`:
  functoriality of the Pfaffian under ring homomorphisms.
* `Papers.arxiv_2509_12347.pfaffianTerm_perm_eq`: representation invariance of Pfaffian summands
  under arbitrary matching-realizing permutations over any commutative ring.
* `Papers.arxiv_2509_12347.walkWeight_reverse`, `Papers.arxiv_2509_12347.cycleWeight_orientAt`,
  `Papers.arxiv_2509_12347.orientAt_orientAt`: alternating-walk reversal, dihedral cycle
  invariance, and involution lemmas underlying Rote's algorithm (completed in `PfaffianSimple.lean`,
  `PfaffianClows.lean`, and `PfaffianCircuit.lean`).
-/

public section

namespace Papers.arxiv_2509_12347

open Finset TauCeti

/-! ### Alternating matrices and canonical pairing on `Fin (2 * m)` -/

/-- A square matrix `A` is **alternating** if its diagonal is zero and `A j i = -A i j` for all
`i, j`. Over rings where `2` is not a zero-divisor this coincides with skew-symmetry `Aᵀ = -A`;
requiring `A i i = 0` explicitly makes the definition valid in every characteristic. -/
@[expose] def IsAlternating {n : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A j i = -A i j)

lemma IsAlternating.map {n : ℕ} {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) : IsAlternating (A.map f) :=
  ⟨fun i => by simp [hA.1 i], fun i j => by simp [hA.2 i j]⟩

lemma IsAlternating.submatrix_equiv {n m : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (e : Fin m → Fin n) :
    IsAlternating (A.submatrix e e) :=
  ⟨fun i => hA.1 (e i), fun i j => hA.2 (e i) (e j)⟩

/-- Pair index `⌊v / 2⌋` of `v : Fin (2 * m)`. -/
@[expose] def pairIdx {m : ℕ} (v : Fin (2 * m)) : Fin m :=
  ⟨v.val / 2, by omega⟩

/-- Even vertex `2 * h` of pair `h : Fin m`. -/
@[expose] def evenVert {m : ℕ} (h : Fin m) : Fin (2 * m) :=
  ⟨2 * h.val, by omega⟩

/-- Odd vertex `2 * h + 1` of pair `h : Fin m`. -/
@[expose] def oddVert {m : ℕ} (h : Fin m) : Fin (2 * m) :=
  ⟨2 * h.val + 1, by omega⟩

/-- Canonical mate of `v : Fin (2 * m)` in the base matching `M₀ = {{2h, 2h+1}}`. -/
@[expose] def pairMate {m : ℕ} (v : Fin (2 * m)) : Fin (2 * m) :=
  if h : v.val % 2 = 0 then ⟨v.val + 1, by omega⟩ else ⟨v.val - 1, by omega⟩

/-- Parity sign of `v : Fin (2 * m)` (`+1` if `v` is even, `-1` if `v` is odd). -/
@[expose] def pairSign (R : Type*) [Ring R] {m : ℕ} (v : Fin (2 * m)) : R :=
  if v.val % 2 = 0 then 1 else -1

@[simp] lemma evenVert_val_mod_two {m : ℕ} (h : Fin m) : (evenVert h).val % 2 = 0 := by
  simp [evenVert]

@[simp] lemma oddVert_val_mod_two {m : ℕ} (h : Fin m) : (oddVert h).val % 2 = 1 := by
  dsimp only [oddVert]; omega

@[simp] lemma pairIdx_evenVert {m : ℕ} (h : Fin m) : pairIdx (evenVert h) = h := by
  ext; simp [pairIdx, evenVert]

@[simp] lemma pairIdx_oddVert {m : ℕ} (h : Fin m) : pairIdx (oddVert h) = h := by
  ext; dsimp only [pairIdx, oddVert]; omega

@[simp] lemma pairMate_evenVert {m : ℕ} (h : Fin m) : pairMate (evenVert h) = oddVert h := by
  ext; simp [pairMate, evenVert, oddVert]

@[simp] lemma pairMate_oddVert {m : ℕ} (h : Fin m) : pairMate (oddVert h) = evenVert h := by
  ext; simp [pairMate, evenVert, oddVert]

@[simp] lemma pairMate_pairMate {m : ℕ} (v : Fin (2 * m)) : pairMate (pairMate v) = v := by
  ext
  by_cases h : v.val % 2 = 0
  · simp only [pairMate, h, ↓reduceDIte]
    have h1 : ¬ ((v.val + 1) % 2 = 0) := by omega
    simp only [h1, ↓reduceDIte]
    omega
  · simp only [pairMate, h, ↓reduceDIte]
    have h1 : (v.val - 1) % 2 = 0 := by omega
    simp only [h1, ↓reduceDIte]
    omega

lemma pairMate_involutive {m : ℕ} : Function.Involutive (pairMate (m := m)) :=
  pairMate_pairMate

lemma pairMate_ne {m : ℕ} (v : Fin (2 * m)) : pairMate v ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [pairMate] at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

@[simp] lemma pairIdx_pairMate {m : ℕ} (v : Fin (2 * m)) : pairIdx (pairMate v) = pairIdx v := by
  ext
  dsimp only [pairIdx, pairMate]
  split_ifs <;> dsimp only <;> omega

lemma pairIdx_eq_iff {m : ℕ} (u v : Fin (2 * m)) :
    pairIdx u = pairIdx v ↔ u = v ∨ u = pairMate v := by
  constructor
  · intro h
    have hv : u.val / 2 = v.val / 2 := congrArg Fin.val h
    by_cases heq : u.val = v.val
    · exact Or.inl (Fin.ext heq)
    · right
      ext
      dsimp only [pairMate]
      split_ifs <;> dsimp only <;> omega
  · rintro (rfl | rfl)
    · rfl
    · exact pairIdx_pairMate v

lemma eq_evenVert_or_oddVert {m : ℕ} (v : Fin (2 * m)) :
    v = evenVert (pairIdx v) ∨ v = oddVert (pairIdx v) := by
  by_cases h : v.val % 2 = 0
  · left; ext; simp [evenVert, pairIdx]; omega
  · right; ext; simp [oddVert, pairIdx]; omega

lemma evenVert_ne_oddVert {m : ℕ} (h₁ h₂ : Fin m) : evenVert h₁ ≠ oddVert h₂ := by
  intro h
  have := congrArg Fin.val h
  simp only [evenVert, oddVert] at this
  omega

lemma evenVert_injective {m : ℕ} : Function.Injective (evenVert (m := m)) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [evenVert] at this
  exact Fin.ext (by omega)

lemma oddVert_injective {m : ℕ} : Function.Injective (oddVert (m := m)) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [oddVert] at this
  exact Fin.ext (by omega)

@[simp] lemma pairSign_evenVert (R : Type*) [Ring R] {m : ℕ} (h : Fin m) :
    pairSign R (evenVert h) = 1 := by
  simp [pairSign, evenVert]

@[simp] lemma pairSign_oddVert (R : Type*) [Ring R] {m : ℕ} (h : Fin m) :
    pairSign R (oddVert h) = -1 := by
  simp [pairSign, oddVert]

@[simp] lemma pairSign_pairMate (R : Type*) [Ring R] {m : ℕ} (v : Fin (2 * m)) :
    pairSign R (pairMate v) = -pairSign R v := by
  by_cases h : v.val % 2 = 0
  · have h1 : ¬ ((v.val + 1) % 2 = 0) := by omega
    simp [pairSign, pairMate, h, h1]
  · have h1 : (v.val - 1) % 2 = 0 := by omega
    simp [pairSign, pairMate, h, h1]

lemma map_pairSign {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {m : ℕ} (v : Fin (2 * m)) :
    f (pairSign R v) = pairSign S v := by
  dsimp only [pairSign]
  split_ifs <;> simp

/-- Base matching permutation `pairMatePerm : Equiv.Perm (Fin (2 * m))` swapping `2h ↔ 2h+1`. -/
@[expose] def pairMatePerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  pairMate_involutive.toPerm pairMate

@[simp] lemma pairMatePerm_apply {m : ℕ} (v : Fin (2 * m)) : pairMatePerm m v = pairMate v :=
  rfl

/-! ### Canonical Pfaffian (`eq:Pfaffdef`, `main.tex:459`) -/

/-- Left endpoints `{u | u < M u}` of a perfect matching `M` on `Fin (2 * m)`. -/
def leftEnds {m : ℕ} (M : PerfectMatching (Fin (2 * m))) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun u => u < M.val u

lemma card_leftEnds {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    (leftEnds M).card = m := by
  let R := Finset.univ.filter fun u : Fin (2 * m) => M.val u < u
  have hdisj : Disjoint (leftEnds M) R := by
    rw [Finset.disjoint_left]
    intro u hu hru
    simp only [leftEnds, R, Finset.mem_filter, Finset.mem_univ, true_and] at hu hru
    exact lt_asymm hu hru
  have hunion : leftEnds M ∪ R = Finset.univ := by
    ext u
    simp only [Finset.mem_union, leftEnds, R, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (M.apply_ne u).symm
  have hbij : (leftEnds M).card = R.card := by
    refine Finset.card_bij (fun u _ => M.val u) ?_ ?_ ?_
    · intro u hu
      simp only [leftEnds, R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simpa only [M.apply_apply] using hu
    · intro u₁ _ u₂ _ h
      exact M.val.injective h
    · intro v hv
      refine ⟨M.val v, ?_, M.apply_apply v⟩
      simp only [leftEnds, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa only [M.apply_apply] using hv
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- The `r`-th left endpoint of a perfect matching `M`, ordered ascending. -/
noncomputable def leftEnd {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    Fin m ↪o Fin (2 * m) :=
  (leftEnds M).orderEmbOfFin (card_leftEnds M)

lemma leftEnd_lt_partner {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (r : Fin m) :
    leftEnd M r < M.val (leftEnd M r) := by
  have hmem : leftEnd M r ∈ leftEnds M := Finset.orderEmbOfFin_mem _ _ r
  simpa only [leftEnds, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- Canonical permutation `π_M : Equiv.Perm (Fin (2 * m))` sending `2r ↦ leftEnd M r` and
`2r + 1 ↦ M (leftEnd M r)`. -/
noncomputable def canonicalPerm {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * m)) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun x =>
    if x.val % 2 = 0 then leftEnd M (pairIdx x) else M.val (leftEnd M (pairIdx x))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · have hp : pairIdx x = pairIdx y := (leftEnd M).injective hxy
      have := congrArg Fin.val hp
      simp only [pairIdx] at this
      exact Fin.ext (by omega)
    · have h1 := leftEnd_lt_partner M (pairIdx x)
      have h2 := leftEnd_lt_partner M (pairIdx y)
      rw [hxy, M.apply_apply] at h1
      exact absurd h1 (not_lt_of_ge h2.le)
    · have h1 := leftEnd_lt_partner M (pairIdx x)
      have h2 := leftEnd_lt_partner M (pairIdx y)
      rw [← hxy, M.apply_apply] at h2
      exact absurd h2 (not_lt_of_ge h1.le)
    · have hp : pairIdx x = pairIdx y := (leftEnd M).injective (M.val.injective hxy)
      have := congrArg Fin.val hp
      simp only [pairIdx] at this
      exact Fin.ext (by omega)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

@[simp] lemma canonicalPerm_evenVert {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (r : Fin m) :
    canonicalPerm M (evenVert r) = leftEnd M r := by
  simp [canonicalPerm, evenVert, pairIdx]

@[simp] lemma canonicalPerm_oddVert {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (r : Fin m) :
    canonicalPerm M (oddVert r) = M.val (leftEnd M r) := by
  change (if (oddVert r).val % 2 = 0 then leftEnd M (pairIdx (oddVert r))
    else M.val (leftEnd M (pairIdx (oddVert r)))) = M.val (leftEnd M r)
  simp [oddVert_val_mod_two, pairIdx_oddVert]

/-- Canonical sign `sgn(M) ∈ {-1, 1}` of a perfect matching `M` on `Fin (2 * m)`. -/
noncomputable def pfaffianSign {m : ℕ} (M : PerfectMatching (Fin (2 * m))) : ℤˣ :=
  Equiv.Perm.sign (canonicalPerm M)

/-- **Pfaffian of an even-dimensional matrix** `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`
(`eq:Pfaffdef`, `main.tex:459`). -/
@[expose] noncomputable def pfaffianEven {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  ∑ M : PerfectMatching (Fin (2 * m)),
    ((pfaffianSign M : ℤ) : R) * ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r))

/-- **Pfaffian of an `n × n` matrix** `A` over a commutative ring `R` (`eq:Pfaffdef`,
`main.tex:459`), defined to be `0` when `n` is odd. -/
@[expose] noncomputable def pfaffian {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : R :=
  if h : n % 2 = 0 then
    pfaffianEven (A.submatrix (Fin.cast (by omega : 2 * (n / 2) = n))
      (Fin.cast (by omega : 2 * (n / 2) = n)))
  else 0

lemma pfaffianEven_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    f (pfaffianEven A) = pfaffianEven (A.map f) := by
  simp [pfaffianEven, map_sum, map_mul, map_prod, map_intCast]

lemma pfaffian_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    f (pfaffian A) = pfaffian (A.map f) := by
  dsimp only [pfaffian]
  split_ifs
  · rw [pfaffianEven_map]
    rfl
  · exact map_zero f

lemma pfaffianEven_zero {R : Type*} [CommRing R] (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) :
    pfaffianEven A = 1 := by
  have : IsEmpty (Fin (2 * 0)) := ⟨fun x => by have := x.isLt; omega⟩
  rw [pfaffianEven, Fintype.sum_unique]
  have hperm : canonicalPerm (default : PerfectMatching (Fin (2 * 0))) = 1 := by
    ext x; exact isEmptyElim x
  simp [pfaffianSign, hperm]

/-! #### Representation invariance of the Pfaffian summand -/

/-- Lift a permutation `τ : Equiv.Perm (Fin m)` to pairs `{2r, 2r+1}` of `Fin (2 * m)`. -/
@[expose] def blockPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun v := if v.val % 2 = 0 then evenVert (τ (pairIdx v)) else oddVert (τ (pairIdx v))
  invFun v := if v.val % 2 = 0 then evenVert (τ.symm (pairIdx v)) else oddVert (τ.symm (pairIdx v))
  left_inv v := by
    rcases eq_evenVert_or_oddVert v with h | h
    · conv_lhs => rw [h]
      simp only [evenVert_val_mod_two, ↓reduceIte, pairIdx_evenVert, Equiv.symm_apply_apply]
      exact h.symm
    · conv_lhs => rw [h]
      simp only [oddVert_val_mod_two, Nat.one_ne_zero, ↓reduceIte, pairIdx_oddVert,
        Equiv.symm_apply_apply]
      exact h.symm
  right_inv v := by
    rcases eq_evenVert_or_oddVert v with h | h
    · conv_lhs => rw [h]
      simp only [evenVert_val_mod_two, ↓reduceIte, pairIdx_evenVert, Equiv.apply_symm_apply]
      exact h.symm
    · conv_lhs => rw [h]
      simp only [oddVert_val_mod_two, Nat.one_ne_zero, ↓reduceIte, pairIdx_oddVert,
        Equiv.apply_symm_apply]
      exact h.symm

@[simp] lemma blockPerm_evenVert {m : ℕ} (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    blockPerm τ (evenVert r) = evenVert (τ r) := by
  change (if (evenVert r).val % 2 = 0 then evenVert (τ (pairIdx (evenVert r)))
    else oddVert (τ (pairIdx (evenVert r)))) = evenVert (τ r)
  simp [evenVert_val_mod_two, pairIdx_evenVert]

@[simp] lemma blockPerm_oddVert {m : ℕ} (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    blockPerm τ (oddVert r) = oddVert (τ r) := by
  change (if (oddVert r).val % 2 = 0 then evenVert (τ (pairIdx (oddVert r)))
    else oddVert (τ (pairIdx (oddVert r)))) = oddVert (τ r)
  simp [oddVert_val_mod_two, pairIdx_oddVert]

private lemma blockPerm_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    blockPerm (τ₁ * τ₂) = blockPerm τ₁ * blockPerm τ₂ := by
  ext v
  rcases eq_evenVert_or_oddVert v with h | h
  · rw [h]; simp
  · rw [h]; simp

private lemma blockPerm_one {m : ℕ} : blockPerm (1 : Equiv.Perm (Fin m)) = 1 := by
  ext v
  rcases eq_evenVert_or_oddVert v with h | h
  · rw [h]; simp
  · rw [h]; simp

private lemma blockPerm_swap {m : ℕ} (a b : Fin m) :
    blockPerm (Equiv.swap a b) =
      Equiv.swap (evenVert a) (evenVert b) * Equiv.swap (oddVert a) (oddVert b) := by
  ext v
  rcases eq_evenVert_or_oddVert v with h | h
  · rw [h, blockPerm_evenVert, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (evenVert_ne_oddVert _ _) (evenVert_ne_oddVert _ _)]
    by_cases ha : pairIdx v = a
    · subst ha; simp [Equiv.swap_apply_left]
    · by_cases hb : pairIdx v = b
      · subst hb; simp [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne (fun h => ha (evenVert_injective h))
            (fun h => hb (evenVert_injective h))]
  · rw [h, blockPerm_oddVert, Equiv.Perm.mul_apply]
    by_cases ha : pairIdx v = a
    · subst ha
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (evenVert_ne_oddVert _ _).symm
          (evenVert_ne_oddVert _ _).symm]
    · by_cases hb : pairIdx v = b
      · subst hb
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (evenVert_ne_oddVert _ _).symm
            (evenVert_ne_oddVert _ _).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne (fun h => ha (oddVert_injective h))
            (fun h => hb (oddVert_injective h)),
          Equiv.swap_apply_of_ne_of_ne (evenVert_ne_oddVert _ _).symm
            (evenVert_ne_oddVert _ _).symm]

lemma sign_blockPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (blockPerm τ) = 1 := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => rw [blockPerm_one, map_one]
  | swap_mul σ a b hab ih =>
    rw [blockPerm_mul, map_mul, ih, mul_one, blockPerm_swap, map_mul,
      Equiv.Perm.sign_swap (fun h => hab (evenVert_injective h)),
      Equiv.Perm.sign_swap (fun h => hab (oddVert_injective h))]
    rfl

/-- Flip a chosen subset `S : Finset (Fin m)` of pairs `{2r, 2r+1}` in `Fin (2 * m)`. -/
@[expose] def flipPerm {m : ℕ} (S : Finset (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun v := if pairIdx v ∈ S then pairMate v else v
  invFun v := if pairIdx v ∈ S then pairMate v else v
  left_inv v := by
    by_cases h : pairIdx v ∈ S <;> simp [h]
  right_inv v := by
    by_cases h : pairIdx v ∈ S <;> simp [h]

@[simp] lemma flipPerm_evenVert {m : ℕ} (S : Finset (Fin m)) (r : Fin m) :
    flipPerm S (evenVert r) = if r ∈ S then oddVert r else evenVert r := by
  change (if pairIdx (evenVert r) ∈ S then pairMate (evenVert r) else evenVert r) = _
  simp

@[simp] lemma flipPerm_oddVert {m : ℕ} (S : Finset (Fin m)) (r : Fin m) :
    flipPerm S (oddVert r) = if r ∈ S then evenVert r else oddVert r := by
  change (if pairIdx (oddVert r) ∈ S then pairMate (oddVert r) else oddVert r) = _
  simp

lemma sign_flipPerm {m : ℕ} (S : Finset (Fin m)) :
    Equiv.Perm.sign (flipPerm S) = ∏ _r ∈ S, (-1 : ℤˣ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : flipPerm (∅ : Finset (Fin m)) = 1 := by ext v; simp [flipPerm]
    rw [h1, map_one, Finset.prod_empty]
  | insert a s ha ih =>
    have hmul : flipPerm (insert a s) =
        Equiv.swap (evenVert a) (oddVert a) * flipPerm s := by
      ext v
      rcases eq_evenVert_or_oddVert v with hv | hv
      · rw [hv, flipPerm_evenVert, Equiv.Perm.mul_apply, flipPerm_evenVert]
        by_cases hva : pairIdx v = a
        · subst hva
          simp [ha, Equiv.swap_apply_left]
        · by_cases hvs : pairIdx v ∈ s
          · simp only [Finset.mem_insert, hva, false_or, hvs, ↓reduceIte]
            rw [Equiv.swap_apply_of_ne_of_ne (evenVert_ne_oddVert _ _).symm
              (fun h => hva (oddVert_injective h))]
          · simp only [Finset.mem_insert, hva, false_or, hvs, ↓reduceIte]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hva (evenVert_injective h))
              (evenVert_ne_oddVert _ _)]
      · rw [hv, flipPerm_oddVert, Equiv.Perm.mul_apply, flipPerm_oddVert]
        by_cases hva : pairIdx v = a
        · subst hva
          simp [ha, Equiv.swap_apply_right]
        · by_cases hvs : pairIdx v ∈ s
          · simp only [Finset.mem_insert, hva, false_or, hvs, ↓reduceIte]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hva (evenVert_injective h))
              (evenVert_ne_oddVert _ _)]
          · simp only [Finset.mem_insert, hva, false_or, hvs, ↓reduceIte]
            rw [Equiv.swap_apply_of_ne_of_ne (evenVert_ne_oddVert _ _).symm
              (fun h => hva (oddVert_injective h))]
    rw [hmul, map_mul, ih, Equiv.Perm.sign_swap (evenVert_ne_oddVert a a), Finset.prod_insert ha]

/-- **Representation invariance of Pfaffian summands**: for any alternating matrix `A` over any
commutative ring `R`, any permutation `π` whose pairs `(π (2r), π (2r+1))` realize the matching
`M` yields the exact canonical Pfaffian term of `M`. -/
theorem pfaffianTerm_perm_eq {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    (M : PerfectMatching (Fin (2 * m))) (π : Equiv.Perm (Fin (2 * m)))
    (hπ : ∀ r : Fin m, M.val (π (evenVert r)) = π (oddVert r)) :
    ((Equiv.Perm.sign π : ℤ) : R) * ∏ r : Fin m, A (π (evenVert r)) (π (oddVert r)) =
      ((pfaffianSign M : ℤ) : R) * ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r)) := by
  let σ : Equiv.Perm (Fin (2 * m)) := (canonicalPerm M)⁻¹ * π
  have hcomm : ∀ v : Fin (2 * m), σ (pairMate v) = pairMate (σ v) := by
    intro v
    have hMcan : ∀ x : Fin (2 * m), M.val (canonicalPerm M x) = canonicalPerm M (pairMate x) := by
      intro x
      rcases eq_evenVert_or_oddVert x with hx | hx
      · rw [hx, pairMate_evenVert, canonicalPerm_evenVert, canonicalPerm_oddVert]
      · rw [hx, pairMate_oddVert, canonicalPerm_oddVert, canonicalPerm_evenVert, M.apply_apply]
    have hMπ : ∀ x : Fin (2 * m), M.val (π x) = π (pairMate x) := by
      intro x
      rcases eq_evenVert_or_oddVert x with hx | hx
      · rw [hx, pairMate_evenVert, hπ]
      · rw [hx, pairMate_oddVert, ← hπ, M.apply_apply]
    apply (canonicalPerm M).injective
    simp only [σ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [← hMcan, Equiv.apply_symm_apply, hMπ]
  let fτ : Fin m → Fin m := fun r => pairIdx (σ (evenVert r))
  have hfτ_inj : Function.Injective fτ := by
    intro r₁ r₂ h
    rcases (pairIdx_eq_iff _ _).mp h with heq | heq
    · exact evenVert_injective (σ.injective heq)
    · rw [← hcomm, pairMate_evenVert] at heq
      exact absurd (σ.injective heq) (evenVert_ne_oddVert r₁ r₂)
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
  have hτ_apply : ∀ r : Fin m, τ r = pairIdx (σ (evenVert r)) := fun _ => rfl
  let S : Finset (Fin m) := Finset.univ.filter fun r => (σ (evenVert r)).val % 2 = 1
  have hσ_eq : σ = blockPerm τ * flipPerm S := by
    ext v
    rcases eq_evenVert_or_oddVert v with hv | hv
    · rw [hv]
      set r := pairIdx v
      by_cases hodd : (σ (evenVert r)).val % 2 = 1
      · have hrS : r ∈ S := by simp [S, hodd]
        have hval : σ (evenVert r) = oddVert (τ r) := by
          rcases eq_evenVert_or_oddVert (σ (evenVert r)) with he | ho
          · have hmod : (σ (evenVert r)).val % 2 = 0 := by rw [he, evenVert_val_mod_two]
            omega
          · simpa only [hτ_apply] using ho
        simp only [Equiv.Perm.mul_apply, flipPerm_evenVert, hrS, ↓reduceIte, blockPerm_oddVert]
        exact congrArg Fin.val hval
      · have hrS : r ∉ S := by simp [S, hodd]
        have hval : σ (evenVert r) = evenVert (τ r) := by
          rcases eq_evenVert_or_oddVert (σ (evenVert r)) with he | ho
          · simpa only [hτ_apply] using he
          · have hmod : (σ (evenVert r)).val % 2 = 1 := by rw [ho, oddVert_val_mod_two]
            omega
        simp only [Equiv.Perm.mul_apply, flipPerm_evenVert, hrS, ↓reduceIte, blockPerm_evenVert]
        exact congrArg Fin.val hval
    · rw [hv]
      set r := pairIdx v
      have hlhs : σ (oddVert r) = pairMate (σ (evenVert r)) := by
        rw [← pairMate_evenVert, hcomm]
      rw [hlhs]
      by_cases hodd : (σ (evenVert r)).val % 2 = 1
      · have hrS : r ∈ S := by simp [S, hodd]
        have hval : σ (evenVert r) = oddVert (τ r) := by
          rcases eq_evenVert_or_oddVert (σ (evenVert r)) with he | ho
          · have hmod : (σ (evenVert r)).val % 2 = 0 := by rw [he, evenVert_val_mod_two]
            omega
          · simpa only [hτ_apply] using ho
        rw [hval, pairMate_oddVert]
        simp only [Equiv.Perm.mul_apply, flipPerm_oddVert, hrS, ↓reduceIte, blockPerm_evenVert]
      · have hrS : r ∉ S := by simp [S, hodd]
        have hval : σ (evenVert r) = evenVert (τ r) := by
          rcases eq_evenVert_or_oddVert (σ (evenVert r)) with he | ho
          · simpa only [hτ_apply] using he
          · have hmod : (σ (evenVert r)).val % 2 = 1 := by rw [ho, oddVert_val_mod_two]
            omega
        rw [hval, pairMate_evenVert]
        simp only [Equiv.Perm.mul_apply, flipPerm_oddVert, hrS, ↓reduceIte, blockPerm_oddVert]
  have hsign_σ : Equiv.Perm.sign σ = ∏ _r ∈ S, (-1 : ℤˣ) := by
    rw [hσ_eq, map_mul, sign_blockPerm, one_mul, sign_flipPerm]
  have hπ_eq : π = canonicalPerm M * σ := by simp [σ]
  have hsign_π : ((Equiv.Perm.sign π : ℤ) : R) =
      ((pfaffianSign M : ℤ) : R) * ∏ r : Fin m, (if r ∈ S then (-1 : R) else 1) := by
    rw [hπ_eq, map_mul, hsign_σ, pfaffianSign]
    push_cast
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hSf : Finset.univ.filter (fun r : Fin m => r ∈ S) = S := by ext r; simp
    rw [hSf]
  have hterm : ∀ r : Fin m,
      A (π (evenVert r)) (π (oddVert r)) =
        (if r ∈ S then (-1 : R) else 1) * A (leftEnd M (τ r)) (M.val (leftEnd M (τ r))) := by
    intro r
    have hπ1 : π (evenVert r) = canonicalPerm M (blockPerm τ (flipPerm S (evenVert r))) := by
      rw [hπ_eq, hσ_eq]; rfl
    have hπ2 : π (oddVert r) = canonicalPerm M (blockPerm τ (flipPerm S (oddVert r))) := by
      rw [hπ_eq, hσ_eq]; rfl
    rw [hπ1, hπ2]
    by_cases hrS : r ∈ S
    · simp only [flipPerm_evenVert, flipPerm_oddVert, hrS, ↓reduceIte,
        blockPerm_oddVert, blockPerm_evenVert, canonicalPerm_oddVert, canonicalPerm_evenVert]
      rw [hA.2]
      ring
    · simp only [flipPerm_evenVert, flipPerm_oddVert, hrS, ↓reduceIte,
        blockPerm_oddVert, blockPerm_evenVert, canonicalPerm_oddVert, canonicalPerm_evenVert,
        one_mul]
  rw [hsign_π, Finset.prod_congr rfl (fun r _ => hterm r), Finset.prod_mul_distrib]
  have hsq : (∏ r : Fin m, (if r ∈ S then (-1 : R) else 1)) *
      (∏ r : Fin m, (if r ∈ S then (-1 : R) else 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    split_ifs <;> ring
  have hreidx : ∏ r : Fin m, A (leftEnd M (τ r)) (M.val (leftEnd M (τ r))) =
      ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r)) :=
    Equiv.prod_comp τ fun r => A (leftEnd M r) (M.val (leftEnd M r))
  rw [hreidx]
  calc
    ((pfaffianSign M : ℤ) : R) * (∏ r : Fin m, (if r ∈ S then (-1 : R) else 1)) *
        ((∏ r : Fin m, (if r ∈ S then (-1 : R) else 1)) *
          ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r)))
        = ((pfaffianSign M : ℤ) : R) *
            ((∏ r : Fin m, (if r ∈ S then (-1 : R) else 1)) *
              (∏ r : Fin m, (if r ∈ S then (-1 : R) else 1))) *
            ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r)) := by ring
    _ = ((pfaffianSign M : ℤ) : R) * ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r)) := by
          rw [hsq, mul_one]

/-! ### Alternating walks, cycles, and clows -/

/-- Alternating walk weight starting from `u`, visiting entry vertices `ws` (alternating `A`-edges
with `pairMate` `J`-edges weighted by `pairSign`), and ending with the `A`-edge into `target`. -/
@[expose] def walkWeight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Fin (2 * m) → List (Fin (2 * m)) → Fin (2 * m) → R
  | u, [], target => A u target
  | u, w :: ws, target => A u w * pairSign R w * walkWeight A (pairMate w) ws target

/-- Off-diagonal predicate for an alternating walk: no `A`-edge is a diagonal self-loop. -/
@[expose] def WalkOffDiag {m : ℕ} : Fin (2 * m) → List (Fin (2 * m)) → Fin (2 * m) → Prop
  | u, [], target => u ≠ target
  | u, w :: ws, target => u ≠ w ∧ WalkOffDiag (pairMate w) ws target

instance instDecidableWalkOffDiag {m : ℕ} (u : Fin (2 * m)) (ws : List (Fin (2 * m)))
    (target : Fin (2 * m)) : Decidable (WalkOffDiag u ws target) := by
  induction ws generalizing u with
  | nil => exact inferInstanceAs (Decidable (u ≠ target))
  | cons w ws ih =>
    have := ih (pairMate w)
    exact inferInstanceAs (Decidable (u ≠ w ∧ WalkOffDiag (pairMate w) ws target))

lemma walkWeight_eq_zero_of_not_offDiag {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) :
    ∀ {u : Fin (2 * m)} {ws : List (Fin (2 * m))} {target : Fin (2 * m)},
      ¬ WalkOffDiag u ws target → walkWeight A u ws target = 0
  | u, [], target, h => by
    have heq : u = target := Classical.byContradiction h
    subst heq; exact hA.1 u
  | u, w :: ws, target, h => by
    dsimp only [WalkOffDiag] at h
    rw [not_and_or] at h
    rcases h with huw | hws
    · have heq : u = w := Classical.byContradiction huw
      subst heq; simp [walkWeight, hA.1 u]
    · simp [walkWeight, walkWeight_eq_zero_of_not_offDiag hA hws]

lemma walkWeight_append {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    ∀ (u : Fin (2 * m)) (ws₁ : List (Fin (2 * m))) (w : Fin (2 * m))
      (ws₂ : List (Fin (2 * m))) (target : Fin (2 * m)),
      walkWeight A u (ws₁ ++ w :: ws₂) target =
        walkWeight A u ws₁ w * pairSign R w * walkWeight A (pairMate w) ws₂ target
  | u, [], w, ws₂, target => rfl
  | u, x :: xs, w, ws₂, target => by
    simp only [List.cons_append, walkWeight, walkWeight_append A (pairMate x) xs w ws₂ target]
    ring

lemma walkOffDiag_append {m : ℕ} :
    ∀ (u : Fin (2 * m)) (ws₁ : List (Fin (2 * m))) (w : Fin (2 * m))
      (ws₂ : List (Fin (2 * m))) (target : Fin (2 * m)),
      WalkOffDiag u (ws₁ ++ w :: ws₂) target ↔
        WalkOffDiag u ws₁ w ∧ WalkOffDiag (pairMate w) ws₂ target
  | u, [], w, ws₂, target => Iff.rfl
  | u, x :: xs, w, ws₂, target => by
    simp only [List.cons_append, WalkOffDiag, walkOffDiag_append (pairMate x) xs w ws₂ target,
      and_assoc]

lemma walkWeight_reverse {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) :
    ∀ (u target : Fin (2 * m)) (ws : List (Fin (2 * m))),
      walkWeight A target (ws.reverse.map pairMate) u = -walkWeight A u ws target
  | u, target, [] => by simp only [List.reverse_nil, List.map_nil, walkWeight]; exact hA.2 u target
  | u, target, w :: ws => by
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [walkWeight_append, walkWeight_reverse hA (pairMate w) target ws, pairSign_pairMate,
      pairMate_pairMate]
    simp only [walkWeight]
    rw [hA.2 u w]
    ring

lemma walkOffDiag_reverse {m : ℕ} :
    ∀ (u target : Fin (2 * m)) (ws : List (Fin (2 * m))),
      WalkOffDiag target (ws.reverse.map pairMate) u ↔ WalkOffDiag u ws target
  | u, target, [] => by simp [WalkOffDiag, ne_comm]
  | u, target, w :: ws => by
    simp only [List.reverse_cons, List.map_append, List.map_singleton, walkOffDiag_append,
      pairMate_pairMate, WalkOffDiag]
    rw [walkOffDiag_reverse (pairMate w) target ws, ne_comm, and_comm]

/-- A closed off-diagonal alternating walk `u → ws → u` is never fixed by `ws ↦ ws.reverse.map
pairMate`. -/
lemma reverse_map_pairMate_ne_of_walkOffDiag {m : ℕ} :
    ∀ (n : ℕ) (u : Fin (2 * m)) (ws : List (Fin (2 * m))),
      ws.length ≤ n → WalkOffDiag u ws u → ws.reverse.map pairMate ≠ ws
  | 0, u, [], _, h => absurd rfl h
  | 0, _, _ :: _, hlen, _ => absurd hlen (by simp)
  | n + 1, u, [], _, h => absurd rfl h
  | n + 1, u, [w], _, _ => by
    intro heq
    simp only [List.reverse_singleton, List.map_singleton, List.cons.injEq, and_true] at heq
    exact pairMate_ne w heq
  | n + 1, u, w₁ :: w₂ :: rest, hlen, h => by
    intro heq
    have hne : (w₂ :: rest) ≠ [] := List.cons_ne_nil _ _
    set mid := (w₂ :: rest).dropLast
    set wlast := (w₂ :: rest).getLast hne
    have hsplit : w₂ :: rest = mid ++ [wlast] := (List.dropLast_append_getLast hne).symm
    have hlen_mid : mid.length ≤ n := by
      have : (w₁ :: w₂ :: rest).length = mid.length + 2 := by
        rw [List.length_cons, hsplit, List.length_append, List.length_singleton]
      omega
    rw [hsplit] at heq h
    have heq' : pairMate wlast :: (mid.reverse.map pairMate ++ [pairMate w₁]) =
        w₁ :: (mid ++ [wlast]) := by
      simpa [List.reverse_cons, List.reverse_append, List.map_append] using heq
    obtain ⟨hfirst, htail⟩ := List.cons.inj heq'
    have hwlast : wlast = pairMate w₁ := by rw [← hfirst, pairMate_pairMate]
    have hmid_eq : mid.reverse.map pairMate = mid := by
      have hdrop := congrArg List.dropLast htail
      simpa [List.dropLast_append_of_ne_nil] using hdrop
    have hmid_off : WalkOffDiag (pairMate w₁) mid (pairMate w₁) := by
      have h1 : WalkOffDiag (pairMate w₁) (mid ++ [wlast]) u := h.2
      rw [walkOffDiag_append] at h1
      simpa [hwlast] using h1.1
    exact reverse_map_pairMate_ne_of_walkOffDiag n (pairMate w₁) mid hlen_mid hmid_off hmid_eq

/-- Weight of a nonempty alternating cycle `w :: ws` (including `pairSign w`). -/
@[expose] def cycleWeight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : List (Fin (2 * m)) → R
  | [] => 1
  | w :: ws => pairSign R w * walkWeight A (pairMate w) ws w

/-- Off-diagonal predicate for a nonempty alternating cycle `w :: ws`. -/
@[expose] def CycleOffDiag {m : ℕ} : List (Fin (2 * m)) → Prop
  | [] => True
  | w :: ws => WalkOffDiag (pairMate w) ws w

lemma cycleWeight_rotate_append {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (xs ys : List (Fin (2 * m))) :
    cycleWeight A (ys ++ xs) = cycleWeight A (xs ++ ys) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, cycleWeight]
      rw [walkWeight_append, walkWeight_append]
      ring

lemma cycleOffDiag_rotate_append {m : ℕ} (xs ys : List (Fin (2 * m))) :
    CycleOffDiag (ys ++ xs) ↔ CycleOffDiag (xs ++ ys) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, CycleOffDiag, walkOffDiag_append, and_comm]

lemma cycleWeight_reverse_map {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) (vs : List (Fin (2 * m))) :
    cycleWeight A (vs.reverse.map pairMate) = cycleWeight A vs := by
  cases vs with
  | nil => rfl
  | cons w ws =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [cycleWeight_rotate_append]
    simp only [List.singleton_append, cycleWeight, pairSign_pairMate, pairMate_pairMate,
      walkWeight_reverse hA (pairMate w) w ws]
    ring

lemma cycleOffDiag_reverse_map {m : ℕ} (vs : List (Fin (2 * m))) :
    CycleOffDiag (vs.reverse.map pairMate) ↔ CycleOffDiag vs := by
  cases vs with
  | nil => rfl
  | cons w ws =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [cycleOffDiag_rotate_append]
    simp only [List.singleton_append, CycleOffDiag, pairMate_pairMate,
      walkOffDiag_reverse (pairMate w) w ws]

/-! ### Dihedral orientation of pair-disjoint cycles (`orientAt`) -/

/-- Rotate a list `l` so that the first occurrence of `x` moves to the front. -/
private def rotateTo {α : Type*} [DecidableEq α] (l : List α) (x : α) : List α :=
  let i := l.idxOf x
  l.drop i ++ l.take i

private lemma rotateTo_length {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (rotateTo l x).length = l.length := by
  simp only [rotateTo, List.length_append, List.length_drop, List.length_take]
  omega

private lemma rotateTo_mem_iff {α : Type*} [DecidableEq α] (l : List α) (x y : α) :
    y ∈ rotateTo l x ↔ y ∈ l := by
  simp only [rotateTo, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro hy
    have hsplit := List.take_append_drop (l.idxOf x) l
    rw [← hsplit, List.mem_append] at hy
    exact hy.symm

private lemma rotateTo_perm {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (rotateTo l x).Perm l := by
  dsimp only [rotateTo]
  exact List.perm_append_comm.trans (by rw [List.take_append_drop])

private lemma rotateTo_head {α : Type*} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l) :
    ∃ rest, rotateTo l x = x :: rest := by
  dsimp only [rotateTo]
  have hlt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hdrop : l.drop (l.idxOf x) = l[l.idxOf x] :: l.drop (l.idxOf x + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [hdrop, List.getElem_idxOf]
  exact ⟨l.drop (l.idxOf x + 1) ++ l.take (l.idxOf x), rfl⟩

private lemma rotateTo_eq_of_append {α : Type*} [DecidableEq α] {xs ys : List α} {x : α}
    (hnd : (xs ++ x :: ys).Nodup) :
    rotateTo (xs ++ x :: ys) x = x :: (ys ++ xs) := by
  have hnot : x ∉ xs := by
    intro hx
    have := (List.nodup_append.mp hnd).2.2 x hx x List.mem_cons_self
    exact this rfl
  have hidx : (xs ++ x :: ys).idxOf x = xs.length := by
    rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, add_zero]
  simp only [rotateTo, hidx, List.drop_left, List.take_left, List.cons_append]

private lemma rotateTo_rotate_append {α : Type*} [DecidableEq α] {xs ys : List α} {x : α}
    (hnd : (xs ++ ys).Nodup) (hx : x ∈ xs ++ ys) :
    rotateTo (ys ++ xs) x = rotateTo (xs ++ ys) x := by
  have hnd' : (ys ++ xs).Nodup := (List.perm_append_comm.nodup_iff).mp hnd
  rw [List.mem_append] at hx
  rcases hx with hxs | hys
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hxs
    have h1 : rotateTo (a ++ x :: b ++ ys) x = x :: (b ++ ys ++ a) := by
      have := rotateTo_eq_of_append (xs := a) (ys := b ++ ys) (x := x) (by simpa using hnd)
      simpa [List.append_assoc] using this
    have h2 : rotateTo (ys ++ (a ++ x :: b)) x = x :: (b ++ ys ++ a) := by
      have := rotateTo_eq_of_append (xs := ys ++ a) (ys := b) (x := x)
        (by simpa [List.append_assoc] using hnd')
      simpa [List.append_assoc] using this
    rw [h1, h2]
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hys
    have h1 : rotateTo (xs ++ (a ++ x :: b)) x = x :: (b ++ xs ++ a) := by
      have := rotateTo_eq_of_append (xs := xs ++ a) (ys := b) (x := x)
        (by simpa [List.append_assoc] using hnd)
      simpa [List.append_assoc] using this
    have h2 : rotateTo (a ++ x :: b ++ xs) x = x :: (b ++ xs ++ a) := by
      have := rotateTo_eq_of_append (xs := a) (ys := b ++ xs) (x := x) (by simpa using hnd')
      simpa [List.append_assoc] using this
    rw [h1, h2]

private lemma rotateTo_rotateTo {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} (hy : y ∈ l) :
    rotateTo (rotateTo l x) y = rotateTo l y := by
  have hsplit : l = l.take (l.idxOf x) ++ l.drop (l.idxOf x) := (List.take_append_drop _ l).symm
  have hnd' : (l.take (l.idxOf x) ++ l.drop (l.idxOf x)).Nodup := hsplit ▸ hnd
  have hy' : y ∈ l.take (l.idxOf x) ++ l.drop (l.idxOf x) := hsplit ▸ hy
  have h := rotateTo_rotate_append hnd' hy'
  change rotateTo (l.drop (l.idxOf x) ++ l.take (l.idxOf x)) y = rotateTo l y
  exact h.trans (by rw [← hsplit])

private lemma revMate_rotate_append {m : ℕ} (xs ys : List (Fin (2 * m))) :
    (ys ++ xs).reverse.map pairMate = (xs.reverse.map pairMate) ++ (ys.reverse.map pairMate) := by
  simp [List.reverse_append, List.map_append]

/-- Dihedrally orient a pair-disjoint cycle `l` so that it starts with `w` (reversing and mating
every vertex if `pairMate w ∈ l`). -/
def orientAt {m : ℕ} (l : List (Fin (2 * m))) (w : Fin (2 * m)) : List (Fin (2 * m)) :=
  if w ∈ l then rotateTo l w else rotateTo (l.reverse.map pairMate) w

lemma orientAt_length {m : ℕ} (l : List (Fin (2 * m))) (w : Fin (2 * m)) :
    (orientAt l w).length = l.length := by
  dsimp only [orientAt]
  split_ifs <;> simp [rotateTo_length]

lemma orientAt_pairs_perm {m : ℕ} (l : List (Fin (2 * m))) (w : Fin (2 * m)) :
    ((orientAt l w).map pairIdx).Perm (l.map pairIdx) := by
  dsimp only [orientAt]
  split_ifs
  · exact (rotateTo_perm l w).map pairIdx
  · refine ((rotateTo_perm _ w).map pairIdx).trans ?_
    rw [List.map_map]
    have hcomp : pairIdx ∘ pairMate = (pairIdx : Fin (2 * m) → Fin m) :=
      funext pairIdx_pairMate
    rw [hcomp, List.map_reverse]
    exact List.reverse_perm _

lemma orientAt_head {m : ℕ} {l : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hp : pairIdx w ∈ l.map pairIdx) :
    ∃ rest, orientAt l w = w :: rest := by
  dsimp only [orientAt]
  split_ifs with hw
  · exact rotateTo_head hw
  · refine rotateTo_head ?_
    obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hp
    rcases (pairIdx_eq_iff v w).mp hvp with rfl | hvm
    · exact absurd hv hw
    · rw [List.mem_map]
      exact ⟨v, List.mem_reverse.mpr hv, by rw [hvm, pairMate_pairMate]⟩

lemma cycleWeight_orientAt {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    (l : List (Fin (2 * m))) (w : Fin (2 * m)) :
    cycleWeight A (orientAt l w) = cycleWeight A l := by
  dsimp only [orientAt, rotateTo]
  split_ifs
  · rw [cycleWeight_rotate_append, List.take_append_drop]
  · rw [cycleWeight_rotate_append, List.take_append_drop, cycleWeight_reverse_map hA]

lemma cycleOffDiag_orientAt {m : ℕ} (l : List (Fin (2 * m))) (w : Fin (2 * m)) :
    CycleOffDiag (orientAt l w) ↔ CycleOffDiag l := by
  dsimp only [orientAt, rotateTo]
  split_ifs
  · rw [cycleOffDiag_rotate_append, List.take_append_drop]
  · rw [cycleOffDiag_rotate_append, List.take_append_drop, cycleOffDiag_reverse_map]

lemma orientAt_self_head {m : ℕ} {w : Fin (2 * m)} {ws : List (Fin (2 * m))} :
    orientAt (w :: ws) w = w :: ws := by
  simp [orientAt, rotateTo]

lemma orientAt_orientAt {m : ℕ} {l : List (Fin (2 * m))}
    (hndp : (l.map pairIdx).Nodup) {w₁ w₂ : Fin (2 * m)}
    (hp₂ : pairIdx w₂ ∈ l.map pairIdx) :
    orientAt (orientAt l w₁) w₂ = orientAt l w₂ := by
  have hnd : l.Nodup := List.Nodup.of_map pairIdx hndp
  have hnd_rev : (l.reverse.map pairMate).Nodup := by
    have : ((l.reverse.map pairMate).map pairIdx).Nodup := by
      rw [List.map_map, show pairIdx ∘ pairMate = pairIdx from funext pairIdx_pairMate,
        List.map_reverse]
      exact List.nodup_reverse.mpr hndp
    exact List.Nodup.of_map pairIdx this
  have hdisj : ∀ z, z ∈ l → z ∉ l.reverse.map pairMate := by
    intro z hz hzm
    obtain ⟨u, hu, hzu⟩ := List.mem_map.mp hzm
    have hu' : u ∈ l := List.mem_reverse.mp hu
    have hpu : pairIdx u = pairIdx z := by rw [← hzu, pairIdx_pairMate]
    have heq : u = z := by
      have hinj : ∀ a ∈ l, ∀ b ∈ l, pairIdx a = pairIdx b → a = b := by
        intro a ha b hb hab
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have hidx : i = j := by
          have hinj_get := List.nodup_iff_injective_getElem.mp hndp
          have heq_fin : (⟨i, by simpa using hi⟩ : Fin (l.map pairIdx).length) =
              ⟨j, by simpa using hj⟩ :=
            hinj_get (by simpa using hab)
          exact congrArg Fin.val heq_fin
        subst hidx; rfl
      exact hinj u hu' z hz hpu
    subst heq
    exact pairMate_ne u hzu
  have hmem_or : ∀ w, pairIdx w ∈ l.map pairIdx → w ∈ l ∨ w ∈ l.reverse.map pairMate := by
    intro w hw
    obtain ⟨u, hu, hup⟩ := List.mem_map.mp hw
    rcases (pairIdx_eq_iff u w).mp hup with rfl | hvm
    · exact Or.inl hu
    · exact Or.inr (List.mem_map.mpr ⟨u, List.mem_reverse.mpr hu, by rw [hvm, pairMate_pairMate]⟩)
  have hrev_rev : (l.reverse.map pairMate).reverse.map pairMate = l := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    simp [Function.comp_def]
  have hrev_rot : ∀ (L : List (Fin (2 * m))) (x : Fin (2 * m)),
      (rotateTo L x).reverse.map pairMate =
        (L.take (L.idxOf x)).reverse.map pairMate ++ (L.drop (L.idxOf x)).reverse.map pairMate := by
    intro L x
    dsimp only [rotateTo]
    rw [List.reverse_append, List.map_append]
  dsimp only [orientAt]
  by_cases hw₁ : w₁ ∈ l
  · simp only [hw₁, ↓reduceIte, rotateTo_mem_iff]
    by_cases hw₂ : w₂ ∈ l
    · simp only [hw₂, ↓reduceIte]
      exact rotateTo_rotateTo hnd hw₂
    · simp only [hw₂, ↓reduceIte]
      have hw₂' : w₂ ∈ l.reverse.map pairMate := (hmem_or w₂ hp₂).resolve_left hw₂
      rw [hrev_rot]
      have hsplit : l.reverse.map pairMate =
          (l.drop (l.idxOf w₁)).reverse.map pairMate ++
            (l.take (l.idxOf w₁)).reverse.map pairMate := by
        conv_lhs => rw [← List.take_append_drop (l.idxOf w₁) l, List.reverse_append,
          List.map_append]
      rw [hsplit] at hnd_rev hw₂' ⊢
      exact rotateTo_rotate_append hnd_rev hw₂'
  · simp only [hw₁, ↓reduceIte, rotateTo_mem_iff]
    by_cases hw₂ : w₂ ∈ l
    · have hw₂_not : w₂ ∉ l.reverse.map pairMate := hdisj w₂ hw₂
      simp only [hw₂, hw₂_not, ↓reduceIte]
      rw [hrev_rot]
      set L := l.reverse.map pairMate
      have hsplit : l =
          (L.drop (L.idxOf w₁)).reverse.map pairMate ++
            (L.take (L.idxOf w₁)).reverse.map pairMate := by
        conv_lhs => rw [← hrev_rev]
        conv_lhs => rw [← List.take_append_drop (L.idxOf w₁) L, List.reverse_append,
          List.map_append]
      rw [hsplit] at hnd hw₂ ⊢
      exact rotateTo_rotate_append hnd hw₂
    · have hw₂' : w₂ ∈ l.reverse.map pairMate := (hmem_or w₂ hp₂).resolve_left hw₂
      simp only [hw₂, hw₂', ↓reduceIte]
      exact rotateTo_rotateTo hnd_rev hw₂'

/-! ### Alternating clows, clow sequences, and Rote's DP (`clowDP`, `clowPfaffian`) -/

/-- An **alternating clow** on `Fin (2 * m)`: a head pair `head : Fin m` and internal entry
vertices `steps` whose pair indices are strictly greater than `head`. -/
@[ext]
structure Clow (m : ℕ) where
  /-- Minimum pair index (head) of the clow. -/
  head : Fin m
  /-- Internal entry vertices visited after leaving `oddVert head`. -/
  steps : List (Fin (2 * m))
  /-- Every internal entry vertex has pair index strictly greater than `head`. -/
  head_lt : ∀ w ∈ steps, head < pairIdx w
  deriving DecidableEq

/-- Number of `A`-steps (equivalently pairs visited) in a clow. -/
@[expose] def Clow.len {m : ℕ} (c : Clow m) : ℕ := c.steps.length + 1

/-- Full list of entry vertices `evenVert head :: steps` of a clow. -/
@[expose] def Clow.verts {m : ℕ} (c : Clow m) : List (Fin (2 * m)) := evenVert c.head :: c.steps

/-- Weight of a single alternating clow `c`. -/
@[expose] def Clow.weight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (c : Clow m) : R :=
  -walkWeight A (oddVert c.head) c.steps (evenVert c.head)

/-- Off-diagonal predicate for a single alternating clow. -/
@[expose] def Clow.OffDiag {m : ℕ} (c : Clow m) : Prop :=
  WalkOffDiag (oddVert c.head) c.steps (evenVert c.head)

instance instDecidableClowOffDiag {m : ℕ} (c : Clow m) : Decidable c.OffDiag :=
  instDecidableWalkOffDiag _ _ _

lemma Clow.weight_eq_neg_cycleWeight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (c : Clow m) :
    c.weight A = -cycleWeight A c.verts := by
  simp [Clow.weight, Clow.verts, cycleWeight, pairSign_evenVert, pairMate_evenVert]

lemma Clow.offDiag_iff_cycleOffDiag {m : ℕ} (c : Clow m) :
    c.OffDiag ↔ CycleOffDiag c.verts := by
  simp [Clow.OffDiag, Clow.verts, CycleOffDiag, pairMate_evenVert]

lemma Clow.head_le_pairIdx_of_mem_verts {m : ℕ} (c : Clow m) {v : Fin (2 * m)}
    (hv : v ∈ c.verts) : c.head ≤ pairIdx v := by
  simp only [Clow.verts, List.mem_cons] at hv
  rcases hv with rfl | hv
  · simp
  · exact (c.head_lt v hv).le

/-- Predicate characterizing a valid alternating clow sequence of total length `m`: strictly
increasing heads and total clow length `m`. -/
@[expose] def ValidClowSeq (m : ℕ) (cs : List (Clow m)) : Prop :=
  cs.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) ∧ (cs.map Clow.len).sum = m

/-- Weight of a clow sequence: product of the weights of its clows. -/
@[expose] def clowSeqWeight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (cs : List (Clow m)) : R :=
  (cs.map (Clow.weight A)).prod

/-- A clow sequence is **simple** if all visited pairs across all clows are distinct. -/
@[expose] def IsSimpleClowSeq {m : ℕ} (cs : List (Clow m)) : Prop :=
  ((cs.flatMap Clow.verts).map pairIdx).Nodup

/-- A clow sequence is **off-diagonal** if every clow in it is off-diagonal. -/
@[expose] def ClowSeqOffDiag {m : ℕ} (cs : List (Clow m)) : Prop :=
  ∀ c ∈ cs, c.OffDiag

instance instDecidableValidClowSeq {m : ℕ} (cs : List (Clow m)) : Decidable (ValidClowSeq m cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableIsSimpleClowSeq {m : ℕ} (cs : List (Clow m)) :
    Decidable (IsSimpleClowSeq cs) :=
  inferInstanceAs (Decidable (List.Nodup _))

instance instDecidableClowSeqOffDiag {m : ℕ} (cs : List (Clow m)) :
    Decidable (ClowSeqOffDiag cs) :=
  inferInstanceAs (Decidable (∀ c ∈ cs, c.OffDiag))

lemma clowSeqWeight_eq_zero_of_not_offDiag {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) {cs : List (Clow m)}
    (h : ¬ ClowSeqOffDiag cs) : clowSeqWeight A cs = 0 := by
  simp only [ClowSeqOffDiag, not_forall] at h
  obtain ⟨c, hc, hnot⟩ := h
  have h0 : c.weight A = 0 := by
    rw [Clow.weight, walkWeight_eq_zero_of_not_offDiag hA hnot, neg_zero]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨c, hc, h0⟩)

/-- **Rote's alternating-clow DP table** (`dp t h u`): sum of weights of open alternating clow
sequences of `t` completed `A`-steps whose active clow has head `h` and current exit vertex `u`. -/
@[expose] def clowDP {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    ℕ → Fin m → Fin (2 * m) → R
  | 0, h, u => if u = oddVert h then 1 else 0
  | t + 1, h, u =>
    (if h < pairIdx u then
      ∑ v : Fin (2 * m), clowDP A t h v * (A v (pairMate u) * pairSign R (pairMate u))
    else 0) +
    (if u = oddVert h then
      ∑ h_prev ∈ Finset.univ.filter (fun hp : Fin m => hp < h),
        ∑ v : Fin (2 * m), clowDP A t h_prev v * (-A v (evenVert h_prev))
    else 0)

/-- **Rote's division-free Pfaffian algorithm** on an even-dimensional matrix
`A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`. -/
@[expose] def clowPfaffianEven {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  match m with
  | 0 => 1
  | k + 1 =>
    ∑ h : Fin (k + 1), ∑ v : Fin (2 * (k + 1)),
      clowDP A k h v * (-A v (evenVert h))

/-- **Rote's division-free Pfaffian algorithm** on any `n × n` matrix `A` (returning `0` for odd
`n`). -/
@[expose] def clowPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : R :=
  if h : n % 2 = 0 then
    clowPfaffianEven (A.submatrix (Fin.cast (by omega : 2 * (n / 2) = n))
      (Fin.cast (by omega : 2 * (n / 2) = n)))
  else 0

lemma clowDP_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (t : ℕ) (h : Fin m) (u : Fin (2 * m)) :
    f (clowDP A t h u) = clowDP (A.map f) t h u := by
  induction t generalizing h u with
  | zero =>
    dsimp only [clowDP]
    split_ifs <;> simp
  | succ t ih =>
    dsimp only [clowDP]
    rw [map_add]
    congr 1
    · split_ifs
      · simp [map_sum, map_mul, ih, map_pairSign]
      · exact map_zero f
    · split_ifs
      · simp [map_sum, map_mul, map_neg, ih]
      · exact map_zero f

lemma clowPfaffianEven_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    f (clowPfaffianEven A) = clowPfaffianEven (A.map f) := by
  cases m with
  | zero => simp [clowPfaffianEven]
  | succ k => simp [clowPfaffianEven, map_sum, map_mul, map_neg, clowDP_map]

lemma clowPfaffian_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    f (clowPfaffian A) = clowPfaffian (A.map f) := by
  dsimp only [clowPfaffian]
  split_ifs
  · rw [clowPfaffianEven_map]; rfl
  · exact map_zero f

/-! ### Semantic API lemmas for pairings, Pfaffians, clows, and Rote's DP -/

lemma pairIdx_val {m : ℕ} (v : Fin (2 * m)) : (pairIdx v).val = v.val / 2 := rfl

lemma evenVert_val {m : ℕ} (h : Fin m) : (evenVert h).val = 2 * h.val := rfl

lemma oddVert_val {m : ℕ} (h : Fin m) : (oddVert h).val = 2 * h.val + 1 := rfl

lemma pairMate_val {m : ℕ} (v : Fin (2 * m)) :
    (pairMate v).val = if v.val % 2 = 0 then v.val + 1 else v.val - 1 := by
  dsimp only [pairMate]; split_ifs <;> rfl

lemma pairSign_of_even (R : Type*) [Ring R] {m : ℕ} {v : Fin (2 * m)} (hv : v.val % 2 = 0) :
    pairSign R v = 1 := by simp [pairSign, hv]

lemma pairSign_of_odd (R : Type*) [Ring R] {m : ℕ} {v : Fin (2 * m)} (hv : v.val % 2 ≠ 0) :
    pairSign R v = -1 := by simp [pairSign, hv]

lemma pfaffianEven_eq_sum {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffianEven A = ∑ M : PerfectMatching (Fin (2 * m)),
      ((pfaffianSign M : ℤ) : R) * ∏ r : Fin m, A (leftEnd M r) (M.val (leftEnd M r)) := rfl

lemma pfaffian_of_even {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : n % 2 = 0) :
    pfaffian A = pfaffianEven (A.submatrix (Fin.cast (by omega : 2 * (n / 2) = n))
      (Fin.cast (by omega : 2 * (n / 2) = n))) := by
  simp [pfaffian, h]

lemma pfaffian_of_odd {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : n % 2 ≠ 0) :
    pfaffian A = 0 := by
  simp [pfaffian, h]

lemma walkWeight_nil {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (u target : Fin (2 * m)) :
    walkWeight A u [] target = A u target := rfl

lemma walkWeight_cons {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (u w : Fin (2 * m))
    (ws : List (Fin (2 * m))) (target : Fin (2 * m)) :
    walkWeight A u (w :: ws) target =
      A u w * pairSign R w * walkWeight A (pairMate w) ws target := rfl

lemma cycleWeight_nil {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : cycleWeight A [] = 1 := rfl

lemma cycleWeight_cons {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (w : Fin (2 * m)) (ws : List (Fin (2 * m))) :
    cycleWeight A (w :: ws) = pairSign R w * walkWeight A (pairMate w) ws w := rfl

lemma cycleOffDiag_nil {m : ℕ} : CycleOffDiag ([] : List (Fin (2 * m))) := trivial

lemma cycleOffDiag_cons {m : ℕ} (w : Fin (2 * m)) (ws : List (Fin (2 * m))) :
    CycleOffDiag (w :: ws) ↔ WalkOffDiag (pairMate w) ws w := Iff.rfl

lemma Clow.len_eq_succ {m : ℕ} (c : Clow m) : c.len = c.steps.length + 1 := rfl

lemma Clow.len_pos {m : ℕ} (c : Clow m) : 0 < c.len := Nat.succ_pos _

lemma Clow.verts_eq_cons {m : ℕ} (c : Clow m) : c.verts = evenVert c.head :: c.steps := rfl

lemma Clow.length_verts {m : ℕ} (c : Clow m) : c.verts.length = c.len := rfl

lemma Clow.head_mem_verts {m : ℕ} (c : Clow m) : evenVert c.head ∈ c.verts :=
  List.mem_cons_self

lemma Clow.weight_eq_neg_walkWeight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (c : Clow m) :
    c.weight A = -walkWeight A (oddVert c.head) c.steps (evenVert c.head) := rfl

lemma Clow.offDiag_iff {m : ℕ} (c : Clow m) :
    c.OffDiag ↔ WalkOffDiag (oddVert c.head) c.steps (evenVert c.head) := Iff.rfl

lemma validClowSeq_iff {m : ℕ} (cs : List (Clow m)) :
    ValidClowSeq m cs ↔
      cs.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) ∧ (cs.map Clow.len).sum = m := Iff.rfl

lemma clowSeqWeight_nil {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : clowSeqWeight A [] = 1 := rfl

lemma clowSeqWeight_cons {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (c : Clow m) (cs : List (Clow m)) :
    clowSeqWeight A (c :: cs) = c.weight A * clowSeqWeight A cs := rfl

lemma clowSeqWeight_append {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (cs₁ cs₂ : List (Clow m)) :
    clowSeqWeight A (cs₁ ++ cs₂) = clowSeqWeight A cs₁ * clowSeqWeight A cs₂ := by
  simp [clowSeqWeight, List.map_append, List.prod_append]

lemma isSimpleClowSeq_iff {m : ℕ} (cs : List (Clow m)) :
    IsSimpleClowSeq cs ↔ ((cs.flatMap Clow.verts).map pairIdx).Nodup := Iff.rfl

lemma clowDP_zero {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (h : Fin m) (u : Fin (2 * m)) :
    clowDP A 0 h u = if u = oddVert h then 1 else 0 := rfl

lemma clowDP_succ {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (t : ℕ) (h : Fin m) (u : Fin (2 * m)) :
    clowDP A (t + 1) h u =
      (if h < pairIdx u then
        ∑ v : Fin (2 * m), clowDP A t h v * (A v (pairMate u) * pairSign R (pairMate u))
      else 0) +
      (if u = oddVert h then
        ∑ h_prev ∈ Finset.univ.filter (fun hp : Fin m => hp < h),
          ∑ v : Fin (2 * m), clowDP A t h_prev v * (-A v (evenVert h_prev))
      else 0) := rfl

lemma clowPfaffianEven_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : clowPfaffianEven A = 1 := rfl

lemma clowPfaffianEven_succ {k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R) :
    clowPfaffianEven A =
      ∑ h : Fin (k + 1), ∑ v : Fin (2 * (k + 1)), clowDP A k h v * (-A v (evenVert h)) := rfl

lemma clowPfaffian_of_even {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : n % 2 = 0) :
    clowPfaffian A = clowPfaffianEven (A.submatrix (Fin.cast (by omega : 2 * (n / 2) = n))
      (Fin.cast (by omega : 2 * (n / 2) = n))) := by
  simp [clowPfaffian, h]

lemma clowPfaffian_of_odd {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : n % 2 ≠ 0) :
    clowPfaffian A = 0 := by
  simp [clowPfaffian, h]

end Papers.arxiv_2509_12347
