module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Multiplicative Modular Nim
   (MuM)", arXiv:2507.08830 (v1), https://arxiv.org/abs/2507.08830. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08830.PrimeMuM
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic

/-!
# Composite-Modulus Multiplicative Modular Nim and Chinese Remainder Decomposition

This module formalizes Section 5 ("Analysis of Composite Moduli via CRT") and Appendix A.2
("Decomposition of MuM₁₅") of Satyam Tyagi's *Multiplicative Modular Nim (MuM)*
(`arXiv:2507.08830v1`) under standard Lean axioms:

1. **General Composite-Modulus Coprime MuM**:
   - `IsValidCoprimeMuMPos`, `CoprimeMuMPos`, `prodModZMod`, `prodUnit`, `isUnit_prodModZMod`,
     and `isValidCoprimeMuMPos_prime_iff` reconciling coprimality with non-divisibility for prime
     moduli.
   - `ModMuMSubRel`, `modMuMSubDigraph`, `modMuMSubDigraph_wellFounded_flip`,
     `IsCoprimeStranded`, `two_le_card_of_isCoprimeStranded`, `modMuMCompoundDigraph`, and
     `modMuMCompoundDigraph_wellFounded_flip`.
   - `mod_winning_to_losing`, `mod_losing_to_winning`, and the general-modulus Berge kernel
     theorem `isPPosition_modMuMCompoundDigraph_iff` for any modulus `1 < m`.
2. **Chinese Remainder Theorem State Vector Decomposition & Subgame Equivalence**:
   - `crtStateVec`, `crt_prod_eq_one_iff`, `crtStateVec_add`, and `crtStateVec_move` for any list
     of pairwise coprime moduli `ms : List ℕ`.
   - `primePowerFactors`, `primePowerFactors_pairwise_coprime`, `primePowerFactors_prod`,
     `CoprimeMuMPos.ofDvd`, `CoprimeMuMPos.toPrimeMuMPos`,
     `isPPosition_modMuMCompoundDigraph_crt_iff`,
     `isPPosition_modMuMCompoundDigraph_iff_forall_primePower_subgame`,
     `isPPosition_modMuMCompoundDigraph_squarefree_iff`, and
     `isPPosition_modMuMCompoundDigraph_iff_forall_prime_subgame`, with explicit instantiations
     for squarefree `m = 30 = 2 * 3 * 5` and non-squarefree `m = 90 = 2 * 3^2 * 5`.
3. **Appendix A.2 Decomposition of MuM₁₅**:
   - `mum15Decomp`, `mum15_crt_iff`, and `appendix_mum15_decomp_table` verifying all 20
     ordered 3-heap rows `{h₁, h₂, h₃}` with `hᵢ ∈ {11, 13, 14, 16}` and proving that
     `{11, 11, 16}`, `{14, 14, 16}`, and `{16, 16, 16}` are the exact three losing states.

## Main declarations

- `IsValidCoprimeMuMPos`, `isValidCoprimeMuMPos_prime_iff`, `CoprimeMuMPos`, `prodModZMod`,
  `prodUnit`, `isUnit_prodModZMod`, `CoprimeMuMPos.ofDvd`, `CoprimeMuMPos.ofDvd_val`,
  `CoprimeMuMPos.toPrimeMuMPos`, `CoprimeMuMPos.toPrimeMuMPos_val`
- `ModMuMSubRel`, `modMuMSubDigraph`, `modMuMSubDigraph_wellFounded_flip`,
  `IsCoprimeStranded`, `two_le_card_of_isCoprimeStranded`, `modMuMCompoundDigraph`,
  `modMuMCompoundDigraph_wellFounded_flip`
- `mod_winning_to_losing`, `mod_losing_to_winning`, `isPPosition_modMuMCompoundDigraph_iff`,
  `isNPosition_modMuMCompoundDigraph_iff`
- `crtStateVec`, `crt_prod_eq_one_iff`, `crtStateVec_add`, `crtStateVec_move`
- `primePowerFactors`, `primePowerFactors_pairwise_coprime`, `primePowerFactors_prod`,
  `isPPosition_modMuMCompoundDigraph_crt_iff`,
  `isPPosition_modMuMCompoundDigraph_iff_forall_primePower_subgame`,
  `isPPosition_modMuMCompoundDigraph_squarefree_iff`,
  `isPPosition_modMuMCompoundDigraph_iff_forall_prime_subgame`,
  `primePowerFactors_30`, `squarefree_30`, `isPPosition_mum30_iff`, `example_mum30_winning_move`,
  `primePowerFactors_90`, `not_squarefree_90`, `isPPosition_mum90_iff`,
  `example_mum90_winning_move`
- `mum15Decomp`, `mum15_crt_iff`, `isValidCoprimeMuMPos_15_of_mem`, `appendix_mum15_decomp_table`

## Source correspondence

- `myarticle.tex`:
  - Section 5.1: `CoprimeMuMPos`, `modMuMCompoundDigraph`,
    `isPPosition_modMuMCompoundDigraph_iff`, `crtStateVec`, `crt_prod_eq_one_iff`,
    `crtStateVec_add`, `crtStateVec_move`, `primePowerFactors`, `CoprimeMuMPos.ofDvd`,
    `CoprimeMuMPos.toPrimeMuMPos`, `isPPosition_modMuMCompoundDigraph_crt_iff`,
    `isPPosition_modMuMCompoundDigraph_iff_forall_primePower_subgame`,
    `isPPosition_modMuMCompoundDigraph_squarefree_iff`,
    `isPPosition_modMuMCompoundDigraph_iff_forall_prime_subgame`,
    `isPPosition_mum30_iff`, `example_mum30_winning_move`, `isPPosition_mum90_iff`, and
    `example_mum90_winning_move`.
  - Appendix A.2 ("Decomposition of MuM₁₅", Table 4):
    `mum15Decomp`, `mum15_crt_iff`, and `appendix_mum15_decomp_table`.
-/

namespace Papers.arxiv_2507_08830

public section

open Function

/-! ### 1. General composite-modulus coprime MuM positions and game digraphs -/

/-- A multiset `H` of natural numbers is a valid coprime MuM position for modulus `m` if every
heap is at least `1` and coprime to `m`. -/
@[expose] def IsValidCoprimeMuMPos (m : ℕ) (H : Multiset ℕ) : Prop :=
  ∀ h ∈ H, 1 ≤ h ∧ Nat.Coprime h m

/-- Definitional unfolding of `IsValidCoprimeMuMPos`. -/
lemma isValidCoprimeMuMPos_def (m : ℕ) (H : Multiset ℕ) :
    IsValidCoprimeMuMPos m H = ∀ h ∈ H, 1 ≤ h ∧ Nat.Coprime h m := rfl

/-- Membership characterization of `IsValidCoprimeMuMPos`. -/
@[simp]
theorem isValidCoprimeMuMPos_iff {m : ℕ} {H : Multiset ℕ} :
    IsValidCoprimeMuMPos m H ↔ ∀ h ∈ H, 1 ≤ h ∧ Nat.Coprime h m := .rfl

/-- The empty multiset is a valid coprime MuM position for any modulus `m`. -/
theorem isValidCoprimeMuMPos_zero (m : ℕ) : IsValidCoprimeMuMPos m 0 := by
  intro h hh
  exact absurd hh (Multiset.notMem_zero h)

/-- Prepending a heap `a` to `H` preserves coprime MuM validity if and only if `1 ≤ a`,
`Nat.Coprime a m`, and `IsValidCoprimeMuMPos m H`. -/
theorem isValidCoprimeMuMPos_cons {m a : ℕ} {H : Multiset ℕ} :
    IsValidCoprimeMuMPos m (a ::ₘ H) ↔
      (1 ≤ a ∧ Nat.Coprime a m) ∧ IsValidCoprimeMuMPos m H := by
  simp only [isValidCoprimeMuMPos_iff, Multiset.mem_cons]
  constructor
  · intro h
    exact ⟨h a (.inl rfl), fun x hx ↦ h x (.inr hx)⟩
  · rintro ⟨ha, hH⟩ x (rfl | hx)
    · exact ha
    · exact hH x hx

private lemma multiset_singleton_eq' (a : ℕ) : ({a} : Multiset ℕ) = a ::ₘ 0 := rfl

/-- A singleton multiset `{a}` is a valid coprime MuM position for modulus `m` if and only if
`1 ≤ a` and `Nat.Coprime a m`. -/
theorem isValidCoprimeMuMPos_singleton {m a : ℕ} :
    IsValidCoprimeMuMPos m {a} ↔ 1 ≤ a ∧ Nat.Coprime a m := by
  rw [multiset_singleton_eq', isValidCoprimeMuMPos_cons,
    and_iff_left (isValidCoprimeMuMPos_zero m)]

/-- Every heap in a valid coprime MuM position is at least `1`. -/
theorem IsValidCoprimeMuMPos.pos {m : ℕ} {H : Multiset ℕ} (hH : IsValidCoprimeMuMPos m H)
    {h : ℕ} (hh : h ∈ H) : 1 ≤ h :=
  (hH h hh).1

/-- Every heap in a valid coprime MuM position is coprime to `m`. -/
theorem IsValidCoprimeMuMPos.coprime {m : ℕ} {H : Multiset ℕ} (hH : IsValidCoprimeMuMPos m H)
    {h : ℕ} (hh : h ∈ H) : Nat.Coprime h m :=
  (hH h hh).2

/-- Erasing a heap from a valid coprime MuM position preserves validity. -/
theorem IsValidCoprimeMuMPos.erase {m : ℕ} {H : Multiset ℕ} (hH : IsValidCoprimeMuMPos m H)
    (a : ℕ) : IsValidCoprimeMuMPos m (H.erase a) :=
  fun h hh ↦ hH h (Multiset.mem_of_mem_erase hh)

/-- Adding a valid coprime heap to a valid coprime MuM position yields a valid position. -/
theorem IsValidCoprimeMuMPos.cons {m a : ℕ} {H : Multiset ℕ} (ha1 : 1 ≤ a)
    (hac : Nat.Coprime a m) (hH : IsValidCoprimeMuMPos m H) :
    IsValidCoprimeMuMPos m (a ::ₘ H) :=
  isValidCoprimeMuMPos_cons.mpr ⟨⟨ha1, hac⟩, hH⟩

/-- The product of all heaps in a valid coprime MuM position is at least `1`. -/
theorem IsValidCoprimeMuMPos.prod_pos {m : ℕ} {H : Multiset ℕ}
    (hH : IsValidCoprimeMuMPos m H) : 1 ≤ H.prod := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [isValidCoprimeMuMPos_cons] at hH
    rw [Multiset.prod_cons]
    exact Nat.mul_pos hH.1.1 (ih hH.2)

/-- The product of all heaps in a valid coprime MuM position for modulus `m` is coprime to `m`. -/
theorem IsValidCoprimeMuMPos.coprime_prod {m : ℕ} {H : Multiset ℕ}
    (hH : IsValidCoprimeMuMPos m H) : Nat.Coprime H.prod m := by
  induction H using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    exact Nat.coprime_one_left m
  | cons a s ih =>
    rw [isValidCoprimeMuMPos_cons] at hH
    rw [Multiset.prod_cons]
    exact hH.1.2.mul_left (ih hH.2)

/-- Consolidating a valid coprime MuM position `H` into `{H.prod}` preserves coprime MuM
validity. -/
theorem IsValidCoprimeMuMPos.singleton_prod {m : ℕ} {H : Multiset ℕ}
    (hH : IsValidCoprimeMuMPos m H) : IsValidCoprimeMuMPos m {H.prod} :=
  isValidCoprimeMuMPos_singleton.mpr ⟨hH.prod_pos, hH.coprime_prod⟩

/-- For a prime modulus `p`, `IsValidCoprimeMuMPos p H` agrees with `IsValidMuMPos p H`. -/
theorem isValidCoprimeMuMPos_prime_iff {p : ℕ} [hp : Fact p.Prime] {H : Multiset ℕ} :
    IsValidCoprimeMuMPos p H ↔ IsValidMuMPos p H := by
  simp only [isValidCoprimeMuMPos_iff, isValidMuMPos_iff]
  refine forall₂_congr fun h _ ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]

/-- A valid coprime MuM position for general modulus `m`, pairing `val : Multiset ℕ` with its
validity invariant `property : IsValidCoprimeMuMPos m val`. -/
@[ext]
structure CoprimeMuMPos (m : ℕ) : Type where
  /-- The underlying multiset of heap sizes. -/
  val : Multiset ℕ
  /-- Validity invariant: all heaps are at least `1` and coprime to `m`. -/
  property : IsValidCoprimeMuMPos m val

instance instInhabitedCoprimeMuMPos (m : ℕ) : Inhabited (CoprimeMuMPos m) :=
  ⟨⟨0, isValidCoprimeMuMPos_zero m⟩⟩

namespace CoprimeMuMPos

/-- Injectivity of the underlying multiset projection on `CoprimeMuMPos m`. -/
theorem val_injective (m : ℕ) : Function.Injective (fun H : CoprimeMuMPos m ↦ H.1) :=
  fun _ _ h ↦ CoprimeMuMPos.ext h

/-- Restrict a valid coprime MuM position `H` for modulus `m` to any divisor `d ∣ m`. -/
@[expose] def ofDvd {m d : ℕ} (hd : d ∣ m) (H : CoprimeMuMPos m) : CoprimeMuMPos d :=
  ⟨H.1, fun _ hh ↦ ⟨H.2.pos hh, (H.2.coprime hh).coprime_dvd_right hd⟩⟩

/-- Underlying multiset of `H.ofDvd hd`. -/
@[simp]
theorem ofDvd_val {m d : ℕ} (hd : d ∣ m) (H : CoprimeMuMPos m) :
    (H.ofDvd hd).1 = H.1 := rfl

/-- Project a valid coprime MuM position `H` for modulus `m` to a prime-modulus `MuMPos p`
for any prime factor `p ∣ m`. -/
@[expose]
def toPrimeMuMPos {m p : ℕ} [Fact p.Prime] (hp : p ∣ m) (H : CoprimeMuMPos m) : MuMPos p :=
  ⟨H.1, isValidCoprimeMuMPos_prime_iff.mp fun _ hh ↦ ⟨H.2.pos hh,
    (H.2.coprime hh).coprime_dvd_right hp⟩⟩

/-- Underlying multiset of `H.toPrimeMuMPos hp`. -/
@[simp]
theorem toPrimeMuMPos_val {m p : ℕ} [Fact p.Prime] (hp : p ∣ m) (H : CoprimeMuMPos m) :
    (H.toPrimeMuMPos hp).1 = H.1 := rfl

/-- The product of all heap sizes in `H : CoprimeMuMPos m`, reduced modulo `m`. -/
@[expose] def prodModZMod {m : ℕ} (H : CoprimeMuMPos m) : ZMod m :=
  (H.1.prod : ZMod m)

/-- The product of all heap sizes in `H : CoprimeMuMPos m` as an element of `(ZMod m)ˣ`. -/
@[expose] def prodUnit {m : ℕ} (H : CoprimeMuMPos m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime H.1.prod H.2.coprime_prod

/-- For any valid coprime MuM position `H`, `H.prodModZMod` is a unit in `ZMod m`. -/
theorem isUnit_prodModZMod {m : ℕ} (H : CoprimeMuMPos m) : IsUnit H.prodModZMod :=
  (ZMod.isUnit_iff_coprime H.1.prod m).mpr H.2.coprime_prod

end CoprimeMuMPos

export CoprimeMuMPos (prodModZMod prodUnit isUnit_prodModZMod)

/-- Definitional unfolding of `prodModZMod`. -/
lemma prodModZMod_def {m : ℕ} (H : CoprimeMuMPos m) :
    H.prodModZMod = (H.1.prod : ZMod m) := rfl

/-- Evaluation of `prodModZMod` on an explicit constructor `⟨H, hH⟩`. -/
@[simp, grind =]
theorem prodModZMod_mk {m : ℕ} (H : Multiset ℕ) (hH : IsValidCoprimeMuMPos m H) :
    prodModZMod ⟨H, hH⟩ = (H.prod : ZMod m) := rfl

/-- Coercion of `H.prodUnit` to `ZMod m` equals `H.prodModZMod`. -/
@[simp, grind =]
theorem coe_prodUnit {m : ℕ} (H : CoprimeMuMPos m) :
    (H.prodUnit : ZMod m) = H.prodModZMod :=
  ZMod.coe_unitOfCoprime H.1.prod H.2.coprime_prod

/-- For `1 < m`, `H.prodModZMod` is nonzero for every valid coprime MuM position `H`. -/
theorem prodModZMod_ne_zero {m : ℕ} (hm : 1 < m) (H : CoprimeMuMPos m) :
    H.prodModZMod ≠ 0 := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  exact H.isUnit_prodModZMod.ne_zero

/-- Legal single-heap subtraction relation on multisets for composite modulus `m`: `H'` is
obtained from `H` by choosing `h ∈ H` and `1 ≤ r < m` with `r < h` and `Nat.Coprime (h - r) m`,
and replacing `h` with `h - r`. -/
@[expose] def ModMuMSubRel (m : ℕ) (H H' : Multiset ℕ) : Prop :=
  ∃ h ∈ H, ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ r < h ∧ Nat.Coprime (h - r) m ∧
    H' = (h - r) ::ₘ (H.erase h)

/-- Definitional unfolding of `ModMuMSubRel`. -/
lemma modMuMSubRel_def (m : ℕ) (H H' : Multiset ℕ) :
    ModMuMSubRel m H H' =
      (∃ h ∈ H, ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ r < h ∧ Nat.Coprime (h - r) m ∧
        H' = (h - r) ::ₘ (H.erase h)) :=
  rfl

/-- A legal subtraction move preserves coprime MuM validity. -/
theorem IsValidCoprimeMuMPos.of_modMuMSubRel {m : ℕ} {H H' : Multiset ℕ}
    (hH : IsValidCoprimeMuMPos m H) (hmove : ModMuMSubRel m H H') :
    IsValidCoprimeMuMPos m H' := by
  rcases hmove with ⟨_, _, r, _, _, hrh, hcop, rfl⟩
  exact (hH.erase _).cons (by omega) hcop

/-- The game digraph on `CoprimeMuMPos m` whose arcs are legal single-heap subtraction moves. -/
@[expose] def modMuMSubDigraph (m : ℕ) : Digraph (CoprimeMuMPos m) where
  Adj H H' := ModMuMSubRel m H.1 H'.1

/-- Adjacency characterization for `modMuMSubDigraph`. -/
@[simp]
theorem modMuMSubDigraph_adj {m : ℕ} {H H' : CoprimeMuMPos m} :
    (modMuMSubDigraph m).Adj H H' ↔ ModMuMSubRel m H.1 H'.1 := .rfl

/-- Every legal subtraction move strictly decreases the total sum of heap sizes. -/
theorem modMuMSubDigraph_sum_lt {m : ℕ} {H H' : CoprimeMuMPos m}
    (hadj : (modMuMSubDigraph m).Adj H H') : H'.1.sum < H.1.sum := by
  rcases hadj with ⟨h, hh, r, hr1, _, hrh, _, hHeq⟩
  have hsumH : H.1.sum = h + (H.1.erase h).sum := by
    conv_lhs => rw [← Multiset.cons_erase hh, Multiset.sum_cons]
  rw [hHeq, Multiset.sum_cons, hsumH]
  omega

/-- Every legal subtraction move preserves the number of heaps. -/
theorem modMuMSubDigraph_card_eq {m : ℕ} {H H' : CoprimeMuMPos m}
    (hadj : (modMuMSubDigraph m).Adj H H') : H'.1.card = H.1.card := by
  rcases hadj with ⟨h, hh, _, _, _, _, _, hHeq⟩
  rw [hHeq, Multiset.card_cons, Multiset.card_erase_add_one hh]

/-- The reverse move relation of `modMuMSubDigraph m` is well-founded for every modulus `m`. -/
theorem modMuMSubDigraph_wellFounded_flip (m : ℕ) :
    WellFounded (flip (modMuMSubDigraph m).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun H : CoprimeMuMPos m ↦ H.1.sum)
    modMuMSubDigraph_sum_lt

/-- Every position in `modMuMSubDigraph m` has finitely many legal subtraction moves. -/
theorem modMuMSubDigraph_isOutLocallyFinite (m : ℕ) :
    (modMuMSubDigraph m).IsOutLocallyFinite := by
  classical
  intro H
  let S : Finset (Multiset ℕ) :=
    (H.1.toFinset ×ˢ Finset.range m).image fun hr ↦ (hr.1 - hr.2) ::ₘ (H.1.erase hr.1)
  have hsub :
      (fun X : CoprimeMuMPos m ↦ X.1) '' (modMuMSubDigraph m).outNeighborSet H ⊆
        (S : Set (Multiset ℕ)) := by
    rintro _ ⟨H', ⟨h, hh, r, _, hrm, _, _, hHeq⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(h, r), Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hh,
      Finset.mem_range.mpr hrm⟩, hHeq.symm⟩
  exact (S.finite_toSet.subset hsub).of_finite_image (CoprimeMuMPos.val_injective m).injOn

/-- A valid coprime MuM position `H` is *stranded* if `(H.1.prod : ZMod m) ≠ 1`, every heap in
`H` is strictly smaller than `m`, and no legal subtraction move from `H` reaches a position with
modular product `1`. -/
@[expose] def IsCoprimeStranded (m : ℕ) (H : CoprimeMuMPos m) : Prop :=
  (H.1.prod : ZMod m) ≠ 1 ∧ (∀ h ∈ H.1, h < m) ∧
    (∀ H', (modMuMSubDigraph m).Adj H H' → (H'.1.prod : ZMod m) ≠ 1)

/-- Definitional unfolding of `IsCoprimeStranded`. -/
lemma isCoprimeStranded_def (m : ℕ) (H : CoprimeMuMPos m) :
    IsCoprimeStranded m H =
      ((H.1.prod : ZMod m) ≠ 1 ∧ (∀ h ∈ H.1, h < m) ∧
        (∀ H', (modMuMSubDigraph m).Adj H H' → (H'.1.prod : ZMod m) ≠ 1)) :=
  rfl

/-- For `1 < m`, every stranded coprime MuM position contains at least two heaps. -/
theorem two_le_card_of_isCoprimeStranded {m : ℕ} (hm : 1 < m) {H : CoprimeMuMPos m}
    (hstr : IsCoprimeStranded m H) : 2 ≤ H.1.card := by
  have : NeZero m := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm)⟩
  by_contra hlt
  have hle : H.1.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hcard0 | hcard1
  · rw [Multiset.card_eq_zero] at hcard0
    apply hstr.1
    rw [hcard0, Multiset.prod_zero, Nat.cast_one]
  · obtain ⟨h, hh⟩ := Multiset.card_eq_one.mp hcard1
    have hmem : h ∈ H.1 := hh ▸ Multiset.mem_singleton_self h
    have hh1 : 1 ≤ h := H.2.pos hmem
    have hhm : h < m := hstr.2.1 h hmem
    have hne1 : h ≠ 1 := by
      rintro rfl
      apply hstr.1
      rw [hh, Multiset.prod_singleton, Nat.cast_one]
    have h1lt : 1 < h := by omega
    let H' : CoprimeMuMPos m :=
      ⟨{1}, isValidCoprimeMuMPos_singleton.mpr ⟨le_rfl, Nat.coprime_one_left m⟩⟩
    have hadj : (modMuMSubDigraph m).Adj H H' := by
      refine ⟨h, hmem, h - 1, by omega, by omega, by omega, ?_, ?_⟩
      · have hsub : h - (h - 1) = 1 := by omega
        rw [hsub]
        exact Nat.coprime_one_left m
      · have hsub : h - (h - 1) = 1 := by omega
        rw [hsub, hh, multiset_singleton_eq', Multiset.erase_cons_head]
        rfl
    have hP' : (H'.1.prod : ZMod m) = 1 := by
      rw [Multiset.prod_singleton, Nat.cast_one]
    exact hstr.2.2 H' hadj hP'

/-- The game digraph for general-modulus coprime MuM with compound consolidation: from a stranded
position `H`, a player consolidates `H` to `Hc` with `Hc.1 = {H.1.prod}` and immediately performs
a legal subtraction move from `Hc` to `H'`. -/
@[expose] def modMuMCompoundDigraph (m : ℕ) : Digraph (CoprimeMuMPos m) where
  Adj H H' :=
    (modMuMSubDigraph m).Adj H H' ∨
      (IsCoprimeStranded m H ∧
        ∃ Hc : CoprimeMuMPos m, Hc.1 = {H.1.prod} ∧ (modMuMSubDigraph m).Adj Hc H')

/-- Adjacency characterization for `modMuMCompoundDigraph`. -/
@[simp]
theorem modMuMCompoundDigraph_adj {m : ℕ} {H H' : CoprimeMuMPos m} :
    (modMuMCompoundDigraph m).Adj H H' ↔
      (modMuMSubDigraph m).Adj H H' ∨
        (IsCoprimeStranded m H ∧
          ∃ Hc : CoprimeMuMPos m, Hc.1 = {H.1.prod} ∧ (modMuMSubDigraph m).Adj Hc H') :=
  .rfl

/-- For `1 < m`, the reverse move relation of `modMuMCompoundDigraph m` is well-founded via
lexicographic descent on `(H.1.card, H.1.sum)`. -/
theorem modMuMCompoundDigraph_wellFounded_flip (m : ℕ) (hm : 1 < m) :
    WellFounded (flip (modMuMCompoundDigraph m).Adj) := by
  let f : CoprimeMuMPos m → ℕ × ℕ := fun H ↦ (H.1.card, H.1.sum)
  have hwfLex : WellFounded (Prod.Lex (· < ·) (· < ·)) :=
    WellFounded.prod_lex (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := ℕ))
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) f) ?_ (InvImage.wf f hwfLex)
  intro H' H hadj
  change Prod.Lex (· < ·) (· < ·) (H'.1.card, H'.1.sum) (H.1.card, H.1.sum)
  rcases hadj with hsub | ⟨hstr, Hc, hHc, hadjc⟩
  · rw [modMuMSubDigraph_card_eq hsub]
    exact Prod.Lex.right _ (modMuMSubDigraph_sum_lt hsub)
  · have h2 : 2 ≤ H.1.card := two_le_card_of_isCoprimeStranded hm hstr
    have h1 : H'.1.card = 1 := by
      rw [modMuMSubDigraph_card_eq hadjc, hHc, Multiset.card_singleton]
    exact Prod.Lex.left _ _ (by omega)

/-- Every position in `modMuMCompoundDigraph m` has finitely many legal moves. -/
theorem modMuMCompoundDigraph_isOutLocallyFinite (m : ℕ) :
    (modMuMCompoundDigraph m).IsOutLocallyFinite := by
  classical
  intro H
  have hfinC :
      {H' : CoprimeMuMPos m |
        ∃ Hc : CoprimeMuMPos m, Hc.1 = {H.1.prod} ∧ (modMuMSubDigraph m).Adj Hc H'}.Finite :=
    by
    let Hc₀ : CoprimeMuMPos m := ⟨{H.1.prod}, H.2.singleton_prod⟩
    have hsub :
        {H' : CoprimeMuMPos m |
          ∃ Hc : CoprimeMuMPos m, Hc.1 = {H.1.prod} ∧ (modMuMSubDigraph m).Adj Hc H'} ⊆
          (modMuMSubDigraph m).outNeighborSet Hc₀ := by
      rintro H' ⟨Hc, hHc, hadj⟩
      have hEq : Hc = Hc₀ := CoprimeMuMPos.ext hHc
      exact hEq ▸ hadj
    exact (modMuMSubDigraph_isOutLocallyFinite m Hc₀).subset hsub
  have hsub : (modMuMCompoundDigraph m).outNeighborSet H ⊆
      (modMuMSubDigraph m).outNeighborSet H ∪
        {H' : CoprimeMuMPos m |
          ∃ Hc : CoprimeMuMPos m, Hc.1 = {H.1.prod} ∧ (modMuMSubDigraph m).Adj Hc H'} := by
    intro H' hH'
    rcases hH' with h1 | ⟨_, h2⟩
    · exact .inl h1
    · exact .inr h2
  exact ((modMuMSubDigraph_isOutLocallyFinite m H).union hfinC).subset hsub

/-! ### 2. General-modulus Bouton transitions and compound kernel theorem -/

/-- **General Modulus Winning-to-Losing.** For `1 < m`, if `(H.1.prod : ZMod m) ≠ 1` and some
heap in `H` strictly exceeds `m`, there exists a legal subtraction move to a position `H'` with
`(H'.1.prod : ZMod m) = 1`. -/
theorem mod_winning_to_losing {m : ℕ} (hm : 1 < m) {H : CoprimeMuMPos m}
    (hP : (H.1.prod : ZMod m) ≠ 1) (hgt : ∃ h ∈ H.1, m < h) :
    ∃ H', (modMuMSubDigraph m).Adj H H' ∧ (H'.1.prod : ZMod m) = 1 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨h, hh, hmh⟩ := hgt
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime (H.1.erase h).prod (H.2.erase h).coprime_prod
  have hprod_eq : (H.1.prod : ZMod m) = (h : ZMod m) * (u : ZMod m) := by
    rw [ZMod.coe_unitOfCoprime]
    conv_lhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons, Nat.cast_mul]
  let r : ℕ := ((h : ZMod m) - (u⁻¹ : (ZMod m)ˣ)).val
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hval0 : ((h : ZMod m) - (u⁻¹ : (ZMod m)ˣ)).val = 0 := by omega
    rw [ZMod.val_eq_zero] at hval0
    have hh_eq : (h : ZMod m) = (u⁻¹ : (ZMod m)ˣ) := sub_eq_zero.mp hval0
    apply hP
    rw [hprod_eq, hh_eq, Units.inv_mul]
  have hrm : r < m := ZMod.val_lt _
  have hrh : r < h := lt_trans hrm hmh
  have hcast : ((h - r : ℕ) : ZMod m) = (u⁻¹ : (ZMod m)ˣ) := by
    rw [Nat.cast_sub (le_of_lt hrh)]
    have hr_cast : (r : ZMod m) = (h : ZMod m) - (u⁻¹ : (ZMod m)ˣ) :=
      ZMod.natCast_zmod_val _
    rw [hr_cast]
    ring
  have hcop : Nat.Coprime (h - r) m := by
    rw [← ZMod.isUnit_iff_coprime, hcast]
    exact Units.isUnit u⁻¹
  have hmove : ModMuMSubRel m H.1 ((h - r) ::ₘ H.1.erase h) :=
    ⟨h, hh, r, hr1, hrm, hrh, hcop, rfl⟩
  let H' : CoprimeMuMPos m := ⟨(h - r) ::ₘ H.1.erase h, H.2.of_modMuMSubRel hmove⟩
  refine ⟨H', hmove, ?_⟩
  rw [Multiset.prod_cons, Nat.cast_mul, hcast,
    ← ZMod.coe_unitOfCoprime (H.1.erase h).prod (H.2.erase h).coprime_prod]
  exact Units.inv_mul u

/-- Corollary of `mod_winning_to_losing` for `modMuMCompoundDigraph`. -/
theorem mod_winning_to_losing_compound {m : ℕ} (hm : 1 < m) {H : CoprimeMuMPos m}
    (hP : (H.1.prod : ZMod m) ≠ 1) (hgt : ∃ h ∈ H.1, m < h) :
    ∃ H', (modMuMCompoundDigraph m).Adj H H' ∧ (H'.1.prod : ZMod m) = 1 := by
  obtain ⟨H', hadj, hP'⟩ := mod_winning_to_losing hm hP hgt
  exact ⟨H', .inl hadj, hP'⟩

/-- **General Modulus Losing-to-Winning.** For `1 < m`, if `(H.1.prod : ZMod m) = 1`, then every
legal subtraction move from `H` leads to a position `H'` with `(H'.1.prod : ZMod m) ≠ 1`. -/
theorem mod_losing_to_winning {m : ℕ} (hm : 1 < m) {H H' : CoprimeMuMPos m}
    (hP : (H.1.prod : ZMod m) = 1) (hadj : (modMuMSubDigraph m).Adj H H') :
    (H'.1.prod : ZMod m) ≠ 1 := by
  rcases hadj with ⟨h, hh, r, hr1, hrm, hrh, _, hHeq⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime (H.1.erase h).prod (H.2.erase h).coprime_prod
  have hprod_eq : (h : ZMod m) * (u : ZMod m) = 1 := by
    rw [← hP, ZMod.coe_unitOfCoprime]
    conv_rhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons, Nat.cast_mul]
  have hprod'_eq : (H'.1.prod : ZMod m) = 1 - (r : ZMod m) * (u : ZMod m) := by
    rw [hHeq, Multiset.prod_cons, Nat.cast_mul, Nat.cast_sub (le_of_lt hrh),
      ← ZMod.coe_unitOfCoprime (H.1.erase h).prod (H.2.erase h).coprime_prod]
    rw [sub_mul, hprod_eq]
  intro hP'
  rw [hP'] at hprod'_eq
  have hru0 : (r : ZMod m) * (u : ZMod m) = 0 := sub_eq_self.mp hprod'_eq.symm
  have hr0 : (r : ZMod m) = 0 := by
    have hmul := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hru0
    simpa [mul_assoc] using hmul
  rw [ZMod.natCast_eq_zero_iff] at hr0
  have hle : m ≤ r := Nat.le_of_dvd hr1 hr0
  have h1r : 1 < r := lt_of_lt_of_le hm hle
  omega

/-- Every legal move in `modMuMCompoundDigraph m` from a position with `(H.1.prod : ZMod m) = 1`
leads to a position `H'` with `(H'.1.prod : ZMod m) ≠ 1`. -/
theorem mod_losing_to_winning_compound {m : ℕ} (hm : 1 < m) {H H' : CoprimeMuMPos m}
    (hP : (H.1.prod : ZMod m) = 1) (hadj : (modMuMCompoundDigraph m).Adj H H') :
    (H'.1.prod : ZMod m) ≠ 1 := by
  rcases hadj with hsub | ⟨hstr, _⟩
  · exact mod_losing_to_winning hm hP hsub
  · exact absurd hP hstr.1

/-- **General Modulus Compound Kernel Theorem.** For any modulus `1 < m`, a valid coprime position
`H : CoprimeMuMPos m` is a P-position in `modMuMCompoundDigraph m` if and only if
`(H.1.prod : ZMod m) = 1`. -/
theorem isPPosition_modMuMCompoundDigraph_iff {m : ℕ} (hm : 1 < m) (H : CoprimeMuMPos m) :
    (modMuMCompoundDigraph m).IsPPosition (modMuMCompoundDigraph_wellFounded_flip m hm) H ↔
      (H.1.prod : ZMod m) = 1 := by
  refine Digraph.isPPosition_iff_of_kernel (modMuMCompoundDigraph_wellFounded_flip m hm)
    (K := fun X : CoprimeMuMPos m ↦ (X.1.prod : ZMod m) = 1)
    (fun _ _ hP hadj ↦ mod_losing_to_winning_compound hm hP hadj) ?_ H
  intro X hP
  by_cases hgt : ∃ h ∈ X.1, m < h
  · exact mod_winning_to_losing_compound hm hP hgt
  · have hlt_all : ∀ h ∈ X.1, h < m := by
      intro h hh
      have hle : h ≤ m := not_lt.mp fun hlt ↦ hgt ⟨h, hh, hlt⟩
      have hne : h ≠ m := by
        intro heq
        have h1 : m = 1 := (Nat.coprime_self _).mp (heq ▸ X.2.coprime hh)
        omega
      omega
    by_cases hsub : ∃ X', (modMuMSubDigraph m).Adj X X' ∧ (X'.1.prod : ZMod m) = 1
    · obtain ⟨X', hadj, hP'⟩ := hsub
      exact ⟨X', .inl hadj, hP'⟩
    · have hno : ∀ X', (modMuMSubDigraph m).Adj X X' → (X'.1.prod : ZMod m) ≠ 1 := by
        intro X' hadj hP'
        exact hsub ⟨X', hadj, hP'⟩
      have hstr : IsCoprimeStranded m X := ⟨hP, hlt_all, hno⟩
      let Xc : CoprimeMuMPos m := ⟨{X.1.prod}, X.2.singleton_prod⟩
      have hXc_P : (Xc.1.prod : ZMod m) ≠ 1 := by
        rw [Multiset.prod_singleton]
        exact hP
      have hn1 : 1 ≤ X.1.prod := X.2.prod_pos
      have hn_ne1 : X.1.prod ≠ 1 := by
        intro heq
        apply hP
        rw [heq, Nat.cast_one]
      have h1lt : 1 < X.1.prod := by omega
      have hn_nem : X.1.prod ≠ m := by
        intro heq
        have hcop : Nat.Coprime m m := by
          have h0 := X.2.coprime_prod
          rwa [heq] at h0
        have h1 : m = 1 := (Nat.coprime_self m).mp hcop
        omega
      rcases lt_trichotomy X.1.prod m with hnm | hnm | hmn
      · let X' : CoprimeMuMPos m :=
          ⟨{1}, isValidCoprimeMuMPos_singleton.mpr ⟨le_rfl, Nat.coprime_one_left m⟩⟩
        have hadjc : (modMuMSubDigraph m).Adj Xc X' := by
          refine ⟨X.1.prod, Multiset.mem_singleton_self _, X.1.prod - 1,
            by omega, by omega, by omega, ?_, ?_⟩
          · have hsub1 : X.1.prod - (X.1.prod - 1) = 1 := by omega
            rw [hsub1]
            exact Nat.coprime_one_left m
          · have hsub1 : X.1.prod - (X.1.prod - 1) = 1 := by omega
            have her : ({X.1.prod} : Multiset ℕ).erase X.1.prod = 0 :=
              Multiset.erase_cons_head X.1.prod 0
            change ({1} : Multiset ℕ) =
              (X.1.prod - (X.1.prod - 1)) ::ₘ ({X.1.prod} : Multiset ℕ).erase X.1.prod
            rw [hsub1, her]
            rfl
        have hX'_P : (X'.1.prod : ZMod m) = 1 := by
          rw [Multiset.prod_singleton, Nat.cast_one]
        exact ⟨X', .inr ⟨hstr, Xc, rfl, hadjc⟩, hX'_P⟩
      · exact absurd hnm hn_nem
      · obtain ⟨X', hadjc, hP'⟩ :=
          mod_winning_to_losing hm hXc_P ⟨X.1.prod, Multiset.mem_singleton_self _, hmn⟩
        exact ⟨X', .inr ⟨hstr, Xc, rfl, hadjc⟩, hP'⟩

/-- N-position characterization in `modMuMCompoundDigraph m` for any modulus `1 < m`. -/
theorem isNPosition_modMuMCompoundDigraph_iff {m : ℕ} (hm : 1 < m) (H : CoprimeMuMPos m) :
    (modMuMCompoundDigraph m).IsNPosition (modMuMCompoundDigraph_wellFounded_flip m hm) H ↔
      (H.1.prod : ZMod m) ≠ 1 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_modMuMCompoundDigraph_iff hm H]

/-! ### 3. Chinese Remainder Theorem state vector decomposition -/

/-- The CRT decomposed state vector `V(H) = (V₁, …, V_N)` for a list of moduli `ms`, where
`V_i = (H.prod : ZMod (ms[i]))`. -/
@[expose] def crtStateVec (ms : List ℕ) (H : Multiset ℕ) : ∀ i : Fin ms.length, ZMod (ms[i]) :=
  fun i ↦ (H.prod : ZMod (ms[i]))

/-- Definitional unfolding of `crtStateVec`. -/
lemma crtStateVec_def (ms : List ℕ) (H : Multiset ℕ) :
    crtStateVec ms H = fun i : Fin ms.length ↦ (H.prod : ZMod (ms[i])) := rfl

/-- Component evaluation of `crtStateVec`. -/
@[simp, grind =]
theorem crtStateVec_apply (ms : List ℕ) (H : Multiset ℕ) (i : Fin ms.length) :
    crtStateVec ms H i = (H.prod : ZMod (ms[i])) := rfl

private lemma zmod_mul_natCast_eq_one_iff {a m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    (a : ZMod (m₁ * m₂)) = 1 ↔ (a : ZMod m₁) = 1 ∧ (a : ZMod m₂) = 1 := by
  let e := ZMod.chineseRemainder hcop
  rw [← e.injective.eq_iff, map_natCast, map_one, Prod.ext_iff]
  simp

private lemma crt_natCast_eq_one_iff {ms : List ℕ} (hms : ms.Pairwise Nat.Coprime) (a : ℕ) :
    (a : ZMod ms.prod) = 1 ↔ ∀ i : Fin ms.length, (a : ZMod (ms[i])) = 1 := by
  induction ms with
  | nil =>
    have : Subsingleton (ZMod ([] : List ℕ).prod) := ZMod.subsingleton_iff.mpr rfl
    exact iff_of_true (Subsingleton.elim _ _) (fun i ↦ Fin.elim0 i)
  | cons m ms ih =>
    rw [List.pairwise_cons] at hms
    rcases hms with ⟨hm_cop, hms'⟩
    have hcop_prod : Nat.Coprime m ms.prod := Nat.coprime_list_prod_right_iff.mpr hm_cop
    have hfin : (∀ i : Fin (m :: ms).length, (a : ZMod ((m :: ms)[i])) = 1) ↔
        (a : ZMod m) = 1 ∧ ∀ i : Fin ms.length, (a : ZMod (ms[i])) = 1 := by
      simp only [List.length_cons, Fin.forall_fin_succ]
      rfl
    rw [List.prod_cons, zmod_mul_natCast_eq_one_iff hcop_prod, ih hms', hfin]

/-- **CRT Losing-Condition Equivalence.** For any list of pairwise coprime moduli `ms`, the
modular product `(H.prod : ZMod ms.prod)` equals `1` if and only if every component of the
decomposed state vector equals `1`. -/
theorem crt_prod_eq_one_iff {ms : List ℕ} (hms : ms.Pairwise Nat.Coprime) (H : Multiset ℕ) :
    (H.prod : ZMod ms.prod) = 1 ↔ ∀ i : Fin ms.length, (H.prod : ZMod (ms[i])) = 1 :=
  crt_natCast_eq_one_iff hms H.prod

/-- State-vector formulation of `crt_prod_eq_one_iff`. -/
theorem crtStateVec_eq_one_iff {ms : List ℕ} (hms : ms.Pairwise Nat.Coprime) (H : Multiset ℕ) :
    (H.prod : ZMod ms.prod) = 1 ↔ crtStateVec ms H = fun _ ↦ 1 := by
  rw [crt_prod_eq_one_iff hms H, funext_iff]
  rfl

/-- **CRT Multiplicative Homomorphism.** Disjunctive union (`H₁ + H₂`) of heap multisets
corresponds to componentwise multiplication of CRT state vectors. -/
theorem crtStateVec_add (ms : List ℕ) (H₁ H₂ : Multiset ℕ) (i : Fin ms.length) :
    crtStateVec ms (H₁ + H₂) i = crtStateVec ms H₁ i * crtStateVec ms H₂ i := by
  simp only [crtStateVec_apply, Multiset.prod_add, Nat.cast_mul]

/-- **CRT Move Evolution.** Replacing a single heap `h ∈ H` with `h'` updates each CRT component
`i` independently via multiplication by `h'` and division by `h`. -/
theorem crtStateVec_move (ms : List ℕ) {H H' : Multiset ℕ} {h h' : ℕ}
    (hh : h ∈ H) (hH' : H' = h' ::ₘ (H.erase h)) (i : Fin ms.length) :
    crtStateVec ms H' i * (h : ZMod (ms[i])) =
      crtStateVec ms H i * (h' : ZMod (ms[i])) := by
  simp only [crtStateVec_apply, hH', Multiset.prod_cons, Nat.cast_mul]
  have hprod : H.prod = h * (H.erase h).prod := by
    conv_lhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons]
  rw [hprod, Nat.cast_mul]
  ring

/-- Unit-inverse form of `crtStateVec_move` when `h` is coprime to `ms[i]`. -/
theorem crtStateVec_move_eq_mul_inv (ms : List ℕ) {H H' : Multiset ℕ} {h h' : ℕ}
    (hh : h ∈ H) (hH' : H' = h' ::ₘ (H.erase h)) (i : Fin ms.length)
    (hcop : Nat.Coprime h (ms[i])) :
    crtStateVec ms H' i =
      crtStateVec ms H i * (h' : ZMod (ms[i])) *
        (((ZMod.unitOfCoprime h hcop)⁻¹ : (ZMod (ms[i]))ˣ) : ZMod (ms[i])) := by
  let u := ZMod.unitOfCoprime h hcop
  have hu : (u : ZMod (ms[i])) * (((u⁻¹ : (ZMod (ms[i]))ˣ) : ZMod (ms[i]))) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    crtStateVec ms H' i = crtStateVec ms H' i * 1 := (mul_one _).symm
    _ = crtStateVec ms H' i *
          ((u : ZMod (ms[i])) * (((u⁻¹ : (ZMod (ms[i]))ˣ) : ZMod (ms[i])))) := by
      rw [hu]
    _ = (crtStateVec ms H' i * (h : ZMod (ms[i]))) *
          (((u⁻¹ : (ZMod (ms[i]))ˣ) : ZMod (ms[i]))) := by
      rw [← mul_assoc, ZMod.coe_unitOfCoprime]
    _ = (crtStateVec ms H i * (h' : ZMod (ms[i]))) *
          (((u⁻¹ : (ZMod (ms[i]))ˣ) : ZMod (ms[i]))) := by
      rw [crtStateVec_move ms hh hH' i]
    _ = crtStateVec ms H i * (h' : ZMod (ms[i])) *
          (((u⁻¹ : (ZMod (ms[i]))ˣ) : ZMod (ms[i]))) := rfl

/-! ### 4. Canonical prime-power factorization decomposition -/

/-- The canonical list of maximal prime-power factors `p ^ m.factorization p` over the distinct
prime divisors `p` of `m`. -/
@[expose] def primePowerFactors (m : ℕ) : List ℕ :=
  m.primeFactorsList.dedup.map fun p ↦ p ^ m.factorization p

/-- Definitional unfolding of `primePowerFactors`. -/
lemma primePowerFactors_def (m : ℕ) :
    primePowerFactors m = m.primeFactorsList.dedup.map fun p ↦ p ^ m.factorization p := rfl

private lemma primePowerFactors_eq_count (m : ℕ) :
    primePowerFactors m =
      m.primeFactorsList.dedup.map fun p ↦ p ^ m.primeFactorsList.count p := by
  simp only [primePowerFactors_def, Nat.primeFactorsList_count_eq]

/-- The maximal prime-power factors of any natural number `m` are pairwise coprime. -/
theorem primePowerFactors_pairwise_coprime (m : ℕ) :
    (primePowerFactors m).Pairwise Nat.Coprime := by
  rw [primePowerFactors_def, List.pairwise_map]
  refine (List.nodup_dedup m.primeFactorsList).imp_of_mem fun {p q} hp hq hpq ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hq)
  exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _

private lemma list_dedup_map_prod {α : Type*} [CommMonoid α] (L : List ℕ) (f : ℕ → α) :
    (L.dedup.map f).prod = ∏ x ∈ L.toFinset, f x := by
  have hnodup : (L.dedup : Multiset ℕ).Nodup := Multiset.coe_nodup.mpr (List.nodup_dedup L)
  have hfin : (⟨L.dedup, hnodup⟩ : Finset ℕ) = L.toFinset := by
    ext x
    simp
  rw [← hfin, Finset.prod_mk, Multiset.map_coe, Multiset.prod_coe]

/-- The product of `primePowerFactors m` equals `m` whenever `m ≠ 0`. -/
theorem primePowerFactors_prod {m : ℕ} (hm : m ≠ 0) : (primePowerFactors m).prod = m := by
  rw [primePowerFactors_def, list_dedup_map_prod]
  have hsupp : m.primeFactorsList.toFinset = m.factorization.support := by
    ext p
    simp [Nat.mem_primeFactors, hm]
  rw [hsupp]
  exact Nat.prod_factorization_pow_eq_self hm

private lemma forall_fin_getElem_iff {α : Type*} (L : List α) (P : α → Prop) :
    (∀ i : Fin L.length, P (L[i])) ↔ ∀ x ∈ L, P x := by
  rw [Fin.forall_iff]
  exact List.forall_mem_iff_getElem.symm

private lemma zmod_factorization_prod_eq_one_iff {m : ℕ} (hm : m ≠ 0) (a : ℕ) :
    (a : ZMod m) = 1 ↔
      ∀ p ∈ m.primeFactors, (a : ZMod (p ^ m.factorization p)) = 1 := by
  conv_lhs => rw [← primePowerFactors_prod hm]
  rw [crt_natCast_eq_one_iff (primePowerFactors_pairwise_coprime m) a,
    forall_fin_getElem_iff (primePowerFactors m) (fun x ↦ (a : ZMod x) = 1)]
  simp only [primePowerFactors_def, List.mem_map, List.mem_dedup,
    ← Nat.mem_primeFactors_iff_mem_primeFactorsList]
  constructor
  · intro h p hp
    exact h (p ^ m.factorization p) ⟨p, hp, rfl⟩
  · rintro h _ ⟨p, hp, rfl⟩
    exact h p hp

/-- **Prime-Power CRT Strategic Equivalence.** For any modulus `1 < m`, a position
`H : CoprimeMuMPos m` is a P-position in `modMuMCompoundDigraph m` if and only if
`(H.1.prod : ZMod (p ^ m.factorization p)) = 1` for every prime factor `p ∈ m.primeFactors`. -/
theorem isPPosition_modMuMCompoundDigraph_crt_iff {m : ℕ} (hm : 1 < m) (H : CoprimeMuMPos m) :
    (modMuMCompoundDigraph m).IsPPosition (modMuMCompoundDigraph_wellFounded_flip m hm) H ↔
      ∀ p ∈ m.primeFactors, (H.1.prod : ZMod (p ^ m.factorization p)) = 1 := by
  rw [isPPosition_modMuMCompoundDigraph_iff hm H]
  exact zmod_factorization_prod_eq_one_iff (by omega) H.1.prod

/-- **Squarefree Full Prime Decomposition.** When `m` is squarefree and `1 < m`, every prime
divisor `p ∈ m.primeFactors` has multiplicity `1`, so `H : CoprimeMuMPos m` is a P-position in
`modMuMCompoundDigraph m` if and only if `(H.1.prod : ZMod p) = 1` for all
`p ∈ m.primeFactors`. -/
theorem isPPosition_modMuMCompoundDigraph_squarefree_iff {m : ℕ} (hsq : Squarefree m)
    (hm : 1 < m) (H : CoprimeMuMPos m) :
    (modMuMCompoundDigraph m).IsPPosition (modMuMCompoundDigraph_wellFounded_flip m hm) H ↔
      ∀ p ∈ m.primeFactors, (H.1.prod : ZMod p) = 1 := by
  rw [isPPosition_modMuMCompoundDigraph_crt_iff hm H]
  refine forall₂_congr fun p hp ↦ ?_
  have hfac : m.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  rw [hfac, pow_one]

/-- **Subgame-Level Prime-Power CRT Equivalence.** For any modulus `1 < m`, `H : CoprimeMuMPos m`
is a P-position in `modMuMCompoundDigraph m` if and only if its restriction
`H.ofDvd (Nat.ordProj_dvd m p)` is a P-position in each independent prime-power factor subgame
`modMuMCompoundDigraph (p ^ m.factorization p)` for `p ∈ m.primeFactors`. -/
theorem isPPosition_modMuMCompoundDigraph_iff_forall_primePower_subgame {m : ℕ} (hm : 1 < m)
    (H : CoprimeMuMPos m) :
    (modMuMCompoundDigraph m).IsPPosition (modMuMCompoundDigraph_wellFounded_flip m hm) H ↔
      ∀ p (hp : p ∈ m.primeFactors),
        (modMuMCompoundDigraph (p ^ m.factorization p)).IsPPosition
          (modMuMCompoundDigraph_wellFounded_flip _
            (one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt
              (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
                (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne'))
          (H.ofDvd (Nat.ordProj_dvd m p)) := by
  rw [isPPosition_modMuMCompoundDigraph_crt_iff hm H]
  refine forall₂_congr fun p hp ↦ ?_
  symm
  exact isPPosition_modMuMCompoundDigraph_iff
    (one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
        (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne')
    (H.ofDvd (Nat.ordProj_dvd m p))

/-- **Subgame-Level Squarefree Prime CRT Equivalence.** When `m` is squarefree and `1 < m`,
`H : CoprimeMuMPos m` is a P-position in `modMuMCompoundDigraph m` if and only if its prime
projection `H.toPrimeMuMPos (Nat.dvd_of_mem_primeFactors hp)` is a P-position in each independent
prime-modulus subgame `mumCompoundDigraph p` for `p ∈ m.primeFactors`. -/
theorem isPPosition_modMuMCompoundDigraph_iff_forall_prime_subgame {m : ℕ} (hsq : Squarefree m)
    (hm : 1 < m) (H : CoprimeMuMPos m) :
    (modMuMCompoundDigraph m).IsPPosition (modMuMCompoundDigraph_wellFounded_flip m hm) H ↔
      ∀ p (hp : p ∈ m.primeFactors),
        @Digraph.IsPPosition _ (mumCompoundDigraph p)
          (@mumCompoundDigraph_wellFounded_flip p ⟨Nat.prime_of_mem_primeFactors hp⟩)
          (@CoprimeMuMPos.toPrimeMuMPos m p ⟨Nat.prime_of_mem_primeFactors hp⟩
            (Nat.dvd_of_mem_primeFactors hp) H) := by
  rw [isPPosition_modMuMCompoundDigraph_squarefree_iff hsq hm H]
  refine forall₂_congr fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  symm
  rw [isPPosition_mumCompoundDigraph_iff, prodZMod_mk]
  rfl

private lemma minFac_eq_three {n : ℕ} (hn1 : n ≠ 1) (h2 : ¬ 2 ∣ n) (h3 : 3 ∣ n) :
    Nat.minFac n = 3 := by
  have hle : Nat.minFac n ≤ 3 := Nat.minFac_le_of_dvd (by decide) h3
  have hge : 2 ≤ Nat.minFac n := (Nat.minFac_prime hn1).two_le
  have hne : Nat.minFac n ≠ 2 := mt (Nat.minFac_eq_two_iff n).mp h2
  omega

private lemma primeFactorsList_step {n : ℕ} (m q : ℕ) (hn : 2 ≤ n) (hm : Nat.minFac n = m)
    (hq : n / m = q) : n.primeFactorsList = m :: q.primeFactorsList := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.primeFactorsList_add_two, hm, hq]

private lemma primeFactorsList_30 : (30 : ℕ).primeFactorsList = [2, 3, 5] := by
  have hm30 : Nat.minFac 30 = 2 := (Nat.minFac_eq_two_iff 30).mpr (by decide)
  have hm15 : Nat.minFac 15 = 3 := minFac_eq_three (by decide) (by decide) (by decide)
  have hm5 : Nat.minFac 5 = 5 := (by decide : Nat.Prime 5).minFac_eq
  rw [primeFactorsList_step 2 15 (by decide) hm30 (by decide),
    primeFactorsList_step 3 5 (by decide) hm15 (by decide),
    primeFactorsList_step 5 1 (by decide) hm5 (by decide),
    Nat.primeFactorsList_one]

private lemma primeFactorsList_90 : (90 : ℕ).primeFactorsList = [2, 3, 3, 5] := by
  have hm90 : Nat.minFac 90 = 2 := (Nat.minFac_eq_two_iff 90).mpr (by decide)
  have hm45 : Nat.minFac 45 = 3 := minFac_eq_three (by decide) (by decide) (by decide)
  have hm15 : Nat.minFac 15 = 3 := minFac_eq_three (by decide) (by decide) (by decide)
  have hm5 : Nat.minFac 5 = 5 := (by decide : Nat.Prime 5).minFac_eq
  rw [primeFactorsList_step 2 45 (by decide) hm90 (by decide),
    primeFactorsList_step 3 15 (by decide) hm45 (by decide),
    primeFactorsList_step 3 5 (by decide) hm15 (by decide),
    primeFactorsList_step 5 1 (by decide) hm5 (by decide),
    Nat.primeFactorsList_one]

/-- Explicit squarefree prime-power list for `m = 30 = 2 * 3 * 5`. -/
theorem primePowerFactors_30 : primePowerFactors 30 = [2, 3, 5] := by
  rw [primePowerFactors_eq_count, primeFactorsList_30]
  decide

/-- `30 = 2 * 3 * 5` is squarefree. -/
theorem squarefree_30 : Squarefree 30 := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide), primeFactorsList_30]
  decide

private lemma primeFactors_30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
  ext p
  rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, primeFactorsList_30]
  simp

private lemma zmod_30_eq_one_iff (a : ℕ) :
    (a : ZMod 30) = 1 ↔ (a : ZMod 2) = 1 ∧ (a : ZMod 3) = 1 ∧ (a : ZMod 5) = 1 := by
  have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h30, zmod_mul_natCast_eq_one_iff (by decide : Nat.Coprime 2 (3 * 5)),
    zmod_mul_natCast_eq_one_iff (by decide : Nat.Coprime 3 5)]

/-- Explicit full prime decomposition of MuM₃₀ (`m = 30 = 2 * 3 * 5`): a position `H` is a
P-position if and only if its heap product is `1` modulo `2`, `3`, and `5`. -/
theorem isPPosition_mum30_iff (H : CoprimeMuMPos 30) :
    (modMuMCompoundDigraph 30).IsPPosition
      (modMuMCompoundDigraph_wellFounded_flip 30 (by decide)) H ↔
      (H.1.prod : ZMod 2) = 1 ∧ (H.1.prod : ZMod 3) = 1 ∧ (H.1.prod : ZMod 5) = 1 := by
  rw [isPPosition_modMuMCompoundDigraph_squarefree_iff squarefree_30 (by decide) H,
    primeFactors_30]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

/-- Concrete non-vacuity witness in squarefree MuM₃₀ (`m = 30 = 2 * 3 * 5`): `{7, 19}` is an
N-position (CRT vector `(1, 1, 3)` mod `(2, 3, 5)`), and subtracting `6` from `19` reaches the
P-position `{7, 13}` (`7 * 13 = 91 ≡ 1`, CRT vector `(1, 1, 1)`). -/
theorem example_mum30_winning_move :
    ∃ H₁ H₂ : CoprimeMuMPos 30,
      H₁.1 = {7, 19} ∧ H₂.1 = {7, 13} ∧
      (modMuMCompoundDigraph 30).Adj H₁ H₂ ∧
      (modMuMCompoundDigraph 30).IsNPosition
        (modMuMCompoundDigraph_wellFounded_flip 30 (by decide)) H₁ ∧
      (modMuMCompoundDigraph 30).IsPPosition
        (modMuMCompoundDigraph_wellFounded_flip 30 (by decide)) H₂ := by
  have hv1 : IsValidCoprimeMuMPos 30 {7, 19} := by
    intro h hh
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> decide
  have hv2 : IsValidCoprimeMuMPos 30 {7, 13} := by
    intro h hh
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> decide
  let H₁ : CoprimeMuMPos 30 := ⟨{7, 19}, hv1⟩
  let H₂ : CoprimeMuMPos 30 := ⟨{7, 13}, hv2⟩
  have hadj : (modMuMSubDigraph 30).Adj H₁ H₂ := by
    refine ⟨19, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 19),
      6, by decide, by decide, by decide, by decide, ?_⟩
    have hswap : ({7, 19} : Multiset ℕ) = {19, 7} := Multiset.cons_swap 7 19 0
    have her : ({19, 7} : Multiset ℕ).erase 19 = {7} := Multiset.erase_cons_head 19 {7}
    change ({7, 13} : Multiset ℕ) = 13 ::ₘ (({7, 19} : Multiset ℕ).erase 19)
    rw [hswap, her]
    exact Multiset.cons_swap 7 13 0
  have hP₁ : ¬ ((H₁.1.prod : ZMod 2) = 1 ∧ (H₁.1.prod : ZMod 3) = 1 ∧
      (H₁.1.prod : ZMod 5) = 1) := by
    have hp : ({7, 19} : Multiset ℕ).prod = 133 := by simp
    rw [hp]
    decide
  have hP₂ : (H₂.1.prod : ZMod 2) = 1 ∧ (H₂.1.prod : ZMod 3) = 1 ∧
      (H₂.1.prod : ZMod 5) = 1 := by
    have hp : ({7, 13} : Multiset ℕ).prod = 91 := by simp
    rw [hp]
    decide
  refine ⟨H₁, H₂, rfl, rfl, .inl hadj, ?_, ?_⟩
  · rw [isNPosition_modMuMCompoundDigraph_iff (by decide) H₁]
    exact mt (zmod_30_eq_one_iff H₁.1.prod).mp hP₁
  · exact (isPPosition_mum30_iff H₂).mpr hP₂

/-- Explicit maximal prime-power list `{2, 9, 5}` for `m = 90 = 2 * 3^2 * 5`. -/
theorem primePowerFactors_90 : primePowerFactors 90 = [2, 9, 5] := by
  rw [primePowerFactors_eq_count, primeFactorsList_90]
  decide

/-- `90 = 2 * 3^2 * 5` is not squarefree. -/
theorem not_squarefree_90 : ¬ Squarefree 90 := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide), primeFactorsList_90]
  decide

private lemma primeFactors_90 : (90 : ℕ).primeFactors = {2, 3, 5} := by
  ext p
  rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, primeFactorsList_90]
  simp

private lemma zmod_90_eq_one_iff (a : ℕ) :
    (a : ZMod 90) = 1 ↔ (a : ZMod 2) = 1 ∧ (a : ZMod 9) = 1 ∧ (a : ZMod 5) = 1 := by
  have h90 : (90 : ℕ) = 2 * (9 * 5) := by norm_num
  rw [h90, zmod_mul_natCast_eq_one_iff (by decide : Nat.Coprime 2 (9 * 5)),
    zmod_mul_natCast_eq_one_iff (by decide : Nat.Coprime 9 5)]

/-- Explicit maximal prime-power decomposition of MuM₉₀ (`m = 90 = 2 * 3^2 * 5`): a position `H`
is a P-position if and only if its heap product is `1` modulo `2`, `9`, and `5`. -/
theorem isPPosition_mum90_iff (H : CoprimeMuMPos 90) :
    (modMuMCompoundDigraph 90).IsPPosition
      (modMuMCompoundDigraph_wellFounded_flip 90 (by decide)) H ↔
      (H.1.prod : ZMod 2) = 1 ∧ (H.1.prod : ZMod 9) = 1 ∧ (H.1.prod : ZMod 5) = 1 := by
  have hf2 : (90 : ℕ).factorization 2 = 1 := by
    rw [← Nat.primeFactorsList_count_eq, primeFactorsList_90]
    decide
  have hf3 : (90 : ℕ).factorization 3 = 2 := by
    rw [← Nat.primeFactorsList_count_eq, primeFactorsList_90]
    decide
  have hf5 : (90 : ℕ).factorization 5 = 1 := by
    rw [← Nat.primeFactorsList_count_eq, primeFactorsList_90]
    decide
  rw [isPPosition_modMuMCompoundDigraph_crt_iff (by decide) H, primeFactors_90]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rw [hf2, hf3, hf5]

/-- Concrete non-vacuity witness in MuM₉₀: `{7, 19}` is an N-position (CRT vector `(1, 7, 3)` mod
`(2, 9, 5)`), and subtracting `6` from `19` reaches the P-position `{7, 13}` (`7 * 13 = 91 ≡ 1`,
CRT vector `(1, 1, 1)`). -/
theorem example_mum90_winning_move :
    ∃ H₁ H₂ : CoprimeMuMPos 90,
      H₁.1 = {7, 19} ∧ H₂.1 = {7, 13} ∧
      (modMuMCompoundDigraph 90).Adj H₁ H₂ ∧
      (modMuMCompoundDigraph 90).IsNPosition
        (modMuMCompoundDigraph_wellFounded_flip 90 (by decide)) H₁ ∧
      (modMuMCompoundDigraph 90).IsPPosition
        (modMuMCompoundDigraph_wellFounded_flip 90 (by decide)) H₂ := by
  have hv1 : IsValidCoprimeMuMPos 90 {7, 19} := by
    intro h hh
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> decide
  have hv2 : IsValidCoprimeMuMPos 90 {7, 13} := by
    intro h hh
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> decide
  let H₁ : CoprimeMuMPos 90 := ⟨{7, 19}, hv1⟩
  let H₂ : CoprimeMuMPos 90 := ⟨{7, 13}, hv2⟩
  have hadj : (modMuMSubDigraph 90).Adj H₁ H₂ := by
    refine ⟨19, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 19),
      6, by decide, by decide, by decide, by decide, ?_⟩
    have hswap : ({7, 19} : Multiset ℕ) = {19, 7} := Multiset.cons_swap 7 19 0
    have her : ({19, 7} : Multiset ℕ).erase 19 = {7} := Multiset.erase_cons_head 19 {7}
    change ({7, 13} : Multiset ℕ) = 13 ::ₘ (({7, 19} : Multiset ℕ).erase 19)
    rw [hswap, her]
    exact Multiset.cons_swap 7 13 0
  have hP₁ : ¬ ((H₁.1.prod : ZMod 2) = 1 ∧ (H₁.1.prod : ZMod 9) = 1 ∧
      (H₁.1.prod : ZMod 5) = 1) := by
    have hp : ({7, 19} : Multiset ℕ).prod = 133 := by simp
    rw [hp]
    decide
  have hP₂ : (H₂.1.prod : ZMod 2) = 1 ∧ (H₂.1.prod : ZMod 9) = 1 ∧
      (H₂.1.prod : ZMod 5) = 1 := by
    have hp : ({7, 13} : Multiset ℕ).prod = 91 := by simp
    rw [hp]
    decide
  refine ⟨H₁, H₂, rfl, rfl, .inl hadj, ?_, ?_⟩
  · rw [isNPosition_modMuMCompoundDigraph_iff (by decide) H₁]
    exact mt (zmod_90_eq_one_iff H₁.1.prod).mp hP₁
  · exact (isPPosition_mum90_iff H₂).mpr hP₂

/-! ### 5. Appendix A.2: Decomposition of MuM₁₅ (`m = 15 = 3 * 5`) -/

/-- The CRT state decomposition of a heap multiset `H` for `m = 15 = 3 * 5` into
`ZMod 3 × ZMod 5`. -/
@[expose] def mum15Decomp (H : Multiset ℕ) : ZMod 3 × ZMod 5 :=
  ((H.prod : ZMod 3), (H.prod : ZMod 5))

/-- Definitional unfolding of `mum15Decomp`. -/
lemma mum15Decomp_def (H : Multiset ℕ) :
    mum15Decomp H = ((H.prod : ZMod 3), (H.prod : ZMod 5)) := rfl

private lemma zmod_15_eq_one_iff (a : ℕ) :
    (a : ZMod 15) = 1 ↔ (a : ZMod 3) = 1 ∧ (a : ZMod 5) = 1 := by
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  rw [h15, zmod_mul_natCast_eq_one_iff (by decide : Nat.Coprime 3 5)]

/-- **MuM₁₅ CRT Characterization.** A valid coprime position `H : CoprimeMuMPos 15` is a
P-position in `modMuMCompoundDigraph 15` if and only if `mum15Decomp H.1 = (1, 1)`. -/
theorem mum15_crt_iff (H : CoprimeMuMPos 15) :
    (modMuMCompoundDigraph 15).IsPPosition
      (modMuMCompoundDigraph_wellFounded_flip 15 (by decide)) H ↔
      mum15Decomp H.1 = (1, 1) := by
  rw [isPPosition_modMuMCompoundDigraph_iff (by decide) H, mum15Decomp_def, Prod.ext_iff]
  exact zmod_15_eq_one_iff H.1.prod

/-- Every 3-heap position `{h₁, h₂, h₃}` drawn from `{11, 13, 14, 16}` is a valid coprime
MuM position for `m = 15`. -/
theorem isValidCoprimeMuMPos_15_of_mem {h₁ h₂ h₃ : ℕ}
    (hh₁ : h₁ ∈ ({11, 13, 14, 16} : Finset ℕ))
    (hh₂ : h₂ ∈ ({11, 13, 14, 16} : Finset ℕ))
    (hh₃ : h₃ ∈ ({11, 13, 14, 16} : Finset ℕ)) :
    IsValidCoprimeMuMPos 15 {h₁, h₂, h₃} := by
  intro h hh
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂ hh₃
  rcases hh with rfl | rfl | rfl
  · rcases hh₁ with rfl | rfl | rfl | rfl <;> decide
  · rcases hh₂ with rfl | rfl | rfl | rfl <;> decide
  · rcases hh₃ with rfl | rfl | rfl | rfl <;> decide

private lemma mum15_triple_prod (a b c : ℕ) : ({a, b, c} : Multiset ℕ).prod = a * (b * c) := by
  simp [Multiset.insert_eq_cons]

private lemma mum15Decomp_triple (a b c : ℕ) :
    mum15Decomp {a, b, c} = (((a * (b * c) : ℕ) : ZMod 3), ((a * (b * c) : ℕ) : ZMod 5)) := by
  rw [mum15Decomp_def, mum15_triple_prod]

private lemma mum15_triple_losing_iff {h₁ h₂ h₃ : ℕ}
    (hh₁ : h₁ ∈ ({11, 13, 14, 16} : Finset ℕ))
    (hh₂ : h₂ ∈ ({11, 13, 14, 16} : Finset ℕ))
    (hh₃ : h₃ ∈ ({11, 13, 14, 16} : Finset ℕ))
    (h12 : h₁ ≤ h₂) (h23 : h₂ ≤ h₃) :
    mum15Decomp {h₁, h₂, h₃} = (1, 1) ↔
      ({h₁, h₂, h₃} : Multiset ℕ) = {11, 11, 16} ∨
      ({h₁, h₂, h₃} : Multiset ℕ) = {14, 14, 16} ∨
      ({h₁, h₂, h₃} : Multiset ℕ) = {16, 16, 16} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh₁ hh₂ hh₃
  rcases hh₁ with rfl | rfl | rfl | rfl <;>
    rcases hh₂ with rfl | rfl | rfl | rfl <;>
    rcases hh₃ with rfl | rfl | rfl | rfl <;>
    first
    | omega
    | (rw [mum15Decomp_triple]; decide)

/-- **Appendix A.2 Table Verification (`tab:mum15_decomp`).** Verifies all 20 ordered 3-heap
rows `{h₁, h₂, h₃}` with `h₁ ≤ h₂ ≤ h₃` and `hᵢ ∈ {11, 13, 14, 16}` in `MuM₁₅`, confirming
every `(mod 3, mod 5)` product entry and proving that `{11, 11, 16}`, `{14, 14, 16}`, and
`{16, 16, 16}` are the exact 3 losing (`(1, 1)`) states while all other 17 states are winning
(`≠ (1, 1)`). -/
theorem appendix_mum15_decomp_table :
    mum15Decomp {11, 11, 11} = (2, 1) ∧
    mum15Decomp {11, 11, 13} = (1, 3) ∧
    mum15Decomp {11, 11, 14} = (2, 4) ∧
    mum15Decomp {11, 11, 16} = (1, 1) ∧
    mum15Decomp {11, 13, 13} = (2, 4) ∧
    mum15Decomp {11, 13, 14} = (1, 2) ∧
    mum15Decomp {11, 13, 16} = (2, 3) ∧
    mum15Decomp {11, 14, 14} = (2, 1) ∧
    mum15Decomp {11, 14, 16} = (1, 4) ∧
    mum15Decomp {11, 16, 16} = (2, 1) ∧
    mum15Decomp {13, 13, 13} = (1, 2) ∧
    mum15Decomp {13, 13, 14} = (2, 1) ∧
    mum15Decomp {13, 13, 16} = (1, 4) ∧
    mum15Decomp {13, 14, 14} = (1, 3) ∧
    mum15Decomp {13, 14, 16} = (2, 2) ∧
    mum15Decomp {13, 16, 16} = (1, 3) ∧
    mum15Decomp {14, 14, 14} = (2, 4) ∧
    mum15Decomp {14, 14, 16} = (1, 1) ∧
    mum15Decomp {14, 16, 16} = (2, 4) ∧
    mum15Decomp {16, 16, 16} = (1, 1) ∧
    ∀ H : CoprimeMuMPos 15, ∀ h₁ h₂ h₃ : ℕ,
      h₁ ∈ ({11, 13, 14, 16} : Finset ℕ) →
      h₂ ∈ ({11, 13, 14, 16} : Finset ℕ) →
      h₃ ∈ ({11, 13, 14, 16} : Finset ℕ) →
      h₁ ≤ h₂ → h₂ ≤ h₃ →
      H.1 = {h₁, h₂, h₃} →
      ((modMuMCompoundDigraph 15).IsPPosition
          (modMuMCompoundDigraph_wellFounded_flip 15 (by decide)) H ↔
        H.1 = {11, 11, 16} ∨ H.1 = {14, 14, 16} ∨ H.1 = {16, 16, 16}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · rw [mum15Decomp_triple]; decide
  · intro H h₁ h₂ h₃ hh₁ hh₂ hh₃ h12 h23 hH
    rw [mum15_crt_iff H, hH]
    exact mum15_triple_losing_iff hh₁ hh₂ hh₃ h12 h23

attribute [nolint defsWithUnderscore]
  IsValidCoprimeMuMPos CoprimeMuMPos.val instInhabitedCoprimeMuMPos CoprimeMuMPos.ofDvd
  CoprimeMuMPos.toPrimeMuMPos CoprimeMuMPos.prodModZMod CoprimeMuMPos.prodUnit ModMuMSubRel
  modMuMSubDigraph IsCoprimeStranded modMuMCompoundDigraph crtStateVec primePowerFactors
  mum15Decomp

end

end Papers.arxiv_2507_08830
