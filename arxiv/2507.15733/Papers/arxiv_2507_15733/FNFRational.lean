module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_15733.FNFAutomatic
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bitmask Primitives, Rational vs. FNF-Automatic Relations (`L-fnf-vs-rational`),
and Non-Closure under Concatenation

This module provides bitmask and permutation-reachability primitives for finite-alphabet
`FinNFA` constructions, together with **Lemma `L-fnf-vs-rational`** (`main.tex` lines
1015–1041) and the concatenation non-closure remark (`main.tex` lines 1043–1046) from
Dietrich Kuske, *The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`).
-/

public section

namespace Papers.arxiv_2507_15733

universe u

/-! ### Bitmask Helpers for Finite-Alphabet `FinNFA` Constructions -/

namespace FinNFA

/-- Full `S`-bit mask `2 ^ S - 1`. -/
def fullMask (S : ℕ) : ℕ :=
  maskOfPred S (fun _ => true)

/-- Bitmask union on `S` bits. -/
def unionMask (S m₁ m₂ : ℕ) : ℕ :=
  maskOfPred S (fun i => bitAt m₁ i || bitAt m₂ i)

/-- Bitmask set difference `m₁ \ m₂` on `S` bits. -/
def sdiffMask (S m₁ m₂ : ℕ) : ℕ :=
  maskOfPred S (fun i => bitAt m₁ i && !bitAt m₂ i)

/-- Set bit `a` in `S`-bit mask `m`. -/
def setBit (S m a : ℕ) : ℕ :=
  maskOfPred S (fun i => bitAt m i || decide (i = a))

/-- Test subset `mB ⊆ mA` on `S` bits. -/
def isSubsetMask (S mB mA : ℕ) : Bool :=
  (List.range S).all (fun i => !bitAt mB i || bitAt mA i)

/-- Test whether every bit in `mY` is `dep`-related to some bit in `mX` (i.e. `mY ⊆ D(mX)`). -/
def depSubsetMask (S : ℕ) (dep : ℕ → ℕ → Bool) (mX mY : ℕ) : Bool :=
  (List.range S).all (fun b => !bitAt mY b || (List.range S).any (fun a => bitAt mX a && dep a b))

/-- Test whether `mX` and `mY` are pairwise independent under `dep` (i.e. `mX ∥ mY`). -/
def indepMasks (S : ℕ) (dep : ℕ → ℕ → Bool) (mX mY : ℕ) : Bool :=
  (List.range S).all (fun a =>
    !bitAt mX a || (List.range S).all (fun b => !bitAt mY b || !dep a b))

theorem fullMask_lt (S : ℕ) : fullMask S < 2 ^ S := maskOfPred_lt _ _

theorem unionMask_lt (S m₁ m₂ : ℕ) : unionMask S m₁ m₂ < 2 ^ S := maskOfPred_lt _ _

theorem sdiffMask_lt (S m₁ m₂ : ℕ) : sdiffMask S m₁ m₂ < 2 ^ S := maskOfPred_lt _ _

theorem setBit_lt (S m a : ℕ) : setBit S m a < 2 ^ S := maskOfPred_lt _ _

theorem bitAt_fullMask (S i : ℕ) : bitAt (fullMask S) i = decide (i < S) := by
  simp [fullMask, bitAt_maskOfPred]

theorem bitAt_unionMask (S m₁ m₂ i : ℕ) :
    bitAt (unionMask S m₁ m₂) i = (decide (i < S) && (bitAt m₁ i || bitAt m₂ i)) :=
  bitAt_maskOfPred S _ i

theorem bitAt_sdiffMask (S m₁ m₂ i : ℕ) :
    bitAt (sdiffMask S m₁ m₂) i = (decide (i < S) && (bitAt m₁ i && !bitAt m₂ i)) :=
  bitAt_maskOfPred S _ i

theorem bitAt_setBit (S m a i : ℕ) :
    bitAt (setBit S m a) i = (decide (i < S) && (bitAt m i || decide (i = a))) :=
  bitAt_maskOfPred S _ i

theorem isSubsetMask_eq_true (S mB mA : ℕ) :
    isSubsetMask S mB mA = true ↔ ∀ i < S, bitAt mB i = true → bitAt mA i = true := by
  simp only [isSubsetMask, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h i hi hbi
    rcases h i hi with hfalse | htrue
    · exact absurd (hbi.symm.trans hfalse) (by decide)
    · exact htrue
  · intro h i hi
    cases hbi : bitAt mB i
    · exact Or.inl rfl
    · exact Or.inr (h i hi hbi)

theorem depSubsetMask_eq_true (S : ℕ) (dep : ℕ → ℕ → Bool) (mX mY : ℕ) :
    depSubsetMask S dep mX mY = true ↔
      ∀ b < S, bitAt mY b = true → ∃ a < S, bitAt mX a = true ∧ dep a b = true := by
  simp only [depSubsetMask, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h b hb hby
    rcases h b hb with hfalse | hex
    · exact absurd (hby.symm.trans hfalse) (by decide)
    · exact hex
  · intro h b hb
    cases hby : bitAt mY b
    · exact Or.inl rfl
    · exact Or.inr (h b hb hby)

theorem indepMasks_eq_true (S : ℕ) (dep : ℕ → ℕ → Bool) (mX mY : ℕ) :
    indepMasks S dep mX mY = true ↔
      ∀ a < S, bitAt mX a = true → ∀ b < S, bitAt mY b = true → dep a b = false := by
  simp only [indepMasks, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h a ha hax b hb hby
    rcases h a ha with hfalse | hinner
    · exact absurd (hax.symm.trans hfalse) (by decide)
    · rcases hinner b hb with hfalse' | hdep
      · exact absurd (hby.symm.trans hfalse') (by decide)
      · exact hdep
  · intro h a ha
    cases hax : bitAt mX a
    · exact Or.inl rfl
    · right
      intro b hb
      cases hby : bitAt mY b
      · exact Or.inl rfl
      · exact Or.inr (h a ha hax b hb hby)

/-- Encode a `Finset α` as an `S`-bit mask via `eα : α ≃ Fin S`. -/
def maskOfFinset {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) (T : Finset α) : ℕ :=
  maskOfPred S (fun i => if h : i < S then decide (eα.symm ⟨i, h⟩ ∈ T) else false)

theorem maskOfFinset_lt {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) (T : Finset α) :
    maskOfFinset eα T < 2 ^ S :=
  maskOfPred_lt _ _

theorem bitAt_maskOfFinset {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S)
    (T : Finset α) (i : ℕ) :
    bitAt (maskOfFinset eα T) i = true ↔ ∃ h : i < S, eα.symm ⟨i, h⟩ ∈ T := by
  rw [maskOfFinset, bitAt_maskOfPred]
  by_cases hi : i < S
  · simp [hi]
  · simp [hi]

theorem bitAt_maskOfFinset_apply {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S)
    (T : Finset α) (a : α) :
    bitAt (maskOfFinset eα T) (eα a).val = true ↔ a ∈ T := by
  rw [bitAt_maskOfFinset]
  constructor
  · rintro ⟨_, ha⟩; simpa using ha
  · intro ha; exact ⟨(eα a).isLt, by simpa using ha⟩

theorem maskOfFinset_empty {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) :
    maskOfFinset eα ∅ = 0 := by
  apply eq_of_bitAt_eq (maskOfFinset_lt eα ∅) (Nat.pos_of_ne_zero (by positivity))
  intro i hi
  cases hb : bitAt (maskOfFinset eα ∅) i
  · rw [bitAt_zero]
  · exfalso
    obtain ⟨_, hmem⟩ := (bitAt_maskOfFinset eα ∅ i).mp hb
    exact Finset.notMem_empty _ hmem

theorem maskOfFinset_univ {α : Type u} [Fintype α] [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) :
    maskOfFinset eα Finset.univ = fullMask S := by
  apply eq_of_bitAt_eq (maskOfFinset_lt eα _) (fullMask_lt S)
  intro i hi
  rw [bitAt_fullMask, decide_eq_true hi]
  exact (bitAt_maskOfFinset eα Finset.univ i).mpr ⟨hi, Finset.mem_univ _⟩

theorem maskOfFinset_sdiff {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S)
    (A B : Finset α) :
    maskOfFinset eα (A \ B) = sdiffMask S (maskOfFinset eα A) (maskOfFinset eα B) := by
  apply eq_of_bitAt_eq (maskOfFinset_lt eα _) (sdiffMask_lt S _ _)
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [bitAt_maskOfFinset, bitAt_sdiffMask]
  simp only [decide_true, hi, Bool.true_and, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, Finset.mem_sdiff]
  constructor
  · rintro ⟨_, ha, hb⟩
    refine ⟨(bitAt_maskOfFinset eα A i).mpr ⟨hi, ha⟩, ?_⟩
    cases h : bitAt (maskOfFinset eα B) i
    · rfl
    · exact absurd ((bitAt_maskOfFinset eα B i).mp h).2 hb
  · rintro ⟨ha, hb⟩
    refine ⟨trivial, ((bitAt_maskOfFinset eα A i).mp ha).2, fun hmem => ?_⟩
    have htrue := (bitAt_maskOfFinset eα B i).mpr ⟨hi, hmem⟩
    rw [hb] at htrue
    exact Bool.noConfusion htrue

theorem maskOfFinset_union {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S)
    (A B : Finset α) :
    maskOfFinset eα (A ∪ B) = unionMask S (maskOfFinset eα A) (maskOfFinset eα B) := by
  apply eq_of_bitAt_eq (maskOfFinset_lt eα _) (unionMask_lt S _ _)
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [bitAt_maskOfFinset, bitAt_unionMask]
  simp only [decide_true, hi, Bool.true_and, Bool.or_eq_true, Finset.mem_union]
  constructor
  · rintro ⟨_, ha | hb⟩
    · exact Or.inl ((bitAt_maskOfFinset eα A i).mpr ⟨hi, ha⟩)
    · exact Or.inr ((bitAt_maskOfFinset eα B i).mpr ⟨hi, hb⟩)
  · rintro (ha | hb)
    · exact ⟨trivial, Or.inl ((bitAt_maskOfFinset eα A i).mp ha).2⟩
    · exact ⟨trivial, Or.inr ((bitAt_maskOfFinset eα B i).mp hb).2⟩

theorem maskOfFinset_inj {α : Type u} [DecidableEq α] {S : ℕ} (eα : α ≃ Fin S) :
    Function.Injective (maskOfFinset eα) := by
  intro A B h
  ext a
  rw [← bitAt_maskOfFinset_apply eα A a, ← bitAt_maskOfFinset_apply eα B a, h]

/-- Encode a 4-tuple `(x₁, p₁, p₂, x₂)` with `x₁, x₂ < numM`, `p₁ < Q₁`, `p₂ < Q₂`. -/
def enc4 (numM Q₁ Q₂ x₁ p₁ p₂ x₂ : ℕ) : ℕ :=
  ((x₁ * Q₁ + p₁) * Q₂ + p₂) * numM + x₂

private theorem pair_lt {m n a b : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by
  calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := by rw [Nat.succ_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n ha

private theorem pair_inj {n a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ < n) (hb₂ : b₂ < n)
    (heq : a₁ * n + b₁ = a₂ * n + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hn : 0 < n := by omega
  have hdiv := congrArg (· / n) heq
  have hmod := congrArg (· % n) heq
  rw [Nat.mul_comm a₁ n, Nat.mul_comm a₂ n] at hdiv hmod
  rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
  exact ⟨hdiv, hmod⟩

theorem enc4_lt {numM Q₁ Q₂ x₁ p₁ p₂ x₂ : ℕ}
    (hx₁ : x₁ < numM) (hp₁ : p₁ < Q₁) (hp₂ : p₂ < Q₂) (hx₂ : x₂ < numM) :
    enc4 numM Q₁ Q₂ x₁ p₁ p₂ x₂ < numM * Q₁ * Q₂ * numM :=
  pair_lt (pair_lt (pair_lt hx₁ hp₁) hp₂) hx₂

theorem enc4_inj {numM Q₁ Q₂ x₁ x₁' p₁ p₁' p₂ p₂' x₂ x₂' : ℕ}
    (hp₁ : p₁ < Q₁) (hp₁' : p₁' < Q₁) (hp₂ : p₂ < Q₂) (hp₂' : p₂' < Q₂)
    (hx₂ : x₂ < numM) (hx₂' : x₂' < numM)
    (heq : enc4 numM Q₁ Q₂ x₁ p₁ p₂ x₂ = enc4 numM Q₁ Q₂ x₁' p₁' p₂' x₂') :
    x₁ = x₁' ∧ p₁ = p₁' ∧ p₂ = p₂' ∧ x₂ = x₂' := by
  obtain ⟨h3, hx2⟩ := pair_inj hx₂ hx₂' heq
  obtain ⟨h2, hp2⟩ := pair_inj hp₂ hp₂' h3
  obtain ⟨hx1, hp1⟩ := pair_inj hp₁ hp₁' h2
  exact ⟨hx1, hp1, hp2, hx2⟩

/-! ### Permutation Reachability in a `FinNFA` (`∃ w ∈ [B], p₂ --w-->₂ q₂`) -/

/-- List of encoded `(mask, state)` pairs reachable from `(0, p₂)` in `A₂` by reading distinct
letters from `maskB`. -/
def reachPermList (S : ℕ) (A₂ : FinNFA) (maskB p₂ : ℕ) : List ℕ :=
  let numM := 2 ^ S
  let Q₂ := A₂.numStates
  let edges : List (ℕ × ℕ) :=
    (List.range numM).flatMap fun m =>
      A₂.validTrans.flatMap fun t =>
        if t.2.1 < S ∧ bitAt maskB t.2.1 = true ∧ bitAt m t.2.1 = false then
          [(m * Q₂ + t.1, setBit S m t.2.1 * Q₂ + t.2.2)]
        else []
  bfsReach (numM * Q₂) edges (if p₂ < Q₂ then [p₂] else [])

/-- List of states `q₂ < A₂.numStates` reachable from `p₂` by some permutation of `maskB`. -/
def reachPermStates (S : ℕ) (A₂ : FinNFA) (maskB p₂ : ℕ) : List ℕ :=
  let Q₂ := A₂.numStates
  let reach := reachPermList S A₂ maskB p₂
  (List.range Q₂).filter (fun q₂ => reach.any (fun v => decide (v = maskB * Q₂ + q₂)))

/-! ### Primitive Recursiveness of Bitmask and Permutation-Reachability Helpers -/

theorem primrec_fullMask : Primrec fullMask :=
  primrec_maskOfPred Primrec.id (Primrec₂.const true)

theorem primrec_unionMask {α : Type*} [Primcodable α] {S m₁ m₂ : α → ℕ}
    (hS : Primrec S) (h1 : Primrec m₁) (h2 : Primrec m₂) :
    Primrec fun a => unionMask (S a) (m₁ a) (m₂ a) :=
  primrec_maskOfPred hS
    (Primrec.or.comp (primrec₂_bitAt.comp (h1.comp Primrec.fst) Primrec.snd)
      (primrec₂_bitAt.comp (h2.comp Primrec.fst) Primrec.snd)).to₂

theorem primrec_sdiffMask {α : Type*} [Primcodable α] {S m₁ m₂ : α → ℕ}
    (hS : Primrec S) (h1 : Primrec m₁) (h2 : Primrec m₂) :
    Primrec fun a => sdiffMask (S a) (m₁ a) (m₂ a) :=
  primrec_maskOfPred hS
    (Primrec.and.comp (primrec₂_bitAt.comp (h1.comp Primrec.fst) Primrec.snd)
      (Primrec.not.comp (primrec₂_bitAt.comp (h2.comp Primrec.fst) Primrec.snd))).to₂

theorem primrec_setBit {α : Type*} [Primcodable α] {S m a : α → ℕ}
    (hS : Primrec S) (hm : Primrec m) (ha : Primrec a) :
    Primrec fun x => setBit (S x) (m x) (a x) :=
  primrec_maskOfPred hS
    (Primrec.or.comp (primrec₂_bitAt.comp (hm.comp Primrec.fst) Primrec.snd)
      (Primrec.eq.decide.comp Primrec.snd (ha.comp Primrec.fst))).to₂

theorem primrec_isSubsetMask {α : Type*} [Primcodable α] {S mB mA : α → ℕ}
    (hS : Primrec S) (hB : Primrec mB) (hA : Primrec mA) :
    Primrec fun a => isSubsetMask (S a) (mB a) (mA a) :=
  Primrec.list_all (Primrec.list_range.comp hS)
    (Primrec.or.comp
      (Primrec.not.comp (primrec₂_bitAt.comp (hB.comp Primrec.fst) Primrec.snd))
      (primrec₂_bitAt.comp (hA.comp Primrec.fst) Primrec.snd)).to₂

theorem primrec_depSubsetMask {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {mX mY : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hX : Primrec mX) (hY : Primrec mY) :
    Primrec fun a => depSubsetMask (S a) (dep a) (mX a) (mY a) :=
  Primrec.list_all (Primrec.list_range.comp hS)
    (Primrec.or.comp
      (Primrec.not.comp (primrec₂_bitAt.comp (hY.comp Primrec.fst) Primrec.snd))
      (Primrec.list_any (Primrec.list_range.comp (hS.comp Primrec.fst))
        (Primrec.and.comp
          (primrec₂_bitAt.comp (hX.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (hdep.comp ((Primrec.fst.comp Primrec.fst).pair
            (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))).to₂)).to₂

theorem primrec_indepMasks {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {mX mY : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hX : Primrec mX) (hY : Primrec mY) :
    Primrec fun a => indepMasks (S a) (dep a) (mX a) (mY a) :=
  Primrec.list_all (Primrec.list_range.comp hS)
    (Primrec.or.comp
      (Primrec.not.comp (primrec₂_bitAt.comp (hX.comp Primrec.fst) Primrec.snd))
      (Primrec.list_all (Primrec.list_range.comp (hS.comp Primrec.fst))
        (Primrec.or.comp
          (Primrec.not.comp
            (primrec₂_bitAt.comp (hY.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.not.comp
            (hdep.comp ((Primrec.fst.comp Primrec.fst).pair
              ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))).to₂)).to₂

theorem primrec_enc4 {α : Type*} [Primcodable α] {numM Q₁ Q₂ x₁ p₁ p₂ x₂ : α → ℕ}
    (hn : Primrec numM) (h1 : Primrec Q₁) (h2 : Primrec Q₂)
    (hx1 : Primrec x₁) (hp1 : Primrec p₁) (hp2 : Primrec p₂) (hx2 : Primrec x₂) :
    Primrec fun a => enc4 (numM a) (Q₁ a) (Q₂ a) (x₁ a) (p₁ a) (p₂ a) (x₂ a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hx1 h1) hp1) h2) hp2)
      hn)
    hx2

theorem primrec_reachPermList {α : Type*} [Primcodable α]
    {S : α → ℕ} {A₂ : α → FinNFA} {maskB p₂ : α → ℕ}
    (hS : Primrec S) (hA₂ : Primrec A₂) (hm : Primrec maskB) (hp₂ : Primrec p₂) :
    Primrec fun a => reachPermList (S a) (A₂ a) (maskB a) (p₂ a) := by
  have hnumM : Primrec fun a => 2 ^ S a := primrec₂_nat_pow.comp (Primrec.const 2) hS
  have hQ₂ : Primrec fun a => (A₂ a).numStates := primrec_numStates.comp hA₂
  have hedges : Primrec fun a =>
      (List.range (2 ^ S a)).flatMap fun m =>
        (A₂ a).validTrans.flatMap fun t =>
          if t.2.1 < S a ∧ bitAt (maskB a) t.2.1 = true ∧ bitAt m t.2.1 = false then
            [(m * (A₂ a).numStates + t.1, setBit (S a) m t.2.1 * (A₂ a).numStates + t.2.2)]
          else [] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hnumM) ?_
    unfold Primrec₂
    refine Primrec.list_flatMap (primrec_validTrans.comp (hA₂.comp Primrec.fst)) ?_
    have hcond : PrimrecPred fun p : (α × ℕ) × ℕ × ℕ × ℕ =>
        p.2.2.1 < S p.1.1 ∧ bitAt (maskB p.1.1) p.2.2.1 = true ∧
          bitAt p.1.2 p.2.2.1 = false :=
      PrimrecPred.and
        (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (hS.comp (Primrec.fst.comp Primrec.fst)))
        (PrimrecPred.and
          (Primrec.eq.comp
            (primrec₂_bitAt.comp (hm.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.const true))
          (Primrec.eq.comp
            (primrec₂_bitAt.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.const false)))
    have hpair : Primrec fun p : (α × ℕ) × ℕ × ℕ × ℕ =>
        (p.1.2 * (A₂ p.1.1).numStates + p.2.1,
          setBit (S p.1.1) p.1.2 p.2.2.1 * (A₂ p.1.1).numStates + p.2.2.2) :=
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (hQ₂.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (primrec_setBit (hS.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hQ₂.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact (Primrec.ite hcond (Primrec.list_cons.comp hpair (Primrec.const []))
      (Primrec.const [])).to₂
  exact primrec_bfsReach (Primrec.nat_mul.comp hnumM hQ₂) hedges
    (Primrec.ite (Primrec.nat_lt.comp hp₂ hQ₂)
      (Primrec.list_cons.comp hp₂ (Primrec.const [])) (Primrec.const []))

theorem primrec_reachPermStates {α : Type*} [Primcodable α]
    {S : α → ℕ} {A₂ : α → FinNFA} {maskB p₂ : α → ℕ}
    (hS : Primrec S) (hA₂ : Primrec A₂) (hm : Primrec maskB) (hp₂ : Primrec p₂) :
    Primrec fun a => reachPermStates (S a) (A₂ a) (maskB a) (p₂ a) :=
  primrec_list_filter (Primrec.list_range.comp (primrec_numStates.comp hA₂))
    (Primrec.list_any (primrec_reachPermList hS hA₂ hm hp₂ |>.comp Primrec.fst)
      (Primrec.eq.decide.comp Primrec.snd
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (hm.comp (Primrec.fst.comp Primrec.fst))
            (primrec_numStates.comp (hA₂.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.snd.comp Primrec.fst))).to₂).to₂

theorem mem_reachPermStates_iff (S : ℕ) (A₂ : FinNFA) {maskB p₂ q₂ : ℕ}
    (hmaskB : maskB < 2 ^ S) :
    q₂ ∈ reachPermStates S A₂ maskB p₂ ↔
      ∃ w : List ℕ, w.Nodup ∧ (∀ a, a ∈ w ↔ a < S ∧ bitAt maskB a = true) ∧
        A₂.Reach p₂ w q₂ := by
  let numM := 2 ^ S
  let Q₂ := A₂.numStates
  let edges : List (ℕ × ℕ) :=
    (List.range numM).flatMap fun m =>
      A₂.validTrans.flatMap fun t =>
        if t.2.1 < S ∧ bitAt maskB t.2.1 = true ∧ bitAt m t.2.1 = false then
          [(m * Q₂ + t.1, setBit S m t.2.1 * Q₂ + t.2.2)]
        else []
  have hvalidTrans : ∀ t : ℕ × ℕ × ℕ,
      t ∈ A₂.validTrans ↔ t ∈ A₂.trans ∧ t.1 < Q₂ ∧ t.2.2 < Q₂ := fun _ => mem_validTrans
  have hbound : ∀ u v, (u, v) ∈ edges → u < numM * Q₂ ∧ v < numM * Q₂ := by
    intro u v huv
    simp only [edges, List.mem_flatMap, List.mem_range] at huv
    obtain ⟨m, hm, t, ht, hmem⟩ := huv
    obtain ⟨_, ht1, ht2⟩ := (hvalidTrans t).mp ht
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨pair_lt hm ht1, pair_lt (setBit_lt S m t.2.1) ht2⟩
    · simp at hmem
  have hedge_iff : ∀ m₁ r₁ m₂ r₂, m₁ < numM → r₁ < Q₂ → m₂ < numM → r₂ < Q₂ →
      ((m₁ * Q₂ + r₁, m₂ * Q₂ + r₂) ∈ edges ↔
        ∃ a < S, bitAt maskB a = true ∧ bitAt m₁ a = false ∧
          m₂ = setBit S m₁ a ∧ A₂.Step r₁ a r₂) := by
    intro m₁ r₁ m₂ r₂ hm₁ hr₁ hm₂ hr₂
    simp only [edges, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨m, hm, ⟨u, a, v⟩, ht, hmem⟩
      obtain ⟨htr, hu, hv⟩ := (hvalidTrans (u, a, v)).mp ht
      split_ifs at hmem with hcond
      · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨h1, h2⟩ := pair_inj hu hr₁ hmem.1.symm
        obtain ⟨h3, h4⟩ := pair_inj hv hr₂ hmem.2.symm
        subst h1; subst h2; subst h3; subst h4
        exact ⟨a, hcond.1, hcond.2.1, hcond.2.2, rfl, step_iff.mpr ⟨hr₁, hr₂, htr⟩⟩
      · simp at hmem
    · rintro ⟨a, ha, hB, hm1a, rfl, hstep⟩
      obtain ⟨_, _, htr⟩ := step_iff.mp hstep
      refine ⟨m₁, hm₁, (r₁, a, r₂), (hvalidTrans _).mpr ⟨htr, hr₁, hr₂⟩, ?_⟩
      simp [ha, hB, hm1a]
  have hpath_sound : ∀ v, Relation.ReflTransGen (fun x y => (x, y) ∈ edges) p₂ v →
      p₂ < Q₂ →
      ∃ m r w, m < numM ∧ r < Q₂ ∧ v = m * Q₂ + r ∧ w.Nodup ∧
        (∀ a, a ∈ w ↔ a < S ∧ bitAt m a = true) ∧
        (∀ a ∈ w, bitAt maskB a = true) ∧
        A₂.Reach p₂ w r := by
    intro v hpath hp₂
    induction hpath with
    | refl =>
      refine ⟨0, p₂, [], Nat.pos_of_ne_zero (by positivity), hp₂, by simp, List.nodup_nil,
        fun a => by simp, fun _ h => absurd h List.not_mem_nil, reach_nil.mpr ⟨hp₂, rfl⟩⟩
    | @tail x y hpx hxy ih =>
      obtain ⟨m, r, w, hm, hr, rfl, hnodup, hbits, hsub, hreach⟩ := ih
      have hy_lt : y < numM * Q₂ := (hbound _ _ hxy).2
      have hQ₂ : 0 < Q₂ := by omega
      have hmy : y / Q₂ < numM := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy_lt)
      have hry : y % Q₂ < Q₂ := Nat.mod_lt y hQ₂
      have hy_eq : y = (y / Q₂) * Q₂ + (y % Q₂) := by
        have := Nat.div_add_mod y Q₂; rw [Nat.mul_comm] at this; exact this.symm
      rw [hy_eq] at hxy
      obtain ⟨a, ha, hB, hma, hmy_eq, hstep⟩ := (hedge_iff m r (y / Q₂) (y % Q₂) hm hr hmy hry).mp
        hxy
      have ha_notmem : a ∉ w := by
        intro ham
        have := ((hbits a).mp ham).2
        rw [hma] at this; exact Bool.noConfusion this
      refine ⟨setBit S m a, y % Q₂, w ++ [a], setBit_lt S m a, hry, hmy_eq ▸ hy_eq, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton a, fun z hz y hy hzy => ?_⟩
        rw [List.mem_singleton.mp hy] at hzy
        exact ha_notmem (hzy ▸ hz)
      · intro c
        rw [List.mem_append, List.mem_singleton, hbits c, bitAt_setBit]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨hcS, hmc⟩ | rfl)
          · exact ⟨hcS, hcS, Or.inl hmc⟩
          · exact ⟨ha, ha, Or.inr rfl⟩
        · rintro ⟨hcS, _, hmc | hca⟩
          · exact Or.inl ⟨hcS, hmc⟩
          · exact Or.inr hca
      · intro c hc
        rcases List.mem_append.mp hc with hcw | hca
        · exact hsub c hcw
        · rw [List.mem_singleton.mp hca]; exact hB
      · exact reach_append.mpr ⟨r, hreach, reach_cons.mpr ⟨y % Q₂, hstep, reach_nil.mpr ⟨hry, rfl⟩⟩⟩
  have hpath_comp : ∀ (w : List ℕ) (m₁ r₁ : ℕ),
      m₁ < numM → r₁ < Q₂ → w.Nodup →
      (∀ a ∈ w, a < S ∧ bitAt maskB a = true ∧ bitAt m₁ a = false) →
      A₂.Reach r₁ w q₂ →
      ∃ m₂ < numM, (∀ i < S, bitAt m₂ i = (bitAt m₁ i || decide (i ∈ w))) ∧
        Relation.ReflTransGen (fun x y => (x, y) ∈ edges) (m₁ * Q₂ + r₁) (m₂ * Q₂ + q₂) := by
    intro w
    induction w with
    | nil =>
      intro m₁ r₁ hm₁ hr₁ _ _ hreach
      simp only [reach_nil] at hreach
      rcases hreach with ⟨_, rfl⟩
      exact ⟨m₁, hm₁, fun _ _ => by simp, Relation.ReflTransGen.refl⟩
    | cons a ws ih =>
      intro m₁ r₁ hm₁ hr₁ hnodup hall hreach
      obtain ⟨ha_notmem, hws_nodup⟩ := List.nodup_cons.mp hnodup
      obtain ⟨haS, haB, ham1⟩ := hall a List.mem_cons_self
      obtain ⟨r₂, hstep, hreach'⟩ := reach_cons.mp hreach
      have hr₂ : r₂ < Q₂ := (step_iff.mp hstep).2.1
      have h1 : (m₁ * Q₂ + r₁, setBit S m₁ a * Q₂ + r₂) ∈ edges :=
        (hedge_iff m₁ r₁ (setBit S m₁ a) r₂ hm₁ hr₁ (setBit_lt S m₁ a) hr₂).mpr
          ⟨a, haS, haB, ham1, rfl, hstep⟩
      have hall' : ∀ b ∈ ws, b < S ∧ bitAt maskB b = true ∧ bitAt (setBit S m₁ a) b = false := by
        intro b hb
        obtain ⟨hbS, hbB, hbm1⟩ := hall b (List.mem_cons_of_mem a hb)
        have hba : b ≠ a := fun h => ha_notmem (h ▸ hb)
        refine ⟨hbS, hbB, ?_⟩
        rw [bitAt_setBit]
        simp [hbS, hbm1, hba]
      obtain ⟨m₂, hm₂, hbits₂, hpath₂⟩ := ih (setBit S m₁ a) r₂ (setBit_lt S m₁ a) hr₂ hws_nodup
        hall' hreach'
      refine ⟨m₂, hm₂, fun i hi => ?_, Relation.ReflTransGen.head h1 hpath₂⟩
      rw [hbits₂ i hi, bitAt_setBit]
      simp only [hi, decide_true, Bool.true_and, List.mem_cons]
      cases bitAt m₁ i <;> by_cases hia : i = a <;> by_cases hiw : i ∈ ws <;> simp [hia, hiw]
  simp only [reachPermStates, List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hq₂, v, hv, rfl⟩
    change maskB * Q₂ + q₂ ∈ bfsReach (numM * Q₂) edges (if p₂ < Q₂ then [p₂] else []) at hv
    rw [mem_bfsReach_iff hbound] at hv
    obtain ⟨s, hs, hpath⟩ := hv
    by_cases hp₂ : p₂ < Q₂
    · simp only [hp₂, ↓reduceIte, List.mem_singleton] at hs
      subst hs
      obtain ⟨m, r, w, hm, hr, heq, hnodup, hbits, _, hreach⟩ := hpath_sound _ hpath hp₂
      obtain ⟨hm_eq, hr_eq⟩ := pair_inj hq₂ hr heq
      subst hm_eq; subst hr_eq
      exact ⟨w, hnodup, hbits, hreach⟩
    · simp [hp₂] at hs
  · rintro ⟨w, hnodup, hbits, hreach⟩
    have hp₂ : p₂ < Q₂ := hreach.lt_left
    have hq₂ : q₂ < Q₂ := hreach.lt_right
    have hall : ∀ a ∈ w, a < S ∧ bitAt maskB a = true ∧ bitAt 0 a = false := by
      intro a ha
      obtain ⟨haS, haB⟩ := (hbits a).mp ha
      exact ⟨haS, haB, bitAt_zero a⟩
    obtain ⟨m₂, hm₂, hbits₂, hpath⟩ :=
      hpath_comp w 0 p₂ (Nat.pos_of_ne_zero (by positivity)) hp₂ hnodup hall hreach
    have hm₂_eq : m₂ = maskB := by
      apply eq_of_bitAt_eq hm₂ hmaskB
      intro i hi
      rw [hbits₂ i hi, bitAt_zero, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp [hbits i, hi]
    rw [hm₂_eq] at hpath
    refine ⟨hq₂, maskB * Q₂ + q₂, ?_, rfl⟩
    change maskB * Q₂ + q₂ ∈ bfsReach (numM * Q₂) edges (if p₂ < Q₂ then [p₂] else [])
    rw [mem_bfsReach_iff hbound]
    exact ⟨p₂, by simp [hp₂], by simpa using hpath⟩

end FinNFA

/-! ### Lemma `L-fnf-vs-rational` and Non-Closure Remark (`main.tex` L1009–1046) -/

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-- Inductive definition of rational `k`-ary trace relations (`main.tex` lines 1009–1012):
generated from finite relations by union, componentwise concatenation, and componentwise Kleene
star. -/
inductive IsRationalRel (k : ℕ) : Set (Fin k → D.TraceMonoid) → Prop
  | finite {R : Set (Fin k → D.TraceMonoid)} (h : R.Finite) : IsRationalRel k R
  | union {R₁ R₂} (h₁ : IsRationalRel k R₁) (h₂ : IsRationalRel k R₂) :
      IsRationalRel k (R₁ ∪ R₂)
  | mul {R₁ R₂} (h₁ : IsRationalRel k R₁) (h₂ : IsRationalRel k R₂) :
      IsRationalRel k {v | ∃ u ∈ R₁, ∃ w ∈ R₂, ∀ i, v i = u i * w i}
  | star {R} (h : IsRationalRel k R) :
      IsRationalRel k {v | ∃ us : List (Fin k → D.TraceMonoid),
        (∀ u ∈ us, u ∈ R) ∧ ∀ i, v i = (us.map (fun u => u i)).prod}

/-- Evaluating a word over `𝔉^k` into `𝕄^k`. -/
def evalTuple {k : ℕ} (W : List (Fin k → IndepSet D)) : Fin k → D.TraceMonoid :=
  fun i => D.evalFNF (W.map (fun v => v i))

private theorem evalTuple_nil {k : ℕ} :
    D.evalTuple ([] : List (Fin k → IndepSet D)) = fun _ => 1 := by
  funext i; simp [evalTuple]

private theorem evalTuple_append {k : ℕ} (U V : List (Fin k → IndepSet D)) :
    D.evalTuple (U ++ V) = fun i => D.evalTuple U i * D.evalTuple V i := by
  funext i; simp [evalTuple, D.evalFNF_append]

/-- Image of a word language over `𝔉^k` under `evalTuple`. -/
private def evalImage {k : ℕ} (L : Language (Fin k → IndepSet D)) :
    Set (Fin k → D.TraceMonoid) :=
  {x | ∃ W ∈ L, D.evalTuple W = x}

private theorem isRationalRel_image_regex {k : ℕ}
    (r : RegularExpression (Fin k → IndepSet D)) :
    D.IsRationalRel k (D.evalImage r.matches') := by
  induction r with
  | zero =>
    have heq : D.evalImage
        (RegularExpression.zero : RegularExpression (Fin k → IndepSet D)).matches' = ∅ := by
      ext x
      simp only [evalImage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro W ⟨hW, _⟩
      change W ∈ (0 : RegularExpression _).matches' at hW
      rw [RegularExpression.matches'_zero] at hW
      exact hW
    rw [heq]; exact IsRationalRel.finite Set.finite_empty
  | epsilon =>
    have heq : D.evalImage
        (RegularExpression.epsilon : RegularExpression (Fin k → IndepSet D)).matches' =
        {fun _ => 1} := by
      ext x
      simp only [evalImage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨W, hW, rfl⟩
        change W ∈ (1 : RegularExpression _).matches' at hW
        rw [RegularExpression.matches'_epsilon, Language.mem_one] at hW
        subst hW; exact D.evalTuple_nil
      · rintro rfl
        refine ⟨[], ?_, D.evalTuple_nil⟩
        change [] ∈ (1 : RegularExpression _).matches'
        rw [RegularExpression.matches'_epsilon, Language.mem_one]
    rw [heq]; exact IsRationalRel.finite (Set.finite_singleton _)
  | char v =>
    have heq : D.evalImage (RegularExpression.char v).matches' = {D.evalTuple [v]} := by
      ext x
      simp only [evalImage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨W, hW, rfl⟩
        rw [RegularExpression.matches'_char] at hW
        have : W = [v] := hW
        subst this; rfl
      · rintro rfl
        exact ⟨[v], by rw [RegularExpression.matches'_char]; rfl, rfl⟩
    rw [heq]; exact IsRationalRel.finite (Set.finite_singleton _)
  | plus r₁ r₂ ih₁ ih₂ =>
    have heq : D.evalImage (r₁.plus r₂).matches' =
        D.evalImage r₁.matches' ∪ D.evalImage r₂.matches' := by
      ext x
      simp only [evalImage, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨W, hW, rfl⟩
        change W ∈ (r₁ + r₂).matches' at hW
        rw [RegularExpression.matches'_add, Language.mem_add] at hW
        rcases hW with h1 | h2
        · exact Or.inl ⟨W, h1, rfl⟩
        · exact Or.inr ⟨W, h2, rfl⟩
      · rintro (⟨W, h1, rfl⟩ | ⟨W, h2, rfl⟩)
        · refine ⟨W, ?_, rfl⟩
          change W ∈ (r₁ + r₂).matches'
          rw [RegularExpression.matches'_add, Language.mem_add]
          exact Or.inl h1
        · refine ⟨W, ?_, rfl⟩
          change W ∈ (r₁ + r₂).matches'
          rw [RegularExpression.matches'_add, Language.mem_add]
          exact Or.inr h2
    rw [heq]; exact IsRationalRel.union ih₁ ih₂
  | comp r₁ r₂ ih₁ ih₂ =>
    have heq : D.evalImage (r₁.comp r₂).matches' =
        {v | ∃ u ∈ D.evalImage r₁.matches',
          ∃ w ∈ D.evalImage r₂.matches', ∀ i, v i = u i * w i} := by
      ext x
      simp only [evalImage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨W, hW, rfl⟩
        change W ∈ (r₁ * r₂).matches' at hW
        rw [RegularExpression.matches'_mul, Language.mem_mul] at hW
        obtain ⟨U, hU, V, hV, rfl⟩ := hW
        refine ⟨D.evalTuple U, ⟨U, hU, rfl⟩, D.evalTuple V, ⟨V, hV, rfl⟩, fun i => ?_⟩
        rw [D.evalTuple_append]
      · rintro ⟨u, ⟨U, hU, rfl⟩, w, ⟨V, hV, rfl⟩, hmul⟩
        refine ⟨U ++ V, ?_, ?_⟩
        · change U ++ V ∈ (r₁ * r₂).matches'
          rw [RegularExpression.matches'_mul, Language.mem_mul]
          exact ⟨U, hU, V, hV, rfl⟩
        · funext i; rw [D.evalTuple_append, hmul i]
    rw [heq]; exact IsRationalRel.mul ih₁ ih₂
  | star r ih =>
    have hflat : ∀ (Ws : List (List (Fin k → IndepSet D))) (i : Fin k),
        D.evalTuple Ws.flatten i = (Ws.map (fun U => D.evalTuple U i)).prod := by
      intro Ws i
      induction Ws with
      | nil => simp [D.evalTuple_nil]
      | cons U Us ihU =>
        rw [List.flatten_cons, D.evalTuple_append, List.map_cons, List.prod_cons]
        dsimp only
        rw [ihU]
    have heq : D.evalImage (RegularExpression.star r).matches' =
        {v | ∃ us : List (Fin k → D.TraceMonoid),
          (∀ u ∈ us, u ∈ D.evalImage r.matches') ∧
          ∀ i, v i = (us.map (fun u => u i)).prod} := by
      ext x
      simp only [evalImage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨W, hW, rfl⟩
        rw [RegularExpression.matches'_star] at hW
        obtain ⟨Ws, rfl, hWs⟩ := Language.mem_kstar.mp hW
        refine ⟨Ws.map D.evalTuple, ?_, fun i => ?_⟩
        · intro u hu
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hu
          exact ⟨U, hWs U hU, rfl⟩
        · rw [hflat Ws i, List.map_map]; rfl
      · rintro ⟨us, hus, hprod⟩
        have hlist : ∃ Ws : List (List (Fin k → IndepSet D)),
            (∀ U ∈ Ws, U ∈ r.matches') ∧ Ws.map D.evalTuple = us := by
          clear hprod
          induction us with
          | nil => exact ⟨[], by simp, rfl⟩
          | cons u rest ihu =>
            obtain ⟨U, hU, hUe⟩ := hus u List.mem_cons_self
            obtain ⟨Ws, hWs, hWse⟩ :=
              ihu (fun z hz => hus z (List.mem_cons_of_mem u hz))
            refine ⟨U :: Ws, fun Z hZ => ?_, by simp [hUe, hWse]⟩
            rcases List.mem_cons.mp hZ with rfl | hZ'
            · exact hU
            · exact hWs Z hZ'
        obtain ⟨Ws, hWs, rfl⟩ := hlist
        refine ⟨Ws.flatten, ?_, ?_⟩
        · rw [RegularExpression.matches'_star]
          exact Language.mem_kstar.mpr ⟨Ws, rfl, hWs⟩
        · funext i
          rw [hprod i, hflat Ws i, List.map_map]; rfl
    rw [heq]; exact IsRationalRel.star ih

/-- Lemma `L-fnf-vs-rational` (Part 1, `main.tex` lines 1015–1034): every fnf-automatic `k`-ary
relation is rational. -/
theorem isRationalRel_of_isFNFAutomatic [Finite α] {k : ℕ} {R : Set (Fin k → D.TraceMonoid)}
    (hR : D.IsFNFAutomatic R) : D.IsRationalRel k R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hfin : Finite (Fin k → IndepSet D) := inferInstance
  obtain ⟨r, hr⟩ := Cslib.Language.IsRegular.iff_regex.mp (D.isFNFAutomatic_iff.mp hR)
  have himage : R = D.evalImage r.matches' := by
    ext x
    simp only [evalImage, Set.mem_ofPred_eq, ← hr]
    constructor
    · intro hx
      obtain ⟨W, hW, heval⟩ := D.exists_word_of_mem_rel hx
      exact ⟨W, hW, heval⟩
    · rintro ⟨W, hW, rfl⟩
      exact ((D.mem_relLang).mp hW).2
  rw [himage]
  exact D.isRationalRel_image_regex r

/-- Lemma `L-fnf-vs-rational` (Part 2, `main.tex` lines 1015–1041): for independent letters
`a ∥ b`, the rational trace language `[aab]*` is not fnf-automatic. -/
theorem exists_rational_not_fnfAutomatic {a b : α} (hab : D.indep a b) :
    ∃ L : Set D.TraceMonoid, D.IsRational L ∧ D.IsRationalRel 1 (D.unaryRel L) ∧
      ¬ D.IsFNFAutomatic (D.unaryRel L) := by
  classical
  let L : Set D.TraceMonoid := {x | ∃ n : ℕ, x = (D.toTrace [a, a, b]) ^ n}
  have hne_ab : a ≠ b := hab.ne
  let sAB : IndepSet D := ⟨{a, b}, by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact D.indep_symm hab
    · exact absurd rfl hxy⟩
  let sA : IndepSet D := IndepSet.singleton D a
  let sE : IndepSet D := IndepSet.empty D
  have hsAB_trace : sAB.toTrace = D.toTrace [a, b] := by
    symm
    apply IndepSet.toTrace_eq_of_nodup D (by simp [hne_ab])
    intro x; simp [sAB]
  have hcomm : Commute (D.toTrace [a]) (D.toTrace [b]) := D.toTrace_singleton_comm hab
  have hfnf_aab : ∀ n : ℕ,
      D.fnf ((D.toTrace [a, a, b]) ^ n) = List.replicate n sAB ++ List.replicate n sA := by
    intro n
    have hfnf : D.IsFNF (List.replicate n sAB ++ List.replicate n sA) := by
      rw [D.isFNF_iff, D.isEFNF_iff]
      refine ⟨fun i hi => ?_, fun X hX => ?_⟩
      · have hlen : (List.replicate n sAB ++ List.replicate n sA).length = n + n := by simp
        intro x hx
        by_cases hi1 : i + 1 < n
        · have h1 : (List.replicate n sAB ++ List.replicate n sA)[i]'(by omega) = sAB := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have h2 : (List.replicate n sAB ++ List.replicate n sA)[i + 1]'hi = sAB := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          rw [h1]; rw [h2] at hx
          exact D.subset_depSet _ hx
        · by_cases hi0 : i < n
          · have h1 : (List.replicate n sAB ++ List.replicate n sA)[i]'(by omega) = sAB := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            have h2 : (List.replicate n sAB ++ List.replicate n sA)[i + 1]'hi = sA := by
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            rw [h1]; rw [h2] at hx
            simp only [sA, IndepSet.toFinset_singleton, Finset.coe_singleton,
              Set.mem_singleton_iff] at hx
            subst hx
            exact (D.mem_depSet).mpr ⟨x, by simp [sAB], D.refl x⟩
          · have h1 : (List.replicate n sAB ++ List.replicate n sA)[i]'(by omega) = sA := by
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            have h2 : (List.replicate n sAB ++ List.replicate n sA)[i + 1]'hi = sA := by
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            rw [h1]; rw [h2] at hx
            exact D.subset_depSet _ hx
      · rcases List.mem_append.mp hX with h1 | h2
        · rw [List.eq_of_mem_replicate h1]; exact ⟨a, by simp [sAB]⟩
        · rw [List.eq_of_mem_replicate h2]; exact ⟨a, by simp [sA]⟩
    have heval : D.evalFNF (List.replicate n sAB ++ List.replicate n sA) =
        (D.toTrace [a, a, b]) ^ n := by
      have hrep : ∀ (X : IndepSet D) (k : ℕ), D.evalFNF (List.replicate k X) = X.toTrace ^ k := by
        intro X k
        induction k with
        | zero => simp
        | succ k ih => rw [List.replicate_succ, D.evalFNF_cons, ih, pow_succ']
      rw [D.evalFNF_append, hrep, hrep, hsAB_trace, IndepSet.toTrace_singleton]
      have hab_eq : D.toTrace [a, b] = D.toTrace [a] * D.toTrace [b] := rfl
      have haab_eq : D.toTrace [a, a, b] = D.toTrace [a] * D.toTrace [a] * D.toTrace [b] := by
        change D.toTrace ([a] ++ [a] ++ [b]) = _
        rw [D.toTrace_append, D.toTrace_append]
      rw [hab_eq, haab_eq, hcomm.mul_pow, (hcomm.mul_left hcomm).mul_pow,
        (Commute.refl (D.toTrace [a])).mul_pow]
      have hpow_comm : D.toTrace [b] ^ n * D.toTrace [a] ^ n =
          D.toTrace [a] ^ n * D.toTrace [b] ^ n := (hcomm.symm.pow_pow n n).eq
      calc D.toTrace [a] ^ n * D.toTrace [b] ^ n * D.toTrace [a] ^ n
          = D.toTrace [a] ^ n * (D.toTrace [b] ^ n * D.toTrace [a] ^ n) := by rw [mul_assoc]
        _ = D.toTrace [a] ^ n * (D.toTrace [a] ^ n * D.toTrace [b] ^ n) := by rw [hpow_comm]
        _ = D.toTrace [a] ^ n * D.toTrace [a] ^ n * D.toTrace [b] ^ n := by rw [mul_assoc]
    rw [← heval, D.fnf_evalFNF hfnf]
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [D.isRational_iff]
    refine ⟨KStar.kstar ({[a, a, b]} : Language α), ?_, ?_⟩
    · refine Cslib.Language.IsRegular.kstar ?_
      have h1 : ({[a]} : Language α) * ({[a]} : Language α) * ({[b]} : Language α) =
          ({[a, a, b]} : Language α) := by
        ext w; simp [Language.mem_mul, eq_comm]
      rw [← h1]
      exact Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a)
          (Cslib.Language.IsRegular.char a))
        (Cslib.Language.IsRegular.char b)
    · ext x
      rw [D.mem_traceImage]
      simp only [L, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨(List.replicate n [a, a, b]).flatten,
          Language.mem_kstar.mpr ⟨List.replicate n [a, a, b], rfl, fun y hy => by
            simpa using List.eq_of_mem_replicate hy⟩, ?_⟩
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.replicate_succ, List.flatten_cons, D.toTrace_append, ih, pow_succ']
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.mp hw
        refine ⟨ws.length, ?_⟩
        clear hw
        induction ws with
        | nil => simp
        | cons y ys ih =>
          have hy : y = [a, a, b] := hws y List.mem_cons_self
          rw [List.flatten_cons, hy, D.toTrace_append, List.length_cons, pow_succ',
            ih (fun z hz => hws z (List.mem_cons_of_mem y hz))]
  · have hstar : D.unaryRel L =
        {v | ∃ us : List (Fin 1 → D.TraceMonoid),
          (∀ u ∈ us, u ∈ ({fun _ => D.toTrace [a, a, b]} : Set (Fin 1 → D.TraceMonoid))) ∧
          ∀ i, v i = (us.map (fun u => u i)).prod} := by
      ext v
      rw [D.mem_unaryRel]
      simp only [L, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hv⟩
        refine ⟨List.replicate n (fun _ => D.toTrace [a, a, b]),
          fun u hu => List.eq_of_mem_replicate hu, fun i => ?_⟩
        fin_cases i
        simp [hv]
      · rintro ⟨us, hus, hprod⟩
        refine ⟨us.length, ?_⟩
        rw [hprod 0]
        clear hprod
        induction us with
        | nil => simp
        | cons u rest ih =>
          have hu : u 0 = D.toTrace [a, a, b] := congrFun (hus u List.mem_cons_self) 0
          rw [List.map_cons, List.prod_cons, hu, List.length_cons, pow_succ',
            ih (fun z hz => hus z (List.mem_cons_of_mem u hz))]
    rw [hstar]
    exact IsRationalRel.star (IsRationalRel.finite (Set.finite_singleton _))
  · intro hauto
    rw [D.isFNFAutomatic_unaryRel_iff] at hauto
    obtain ⟨σ, hfin, M, hM⟩ := hauto
    let f : Fin (Fintype.card σ + 1) → σ := fun k => M.eval (List.replicate k.val sAB)
    obtain ⟨i, j, hij, hfeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hmem_i : List.replicate i.val sAB ++ List.replicate i.val sA ∈ M.accepts := by
      rw [hM, mem_relLang₁]
      have hpair : D.IsEFNF (List.replicate i.val sAB ++ List.replicate i.val sA) ∧
          D.evalFNF (List.replicate i.val sAB ++ List.replicate i.val sA) =
            (D.toTrace [a, a, b]) ^ i.val :=
        (D.isEFNF_and_evalFNF_eq_iff).mpr ⟨0, by simp [hfnf_aab]⟩
      exact ⟨hpair.1, i.val, hpair.2⟩
    have hmem_j : List.replicate j.val sAB ++ List.replicate i.val sA ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hmem_i ⊢
      dsimp only [f, DFA.eval] at hfeq
      rw [← hfeq]; exact hmem_i
    rw [hM, mem_relLang₁] at hmem_j
    obtain ⟨hefnf_j, n, hn⟩ := hmem_j
    obtain ⟨m, hm⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨hefnf_j, hn⟩
    rw [hfnf_aab n] at hm
    have hsAB_ne_sA : sAB ≠ sA := fun h => by
      have hb : b ∈ sA.toFinset := h ▸ (by simp [sAB])
      rw [IndepSet.toFinset_singleton] at hb
      exact hne_ab (Finset.mem_singleton.mp hb).symm
    have hsAB_ne_sE : sAB ≠ sE := fun h => by
      have ha : a ∈ sE.toFinset := h ▸ (by simp [sAB])
      rw [IndepSet.toFinset_empty] at ha
      exact Finset.notMem_empty a ha
    have hsA_ne_sE : sA ≠ sE := fun h => by
      have ha : a ∈ sE.toFinset := h ▸ (by simp [sA])
      rw [IndepSet.toFinset_empty] at ha
      exact Finset.notMem_empty a ha
    have hcAB := congrArg (List.count sAB) hm
    have hcA := congrArg (List.count sA) hm
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq, hsAB_ne_sA, hsAB_ne_sA.symm, show IndepSet.empty D ≠ sAB from hsAB_ne_sE.symm,
      show IndepSet.empty D ≠ sA from hsA_ne_sE.symm, Nat.add_zero, Nat.zero_add] at hcAB hcA
    exact hij (Fin.ext (hcA.trans hcAB.symm))

/-- Non-closure remark (`main.tex` lines 1043–1046): if `a ≠ b`, `(a, b) ∈ D`, and
`{a, b} ∥ {c}`, then `[a]*` and `[bc]*` are both fnf-automatic, yet `[a]* · [bc]*` is not
fnf-automatic. -/
theorem exists_fnfAutomatic_concat_not_fnfAutomatic {a b c : α}
    (hne : a ≠ b) (hab : D.rel a b) (hac : D.indep a c) (hbc : D.indep b c) :
    let L₁ : Set D.TraceMonoid := {x | ∃ m : ℕ, x = (D.toTrace [a]) ^ m}
    let L₂ : Set D.TraceMonoid := {x | ∃ n : ℕ, x = (D.toTrace [b, c]) ^ n}
    D.IsFNFAutomatic (D.unaryRel L₁) ∧
    D.IsFNFAutomatic (D.unaryRel L₂) ∧
    ¬ D.IsFNFAutomatic (D.unaryRel {x | ∃ u ∈ L₁, ∃ v ∈ L₂, x = u * v}) := by
  classical
  intro L₁ L₂
  let sA : IndepSet D := IndepSet.singleton D a
  let sB : IndepSet D := IndepSet.singleton D b
  let sE : IndepSet D := IndepSet.empty D
  let sBC : IndepSet D := ⟨{b, c}, by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hbc
    · exact D.indep_symm hbc
    · exact absurd rfl hxy⟩
  let sAC : IndepSet D := ⟨{a, c}, by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hac
    · exact D.indep_symm hac
    · exact absurd rfl hxy⟩
  have hrep_trace : ∀ (X : IndepSet D) (k : ℕ), D.evalFNF (List.replicate k X) = X.toTrace ^ k := by
    intro X k; induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, D.evalFNF_cons, ih, pow_succ']
  have hrep_fnf : ∀ (X : IndepSet D), X.toFinset.Nonempty → ∀ k : ℕ,
      D.IsFNF (List.replicate k X) := by
    intro X hX k
    rw [D.isFNF_iff, D.isEFNF_iff]
    refine ⟨fun i hi => ?_, fun Y hY => List.eq_of_mem_replicate hY ▸ hX⟩
    rw [List.getElem_replicate, List.getElem_replicate]
    exact D.subset_depSet _
  have hstar_reg : ∀ (X : IndepSet D),
      Language.IsRegular
        ({W : List (IndepSet D) | ∃ n m, W = List.replicate n X ++ List.replicate m sE} :
          Language (IndepSet D)) := by
    intro X
    have heq : ({W : List (IndepSet D) | ∃ n m, W = List.replicate n X ++ List.replicate m sE} :
        Language (IndepSet D)) =
        KStar.kstar ({[X]} : Language (IndepSet D)) *
        KStar.kstar ({[sE]} : Language (IndepSet D)) := by
      ext W
      change (∃ n m, W = List.replicate n X ++ List.replicate m sE) ↔
        W ∈ KStar.kstar ({[X]} : Language (IndepSet D)) *
          KStar.kstar ({[sE]} : Language (IndepSet D))
      rw [Language.mem_mul]
      constructor
      · rintro ⟨n, m, rfl⟩
        refine ⟨List.replicate n X, Language.mem_kstar.mpr ⟨List.replicate n [X], by simp,
          fun y hy => by simpa using List.eq_of_mem_replicate hy⟩,
          List.replicate m sE, Language.mem_kstar.mpr ⟨List.replicate m [sE], by simp,
          fun y hy => by simpa using List.eq_of_mem_replicate hy⟩, rfl⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨us, rfl, hus⟩ := Language.mem_kstar.mp hu
        obtain ⟨vs, rfl, hvs⟩ := Language.mem_kstar.mp hv
        have hu_eq : us.flatten = List.replicate us.length X := by
          clear hvs hv hu
          induction us with
          | nil => rfl
          | cons y ys ih =>
            have hy : y = [X] := hus y List.mem_cons_self
            simp [hy, ih (fun z hz => hus z (List.mem_cons_of_mem y hz)), List.replicate_succ]
        have hv_eq : vs.flatten = List.replicate vs.length sE := by
          clear hus hu hv hu_eq
          induction vs with
          | nil => rfl
          | cons y ys ih =>
            have hy : y = [sE] := hvs y List.mem_cons_self
            simp [hy, ih (fun z hz => hvs z (List.mem_cons_of_mem y hz)), List.replicate_succ]
        exact ⟨us.length, vs.length, by rw [hu_eq, hv_eq]⟩
    rw [heq]
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char X))
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char sE))
  refine ⟨?_, ?_, ?_⟩
  · rw [D.isFNFAutomatic_unaryRel_iff]
    have heq : D.relLang₁ L₁ =
        {W | ∃ n m, W = List.replicate n sA ++ List.replicate m sE} := by
      ext W
      rw [mem_relLang₁]
      change _ ↔ ∃ n m, W = List.replicate n sA ++ List.replicate m sE
      constructor
      · rintro ⟨hW, n, hn⟩
        obtain ⟨m, hm⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨hW, hn⟩
        have hfnf : D.fnf ((D.toTrace [a]) ^ n) = List.replicate n sA := by
          rw [← IndepSet.toTrace_singleton (D := D) a, ← hrep_trace sA n]
          exact D.fnf_evalFNF (hrep_fnf sA ⟨a, by simp [sA]⟩ n)
        exact ⟨n, m, hfnf ▸ hm⟩
      · rintro ⟨n, m, rfl⟩
        exact ⟨((D.isFNF_iff).mp (hrep_fnf sA ⟨a, by simp [sA]⟩ n)).1.append_replicate_empty m,
          n, by rw [D.evalFNF_append_replicate_empty, hrep_trace, IndepSet.toTrace_singleton]⟩
    rw [heq]; exact hstar_reg sA
  · rw [D.isFNFAutomatic_unaryRel_iff]
    have hsBC_trace : sBC.toTrace = D.toTrace [b, c] := by
      symm
      apply IndepSet.toTrace_eq_of_nodup D (by simp [hbc.ne])
      intro x; simp [sBC]
    have heq : D.relLang₁ L₂ =
        {W | ∃ n m, W = List.replicate n sBC ++ List.replicate m sE} := by
      ext W
      rw [mem_relLang₁]
      change _ ↔ ∃ n m, W = List.replicate n sBC ++ List.replicate m sE
      constructor
      · rintro ⟨hW, n, hn⟩
        obtain ⟨m, hm⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨hW, hn⟩
        have hfnf : D.fnf ((D.toTrace [b, c]) ^ n) = List.replicate n sBC := by
          rw [← hsBC_trace, ← hrep_trace sBC n]
          exact D.fnf_evalFNF (hrep_fnf sBC ⟨b, by simp [sBC]⟩ n)
        exact ⟨n, m, hfnf ▸ hm⟩
      · rintro ⟨n, m, rfl⟩
        exact ⟨((D.isFNF_iff).mp (hrep_fnf sBC ⟨b, by simp [sBC]⟩ n)).1.append_replicate_empty m,
          n, by rw [D.evalFNF_append_replicate_empty, hrep_trace, hsBC_trace]⟩
    rw [heq]; exact hstar_reg sBC
  · intro hauto
    rw [D.isFNFAutomatic_unaryRel_iff] at hauto
    obtain ⟨σ, hfin, M, hM⟩ := hauto
    have hsAC_trace : sAC.toTrace = D.toTrace [a, c] := by
      symm
      apply IndepSet.toTrace_eq_of_nodup D (by simp [hac.ne])
      intro x; simp [sAC]
    have hcomm_bc : Commute (D.toTrace [b]) (D.toTrace [c]) := D.toTrace_singleton_comm hbc
    have hcomm_ac : Commute (D.toTrace [a]) (D.toTrace [c]) := D.toTrace_singleton_comm hac
    have hmem_diag : ∀ n : ℕ,
        List.replicate n sAC ++ List.replicate n sB ∈ M.accepts := by
      intro n
      rw [hM, mem_relLang₁, D.isEFNF_iff]
      refine ⟨fun i hi => ?_, (D.toTrace [a]) ^ n, ⟨n, rfl⟩, (D.toTrace [b, c]) ^ n, ⟨n, rfl⟩, ?_⟩
      · intro x hx
        by_cases hi1 : i + 1 < n
        · have h1 : (List.replicate n sAC ++ List.replicate n sB)[i]'(by simp at hi ⊢; omega) =
              sAC := by rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have h2 : (List.replicate n sAC ++ List.replicate n sB)[i + 1]'hi = sAC := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          rw [h1]; rw [h2] at hx; exact D.subset_depSet _ hx
        · by_cases hi0 : i < n
          · have h1 : (List.replicate n sAC ++ List.replicate n sB)[i]'(by simp at hi ⊢; omega) =
                sAC := by rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            have h2 : (List.replicate n sAC ++ List.replicate n sB)[i + 1]'hi = sB := by
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            rw [h1]; rw [h2] at hx
            simp only [sB, IndepSet.toFinset_singleton, Finset.coe_singleton,
              Set.mem_singleton_iff] at hx
            subst hx
            exact (D.mem_depSet).mpr ⟨a, by simp [sAC], hab⟩
          · have h1 : (List.replicate n sAC ++ List.replicate n sB)[i]'(by simp at hi ⊢; omega) =
                sB := by rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            have h2 : (List.replicate n sAC ++ List.replicate n sB)[i + 1]'hi = sB := by
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            rw [h1]; rw [h2] at hx; exact D.subset_depSet _ hx
      · rw [D.evalFNF_append, hrep_trace, hrep_trace, hsAC_trace, IndepSet.toTrace_singleton]
        have hac_eq : D.toTrace [a, c] = D.toTrace [a] * D.toTrace [c] := rfl
        have hbc_eq : D.toTrace [b, c] = D.toTrace [b] * D.toTrace [c] := rfl
        rw [hac_eq, hbc_eq, hcomm_ac.mul_pow, hcomm_bc.mul_pow, mul_assoc,
          (hcomm_bc.symm.pow_pow n n).eq]
    let f : Fin (Fintype.card σ + 1) → σ := fun k => M.eval (List.replicate k.val sAC)
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hmem_ji : List.replicate j.val sAC ++ List.replicate i.val sB ∈ M.accepts := by
      have hi := hmem_diag i.val
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hi ⊢
      dsimp only [f, DFA.eval] at hfeq
      rw [← hfeq]; exact hi
    rw [hM, mem_relLang₁] at hmem_ji
    obtain ⟨_, _, ⟨m, rfl⟩, _, ⟨n, rfl⟩, heval⟩ := hmem_ji
    rw [D.evalFNF_append, hrep_trace, hrep_trace, hsAC_trace, IndepSet.toTrace_singleton] at heval
    have hcnt_pow : ∀ (x : D.TraceMonoid) (k : ℕ) (z : α),
        D.traceCount (x ^ k) z = k * D.traceCount x z := by
      intro x k z
      induction k with
      | zero => rw [pow_zero, Nat.zero_mul, ← D.toTrace_nil, D.traceCount_toTrace]; rfl
      | succ k ih => rw [pow_succ', D.traceCount_mul, ih, Nat.succ_mul, Nat.add_comm]
    have hcb := congrArg (fun t => D.traceCount t b) heval
    have hcc := congrArg (fun t => D.traceCount t c) heval
    simp only [D.traceCount_mul, hcnt_pow, D.traceCount_toTrace, List.count_cons, List.count_nil,
      beq_self_eq_true, beq_iff_eq, hne, hbc.ne, hbc.ne.symm, hac.ne,
      ↓reduceIte, Nat.add_zero, Nat.zero_add, mul_one, mul_zero] at hcb hcc
    exact hij (Fin.ext (hcb.trans hcc.symm))

end DependenceAlphabet

end Papers.arxiv_2507_15733
