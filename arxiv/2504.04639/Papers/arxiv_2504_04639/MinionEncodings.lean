module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Minions
public import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plain `Primcodable` Encodings of Relaxation and Polymorphism Minions

This module constructs plain `Primcodable` encodings (Section 2, `main.tex:448`) for the total
element types of `M_AIP`, `M_BLP`, and `Pol(A, B)` (for any finite relational structures `A, B`):

- `instPrimcodableAIPTotal`: sign-magnitude integer-vector encoding of `aipMinion.Total`.
- `instPrimcodableBLPTotal`: reduced nonnegative fraction-vector encoding of `blpMinion.Total`.
- `instPrimcodablePolTotal`: base-`|A|` radix truth-table encoding of
  `(polMinion A.toRelStruct B.toRelStruct).Total`.
-/

public section

namespace Papers.arxiv_2504_04639

/-- Plain sign-magnitude encoding of an integer as `Bool × ℕ`: `(false, n)` for `↑n` and
`(true, n)` for `-(n + 1 : ℤ)` (`main.tex:448`). -/
@[expose] def intEquivSignMag : ℤ ≃ Bool × ℕ where
  toFun
    | Int.ofNat n => (false, n)
    | Int.negSucc n => (true, n)
  invFun
    | (false, n) => Int.ofNat n
    | (true, n) => Int.negSucc n
  left_inv z := by cases z <;> rfl
  right_inv p := by rcases p with ⟨_ | _, n⟩ <;> rfl

/-- Plain raw encoding of an element of `M_AIP` as a list of sign-magnitude integers
(`main.tex:448`). -/
@[expose] def aipTotalToRaw (p : aipMinion.Total) : List (Bool × ℕ) :=
  (List.finRange p.1).map fun i => intEquivSignMag (p.2.val i)

private def sumSignMagPos (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc p => if p.1 then acc else acc + p.2) 0

private def sumSignMagNeg (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc p => if p.1 then acc + (p.2 + 1) else acc) 0

private theorem sumSignMag_spec (l : List (Bool × ℕ)) :
    (l.map intEquivSignMag.symm).sum = (sumSignMagPos l : ℤ) - (sumSignMagNeg l : ℤ) := by
  have auxPos : ∀ (xs : List (Bool × ℕ)) (a : ℕ),
      xs.foldl (fun acc p => if p.1 then acc else acc + p.2) a = a + sumSignMagPos xs := by
    intro xs
    induction xs with
    | nil => intro a; simp [sumSignMagPos]
    | cons x xs ih =>
      intro a
      rw [List.foldl_cons]
      dsimp only [sumSignMagPos]
      rw [List.foldl_cons, ih, ih]
      cases x.1 <;> simp [add_assoc]
  have auxNeg : ∀ (xs : List (Bool × ℕ)) (a : ℕ),
      xs.foldl (fun acc p => if p.1 then acc + (p.2 + 1) else acc) a = a + sumSignMagNeg xs := by
    intro xs
    induction xs with
    | nil => intro a; simp [sumSignMagNeg]
    | cons x xs ih =>
      intro a
      rw [List.foldl_cons]
      dsimp only [sumSignMagNeg]
      rw [List.foldl_cons, ih, ih]
      cases x.1 <;> simp [add_assoc]
  induction l with
  | nil => simp [sumSignMagPos, sumSignMagNeg]
  | cons x xs ih =>
    rcases x with ⟨b, n⟩
    have hpos : sumSignMagPos ((b, n) :: xs) = (if b then 0 else n) + sumSignMagPos xs := by
      change ((b, n) :: xs).foldl (fun acc p => if p.1 then acc else acc + p.2) 0 =
        (if b then 0 else n) + sumSignMagPos xs
      rw [List.foldl_cons, auxPos]
      cases b <;> simp
    have hneg : sumSignMagNeg ((b, n) :: xs) = (if b then n + 1 else 0) + sumSignMagNeg xs := by
      change ((b, n) :: xs).foldl (fun acc p => if p.1 then acc + (p.2 + 1) else acc) 0 =
        (if b then n + 1 else 0) + sumSignMagNeg xs
      rw [List.foldl_cons, auxNeg]
      cases b <;> simp
    rw [List.map_cons, List.sum_cons, ih, hpos, hneg]
    cases b
    · simp only [intEquivSignMag, Equiv.coe_fn_symm_mk, Int.ofNat_eq_natCast, Bool.false_eq_true,
        ↓reduceIte, zero_add]
      push_cast
      ring
    · simp only [intEquivSignMag, Equiv.coe_fn_symm_mk, ↓reduceIte, zero_add, Int.negSucc_eq]
      push_cast
      ring

/-- Boolean validity check for raw encodings of `M_AIP`. -/
def isValidAIPRaw (l : List (Bool × ℕ)) : Bool :=
  decide (0 < l.length) && decide (sumSignMagPos l = sumSignMagNeg l + 1)

private theorem isValidAIPRaw_iff (l : List (Bool × ℕ)) :
    isValidAIPRaw l = true ↔ 0 < l.length ∧ (l.map intEquivSignMag.symm).sum = 1 := by
  simp only [isValidAIPRaw, Bool.and_eq_true, decide_eq_true_eq, sumSignMag_spec]
  omega

private theorem primrec_sumSignMagPos : Primrec sumSignMagPos := by
  have hh : Primrec₂ (fun (_ : List (Bool × ℕ)) (p : ℕ × (Bool × ℕ)) =>
      if p.2.1 then p.1 else p.1 + p.2.2) :=
    (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq <| by
      rintro ⟨_, _, b, _⟩
      cases b <;> rfl
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hh

private theorem primrec_sumSignMagNeg : Primrec sumSignMagNeg := by
  have hh : Primrec₂ (fun (_ : List (Bool × ℕ)) (p : ℕ × (Bool × ℕ)) =>
      if p.2.1 then p.1 + (p.2.2 + 1) else p.1) :=
    (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.snd)).of_eq <| by
      rintro ⟨_, _, b, _⟩
      cases b <;> rfl
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hh

/-- Validity of raw `M_AIP` encodings is primitive recursive. -/
theorem primrec_isValidAIPRaw : Primrec isValidAIPRaw :=
  Primrec.and.comp
    ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length (α := Bool × ℕ))).decide)
    ((Primrec.eq.comp primrec_sumSignMagPos (Primrec.succ.comp primrec_sumSignMagNeg)).decide)

private theorem aipTotalToRaw_injective : Function.Injective aipTotalToRaw := by
  rintro ⟨n₁, ⟨v₁, hs₁⟩⟩ ⟨n₂, ⟨v₂, hs₂⟩⟩ h
  have hn : (n₁ : ℕ) = (n₂ : ℕ) := by
    have hlen := congrArg List.length h
    simpa [aipTotalToRaw] using hlen
  have heq : n₁ = n₂ := PNat.eq hn
  subst heq
  congr 1
  change AIPElem.mk v₁ hs₁ = AIPElem.mk v₂ hs₂
  congr 1
  funext i
  have hi := congrArg (fun l : List (Bool × ℕ) => l[i.val]?) h
  have hlt1 : i.val < (aipTotalToRaw ⟨n₁, ⟨v₁, hs₁⟩⟩).length := by simp [aipTotalToRaw, i.isLt]
  have hlt2 : i.val < (aipTotalToRaw ⟨n₁, ⟨v₂, hs₂⟩⟩).length := by simp [aipTotalToRaw, i.isLt]
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hi
  simp only [aipTotalToRaw, Option.some.injEq, List.getElem_map, List.getElem_finRange] at hi
  exact intEquivSignMag.injective hi

private def aipTotalOfValidRaw (raw : {l : List (Bool × ℕ) // isValidAIPRaw l = true}) :
    aipMinion.Total :=
  have hspec := (isValidAIPRaw_iff raw.1).mp raw.2
  ⟨pnatOfPos raw.1.length hspec.1,
    { val := fun i => intEquivSignMag.symm raw.1[i.val]
      sum_eq := by
        have h1 : (∑ i : Fin (pnatOfPos raw.1.length hspec.1),
            intEquivSignMag.symm raw.1[i.val]) = (raw.1.map intEquivSignMag.symm).sum := by
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
        exact h1.trans hspec.2 }⟩

private theorem aipTotalToRaw_ofValidRaw
    (raw : {l : List (Bool × ℕ) // isValidAIPRaw l = true}) :
    aipTotalToRaw (aipTotalOfValidRaw raw) = raw.1 := by
  rcases raw with ⟨l, hl⟩
  dsimp only [aipTotalToRaw, aipTotalOfValidRaw]
  refine List.ext_getElem (by simp) ?_
  intro i hi1 hi2
  simp

/-- Equivalence between `aipMinion.Total` and valid non-empty sign-magnitude integer lists
summing to `1`. -/
def aipTotalEquivValidRaw : aipMinion.Total ≃ {l : List (Bool × ℕ) // isValidAIPRaw l = true} where
  toFun p :=
    ⟨aipTotalToRaw p, by
      rw [isValidAIPRaw_iff]
      refine ⟨by simp [aipTotalToRaw, p.1.pos], ?_⟩
      have hmap : (aipTotalToRaw p).map intEquivSignMag.symm = (List.finRange p.1).map p.2.val := by
        simp [aipTotalToRaw, List.map_map]
      rw [hmap]
      have hsum : ((List.finRange p.1).map p.2.val).sum = ∑ i : Fin p.1, p.2.val i := by
        rw [← Fin.sum_univ_def]
      rw [hsum, p.2.sum_eq]⟩
  invFun := aipTotalOfValidRaw
  left_inv p := aipTotalToRaw_injective (aipTotalToRaw_ofValidRaw _)
  right_inv raw := Subtype.ext (aipTotalToRaw_ofValidRaw raw)

/-- Underlying raw list of `aipTotalEquivValidRaw p` is `aipTotalToRaw p`. -/
@[simp] theorem aipTotalEquivValidRaw_val (p : aipMinion.Total) :
    (aipTotalEquivValidRaw p).val = aipTotalToRaw p := by
  rw [aipTotalEquivValidRaw]
  rfl

/-- `Primcodable` plain encoding of `aipMinion.Total` (`main.tex:448`). -/
instance instPrimcodableAIPTotal : Primcodable aipMinion.Total :=
  let _ : Primcodable {l : List (Bool × ℕ) // isValidAIPRaw l = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidAIPRaw (Primrec.const true))
  Primcodable.ofEquiv _ aipTotalEquivValidRaw

/-- Plain raw encoding of an element of `M_BLP` as a list of irreducible fractions `(num, den)`
with `num, den : ℕ` (`main.tex:448`). -/
@[expose] def blpTotalToRaw (p : blpMinion.Total) : List (ℕ × ℕ) :=
  (List.finRange p.1).map fun i => ((p.2.val i).num.toNat, (p.2.val i).den)

private def isCoprimeBool (a b : ℕ) : Bool :=
  (List.range (b + 1)).all fun d => decide (d < 2) || decide (a % d ≠ 0) || decide (b % d ≠ 0)

private theorem isCoprimeBool_iff {a b : ℕ} (hb : 0 < b) :
    isCoprimeBool a b = true ↔ Nat.Coprime a b := by
  simp only [isCoprimeBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    by_contra hnc
    have hg : 1 < Nat.gcd a b := by
      have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
      have hne : Nat.gcd a b ≠ 1 := hnc
      omega
    have hle : Nat.gcd a b ≤ b := Nat.gcd_le_right a hb
    have h1 := h (Nat.gcd a b) (by omega)
    have hda : a % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)
    have hdb : b % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)
    omega
  · intro hc d _
    by_cases hd : d < 2
    · exact Or.inl (Or.inl hd)
    · by_cases hda : a % d = 0
      · by_cases hdb : b % d = 0
        · exfalso
          have hdvd : d ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda)
            (Nat.dvd_of_mod_eq_zero hdb)
          rw [hc] at hdvd
          have := Nat.le_of_dvd Nat.one_pos hdvd
          omega
        · exact Or.inr hdb
      · exact Or.inl (Or.inr hda)

private def prodDens (l : List (ℕ × ℕ)) : ℕ :=
  l.foldl (fun acc p => acc * p.2) 1

private def scaledNumSum (D : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldl (fun acc p => acc + p.1 * (D / p.2)) 0

private theorem prodDens_pos {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, 0 < p.2) : 0 < prodDens l := by
  have aux : ∀ (xs : List (ℕ × ℕ)) (a : ℕ), 0 < a → (∀ p ∈ xs, 0 < p.2) →
      0 < xs.foldl (fun acc p => acc * p.2) a := by
    intro xs
    induction xs with
    | nil => intro a ha _; exact ha
    | cons x xs ih =>
      intro a ha hxs
      simp only [List.foldl_cons]
      exact ih (a * x.2) (Nat.mul_pos ha (hxs x List.mem_cons_self))
        (fun p hp => hxs p (List.mem_cons_of_mem x hp))
  exact aux l 1 Nat.one_pos h

private theorem dvd_prodDens {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) : p.2 ∣ prodDens l := by
  have aux : ∀ (xs : List (ℕ × ℕ)) (a : ℕ),
      (p.2 ∣ a ∨ p ∈ xs) → p.2 ∣ xs.foldl (fun acc q => acc * q.2) a := by
    intro xs
    induction xs with
    | nil =>
      intro a h
      rcases h with ha | hmem
      · exact ha
      · simp at hmem
    | cons x xs ih =>
      intro a h
      simp only [List.foldl_cons]
      rcases h with ha | hmem
      · exact ih _ (Or.inl (dvd_mul_of_dvd_left ha x.2))
      · rcases List.mem_cons.mp hmem with rfl | htail
        · exact ih _ (Or.inl (dvd_mul_left p.2 a))
        · exact ih _ (Or.inr htail)
  exact aux l 1 (Or.inr hp)

private theorem rat_sum_eq_one_iff {l : List (ℕ × ℕ)} (hpos : ∀ p ∈ l, 0 < p.2) :
    (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = 1 ↔
      scaledNumSum (prodDens l) l = prodDens l := by
  set D := prodDens l
  have hDpos : 0 < D := prodDens_pos hpos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  have haux : ∀ (xs : List (ℕ × ℕ)) (a : ℕ), (∀ p ∈ xs, 0 < p.2 ∧ p.2 ∣ D) →
      ((xs.foldl (fun acc p => acc + p.1 * (D / p.2)) a : ℕ) : ℚ) =
        (a : ℚ) + (D : ℚ) * (xs.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
    intro xs
    induction xs with
    | nil => intro a _; simp
    | cons x xs ih =>
      intro a hxs
      have hx := hxs x List.mem_cons_self
      have hne : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx.1)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun p hp => hxs p (List.mem_cons_of_mem x hp))]
      have hdiv : ((D / x.2 : ℕ) : ℚ) * (x.2 : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hx.2
      have hmul : ((x.1 * (D / x.2) : ℕ) : ℚ) = (D : ℚ) * ((x.1 : ℚ) / (x.2 : ℚ)) := by
        push_cast
        rw [← mul_div_assoc, eq_div_iff hne]
        calc (x.1 : ℚ) * ((D / x.2 : ℕ) : ℚ) * (x.2 : ℚ)
            = (x.1 : ℚ) * (((D / x.2 : ℕ) : ℚ) * (x.2 : ℚ)) := by ring
          _ = (x.1 : ℚ) * (D : ℚ) := by rw [hdiv]
          _ = (D : ℚ) * (x.1 : ℚ) := by ring
      push_cast at hmul ⊢
      rw [hmul]
      ring
  have hmain := haux l 0 (fun p hp => ⟨hpos p hp, dvd_prodDens hp⟩)
  change ((scaledNumSum D l : ℕ) : ℚ) = 0 + (D : ℚ) * (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum
    at hmain
  rw [zero_add] at hmain
  constructor
  · intro hsum
    rw [hsum, mul_one] at hmain
    exact Nat.cast_injective hmain
  · intro hnat
    have hq : ((scaledNumSum D l : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hnat
    rw [hq] at hmain
    have hmul : (D : ℚ) * (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = (D : ℚ) * 1 := by
      linarith
    exact mul_left_cancel₀ hDne hmul

/-- Boolean validity check for raw encodings of `M_BLP`. -/
def isValidBLPRaw (l : List (ℕ × ℕ)) : Bool :=
  decide (0 < l.length) &&
    l.all (fun p => decide (0 < p.2) && isCoprimeBool p.1 p.2) &&
    decide (scaledNumSum (prodDens l) l = prodDens l)

private theorem isValidBLPRaw_iff (l : List (ℕ × ℕ)) :
    isValidBLPRaw l = true ↔
      0 < l.length ∧
      (∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2) ∧
      (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = 1 := by
  simp only [isValidBLPRaw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hlen, hall⟩, hsum⟩
    have hpair : ∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2 := fun p hp => by
      have h1 := hall p hp
      exact ⟨h1.1, (isCoprimeBool_iff h1.1).mp h1.2⟩
    exact ⟨hlen, hpair, (rat_sum_eq_one_iff fun p hp => (hpair p hp).1).mpr hsum⟩
  · rintro ⟨hlen, hpair, hsum⟩
    refine ⟨⟨hlen, fun p hp =>
      ⟨(hpair p hp).1, (isCoprimeBool_iff (hpair p hp).1).mpr (hpair p hp).2⟩⟩,
      (rat_sum_eq_one_iff fun p hp => (hpair p hp).1).mp hsum⟩

private theorem primrec_isCoprimeBool : Primrec₂ isCoprimeBool := by
  unfold isCoprimeBool
  refine Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_
  have h1 : Primrec₂ (fun (_ : ℕ × ℕ) (d : ℕ) => decide (d < 2)) :=
    (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)).decide
  have h2 : Primrec₂ (fun (q : ℕ × ℕ) (d : ℕ) => decide (q.1 % d ≠ 0)) :=
    (Primrec.not.comp
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).decide).of_eq fun _ => by simp
  have h3 : Primrec₂ (fun (q : ℕ × ℕ) (d : ℕ) => decide (q.2 % d ≠ 0)) :=
    (Primrec.not.comp
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).decide).of_eq fun _ => by simp
  exact Primrec.or.comp (Primrec.or.comp h1 h2) h3

private theorem primrec_prodDens : Primrec prodDens := by
  have hh : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : ℕ × (ℕ × ℕ)) => p.1 * p.2.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 1) hh

private theorem primrec_scaledNumSum : Primrec₂ scaledNumSum := by
  have hh : Primrec₂ (fun (a : ℕ × List (ℕ × ℕ)) (p : ℕ × (ℕ × ℕ)) =>
      p.1 + p.2.1 * (a.1 / p.2.2)) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl Primrec.snd (Primrec.const 0) hh

/-- Validity of raw `M_BLP` encodings is primitive recursive. -/
theorem primrec_isValidBLPRaw : Primrec isValidBLPRaw := by
  unfold isValidBLPRaw
  have h1 := (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length (α := ℕ × ℕ))).decide
  have h2 : Primrec (fun l : List (ℕ × ℕ) =>
      l.all fun p => decide (0 < p.2) && isCoprimeBool p.1 p.2) :=
    Primrec.list_all Primrec.id
      (Primrec.and.comp
        ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).decide)
        (primrec_isCoprimeBool.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  have h3 := (Primrec.eq.comp (primrec_scaledNumSum.comp primrec_prodDens Primrec.id)
    primrec_prodDens).decide
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

private theorem blpTotalToRaw_injective : Function.Injective blpTotalToRaw := by
  rintro ⟨n₁, ⟨v₁, hnn₁, hs₁⟩⟩ ⟨n₂, ⟨v₂, hnn₂, hs₂⟩⟩ h
  have hn : (n₁ : ℕ) = (n₂ : ℕ) := by
    have hlen := congrArg List.length h
    simpa [blpTotalToRaw] using hlen
  have heq : n₁ = n₂ := PNat.eq hn
  subst heq
  congr 1
  change BLPElem.mk v₁ hnn₁ hs₁ = BLPElem.mk v₂ hnn₂ hs₂
  congr 1
  funext i
  have hi := congrArg (fun l : List (ℕ × ℕ) => l[i.val]?) h
  have hlt1 : i.val < (blpTotalToRaw ⟨n₁, ⟨v₁, hnn₁, hs₁⟩⟩).length := by
    simp [blpTotalToRaw, i.isLt]
  have hlt2 : i.val < (blpTotalToRaw ⟨n₁, ⟨v₂, hnn₂, hs₂⟩⟩).length := by
    simp [blpTotalToRaw, i.isLt]
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hi
  simp only [blpTotalToRaw, Option.some.injEq, List.getElem_map, List.getElem_finRange,
    Prod.mk.injEq, Fin.cast_mk, Fin.eta] at hi
  have h1 : 0 ≤ (v₁ i).num := Rat.num_nonneg.mpr (hnn₁ i)
  have h2 : 0 ≤ (v₂ i).num := Rat.num_nonneg.mpr (hnn₂ i)
  have hnum : (v₁ i).num = (v₂ i).num := by omega
  have hden : (v₁ i).den = (v₂ i).den := hi.2
  rw [← Rat.num_div_den (v₁ i), ← Rat.num_div_den (v₂ i), hnum, hden]

private def blpTotalOfValidRaw (raw : {l : List (ℕ × ℕ) // isValidBLPRaw l = true}) :
    blpMinion.Total :=
  have hspec := (isValidBLPRaw_iff raw.1).mp raw.2
  ⟨pnatOfPos raw.1.length hspec.1,
    { val := fun i => (raw.1[i.val].1 : ℚ) / (raw.1[i.val].2 : ℚ)
      nonneg := fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      sum_eq := by
        have h1 : (∑ i : Fin (pnatOfPos raw.1.length hspec.1),
            (raw.1[i.val].1 : ℚ) / (raw.1[i.val].2 : ℚ)) =
            (raw.1.map fun q => (q.1 : ℚ) / (q.2 : ℚ)).sum := by
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
        exact h1.trans hspec.2.2 }⟩

private theorem blpTotalToRaw_ofValidRaw
    (raw : {l : List (ℕ × ℕ) // isValidBLPRaw l = true}) :
    blpTotalToRaw (blpTotalOfValidRaw raw) = raw.1 := by
  rcases raw with ⟨l, hl⟩
  have hspec := (isValidBLPRaw_iff l).mp hl
  dsimp only [blpTotalToRaw, blpTotalOfValidRaw]
  refine List.ext_getElem (by simp) ?_
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hp := hspec.2.1 l[i] (List.getElem_mem hi2)
  let q : ℚ := ⟨(l[i].1 : ℤ), l[i].2, Nat.ne_of_gt hp.1, by simpa using hp.2⟩
  have hrat : (l[i].1 : ℚ) / (l[i].2 : ℚ) = q := by
    simpa [q] using Rat.num_div_den q
  rw [hrat]
  simp [q]

/-- Equivalence between `blpMinion.Total` and valid lists of irreducible nonnegative fractions
summing to `1`. -/
def blpTotalEquivValidRaw : blpMinion.Total ≃ {l : List (ℕ × ℕ) // isValidBLPRaw l = true} where
  toFun p :=
    ⟨blpTotalToRaw p, by
      rw [isValidBLPRaw_iff]
      refine ⟨by simp [blpTotalToRaw, p.1.pos], ?_, ?_⟩
      · intro q hq
        simp only [blpTotalToRaw, List.mem_map, List.mem_finRange, true_and] at hq
        obtain ⟨i, rfl⟩ := hq
        have hnn : 0 ≤ (p.2.val i).num := Rat.num_nonneg.mpr (p.2.nonneg i)
        have hnat : (p.2.val i).num.toNat = (p.2.val i).num.natAbs := by omega
        exact ⟨(p.2.val i).den_pos, hnat ▸ (p.2.val i).reduced⟩
      · have hmap : ((blpTotalToRaw p).map fun q => (q.1 : ℚ) / (q.2 : ℚ)) =
            (List.finRange p.1).map p.2.val := by
          simp only [blpTotalToRaw, List.map_map]
          refine List.map_congr_left fun i _ => ?_
          dsimp only [Function.comp_apply]
          have hnn : 0 ≤ (p.2.val i).num := Rat.num_nonneg.mpr (p.2.nonneg i)
          have hcast : (((p.2.val i).num.toNat : ℕ) : ℚ) = ((p.2.val i).num : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast, Rat.num_div_den]
        rw [hmap]
        have hsum : ((List.finRange p.1).map p.2.val).sum = ∑ i : Fin p.1, p.2.val i := by
          rw [← Fin.sum_univ_def]
        rw [hsum, p.2.sum_eq]⟩
  invFun := blpTotalOfValidRaw
  left_inv p := blpTotalToRaw_injective (blpTotalToRaw_ofValidRaw _)
  right_inv raw := Subtype.ext (blpTotalToRaw_ofValidRaw raw)

/-- Underlying raw list of `blpTotalEquivValidRaw p` is `blpTotalToRaw p`. -/
@[simp] theorem blpTotalEquivValidRaw_val (p : blpMinion.Total) :
    (blpTotalEquivValidRaw p).val = blpTotalToRaw p := by
  rw [blpTotalEquivValidRaw]
  rfl

/-- `Primcodable` plain encoding of `blpMinion.Total` (`main.tex:448`). -/
instance instPrimcodableBLPTotal : Primcodable blpMinion.Total :=
  let _ : Primcodable {l : List (ℕ × ℕ) // isValidBLPRaw l = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidBLPRaw (Primrec.const true))
  Primcodable.ofEquiv _ blpTotalEquivValidRaw

/-- Base-`b` least-significant-digit-first radix encoding of a list of natural numbers. -/
def radixEncodeList (b : ℕ) (l : List ℕ) : ℕ :=
  l.reverse.foldl (fun acc x => x + b * acc) 0

private theorem radixEncodeList_nil (b : ℕ) : radixEncodeList b [] = 0 := rfl

private theorem radixEncodeList_cons (b x : ℕ) (xs : List ℕ) :
    radixEncodeList b (x :: xs) = x + b * radixEncodeList b xs := by
  simp [radixEncodeList, List.reverse_cons, List.foldl_append]

private theorem radixEncodeList_lt {b : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < b) :
    radixEncodeList b l < b ^ l.length := by
  induction l with
  | nil => simp [radixEncodeList_nil]
  | cons x xs ih =>
    rw [radixEncodeList_cons, List.length_cons, pow_succ']
    have hx : x < b := h x List.mem_cons_self
    have hxs : radixEncodeList b xs < b ^ xs.length :=
      ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have hmul : b * radixEncodeList b xs + b ≤ b * b ^ xs.length := by
      have h1 : radixEncodeList b xs + 1 ≤ b ^ xs.length := hxs
      calc b * radixEncodeList b xs + b = b * (radixEncodeList b xs + 1) := by ring
        _ ≤ b * b ^ xs.length := Nat.mul_le_mul_left b h1
    omega

private theorem radixEncodeList_div_mod {b : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < b)
    (i : ℕ) (hi : i < l.length) :
    (radixEncodeList b l / b ^ i) % b = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : x < b := h x List.mem_cons_self
    have hb : 0 < b := Nat.pos_of_ne_zero (by omega)
    rw [radixEncodeList_cons]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ k =>
      simp only [List.getElem_cons_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) k (by simpa using hi)

private theorem radixEncodeList_decode {b n m : ℕ} (hm : m < b ^ n) :
    radixEncodeList b ((List.range n).map fun i => (m / b ^ i) % b) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    subst this
    simp [radixEncodeList_nil]
  | succ k ih =>
    have hb : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0
      simp at hm
    have hmap : ((List.range (k + 1)).map fun i => (m / b ^ i) % b) =
        (m % b) :: ((List.range k).map fun i => ((m / b) / b ^ i) % b) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Nat.div_one, Function.comp_def, pow_succ', Nat.div_div_eq_div_mul]
    rw [hmap, radixEncodeList_cons]
    have hlt : m / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
      exact hm
    rw [ih hlt]
    simpa [mul_comm] using Nat.mod_add_div m b

/-- Base-`A.size` radix index of a tuple `a : Fin n → Fin A.size`. -/
def radixFin {b n : ℕ} (a : Fin n → Fin b) : Fin (b ^ n) :=
  ⟨radixEncodeList b ((List.finRange n).map fun i => (a i).val), by
    have h := radixEncodeList_lt ((List.finRange n).map fun i => (a i).val) (by
      intro x hx
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (a i).isLt)
    simpa using h⟩

/-- Inverse of `radixFin`: decode `m < b ^ n` into a tuple `Fin n → Fin b`. -/
def unradixFin {b n : ℕ} (m : Fin (b ^ n)) (i : Fin n) : Fin b :=
  ⟨(m.val / b ^ i.val) % b, Nat.mod_lt _ (by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    have h1 : 0 ^ n = 0 := Nat.zero_pow (Nat.pos_of_ne_zero (by have := i.isLt; omega))
    have := m.isLt
    omega)⟩

private theorem unradixFin_radixFin {b n : ℕ} (a : Fin n → Fin b) :
    unradixFin (radixFin a) = a := by
  funext i
  apply Fin.ext
  change (radixEncodeList b ((List.finRange n).map fun j => (a j).val) / b ^ i.val) % b = (a i).val
  have h := radixEncodeList_div_mod ((List.finRange n).map fun j => (a j).val) (by
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (a j).isLt) i.val (by simp [i.isLt])
  simpa using h

private theorem radixFin_unradixFin {b n : ℕ} (m : Fin (b ^ n)) :
    radixFin (unradixFin m) = m := by
  apply Fin.ext
  change radixEncodeList b ((List.finRange n).map fun i => (m.val / b ^ i.val) % b) = m.val
  have hlist : ((List.finRange n).map fun i => (m.val / b ^ i.val) % b) =
      ((List.range n).map fun i => (m.val / b ^ i) % b) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  rw [hlist]
  exact radixEncodeList_decode m.isLt

/-- Raw representation of an `n`-ary polymorphism `f : A^n → B` of a finite template `(A, B)` as
`(n, values-table)` indexed by `radixFin` (`main.tex:448`). -/
def polTotalToRaw {sig : RelSig} (A B : FinRelStruct sig)
    (p : (polMinion A.toRelStruct B.toRelStruct).Total) : ℕ × List ℕ :=
  ((p.1 : ℕ), (List.finRange (A.size ^ (p.1 : ℕ))).map fun idx => (p.2.toFun (unradixFin idx)).val)

/-- For a fixed finite template `(A, B)` and any `n : ℕ+`, the `n`-ary polymorphisms `Pol^(n)(A, B)`
form a finite set. -/
theorem polMinion_isLocallyFinite {sig : RelSig} (A B : FinRelStruct sig) :
    (polMinion A.toRelStruct B.toRelStruct).IsLocallyFinite := by
  intro n
  let emb : (polMinion A.toRelStruct B.toRelStruct).Elem n → (Fin n → Fin A.size) → Fin B.size :=
    fun f => f.toFun
  exact Finite.of_injective emb fun f g h => RelHom.ext h

/-- Boolean validity check for a raw `(n, table)` encoding of a polymorphism in `Pol(A, B)`. -/
def isValidPolRaw {sig : RelSig} (A B : FinRelStruct sig) (p : ℕ × List ℕ) : Bool :=
  decide (0 < p.1) &&
  decide (p.2.length = A.size ^ p.1) &&
  p.2.all (fun v => decide (v < B.size)) &&
  (List.finRange (FinEnum.card sig.Sym)).all fun idx =>
    let R := (FinEnum.equiv (α := sig.Sym)).symm idx
    let r : ℕ := (sig.ar R : ℕ)
    let rawA : List (List ℕ) :=
      (A.rels R).map fun t => (List.finRange r).map fun i => (t i).val
    let rawB : List (List ℕ) :=
      (B.rels R).map fun t => (List.finRange r).map fun i => (t i).val
    (List.range (rawA.length ^ p.1)).all fun m =>
      let out : List ℕ := (List.range r).map fun i =>
        let col : List ℕ := (List.range p.1).map fun j =>
          (rawA.getD ((m / rawA.length ^ j) % rawA.length) []).getD i 0
        p.2.getD (radixEncodeList A.size col) 0
      rawB.any fun tup => decide (tup = out)

private theorem primrec_radixEncodeList (b : ℕ) : Primrec (radixEncodeList b) := by
  have hh : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.2 + b * p.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const b) (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) hh

private theorem primrec_nat_pow_const (b : ℕ) : Primrec (fun n : ℕ => b ^ n) := by
  have h : (fun n : ℕ => b ^ n) = fun n => (List.range n).foldl (fun acc _ => acc * b) 1 := by
    funext n
    have aux : ∀ (l : List ℕ) (a : ℕ), l.foldl (fun acc _ => acc * b) a = a * b ^ l.length := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons _ xs ih =>
        intro a
        simp only [List.foldl_cons, List.length_cons, ih, pow_succ']
        ring
    rw [aux, List.length_range, one_mul]
  rw [h]
  have hh : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.1 * b) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.const b)
  exact Primrec.list_foldl Primrec.list_range (Primrec.const 1) hh

/-- Checking validity of raw polymorphism tables for a fixed finite template `(A, B)` is
primitive recursive. -/
theorem primrec_isValidPolRaw {sig : RelSig} (A B : FinRelStruct sig) :
    Primrec (isValidPolRaw A B) := by
  unfold isValidPolRaw
  have h1 : Primrec (fun p : ℕ × List ℕ => decide (0 < p.1)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).decide
  have h2 : Primrec (fun p : ℕ × List ℕ => decide (p.2.length = A.size ^ p.1)) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      ((primrec_nat_pow_const A.size).comp Primrec.fst)).decide
  have h3 : Primrec (fun p : ℕ × List ℕ => p.2.all fun v => decide (v < B.size)) :=
    Primrec.list_all Primrec.snd ((Primrec.nat_lt.comp Primrec.snd (Primrec.const B.size)).decide)
  have hR : ∀ idx : Fin (FinEnum.card sig.Sym),
      Primrec (fun p : ℕ × List ℕ =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        let r : ℕ := (sig.ar R : ℕ)
        let rawA : List (List ℕ) :=
          (A.rels R).map fun t => (List.finRange r).map fun i => (t i).val
        let rawB : List (List ℕ) :=
          (B.rels R).map fun t => (List.finRange r).map fun i => (t i).val
        (List.range (rawA.length ^ p.1)).all fun m =>
          let out : List ℕ := (List.range r).map fun i =>
            let col : List ℕ := (List.range p.1).map fun j =>
              (rawA.getD ((m / rawA.length ^ j) % rawA.length) []).getD i 0
            p.2.getD (radixEncodeList A.size col) 0
          rawB.any fun tup => decide (tup = out)) := by
    intro idx
    set R := (FinEnum.equiv (α := sig.Sym)).symm idx
    set r : ℕ := (sig.ar R : ℕ)
    set rawA : List (List ℕ) :=
      (A.rels R).map fun t => (List.finRange r).map fun i => (t i).val
    set rawB : List (List ℕ) :=
      (B.rels R).map fun t => (List.finRange r).map fun i => (t i).val
    have hcol : Primrec₂ (fun (q : (ℕ × List ℕ) × ℕ) (i : ℕ) =>
        (List.range q.1.1).map fun j =>
          (rawA.getD ((q.2 / rawA.length ^ j) % rawA.length) []).getD i 0) := by
      refine Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
      have hidx : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
          (x.1.1.2 / rawA.length ^ x.2) % rawA.length) :=
        Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            ((primrec_nat_pow_const rawA.length).comp Primrec.snd))
          (Primrec.const rawA.length)
      exact (Primrec.list_getD 0).comp
        ((Primrec.list_getD []).comp (Primrec.const rawA) hidx)
        (Primrec.snd.comp Primrec.fst)
    have hout : Primrec₂ (fun (p : ℕ × List ℕ) (m : ℕ) =>
        (List.range r).map fun i =>
          let col : List ℕ := (List.range p.1).map fun j =>
            (rawA.getD ((m / rawA.length ^ j) % rawA.length) []).getD i 0
          p.2.getD (radixEncodeList A.size col) 0) := by
      refine Primrec.list_map (Primrec.const (List.range r)) ?_
      exact (Primrec.list_getD 0).comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        ((primrec_radixEncodeList A.size).comp hcol)
    have hany : Primrec₂ (fun (p : ℕ × List ℕ) (m : ℕ) =>
        rawB.any fun tup => decide (tup =
          (List.range r).map fun i =>
            let col : List ℕ := (List.range p.1).map fun j =>
              (rawA.getD ((m / rawA.length ^ j) % rawA.length) []).getD i 0
            p.2.getD (radixEncodeList A.size col) 0)) := by
      have heq : Primrec (fun q : (ℕ × List ℕ) × ℕ =>
          !rawB.all fun tup => !decide (tup =
            (List.range r).map fun i =>
              let col : List ℕ := (List.range q.1.1).map fun j =>
                (rawA.getD ((q.2 / rawA.length ^ j) % rawA.length) []).getD i 0
              q.1.2.getD (radixEncodeList A.size col) 0)) :=
        Primrec.not.comp <| Primrec.list_all (Primrec.const rawB) <|
          Primrec.not.comp <|
            (Primrec.eq.comp Primrec.snd
              (hout.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))).decide
      exact heq.of_eq fun q => by
        simp [List.any_eq_not_all_not]
    exact Primrec.list_all
      (Primrec.list_range.comp ((primrec_nat_pow_const rawA.length).comp Primrec.fst)) hany
  have h4 : Primrec (fun p : ℕ × List ℕ =>
      (List.finRange (FinEnum.card sig.Sym)).all fun idx =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        let r : ℕ := (sig.ar R : ℕ)
        let rawA : List (List ℕ) :=
          (A.rels R).map fun t => (List.finRange r).map fun i => (t i).val
        let rawB : List (List ℕ) :=
          (B.rels R).map fun t => (List.finRange r).map fun i => (t i).val
        (List.range (rawA.length ^ p.1)).all fun m =>
          let out : List ℕ := (List.range r).map fun i =>
            let col : List ℕ := (List.range p.1).map fun j =>
              (rawA.getD ((m / rawA.length ^ j) % rawA.length) []).getD i 0
            p.2.getD (radixEncodeList A.size col) 0
          rawB.any fun tup => decide (tup = out)) := by
    have hall : ∀ (l : List (Fin (FinEnum.card sig.Sym))),
        Primrec (fun p : ℕ × List ℕ => l.all fun idx =>
          let R := (FinEnum.equiv (α := sig.Sym)).symm idx
          let r : ℕ := (sig.ar R : ℕ)
          let rawA : List (List ℕ) :=
            (A.rels R).map fun t => (List.finRange r).map fun i => (t i).val
          let rawB : List (List ℕ) :=
            (B.rels R).map fun t => (List.finRange r).map fun i => (t i).val
          (List.range (rawA.length ^ p.1)).all fun m =>
            let out : List ℕ := (List.range r).map fun i =>
              let col : List ℕ := (List.range p.1).map fun j =>
                (rawA.getD ((m / rawA.length ^ j) % rawA.length) []).getD i 0
              p.2.getD (radixEncodeList A.size col) 0
            rawB.any fun tup => decide (tup = out)) := by
      intro l
      induction l with
      | nil => exact Primrec.const true
      | cons idx xs ih => exact Primrec.and.comp (hR idx) ih
    exact hall (List.finRange (FinEnum.card sig.Sym))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem isValidPolRaw_iff {sig : RelSig} (A B : FinRelStruct sig) (p : ℕ × List ℕ) :
    isValidPolRaw A B p = true ↔
      ∃ (_hpos : 0 < p.1) (hlen : p.2.length = A.size ^ p.1) (hval : ∀ v ∈ p.2, v < B.size),
        ∀ (R : sig.Sym) (t : Fin (sig.ar R) → Fin p.1 → Fin A.size),
          (∀ j : Fin p.1, (fun i => t i j) ∈ A.rels R) →
          (fun i : Fin (sig.ar R) =>
            (⟨p.2[(radixFin (t i)).val]'(Nat.lt_of_lt_of_eq (radixFin (t i)).isLt hlen.symm),
              hval _ (List.getElem_mem _)⟩ : Fin B.size)) ∈ B.rels R := by
  simp only [isValidPolRaw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨hpos, hlen⟩, hval⟩, hrel⟩
    refine ⟨hpos, hlen, hval, fun R t ht => ?_⟩
    have hR := hrel (FinEnum.equiv R)
    generalize hR_eq : (FinEnum.equiv (α := sig.Sym)).symm (FinEnum.equiv R) = R' at hR
    have hRR' : R' = R := by rw [← hR_eq, Equiv.symm_apply_apply]
    subst hRR'
    choose idx hidx using fun j : Fin p.1 => List.mem_iff_getElem.mp (ht j)
    let fidx : Fin p.1 → Fin (A.rels R').length := fun j => ⟨idx j, (hidx j).1⟩
    let m : Fin ((A.rels R').length ^ p.1) := radixFin fidx
    have hm_lt : m.val < ((A.rels R').map fun t =>
        (List.finRange (sig.ar R')).map fun i => (t i).val).length ^ p.1 := by
      simp
    obtain ⟨tup, htupB, htupeq⟩ := hR m.val hm_lt
    simp only [List.mem_map] at htupB
    obtain ⟨tB, htB, rfl⟩ := htupB
    have hfun : tB = fun i : Fin (sig.ar R') =>
        (⟨p.2[(radixFin (t i)).val]'(Nat.lt_of_lt_of_eq (radixFin (t i)).isLt hlen.symm),
          hval _ (List.getElem_mem _)⟩ : Fin B.size) := by
      funext i
      apply Fin.ext
      have hi_eq := congrArg (fun l : List ℕ => l.getD i.val 0) htupeq
      have hL : (((List.finRange (sig.ar R')).map fun k => (tB k).val).getD i.val 0) =
          (tB i).val := by
        rw [list_getD_eq_getElem _ _ _ (by simp [i.isLt])]; simp
      have hR' : (((List.range (sig.ar R')).map fun k =>
          p.2.getD (radixEncodeList A.size ((List.range p.1).map fun j =>
            (((A.rels R').map fun u => (List.finRange (sig.ar R')).map fun a => (u a).val).getD
              ((m.val / ((A.rels R').map fun u =>
                (List.finRange (sig.ar R')).map fun a => (u a).val).length ^ j) %
                ((A.rels R').map fun u =>
                  (List.finRange (sig.ar R')).map fun a => (u a).val).length) []).getD k 0))
            0).getD i.val 0) =
          p.2[(radixFin (t i)).val]'(Nat.lt_of_lt_of_eq (radixFin (t i)).isLt hlen.symm) := by
        rw [list_getD_eq_getElem _ _ _ (by simp [i.isLt])]
        simp only [List.getElem_map, List.getElem_range]
        have hcol_eq : ((List.range p.1).map fun j =>
            (((A.rels R').map fun u => (List.finRange (sig.ar R')).map fun a => (u a).val).getD
              ((m.val / ((A.rels R').map fun u =>
                (List.finRange (sig.ar R')).map fun a => (u a).val).length ^ j) %
                ((A.rels R').map fun u =>
                  (List.finRange (sig.ar R')).map fun a => (u a).val).length) []).getD i.val 0) =
            (List.finRange p.1).map fun j => (t i j).val := by
          refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, List.length_map]
          have hjlt : j < p.1 := by simpa using hj1
          have hdec : (m.val / (A.rels R').length ^ j) % (A.rels R').length = idx ⟨j, hjlt⟩ := by
            have h1 := congrArg Fin.val (congrFun (unradixFin_radixFin fidx) ⟨j, hjlt⟩)
            simpa [m, unradixFin, fidx] using h1
          have hgetA := list_getD_eq_getElem
            ((A.rels R').map fun u => (List.finRange (sig.ar R')).map fun a => (u a).val)
            (idx ⟨j, hjlt⟩) [] (by simp [(hidx ⟨j, hjlt⟩).1])
          rw [hdec, hgetA, List.getElem_map]
          rw [list_getD_eq_getElem _ _ _ (by simp [i.isLt])]
          simp only [List.getElem_map, List.getElem_finRange]
          exact congrArg Fin.val (congrFun (hidx ⟨j, hjlt⟩).2 i)
        rw [hcol_eq]
        exact list_getD_eq_getElem p.2 (radixFin (t i)).val 0
          (Nat.lt_of_lt_of_eq (radixFin (t i)).isLt hlen.symm)
      rw [hL, hR'] at hi_eq
      exact hi_eq
    rwa [← hfun]
  · rintro ⟨hpos, hlen, hval, hpol⟩
    refine ⟨⟨⟨hpos, hlen⟩, hval⟩, fun idx m hm => ?_⟩
    set R := (FinEnum.equiv (α := sig.Sym)).symm idx
    have hm' : m < (A.rels R).length ^ p.1 := by simpa [R] using hm
    let fm : Fin p.1 → Fin (A.rels R).length := unradixFin ⟨m, hm'⟩
    let t : Fin (sig.ar R) → Fin p.1 → Fin A.size := fun i j => (A.rels R)[(fm j).val] i
    have ht : ∀ j : Fin p.1, (fun i => t i j) ∈ A.rels R := fun j => List.getElem_mem (fm j).isLt
    have hmemB := hpol R t ht
    refine ⟨(List.finRange (sig.ar R)).map fun i =>
        p.2[(radixFin (t i)).val]'(Nat.lt_of_lt_of_eq (radixFin (t i)).isLt hlen.symm), ?_, ?_⟩
    · simp only [List.mem_map]
      exact ⟨_, hmemB, rfl⟩
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hi_lt : i < (sig.ar R : ℕ) := by simpa using hi1
      have hcol_eq : ((List.range p.1).map fun j =>
          (((A.rels R).map fun u => (List.finRange (sig.ar R)).map fun a => (u a).val).getD
            ((m / ((A.rels R).map fun u =>
              (List.finRange (sig.ar R)).map fun a => (u a).val).length ^ j) %
              ((A.rels R).map fun u =>
                (List.finRange (sig.ar R)).map fun a => (u a).val).length) []).getD i 0) =
          (List.finRange p.1).map fun j => (t ⟨i, hi_lt⟩ j).val := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, List.length_map]
        have hjlt : j < p.1 := by simpa using hj1
        have hfm : (m / (A.rels R).length ^ j) % (A.rels R).length = (fm ⟨j, hjlt⟩).val := rfl
        have hgetA := list_getD_eq_getElem
          ((A.rels R).map fun u => (List.finRange (sig.ar R)).map fun a => (u a).val)
          (fm ⟨j, hjlt⟩).val [] (by simp [(fm ⟨j, hjlt⟩).isLt])
        rw [hfm, hgetA, List.getElem_map]
        rw [list_getD_eq_getElem _ _ _ (by simp [hi_lt])]
        simp [t]
      rw [hcol_eq]
      exact (list_getD_eq_getElem p.2 (radixFin (t ⟨i, hi_lt⟩)).val 0
        (Nat.lt_of_lt_of_eq (radixFin (t ⟨i, hi_lt⟩)).isLt hlen.symm)).symm

private theorem polTotalToRaw_injective {sig : RelSig} (A B : FinRelStruct sig) :
    Function.Injective (polTotalToRaw A B) := by
  rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
  have hn : (n₁ : ℕ) = (n₂ : ℕ) := congrArg Prod.fst h
  have heq : n₁ = n₂ := PNat.eq hn
  subst heq
  congr 1
  apply RelHom.ext
  funext a
  apply Fin.ext
  have htab := congrArg (fun p : ℕ × List ℕ => p.2[(radixFin a).val]?) h
  have hlt1 : (radixFin a).val < (polTotalToRaw A B ⟨n₁, f₁⟩).2.length := by
    simp [polTotalToRaw, (radixFin a).isLt]
  have hlt2 : (radixFin a).val < (polTotalToRaw A B ⟨n₁, f₂⟩).2.length := by
    simp [polTotalToRaw, (radixFin a).isLt]
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at htab
  simp only [polTotalToRaw, Option.some.injEq, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Fin.eta] at htab
  exact (congrArg (fun x => (f₁.toFun x).val) (unradixFin_radixFin a)).symm.trans
    (htab.trans (congrArg (fun x => (f₂.toFun x).val) (unradixFin_radixFin a)))

private def polTotalOfValidRaw {sig : RelSig} (A B : FinRelStruct sig)
    (raw : {p : ℕ × List ℕ // isValidPolRaw A B p = true}) :
    (polMinion A.toRelStruct B.toRelStruct).Total :=
  have hspec := (isValidPolRaw_iff A B raw.1).mp raw.2
  ⟨pnatOfPos raw.1.1 hspec.1,
    { toFun := fun a =>
        ⟨raw.1.2[(radixFin a).val]'(Nat.lt_of_lt_of_eq (radixFin a).isLt hspec.2.1.symm),
          hspec.2.2.1 _ (List.getElem_mem _)⟩
      map_rel := fun R t ht => hspec.2.2.2 R t ht }⟩

private theorem polTotalToRaw_ofValidRaw {sig : RelSig} (A B : FinRelStruct sig)
    (raw : {p : ℕ × List ℕ // isValidPolRaw A B p = true}) :
    polTotalToRaw A B (polTotalOfValidRaw A B raw) = raw.1 := by
  rcases raw with ⟨⟨n, tab⟩, hval⟩
  have hspec := (isValidPolRaw_iff A B (n, tab)).mp hval
  dsimp only [polTotalToRaw, polTotalOfValidRaw]
  refine Prod.ext (val_pnatOfPos n hspec.1) ?_
  refine List.ext_getElem (by simp [hspec.2.1]) ?_
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_finRange, radixFin_unradixFin, Fin.val_cast]

/-- Equivalence between `(polMinion A B).Total` and valid raw polymorphism tables. -/
def polTotalEquivValidRaw {sig : RelSig} (A B : FinRelStruct sig) :
    (polMinion A.toRelStruct B.toRelStruct).Total ≃
      {p : ℕ × List ℕ // isValidPolRaw A B p = true} where
  toFun p :=
    ⟨polTotalToRaw A B p, by
      rw [isValidPolRaw_iff]
      refine ⟨p.1.pos, by simp [polTotalToRaw], ?_, ?_⟩
      · intro v hv
        simp only [polTotalToRaw, List.mem_map, List.mem_finRange, true_and] at hv
        obtain ⟨idx, rfl⟩ := hv
        exact (p.2.toFun (unradixFin idx)).isLt
      · intro R t ht
        have hlen : (polTotalToRaw A B p).2.length = A.size ^ (p.1 : ℕ) := by simp [polTotalToRaw]
        have hlt : ∀ i : Fin (sig.ar R),
            (radixFin (t i)).val < (polTotalToRaw A B p).2.length := fun i =>
          Nat.lt_of_lt_of_eq (radixFin (t i)).isLt hlen.symm
        have heq : (fun i : Fin (sig.ar R) =>
            (⟨(polTotalToRaw A B p).2[(radixFin (t i)).val]'(hlt i), by
              have hv := List.getElem_mem (hlt i)
              simp only [polTotalToRaw, List.mem_map, List.mem_finRange, true_and] at hv
              obtain ⟨idx, hidx⟩ := hv
              have hlt' := (p.2.toFun (unradixFin idx)).isLt
              exact hidx ▸ hlt'⟩ : Fin B.size)) =
            p.2.toFun ∘ t := by
          funext i
          apply Fin.ext
          simp only [polTotalToRaw, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
          exact congrArg (fun x => (p.2.toFun x).val) (unradixFin_radixFin (t i))
        rw [heq]
        exact p.2.map_rel R t ht⟩
  invFun := polTotalOfValidRaw A B
  left_inv p := polTotalToRaw_injective A B (polTotalToRaw_ofValidRaw A B _)
  right_inv raw := Subtype.ext (polTotalToRaw_ofValidRaw A B raw)

/-- `Primcodable` instance for `(polMinion A.toRelStruct B.toRelStruct).Total` via its raw
arity-and-table encoding (`main.tex:448`). -/
instance instPrimcodablePolTotal {sig : RelSig} (A B : FinRelStruct sig) :
    Primcodable (polMinion A.toRelStruct B.toRelStruct).Total :=
  let _ : Primcodable {p : ℕ × List ℕ // isValidPolRaw A B p = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_isValidPolRaw A B) (Primrec.const true))
  Primcodable.ofEquiv _ (polTotalEquivValidRaw A B)

/-- Reading the raw table encoding of a polymorphism is primitive recursive. -/
theorem primrec_polTotalToRaw {sig : RelSig} (A B : FinRelStruct sig) :
    Primrec (polTotalToRaw A B) := by
  let _ : Primcodable {p : ℕ × List ℕ // isValidPolRaw A B p = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_isValidPolRaw A B) (Primrec.const true))
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := polTotalEquivValidRaw A B))

end Papers.arxiv_2504_04639
