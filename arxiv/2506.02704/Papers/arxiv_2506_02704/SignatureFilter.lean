module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02704.ExactMatching

import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Ring

/-!
# Cartesian Forest Signature and `τ`-Filter (`arXiv:2506.02704`, §6)

This module formalizes Section 6 of Bastien Auvray, Julien David, Richard Groult, and
Thierry Lecroq, *Cartesian Forest Matching* (`arXiv:2506.02704`, `main.tex:635-675`).

## Main definitions

* `encodeSNEntry`, `encodeSNList`, `cfSignatureBits`, `bitsToNat`, `cfSignatureNat`
  (`main.tex:642-651`): bitstring and integer Cartesian Forest Signature built from `SN_F`.
* `tauFilter` (`main.tex:663-665`): the `τ`-bit filter extracted from the last `τ` entries
  of a linear representation `LN_x`.
* `metaAlgorithmFilteredPositions`, `metaAlgorithmFiltered` (`main.tex:667-668`): Rabin–Karp
  filtered exact Cartesian Forest Matching.

## Main results

* `cfSignatureBits_length_le` (`main.tex:640, 653`): every `m`-node Cartesian Forest has a
  signature of at most `3 * m` bits (and `≤ 3 * m - 2` for `m ≥ 1`), so
  `cfSignatureNat F < 2 ^ (3 * F.numNodes)`.
* `cfSignatureBits_injective` and `cfSignatureNat_injective_of_numNodes_eq`
  (`main.tex:636, 655`): the signature is a perfect hash (injective on bitstrings of all sizes,
  and injective as an integer on Cartesian Forests of any fixed size `m`).
* `metaAlgorithmFiltered_pd_eq_cfm` and `metaAlgorithmFiltered_sn_eq_cfm` (`main.tex:667-668`):
  filtering Algorithm 1 through `tauFilter` preserves exact CFM correctness with zero false
  negatives.
-/

public section

namespace Papers.arxiv_2506_02704

/-! ### Cartesian Forest Signature (`main.tex:642-655`) -/

/-- Bit-encoding of a single entry `v = SN_F[i]` (`main.tex:645-650`):
* `0` encodes as `[false]` (`0`);
* `v < 0` encodes as `[true, false]` (`10`) followed by `|v| - 1` `true` bits and `false`;
* `v > 0` encodes as `[true, true]` (`11`) followed by `|v| - 1` `true` bits and `false`. -/
def encodeSNEntry (v : ℤ) : List Bool :=
  if v = 0 then [false]
  else if v < 0 then [true, false] ++ List.replicate (v.natAbs - 1) true ++ [false]
  else [true, true] ++ List.replicate (v.natAbs - 1) true ++ [false]

/-- Bit-length of `encodeSNEntry v`. -/
theorem length_encodeSNEntry (v : ℤ) :
    (encodeSNEntry v).length = if v = 0 then 1 else 2 + v.natAbs := by
  unfold encodeSNEntry
  split_ifs with h0 hneg
  · simp
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    have : 1 ≤ v.natAbs := by omega
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    have : 1 ≤ v.natAbs := by omega
    omega

/-- Concatenated bitstring encoding of a Skipped-Number list (`main.tex:644`). -/
def encodeSNList (sn : List ℤ) : List Bool :=
  sn.flatMap encodeSNEntry

/-- Big-endian binary integer value of a bitstring (`main.tex:644`). -/
def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- Bitstring signature of a Cartesian Forest `F` (`main.tex:642-651`). -/
def cfSignatureBits (F : CartesianForest) : List Bool :=
  encodeSNList F.skippedNumber

/-- Integer signature (perfect hash) of a Cartesian Forest `F` (`main.tex:642-651`). -/
def cfSignatureNat (F : CartesianForest) : ℕ :=
  bitsToNat (cfSignatureBits F)

private theorem replicate_true_false_prefix_free :
    ∀ {a b : ℕ} {r₁ r₂ : List Bool},
      List.replicate a true ++ false :: r₁ = List.replicate b true ++ false :: r₂ →
      a = b ∧ r₁ = r₂
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, r₁, r₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have ⟨hab, hr⟩ := replicate_true_false_prefix_free h
    exact ⟨by omega, hr⟩

/-- `encodeSNEntry` is a prefix-free code over `ℤ`. -/
theorem encodeSNEntry_prefix_free {u v : ℤ} {r₁ r₂ : List Bool}
    (h : encodeSNEntry u ++ r₁ = encodeSNEntry v ++ r₂) : u = v ∧ r₁ = r₂ := by
  unfold encodeSNEntry at h
  split_ifs at h with hu0 hv0 hvneg huneg hv0' hvneg' hv0'' hvneg''
  · subst hu0; subst hv0; simpa using h
  · simp at h
  · simp at h
  · simp at h
  · simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      true_and] at h
    have ⟨habs, hr⟩ := replicate_true_false_prefix_free h
    have h1 : 1 ≤ u.natAbs := by omega
    have h2 : 1 ≤ v.natAbs := by omega
    exact ⟨by omega, hr⟩
  · simp at h
  · simp at h
  · simp at h
  · simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      true_and] at h
    have ⟨habs, hr⟩ := replicate_true_false_prefix_free h
    have h1 : 1 ≤ u.natAbs := by omega
    have h2 : 1 ≤ v.natAbs := by omega
    exact ⟨by omega, hr⟩

/-- `encodeSNList` is injective on all integer lists. -/
theorem encodeSNList_injective : Function.Injective encodeSNList := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons v vs =>
      simp only [encodeSNList, List.flatMap_nil, List.flatMap_cons] at h
      have hne : encodeSNEntry v ≠ [] := by
        unfold encodeSNEntry; split_ifs <;> simp
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 hne
  | cons u us ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      simp only [encodeSNList, List.flatMap_nil, List.flatMap_cons] at h
      have hne : encodeSNEntry u ≠ [] := by
        unfold encodeSNEntry; split_ifs <;> simp
      exact absurd (List.append_eq_nil_iff.mp h).1 hne
    | cons v vs =>
      simp only [encodeSNList, List.flatMap_cons] at h
      have ⟨huv, hrest⟩ := encodeSNEntry_prefix_free h
      subst huv
      exact congrArg (u :: ·) (ih hrest)

/-- Bitstring signatures are injective across all Cartesian Forests of any size. -/
theorem cfSignatureBits_injective : Function.Injective cfSignatureBits := by
  intro F G h
  have hsn : F.skippedNumber = G.skippedNumber := encodeSNList_injective h
  rw [CartesianForest.skippedNumber_eq, CartesianForest.skippedNumber_eq,
    skippedNumber_eq_iff, cartesianForest_canonicalSeq, cartesianForest_canonicalSeq] at hsn
  exact hsn

/-- Exact bit-length identity for `encodeSNList`. -/
theorem length_encodeSNList (l : List ℤ) :
    (encodeSNList l).length =
      l.length + (l.countP fun v => decide (v ≠ 0)) + (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp [encodeSNList]
  | cons v vs ih =>
    simp only [encodeSNList, List.flatMap_cons, List.length_append, length_encodeSNEntry,
      List.length_cons, List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases hv : v = 0
    · subst hv; simp; omega
    · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]; omega

/-- **Section 6 Bit-Length Bound (`main.tex:640, 653`)**: a Cartesian Forest with `m` nodes
has a signature of at most `3 * m` bits. -/
theorem cfSignatureBits_length_le (F : CartesianForest) :
    (cfSignatureBits F).length ≤ 3 * F.numNodes := by
  rw [cfSignatureBits, length_encodeSNList, CartesianForest.length_skippedNumber,
    CartesianForest.skippedNumber_eq]
  have hcnt : (skippedNumber F.canonicalSeq).countP (fun v => decide (v ≠ 0)) ≤ F.numNodes := by
    calc (skippedNumber F.canonicalSeq).countP (fun v => decide (v ≠ 0))
        ≤ (skippedNumber F.canonicalSeq).length := List.countP_le_length
      _ = F.numNodes := by simp
  have hsum : ((skippedNumber F.canonicalSeq).map Int.natAbs).sum ≤ F.numNodes := by
    simpa using sum_abs_skippedNumber_le F.canonicalSeq
  omega

/-- Sharp bit-length bound: for any nonempty Cartesian Forest (`1 ≤ F.numNodes`), the
signature uses at most `3 * F.numNodes - 2` bits. -/
theorem cfSignatureBits_length_le_sharp (F : CartesianForest) (hF : 1 ≤ F.numNodes) :
    (cfSignatureBits F).length ≤ 3 * F.numNodes - 2 := by
  rw [cfSignatureBits, length_encodeSNList, CartesianForest.length_skippedNumber,
    CartesianForest.skippedNumber_eq]
  have hne : F.canonicalSeq ≠ [] := by
    intro h
    have := F.length_canonicalSeq
    rw [h] at this; simp at this; omega
  have hsum : ((skippedNumber F.canonicalSeq).map Int.natAbs).sum ≤ F.numNodes - 1 := by
    simpa using sum_abs_skippedNumber_le_pred hne
  have h0_pos : 0 < (skippedNumber F.canonicalSeq).length := by simp; omega
  have hhead : (skippedNumber F.canonicalSeq)[0]'h0_pos = 0 := by
    rw [skippedNumber_getElem]
    exact skippedNumberAt_zero F.canonicalSeq (by simp; omega)
  have hcnt : (skippedNumber F.canonicalSeq).countP (fun v => decide (v ≠ 0)) ≤ F.numNodes - 1 := by
    cases hsn : skippedNumber F.canonicalSeq with
    | nil => rw [hsn] at h0_pos; simp at h0_pos
    | cons a as =>
      have hhead' : a = 0 := by simpa [hsn] using hhead
      subst hhead'
      have hlen : as.length + 1 = F.numNodes := by
        have := congrArg List.length hsn
        simp only [length_skippedNumber, CartesianForest.length_canonicalSeq,
          List.length_cons] at this
        omega
      simp only [List.countP_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      exact le_trans List.countP_le_length (by omega)
  omega

/-! ### Big-Endian Integer Properties and Perfect-Hash Injectivity (`main.tex:636, 655`) -/

private theorem foldl_bits_shift (acc : ℕ) (bs : List Bool) :
    bs.foldl (fun a b => 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ bs.length + bitsToNat bs := by
  induction bs generalizing acc with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.foldl_cons, List.length_cons]
    rw [ih (2 * acc + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
    have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    cases b <;> simp <;> ring

/-- Cons equation for `bitsToNat`. -/
theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs := by
  simpa [bitsToNat] using foldl_bits_shift (if b then 1 else 0) bs

/-- `bitsToNat bs < 2 ^ bs.length`. -/
theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    rw [bitsToNat_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Every `m`-node Cartesian Forest signature fits in `3 * m` bits:
`cfSignatureNat F < 2 ^ (3 * m)`. -/
theorem cfSignatureNat_lt_two_pow (F : CartesianForest) :
    cfSignatureNat F < 2 ^ (3 * F.numNodes) := by
  calc
    cfSignatureNat F < 2 ^ (cfSignatureBits F).length := bitsToNat_lt_two_pow _
    _ ≤ 2 ^ (3 * F.numNodes) :=
      Nat.pow_le_pow_right (by omega) (cfSignatureBits_length_le F)

/-- Strip leading `false` bits from a bitstring. -/
private def stripLeadingFalse (bs : List Bool) : List Bool :=
  bs.dropWhile (fun b => !b)

private theorem bitsToNat_stripLeadingFalse (bs : List Bool) :
    bitsToNat (stripLeadingFalse bs) = bitsToNat bs := by
  induction bs with
  | nil => simp [stripLeadingFalse]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [stripLeadingFalse, List.dropWhile_cons, Bool.not_false, ↓reduceIte]
      rw [bitsToNat_cons]
      simpa [stripLeadingFalse] using ih
    | true =>
      simp [stripLeadingFalse]

private theorem bitsToNat_eq_iff_strip (b₁ b₂ : List Bool) :
    bitsToNat b₁ = bitsToNat b₂ ↔ stripLeadingFalse b₁ = stripLeadingFalse b₂ := by
  have hinj : ∀ (u v : List Bool),
      (∀ t, u ≠ false :: t) → (∀ t, v ≠ false :: t) → bitsToNat u = bitsToNat v → u = v := by
    intro u
    induction u with
    | nil =>
      intro v _ hv h
      cases v with
      | nil => rfl
      | cons b vs =>
        cases b with
        | false => exact absurd rfl (hv vs)
        | true =>
          rw [bitsToNat_cons] at h
          simp only [bitsToNat, List.foldl_nil, ↓reduceIte, one_mul] at h
          have : 0 < 2 ^ vs.length := Nat.two_pow_pos vs.length
          omega
    | cons a us ih =>
      intro v hu hv h
      cases a with
      | false => exact absurd rfl (hu us)
      | true =>
        cases v with
        | nil =>
          rw [bitsToNat_cons] at h
          simp only [bitsToNat, List.foldl_nil, ↓reduceIte, one_mul] at h
          have : 0 < 2 ^ us.length := Nat.two_pow_pos us.length
          omega
        | cons b vs =>
          cases b with
          | false => exact absurd rfl (hv vs)
          | true =>
            have hlen : us.length = vs.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h1 := bitsToNat_lt_two_pow (true :: us)
                have h2 : 2 ^ vs.length ≤ bitsToNat (true :: vs) := by
                  rw [bitsToNat_cons]; simp
                have h3 : 2 ^ (us.length + 1) ≤ 2 ^ vs.length :=
                  Nat.pow_le_pow_right (by omega) hlt
                simp only [List.length_cons] at h1
                omega
              · have h1 := bitsToNat_lt_two_pow (true :: vs)
                have h2 : 2 ^ us.length ≤ bitsToNat (true :: us) := by
                  rw [bitsToNat_cons]; simp
                have h3 : 2 ^ (vs.length + 1) ≤ 2 ^ us.length :=
                  Nat.pow_le_pow_right (by omega) hgt
                simp only [List.length_cons] at h1
                omega
            rw [bitsToNat_cons, bitsToNat_cons, hlen] at h
            simp only [↓reduceIte, one_mul, Nat.add_left_cancel_iff] at h
            have heq_len : ∀ (k : ℕ) (x y : List Bool),
                x.length = k → y.length = k → bitsToNat x = bitsToNat y → x = y := by
              intro k
              induction k with
              | zero =>
                intro x y hx hy _
                rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy]
              | succ k ihk =>
                intro x y hx hy hxy
                cases x with
                | nil => simp at hx
                | cons bx xs =>
                  cases y with
                  | nil => simp at hy
                  | cons by_ ys =>
                    have hxs : xs.length = k := by simp at hx; omega
                    have hys : ys.length = k := by simp at hy; omega
                    rw [bitsToNat_cons, bitsToNat_cons, hxs, hys] at hxy
                    have hbx := bitsToNat_lt_two_pow xs
                    have hby := bitsToNat_lt_two_pow ys
                    rw [hxs] at hbx; rw [hys] at hby
                    have hbe : bx = by_ := by
                      cases bx <;> cases by_ <;> simp at hxy ⊢ <;> omega
                    subst hbe
                    have htail : bitsToNat xs = bitsToNat ys := by
                      cases bx <;> simp at hxy <;> omega
                    exact congrArg (bx :: ·) (ihk xs ys hxs hys htail)
            exact congrArg (true :: ·) (heq_len vs.length us vs hlen rfl h)
  have hno_false : ∀ bs t, stripLeadingFalse bs ≠ false :: t := by
    intro bs
    induction bs with
    | nil => intro t; simp [stripLeadingFalse]
    | cons b bs ih =>
      intro t
      cases b with
      | false => simpa [stripLeadingFalse] using ih t
      | true => simp [stripLeadingFalse]
  constructor
  · intro h
    apply hinj _ _ (hno_false b₁) (hno_false b₂)
    rw [bitsToNat_stripLeadingFalse, bitsToNat_stripLeadingFalse, h]
  · intro h
    rw [← bitsToNat_stripLeadingFalse b₁, ← bitsToNat_stripLeadingFalse b₂, h]

private theorem stripLeadingFalse_encodeSNList (l : List ℤ) :
    stripLeadingFalse (encodeSNList l) = encodeSNList (l.dropWhile (fun v => decide (v = 0))) := by
  induction l with
  | nil => simp [stripLeadingFalse, encodeSNList]
  | cons v vs ih =>
    by_cases hv : v = 0
    · subst hv
      simpa [encodeSNList, encodeSNEntry, stripLeadingFalse] using ih
    · simp only [List.dropWhile_cons, hv, decide_false, Bool.false_eq_true, ↓reduceIte,
        encodeSNList, List.flatMap_cons]
      have hhead : ∃ rest, encodeSNEntry v = true :: rest := by
        unfold encodeSNEntry
        split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      rcases hhead with ⟨rest, hrest⟩
      rw [hrest]
      simp [stripLeadingFalse]

/-- **Section 6 Perfect Hash Theorem (`main.tex:636, 655`)**: for any fixed size `m`, the
integer signature `cfSignatureNat` is injective on `m`-node Cartesian Forests. -/
theorem cfSignatureNat_injective_of_numNodes_eq {F G : CartesianForest}
    (hlen : F.numNodes = G.numNodes) (hsig : cfSignatureNat F = cfSignatureNat G) :
    F = G := by
  have hstrip : stripLeadingFalse (cfSignatureBits F) = stripLeadingFalse (cfSignatureBits G) :=
    (bitsToNat_eq_iff_strip _ _).mp hsig
  simp only [cfSignatureBits, stripLeadingFalse_encodeSNList] at hstrip
  have hdrop : F.skippedNumber.dropWhile (fun v => decide (v = 0)) =
      G.skippedNumber.dropWhile (fun v => decide (v = 0)) :=
    encodeSNList_injective hstrip
  have hsplit1 := List.takeWhile_append_dropWhile (p := fun v : ℤ => decide (v = 0))
    (l := F.skippedNumber)
  have hsplit2 := List.takeWhile_append_dropWhile (p := fun v : ℤ => decide (v = 0))
    (l := G.skippedNumber)
  have hlen_tw : (F.skippedNumber.takeWhile (fun v => decide (v = 0))).length =
      (G.skippedNumber.takeWhile (fun v => decide (v = 0))).length := by
    have h1 := congrArg List.length hsplit1
    have h2 := congrArg List.length hsplit2
    simp only [List.length_append, CartesianForest.length_skippedNumber] at h1 h2
    rw [hdrop] at h1
    omega
  have htw_eq : F.skippedNumber.takeWhile (fun v => decide (v = 0)) =
      G.skippedNumber.takeWhile (fun v => decide (v = 0)) := by
    refine List.ext_getElem hlen_tw ?_
    intro i hi1 hi2
    have h1 := of_decide_eq_true
      (List.mem_takeWhile_imp (p := fun v : ℤ => decide (v = 0)) (List.getElem_mem hi1))
    have h2 := of_decide_eq_true
      (List.mem_takeWhile_imp (p := fun v : ℤ => decide (v = 0)) (List.getElem_mem hi2))
    rw [h1, h2]
  have hsn : F.skippedNumber = G.skippedNumber := by
    rw [← hsplit1, ← hsplit2, htw_eq, hdrop]
  rw [CartesianForest.skippedNumber_eq, CartesianForest.skippedNumber_eq,
    skippedNumber_eq_iff, cartesianForest_canonicalSeq, cartesianForest_canonicalSeq] at hsn
  exact hsn

/-! ### Cartesian Forest `τ`-Filter and Filtered Exact Matching (`main.tex:662-674`) -/

/-- The `τ`-filter `Fil_x` (`main.tex:663-665`): a sequence of `τ` bits (for `τ ≤ ln.length`)
where bit `i` is `false` (`0`) if `LN_x[m - τ + i] = 0` and `true` (`1`) otherwise. -/
def tauFilter (τ : ℕ) (ln : List ℤ) : List Bool :=
  (ln.drop (ln.length - τ)).map (fun v => decide (v ≠ 0))

/-- Length of `tauFilter τ ln` equals `τ` whenever `τ ≤ ln.length`. -/
theorem length_tauFilter {τ : ℕ} {ln : List ℤ} (hτ : τ ≤ ln.length) :
    (tauFilter τ ln).length = τ := by
  simp only [tauFilter, List.length_map, List.length_drop]
  omega

/-- Entrywise characterization of `tauFilter τ ln` matching `main.tex:664`. -/
theorem tauFilter_getElem {τ : ℕ} {ln : List ℤ} (hτ : τ ≤ ln.length) (i : ℕ)
    (hi : i < (tauFilter τ ln).length) :
    (tauFilter τ ln)[i] = decide (ln[ln.length - τ + i]'(by
      rw [length_tauFilter hτ] at hi; omega) ≠ 0) := by
  simp [tauFilter]

/-- Equivalent Cartesian Forests produce identical `τ`-filters under both `PD` and `SN`. -/
theorem tauFilter_eq_of_cfEquiv {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x : List α} {y : List β} (τ : ℕ) (h : CartesianForestEquiv x y) :
    tauFilter τ (parentDistance x) = tauFilter τ (parentDistance y) ∧
    tauFilter τ (skippedNumber x) = tauFilter τ (skippedNumber y) := by
  have hcf : cartesianForest x = cartesianForest y := (cartesianForestEquiv_iff x y).mp h
  have hpd : parentDistance x = parentDistance y := (parentDistance_eq_iff x y).mpr hcf
  have hsn : skippedNumber x = skippedNumber y := (skippedNumber_eq_iff x y).mpr hcf
  exact ⟨congrArg (tauFilter τ) hpd, congrArg (tauFilter τ) hsn⟩

/-- Rabin–Karp `τ`-filtered adaptation of Algorithm 1 (`main.tex:667-668`): checks
`LN_p = LN_x` only when `Fil_p = Fil_x`. -/
def metaAlgorithmFilteredPositions {α β : Type*}
    (τ : ℕ) (lnA : List α → List ℤ) (lnB : List β → List ℤ)
    (p : List α) (t : List β) : List ℕ :=
  if p.length ≤ t.length then
    let lnp := lnA p
    let filp := tauFilter τ lnp
    (List.range (t.length - p.length + 1)).filterMap fun j =>
      let lnx := lnB (factor t j p.length)
      if filp = tauFilter τ lnx ∧ lnp = lnx then some (j + 1) else none
  else []

/-- Occurrence count returned by the `τ`-filtered Algorithm 1. -/
def metaAlgorithmFiltered {α β : Type*}
    (τ : ℕ) (lnA : List α → List ℤ) (lnB : List β → List ℤ)
    (p : List α) (t : List β) : ℕ :=
  (metaAlgorithmFilteredPositions τ lnA lnB p t).length

/-- Filtered Algorithm 1 produces identical results to unfiltered Algorithm 1 for any linear
representation (zero false negatives and zero false positives). -/
theorem metaAlgorithmFiltered_eq_metaAlgorithm {α β : Type*}
    (τ : ℕ) (lnA : List α → List ℤ) (lnB : List β → List ℤ) (p : List α) (t : List β) :
    metaAlgorithmFilteredPositions τ lnA lnB p t = metaAlgorithmPositions lnA lnB p t ∧
      metaAlgorithmFiltered τ lnA lnB p t = metaAlgorithm lnA lnB p t := by
  have hpos :
      metaAlgorithmFilteredPositions τ lnA lnB p t = metaAlgorithmPositions lnA lnB p t := by
    by_cases hle : p.length ≤ t.length
    · rw [metaAlgorithmPositions_of_le lnA lnB hle]
      simp only [metaAlgorithmFilteredPositions, hle, ↓reduceIte]
      refine List.filterMap_congr fun j _ => ?_
      have hiff : (tauFilter τ (lnA p) = tauFilter τ (lnB (factor t j p.length)) ∧
          lnA p = lnB (factor t j p.length)) ↔
          lnA p = lnB (factor t j p.length) :=
        ⟨fun h => h.2, fun h => ⟨congrArg (tauFilter τ) h, h⟩⟩
      simp [hiff]
    · have hgt : t.length < p.length := by omega
      rw [metaAlgorithmPositions_of_gt lnA lnB hgt]
      simp only [metaAlgorithmFilteredPositions, hle, ↓reduceIte]
  exact ⟨hpos, by rw [metaAlgorithm_eq_length, metaAlgorithmFiltered, hpos]⟩

/-- The `τ`-filtered Algorithm 1 using `PD` or `SN` solves the exact CFM problem
(`main.tex:667-673`). -/
theorem metaAlgorithmFiltered_solves_cfm {α β : Type*} [LinearOrder α] [LinearOrder β]
    (τ : ℕ) (p : List α) (t : List β) :
    metaAlgorithmFilteredPositions τ parentDistance parentDistance p t = cfmOccurrences p t ∧
    metaAlgorithmFiltered τ parentDistance parentDistance p t = cfmCount p t ∧
    metaAlgorithmFilteredPositions τ skippedNumber skippedNumber p t = cfmOccurrences p t ∧
    metaAlgorithmFiltered τ skippedNumber skippedNumber p t = cfmCount p t := by
  have h1 := metaAlgorithmFiltered_eq_metaAlgorithm τ parentDistance parentDistance p t
  have h2 := metaAlgorithmFiltered_eq_metaAlgorithm τ skippedNumber skippedNumber p t
  have hpd := proposition_metaAlgorithm_pd p t
  have hsn := proposition_metaAlgorithm_sn p t
  exact ⟨h1.1.trans hpd.1, h1.2.trans hpd.2, h2.1.trans hsn.1, h2.2.trans hsn.2⟩

end Papers.arxiv_2506_02704
