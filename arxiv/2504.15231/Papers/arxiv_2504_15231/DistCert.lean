module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, San Ling,
   Gyanendra K. Verma, "Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted Codes",
   arXiv:2504.15231 (v2), https://arxiv.org/abs/2504.15231v2, DOI:
   https://doi.org/10.3934/amc.2026036. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15231.CodeCert

/-!
# Minimum Hamming Distance Certificate Checkers (`arXiv:2504.15231v2`, Section 6)

Kernel-decidable Hamming-weight lower and upper bound certificate checkers on `List (List A)`
generator matrices, supporting single-basis exhaustive span checks (`hammingMinDist_oneMatrix`),
disjoint-information-set pair checks (`hammingMinDist_twoDisjoint`), three-cover pair checks
(`hammingMinDist_threeCover`), disjoint-information-set triple-nonpivot checks
(`hammingMinDist_twoDisjointTriple`, `hammingMinDist_twoDisjointTriple_of_le_eight`), and
seven-basis covering pair checks (`hammingMinDist_sevenCover5`) for Section 6.

## Main declarations

* `Papers.arxiv_2504_15231.hammingMinDist_oneMatrix`,
  `Papers.arxiv_2504_15231.hammingMinDist_twoDisjoint`,
  `Papers.arxiv_2504_15231.hammingMinDist_threeCover`,
  `Papers.arxiv_2504_15231.hammingMinDist_twoDisjointTriple`,
  `Papers.arxiv_2504_15231.hammingMinDist_twoDisjointTriple_of_le_eight`,
  `Papers.arxiv_2504_15231.hammingMinDist_sevenCover5`: certified minimum Hamming distance
  theorems for linear codes `E : LinearCode F (Fin n)`.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset TauCeti

/-! ### Computational weight and linear-combination checkers -/

/-- Hamming weight of a list relative to a nonzero predicate `isNz`. -/
@[expose] def listWeightA {A : Type*} (isNz : A → Bool) (xs : List A) : ℕ :=
  xs.foldr (fun x acc ↦ if isNz x then acc + 1 else acc) 0

/-- Check whether `xs` has at least `k` entries satisfying `isNz`. -/
@[expose] def hasAtLeastK {A : Type*} (isNz : A → Bool) : ℕ → List A → Bool
  | 0, _ => true
  | _, [] => false
  | k + 1, x :: xs => if isNz x then hasAtLeastK isNz k xs else hasAtLeastK isNz (k + 1) xs

/-- Exhaustively check `k ≤ wt (acc + ∑ c_j r_j)` over all combinations of `rs` with entries in
`allA`. -/
@[expose] def checkAllComb {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (allA : List A) (d : ℕ) : List A → List (List A) → Bool
  | acc, [] => hasAtLeastK isNz d acc
  | acc, r :: rs =>
      allA.all fun a ↦ checkAllComb isNz addA mulA allA d (listMulAdd addA mulA a acc r) rs

/-- Exhaustively check `d ≤ wt (∑ c_j G_j)` for every nonzero coefficient tuple over `allA`. -/
@[expose] def checkMonicSpan {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (allA : List A) (d : ℕ) : List (List A) → Bool
  | [] => true
  | r :: rs => checkAllComb isNz addA mulA allA d r rs && checkMonicSpan isNz addA mulA allA d rs

/-- Check `d ≤ wt (r0 + a * r1)` for every nonzero scalar `a ∈ nzA`. -/
@[expose] def checkPairRow {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (d : ℕ) (r0 r1 : List A) : Bool :=
  nzA.all fun a ↦ hasAtLeastK isNz d (listMulAdd addA mulA a r0 r1)

/-- Check `d ≤ wt (r_i)` and `d ≤ wt (r_i + a * r_j)` for all `i < j` and `a ∈ nzA`. -/
@[expose] def checkRowsPair {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (d : ℕ) : List (List A) → Bool
  | [] => true
  | r :: rs => hasAtLeastK isNz d r && rs.all (checkPairRow isNz addA mulA nzA d r) &&
      checkRowsPair isNz addA mulA nzA d rs

/-- Extract columns `cols` from every row of `G`. -/
@[expose] def sliceCols {A : Type*} (z : A) (cols : List ℕ) (G : List (List A)) :
    List (List A) :=
  G.map fun r ↦ cols.map fun c ↦ r.getD c z

/-- Check that `nonPivs` has no duplicates, has entries `< n`, and is disjoint from `piv`. -/
@[expose] def checkNonPivs (n : ℕ) (nonPivs piv : List ℕ) : Bool :=
  decide nonPivs.Nodup && nonPivs.all fun x ↦ decide (x < n) && !(x ∈ piv)

/-- Check `k ≤ wt (part + b * r2)` for every `r2 ∈ rs` and `b ∈ nzA`. -/
@[expose] def checkTripleTwo {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) (part : List A) : List (List A) → Bool
  | [] => true
  | r2 :: rs => nzA.all (fun b ↦ hasAtLeastK isNz k (listMulAdd addA mulA b part r2)) &&
      checkTripleTwo isNz addA mulA nzA k part rs

/-- Check `k ≤ wt (r0 + a * r1 + b * r2)` for `r1 < r2` in `rs` and `a, b ∈ nzA`. -/
@[expose] def checkTripleWith {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) (r0 : List A) : List (List A) → Bool
  | [] => true
  | r1 :: rs =>
      nzA.all (fun a ↦ checkTripleTwo isNz addA mulA nzA k (listMulAdd addA mulA a r0 r1) rs) &&
        checkTripleWith isNz addA mulA nzA k r0 rs

/-- Check `k ≤ wt (r0 + a * r1 + b * r2)` for all `r0 < r1 < r2` in `rows` and `a, b ∈ nzA`. -/
@[expose] def checkTripleRows {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) : List (List A) → Bool
  | [] => true
  | r0 :: rs => checkTripleWith isNz addA mulA nzA k r0 rs &&
      checkTripleRows isNz addA mulA nzA k rs

/-- Cons composition lemma for `checkTripleRows`. -/
theorem checkTripleRows_cons {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) (r0 : List A) (rs : List (List A))
    (h0 : checkTripleWith isNz addA mulA nzA k r0 rs = true)
    (h1 : checkTripleRows isNz addA mulA nzA k rs = true) :
    checkTripleRows isNz addA mulA nzA k (r0 :: rs) = true := by
  simp only [checkTripleRows, Bool.and_eq_true]; exact ⟨h0, h1⟩

/-- Verify that a list of `(G, piv)` pairs all have `k` length-`n` rows, satisfy `checkPivRows`,
and satisfy `checkRowsPair` for distance `d`. -/
@[expose] def checkBasesPair {A : Type*} [DecidableEq A] (z u1 : A) (isNz : A → Bool)
    (addA mulA : A → A → A) (nzA : List A) (n k d : ℕ) :
    List (List (List A)) → List (List ℕ) → Bool
  | [], [] => true
  | G :: Gs, p :: ps =>
      decide (G.length = k) && checkRowsLen n G && checkPivRows z u1 n G p &&
        checkRowsPair isNz addA mulA nzA d G && checkBasesPair z u1 isNz addA mulA nzA n k d Gs ps
  | _, _ => false

/-- Base case lemma for `checkBasesPair`. -/
theorem checkBasesPair_nil {A : Type*} [DecidableEq A] (z u1 : A) (isNz : A → Bool)
    (addA mulA : A → A → A) (nzA : List A) (n k d : ℕ) :
    checkBasesPair z u1 isNz addA mulA nzA n k d [] [] = true := rfl

/-- Cons composition lemma for `checkBasesPair`. -/
theorem checkBasesPair_cons {A : Type*} [DecidableEq A] (z u1 : A) (isNz : A → Bool)
    (addA mulA : A → A → A) (nzA : List A) (n k d : ℕ)
    (G : List (List A)) (Gs : List (List (List A))) (p : List ℕ) (ps : List (List ℕ))
    (hlen : G.length = k) (hrows : checkRowsLen n G = true)
    (hpiv : checkPivRows z u1 n G p = true)
    (hpair : checkRowsPair isNz addA mulA nzA d G = true)
    (htail : checkBasesPair z u1 isNz addA mulA nzA n k d Gs ps = true) :
    checkBasesPair z u1 isNz addA mulA nzA n k d (G :: Gs) (p :: ps) = true := by
  simp only [checkBasesPair, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hlen, hrows⟩, hpiv⟩, hpair⟩, htail⟩

/-- Check that each coordinate `x < n` appears in at most `bound` pivot lists among `0..B-1`. -/
@[expose] def checkPivCoverLe (n B bound : ℕ) (pivs : List (List ℕ)) : Bool :=
  (List.range n).all fun x ↦
    decide (((List.finRange B).filter fun b ↦ decide (x ∈ pivs.getD b.1 [])).length ≤ bound)

/-! ### Weight and combinatorial soundness lemmas -/

private lemma listWeightA_eq_hammingNorm {F A : Type*} [Zero F] [DecidableEq F]
    (z : A) (dec : A → F) (isNz : A → Bool) (hdec0 : dec z = 0)
    (hdec_inj : Function.Injective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z) :
    ∀ (n : ℕ) (xs : List A), xs.length = n →
      hammingNorm (listVec z dec n xs) = listWeightA isNz xs
  | 0, [], _ => by simp [hammingNorm, listWeightA]
  | n + 1, x :: xs, hxs => by
      have ih := listWeightA_eq_hammingNorm z dec isNz hdec0 hdec_inj hisNz n xs
        (by simpa using hxs)
      have hcard : ∀ (m : ℕ) (f : Fin m → F), hammingNorm f =
          ∑ i : Fin m, if f i ≠ 0 then 1 else 0 := fun m f ↦ by
        simp [hammingNorm, Finset.card_filter]
      rw [hcard (n + 1), Fin.sum_univ_succ]
      simp only [listVec_apply, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, listWeightA, List.foldr_cons]
      have hne : dec x ≠ 0 ↔ isNz x = true := by
        rw [hisNz]; exact ⟨fun h hz ↦ h (hz ▸ hdec0), fun h hd ↦ h (hdec_inj (hd.trans hdec0.symm))⟩
      have htail : (∑ j : Fin n, if dec (xs.getD j.1 z) ≠ 0 then 1 else 0) =
          listWeightA isNz xs := by
        have hc := hcard n (listVec z dec n xs)
        simp only [listVec_apply] at hc; exact hc.symm.trans ih
      rw [htail]
      by_cases hx : isNz x = true
      · have hx' : dec x ≠ 0 := hne.mpr hx
        split_ifs
        change 1 + listWeightA isNz xs = listWeightA isNz xs + 1; omega
      · have hxf : dec x = 0 := by by_contra h0; exact hx (hne.mp h0)
        simp only [hxf, ne_eq, not_true_eq_false, ↓reduceIte, hx, Bool.false_eq_true, zero_add]
        rfl

private lemma hasAtLeastK_iff {A : Type*} (isNz : A → Bool) :
    ∀ (k : ℕ) (xs : List A), hasAtLeastK isNz k xs = true ↔ k ≤ listWeightA isNz xs
  | 0, _ => by simp [hasAtLeastK]
  | _ + 1, [] => by simp [hasAtLeastK, listWeightA]
  | k + 1, x :: xs => by
    simp only [hasAtLeastK, listWeightA, List.foldr_cons]
    split_ifs with hx
    · have ih := hasAtLeastK_iff isNz k xs
      change hasAtLeastK isNz k xs = true ↔ k + 1 ≤ listWeightA isNz xs + 1
      rw [ih]; omega
    · exact hasAtLeastK_iff isNz (k + 1) xs

private lemma listWeightA_map {A : Type*} (isNz : A → Bool) {ι : Type*} (l : List ι) (f : ι → A) :
    listWeightA isNz (l.map f) = (l.filter fun x ↦ isNz (f x)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listWeightA, List.foldr_cons, List.filter_cons]
    split_ifs <;> simpa [listWeightA] using ih

private lemma listWeightA_sub_le {A : Type*} (isNz : A → Bool) {ι : Type*}
    (l lsub : List ι) (hnodup : lsub.Nodup) (hsub : ∀ x ∈ lsub, x ∈ l) (u : ι → A) :
    listWeightA isNz (lsub.map u) ≤ listWeightA isNz (l.map u) := by
  classical
  rw [listWeightA_map, listWeightA_map, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (List.toFinset_card_le _)
  simp only [List.mem_toFinset, List.mem_filter] at hx ⊢
  exact ⟨hsub x hx.1, hx.2⟩

private def pivFunOf {A : Type*} [DecidableEq A] (z u1 : A) {n k : ℕ}
    (G : List (List A)) (hGl : G.length = k) (piv : List ℕ)
    (hpiv : checkPivRows z u1 n G piv = true) : Fin k → Fin n := fun j ↦
  ⟨piv[j.1]'((checkPivRows_piv_lt z u1 G piv hpiv).1 ▸ hGl.symm ▸ j.2),
   (checkPivRows_piv_lt z u1 G piv hpiv).2
     ⟨j.1, (checkPivRows_piv_lt z u1 G piv hpiv).1 ▸ hGl.symm ▸ j.2⟩⟩

private lemma listVec_pivFunOf {F A : Type*} [Field F] [DecidableEq A]
    (z u1 : A) (dec : A → F) (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) {n : ℕ}
    (G : List (List A)) (piv : List ℕ) (hpiv : checkPivRows z u1 n G piv = true)
    (j j' : Fin G.length) :
    listVec z dec n G[j.1] (pivFunOf z u1 G rfl piv hpiv j') = if j = j' then (1 : F) else 0 := by
  rw [listVec_apply]; dsimp [pivFunOf]
  rw [checkPivRows_pivFun z u1 G piv hpiv j j']
  split_ifs <;> simp [hdec0, hdec1]

private lemma pivFunOf_mem {A : Type*} [DecidableEq A] (z u1 : A) {n k : ℕ}
    (G : List (List A)) (hGl : G.length = k) (piv : List ℕ)
    (hpiv : checkPivRows z u1 n G piv = true) (j : Fin k) :
    (pivFunOf z u1 G hGl piv hpiv j).1 ∈ piv :=
  List.getElem_mem _

private lemma pivFunInj_of_checkPivRows {F A : Type*} [Field F] [DecidableEq A]
    (z u1 : A) (dec : A → F) (hdec0 : dec z = 0) (hdec1 : dec u1 = 1)
    {n k : ℕ} (G : List (List A)) (hGl : G.length = k) (piv : List ℕ)
    (hpiv : checkPivRows z u1 n G piv = true) :
    Function.Injective (pivFunOf z u1 G hGl piv hpiv) := by
  intro i j hij
  by_contra hne
  have hi := checkPivRows_pivFun z u1 G piv hpiv ⟨i.1, hGl ▸ i.2⟩ ⟨i.1, hGl ▸ i.2⟩
  have hj := checkPivRows_pivFun z u1 G piv hpiv ⟨i.1, hGl ▸ i.2⟩ ⟨j.1, hGl ▸ j.2⟩
  dsimp only at hi hj
  have heq_p : piv[i.1]'((checkPivRows_piv_lt z u1 G piv hpiv).1 ▸ hGl.symm ▸ i.2) =
      piv[j.1]'((checkPivRows_piv_lt z u1 G piv hpiv).1 ▸ hGl.symm ▸ j.2) := congrArg Fin.val hij
  have hne_fin : (⟨i.1, hGl ▸ i.2⟩ : Fin G.length) ≠ ⟨j.1, hGl ▸ j.2⟩ := fun h ↦
    hne (Fin.ext (Fin.mk.inj h))
  split_ifs at hi with h_ii
  · split_ifs at hj with h_ij
    · exact absurd h_ij hne_fin
    · rw [← heq_p, hi] at hj
      exact one_ne_zero (hdec1.symm.trans ((congrArg dec hj).trans hdec0))
  · exact absurd rfl h_ii

private lemma disjoint_pivFunOf_mem {A : Type*} [DecidableEq A] (z u1 : A) {n k : ℕ}
    {G0 G1 : List (List A)} (hG0_len : G0.length = k) (hG1_len : G1.length = k)
    {piv0 piv1 : List ℕ} (hpiv0 : checkPivRows z u1 n G0 piv0 = true)
    (hpiv1 : checkPivRows z u1 n G1 piv1 = true)
    (hdisj : piv0.all (fun p ↦ !(p ∈ piv1)) = true) {a b : Fin k}
    (hab : pivFunOf z u1 G0 hG0_len piv0 hpiv0 a = pivFunOf z u1 G1 hG1_len piv1 hpiv1 b) :
    False := by
  have hmem := List.all_eq_true.mp hdisj _ (pivFunOf_mem z u1 G0 hG0_len piv0 hpiv0 a)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hmem
  exact hmem ((congrArg Fin.val hab).symm ▸ pivFunOf_mem z u1 G1 hG1_len piv1 hpiv1 b)

private lemma checkAllComb_spec {F A : Type*} [Field F] [DecidableEq F]
    (z : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (allA : List A)
    (hdec0 : dec z = 0) (hdec_inj : Function.Injective dec) (hdec_surj : Function.Surjective dec)
    (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hallA : ∀ a : A, a ∈ allA)
    {n d : ℕ} :
    ∀ (rs : List (List A)) (acc : List A),
      acc.length = n → (∀ r ∈ rs, r.length = n) →
      checkAllComb isNz addA mulA allA d acc rs = true →
      ∀ c : Fin rs.length → F,
        d ≤ hammingNorm (listVec z dec n acc + ∑ j : Fin rs.length, c j • listVec z dec n rs[j.1])
  | [], acc, hacc, _, hcert, _ => by
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [listWeightA_eq_hammingNorm z dec isNz hdec0 hdec_inj hisNz n acc hacc]
      exact (hasAtLeastK_iff isNz d acc).mp hcert
  | r :: rs, acc, hacc, hrs, hcert, c => by
      obtain ⟨a, ha⟩ := hdec_surj (c 0)
      let acc' := listMulAdd addA mulA a acc r
      have hspec := listMulAdd_spec z dec addA mulA hdec_add hdec_mul a n acc r hacc
        (hrs r List.mem_cons_self)
      have ih := checkAllComb_spec z dec isNz addA mulA allA hdec0 hdec_inj hdec_surj hisNz
        hdec_add hdec_mul hallA rs acc' hspec.1 (fun s hs ↦ hrs s (List.mem_cons_of_mem _ hs))
        (List.all_eq_true.mp hcert a (hallA a)) (Fin.tail c)
      have hsum : listVec z dec n acc +
          ∑ j : Fin (r :: rs).length, c j • listVec z dec n (r :: rs)[j.1] =
          listVec z dec n acc' + ∑ j : Fin rs.length, Fin.tail c j • listVec z dec n rs[j.1] := by
        change listVec z dec n acc +
            ∑ j : Fin (rs.length + 1), c j • listVec z dec n (r :: rs)[j.1] = _
        rw [Fin.sum_univ_succ, ← add_assoc, hspec.2, ha]; rfl
      rwa [hsum]

private lemma checkMonicSpan_spec {F A : Type*} [Field F] [DecidableEq F]
    (z : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (allA : List A)
    (hdec0 : dec z = 0) (hdec_inj : Function.Injective dec) (hdec_surj : Function.Surjective dec)
    (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hallA : ∀ a : A, a ∈ allA)
    {n d : ℕ} :
    ∀ (G : List (List A)), (∀ r ∈ G, r.length = n) →
      checkMonicSpan isNz addA mulA allA d G = true →
      ∀ (c : Fin G.length → F), (∃ j, c j ≠ 0) →
        d ≤ hammingNorm (∑ j : Fin G.length, c j • listVec z dec n G[j.1])
  | [], _, _, c, ⟨j, _⟩ => Fin.elim0 j
  | r :: rs, hlen, hcert, c, ⟨j, hj⟩ => by
      simp only [checkMonicSpan, Bool.and_eq_true] at hcert
      by_cases hc0 : c 0 = 0
      · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 from fun h ↦ hj (h ▸ hc0))
        have hsum : (∑ i : Fin (r :: rs).length, c i • listVec z dec n (r :: rs)[i.1]) =
            ∑ i : Fin rs.length, Fin.tail c i • listVec z dec n rs[i.1] := by
          change (∑ i : Fin (rs.length + 1), c i • listVec z dec n (r :: rs)[i.1]) = _
          rw [Fin.sum_univ_succ]; simp [hc0, Fin.tail]
        rw [hsum]
        exact checkMonicSpan_spec z dec isNz addA mulA allA hdec0 hdec_inj hdec_surj hisNz
          hdec_add hdec_mul hallA rs (fun s hs ↦ hlen s (List.mem_cons_of_mem _ hs))
          hcert.2 (Fin.tail c) ⟨j', by simpa [Fin.tail] using hj⟩
      · have hreg : ∀ _ : Fin n, IsSMulRegular F (c 0)⁻¹ := fun _ _ _ h ↦
          mul_left_cancel₀ (inv_ne_zero hc0) (by simpa only [smul_eq_mul] using h)
        rw [← hammingNorm_smul (k := (c 0)⁻¹) (β := fun _ : Fin n ↦ F) hreg, Finset.smul_sum]
        rw [show (∑ x : Fin (r :: rs).length,
                (c 0)⁻¹ • c x • listVec z dec n (r :: rs)[x.1]) =
              ∑ x : Fin (rs.length + 1), (c 0)⁻¹ • c x • listVec z dec n (r :: rs)[x.1] from rfl,
          Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          smul_smul, inv_mul_cancel₀ hc0, one_smul]
        exact checkAllComb_spec z dec isNz addA mulA allA hdec0 hdec_inj hdec_surj hisNz
          hdec_add hdec_mul hallA rs r (hlen r List.mem_cons_self)
          (fun s hs ↦ hlen s (List.mem_cons_of_mem _ hs)) hcert.1
          (fun i : Fin rs.length ↦ (c 0)⁻¹ * c i.succ)

private lemma checkRowsPair_spec {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (d : ℕ) (rows : List (List A))
    (h : checkRowsPair isNz addA mulA nzA d rows = true) :
    (∀ i (hi : i < rows.length), hasAtLeastK isNz d rows[i] = true) ∧
      (∀ i j (hi : i < rows.length) (hj : j < rows.length), i < j →
        checkPairRow isNz addA mulA nzA d rows[i] rows[j] = true) := by
  induction rows with
  | nil => exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ h _ _ ↦ absurd h (Nat.not_lt_zero _)⟩
  | cons r rs ih =>
    simp only [checkRowsPair, Bool.and_eq_true] at h
    have ih' := ih h.2
    constructor
    · intro i hi
      cases i with
      | zero => exact h.1.1
      | succ i' => exact ih'.1 i' (Nat.lt_of_succ_lt_succ hi)
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < rs.length := Nat.lt_of_succ_lt_succ hj
          exact List.all_eq_true.mp h.1.2 (rs[j']'hj') (List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih'.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)

private lemma checkTripleTwo_spec {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) (part : List A) :
    ∀ (rows : List (List A)),
      checkTripleTwo isNz addA mulA nzA k part rows = true →
      ∀ i₂ (h2 : i₂ < rows.length) (b : A), b ∈ nzA →
        hasAtLeastK isNz k (listMulAdd addA mulA b part rows[i₂]) = true
  | [], _ => fun _ h2 ↦ by cases h2
  | r2 :: rs, h => by
      simp only [checkTripleTwo, Bool.and_eq_true] at h
      intro i₂ h2 b hb
      cases i₂ with
      | zero => exact List.all_eq_true.mp h.1 b hb
      | succ j₂ =>
        simpa only [List.getElem_cons_succ] using
          checkTripleTwo_spec isNz addA mulA nzA k part rs h.2 j₂ (Nat.lt_of_succ_lt_succ h2) b hb

private lemma checkTripleWith_spec {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) (r0 : List A) :
    ∀ (rows : List (List A)),
      checkTripleWith isNz addA mulA nzA k r0 rows = true →
      ∀ i₁ i₂ (h1 : i₁ < rows.length) (h2 : i₂ < rows.length), i₁ < i₂ →
        ∀ a ∈ nzA, ∀ b ∈ nzA,
          hasAtLeastK isNz k
            (listMulAdd addA mulA b (listMulAdd addA mulA a r0 rows[i₁]) rows[i₂]) = true
  | [], _ => fun _ _ h1 ↦ by cases h1
  | r1 :: rs, h => by
      simp only [checkTripleWith, Bool.and_eq_true] at h
      intro i₁ i₂ h1 h2 h12 a ha b hb
      cases i₁ with
      | zero =>
        cases i₂ with
        | zero => omega
        | succ j₂ =>
          exact checkTripleTwo_spec isNz addA mulA nzA k (listMulAdd addA mulA a r0 r1) rs
            (List.all_eq_true.mp h.1 a ha) j₂ (Nat.lt_of_succ_lt_succ h2) b hb
      | succ j₁ =>
        cases i₂ with
        | zero => omega
        | succ j₂ =>
          exact checkTripleWith_spec isNz addA mulA nzA k r0 rs h.2 j₁ j₂
            (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h12)
            a ha b hb

private lemma checkTripleRows_spec {A : Type*} (isNz : A → Bool) (addA mulA : A → A → A)
    (nzA : List A) (k : ℕ) :
    ∀ (rows : List (List A)),
      checkTripleRows isNz addA mulA nzA k rows = true →
      ∀ i₀ i₁ i₂ (h0 : i₀ < rows.length) (h1 : i₁ < rows.length) (h2 : i₂ < rows.length),
        i₀ < i₁ → i₁ < i₂ → ∀ a ∈ nzA, ∀ b ∈ nzA,
          hasAtLeastK isNz k
            (listMulAdd addA mulA b (listMulAdd addA mulA a rows[i₀] rows[i₁]) rows[i₂]) = true
  | [], _ => fun _ _ _ h0 ↦ by cases h0
  | r0 :: rs, h => by
      simp only [checkTripleRows, Bool.and_eq_true] at h
      intro i₀ i₁ i₂ h0 h1 h2 h01 h12 a ha b hb
      cases i₀ with
      | zero =>
        cases i₁ with
        | zero => omega
        | succ j₁ =>
          cases i₂ with
          | zero => omega
          | succ j₂ =>
            exact checkTripleWith_spec isNz addA mulA nzA k r0 rs h.1 j₁ j₂
              (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h12)
              a ha b hb
      | succ j₀ =>
        cases i₁ with
        | zero => omega
        | succ j₁ =>
          cases i₂ with
          | zero => omega
          | succ j₂ =>
            exact checkTripleRows_spec isNz addA mulA nzA k rs h.2 j₀ j₁ j₂
              (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
              (Nat.lt_of_succ_lt_succ h01) (Nat.lt_of_succ_lt_succ h12) a ha b hb

private lemma checkBasesPair_spec {A : Type*} [DecidableEq A] (z u1 : A) (isNz : A → Bool)
    (addA mulA : A → A → A) (nzA : List A) (n k d : ℕ) :
    ∀ (Gs : List (List (List A))) (ps : List (List ℕ)),
      checkBasesPair z u1 isNz addA mulA nzA n k d Gs ps = true →
      Gs.length = ps.length ∧
        ∀ i (hi : i < Gs.length) (hip : i < ps.length),
          Gs[i].length = k ∧ (∀ r ∈ Gs[i], r.length = n) ∧
            checkPivRows z u1 n Gs[i] ps[i] = true ∧
            checkRowsPair isNz addA mulA nzA d Gs[i] = true
  | [], [], _ => ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | G :: Gs, p :: ps, h => by
      simp only [checkBasesPair, Bool.and_eq_true, decide_eq_true_eq, checkRowsLen,
        List.all_eq_true] at h
      obtain ⟨hlen_eq, htail⟩ := checkBasesPair_spec z u1 isNz addA mulA nzA n k d Gs ps h.2
      refine ⟨by simp [hlen_eq], fun i hi hip ↦ ?_⟩
      cases i with
      | zero => exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
      | succ j => exact htail j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hip)
  | [], _ :: _, h => by simp [checkBasesPair] at h
  | _ :: _, [], h => by simp [checkBasesPair] at h

private lemma getD_listMulAdd {A : Type*} (z : A) (addA mulA : A → A → A) (s : A) :
    ∀ (xs ys : List A) (c : ℕ), xs.length = ys.length → c < xs.length →
      (listMulAdd addA mulA s xs ys).getD c z = addA (xs.getD c z) (mulA s (ys.getD c z))
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, c + 1, hlen, hc =>
      getD_listMulAdd z addA mulA s xs ys c (by simpa using hlen) (by simpa using hc)
  | [], _, _, _, hc => by cases hc
  | _ :: _, [], _, hlen, _ => by simp at hlen

private lemma listMulAdd_map_getD {A : Type*} (z : A) (addA mulA : A → A → A) (s : A)
    {n : ℕ} (xs ys : List A) (hxs : xs.length = n) (hys : ys.length = n)
    (cols : List ℕ) (hcols : ∀ c ∈ cols, c < n) :
    listMulAdd addA mulA s (cols.map fun c ↦ xs.getD c z) (cols.map fun c ↦ ys.getD c z) =
      cols.map fun c ↦ (listMulAdd addA mulA s xs ys).getD c z := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, listMulAdd_cons]
      congr 1
      · exact (getD_listMulAdd z addA mulA s xs ys c (hxs.trans hys.symm)
          (hxs ▸ hcols c List.mem_cons_self)).symm
      · exact ih fun x hx ↦ hcols x (List.mem_cons_of_mem _ hx)

private lemma hammingNorm_ge_of_piv_le_two {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    {n k d : ℕ} (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G : List (List A)) (hG_len : G.length = k) (hG_row : ∀ r ∈ G, r.length = n)
    (hG_mem : ∀ r ∈ G, listVec z dec n r ∈ E)
    (piv : List ℕ) (hpiv : checkPivRows z u1 n G piv = true)
    (hcert : checkRowsPair isNz addA mulA nzA d G = true)
    {v : Fin n → F} (hv : v ∈ E) (hv0 : v ≠ 0) :
    ((Finset.univ.filter fun j : Fin k ↦
        v (pivFunOf z u1 G hG_len piv hpiv j) ≠ 0).card ≤ 2) →
      d ≤ hammingNorm v := by
  subst hG_len
  let pivF : Fin G.length → Fin n := pivFunOf z u1 G rfl piv hpiv
  have hpivF := listVec_pivFunOf z u1 dec hdec0 hdec1 G piv hpiv
  have hv_eq := eq_sum_of_systematic_rows hdim (fun j : Fin G.length ↦ listVec z dec n G[j.1])
    (fun j ↦ hG_mem G[j.1] (List.getElem_mem j.2)) pivF hpivF v hv
  let c : Fin G.length → F := fun j ↦ v (pivF j)
  let S := Finset.univ.filter fun j : Fin G.length ↦ c j ≠ 0
  have hvS : v = ∑ j ∈ S, c j • listVec z dec n G[j.1] := by
    conv_lhs => rw [hv_eq]
    exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      have hz : c j = 0 := by simpa [S] using hj
      change c j • listVec z dec n G[j.1] = 0; rw [hz, zero_smul]).symm
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hvS; exact hv0 hvS
  have hsmul_wt : ∀ (r : F), r ≠ 0 → hammingNorm (r • v) = hammingNorm v := fun r hr ↦
    hammingNorm_smul (fun _ _ _ h ↦ mul_left_cancel₀ hr h) v
  have hp12 := checkRowsPair_spec isNz addA mulA nzA d G hcert
  intro hcard
  have hSle : S.card ≤ 2 := by simpa [S, c, pivF] using hcard
  have hc_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hc1 | hc2
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
    have hi₀_mem : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
    have hc₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    rw [hi₀, Finset.sum_singleton] at hvS
    have hcv : (c i₀)⁻¹ • v = listVec z dec n G[i₀.1] := by rw [hvS, inv_smul_smul₀ hc₀]
    rw [← hsmul_wt (c i₀)⁻¹ (inv_ne_zero hc₀), hcv,
      listWeightA_eq_hammingNorm z dec isNz hdec0 hdec_inj hisNz n G[i₀.1]
        (hG_row G[i₀.1] (List.getElem_mem i₀.2))]
    exact (hasAtLeastK_iff isNz d G[i₀.1]).mp (hp12.1 i₀.1 i₀.2)
  · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨i₀, i₁, hlt, hS_eq⟩ : ∃ i₀ i₁ : Fin G.length, i₀ < i₁ ∧ S = {i₀, i₁} :=
      (lt_or_gt_of_ne hxy).elim (fun h ↦ ⟨x, y, h, hpair⟩)
        (fun h ↦ ⟨y, x, h, hpair.trans (Finset.pair_comm x y)⟩)
    have hi₀_mem : i₀ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self _ _
    have hi₁_mem : i₁ ∈ S := by rw [hS_eq]; simp
    have hc₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hc₁ : c i₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
    obtain ⟨a, ha⟩ := hdec_surj ((c i₀)⁻¹ * c i₁)
    have ha0 : a ≠ z := fun hz ↦ mul_ne_zero (inv_ne_zero hc₀) hc₁ (by rw [← ha, hz, hdec0])
    rw [hS_eq, Finset.sum_pair hlt.ne] at hvS
    have hspec := listMulAdd_spec z dec addA mulA hdec_add hdec_mul a n G[i₀.1] G[i₁.1]
      (hG_row G[i₀.1] (List.getElem_mem i₀.2)) (hG_row G[i₁.1] (List.getElem_mem i₁.2))
    have hcv : (c i₀)⁻¹ • v = listVec z dec n (listMulAdd addA mulA a G[i₀.1] G[i₁.1]) := by
      rw [hspec.2, hvS, smul_add, inv_smul_smul₀ hc₀, smul_smul, ha]
    rw [← hsmul_wt (c i₀)⁻¹ (inv_ne_zero hc₀), hcv,
      listWeightA_eq_hammingNorm z dec isNz hdec0 hdec_inj hisNz n _ hspec.1]
    exact (hasAtLeastK_iff isNz d _).mp
      (List.all_eq_true.mp (hp12.2 i₀.1 i₁.1 i₀.2 i₁.2 hlt) a (hnzA a ha0))

private lemma card_ge_three_pivot_finset {F : Type*} [Zero F] [DecidableEq F] {n k : ℕ}
    {v : Fin n → F} {piv : Fin k → Fin n} (hinj : Function.Injective piv)
    (hge : 3 ≤ (Finset.univ.filter fun j : Fin k ↦ v (piv j) ≠ 0).card) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ (∀ x ∈ T, v x ≠ 0) ∧ (∀ x ∈ T, x ∈ Set.range piv) := by
  let S := (Finset.univ.filter fun j : Fin k ↦ v (piv j) ≠ 0).image piv
  have hScard : 3 ≤ S.card := by rwa [Finset.card_image_of_injective _ hinj]
  obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq hScard
  refine ⟨T, hT3, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hTS hx)
    exact (Finset.mem_filter.mp hj).2
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hTS hx)
    exact ⟨j, rfl⟩

private lemma hammingMinDist_eq_of_bounds {F A : Type*} [Field F] [DecidableEq F]
    {n d : ℕ} (hd : 0 < d) (z : A) (dec : A → F) (isNz : A → Bool)
    (hdec0 : dec z = 0) (hdec_inj : Function.Injective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    {E : LinearCode F (Fin n)} (u : List A) (hu_len : u.length = n)
    (hu : listVec z dec n u ∈ E) (hu_wt : listWeightA isNz u = d)
    (hlb : ∀ v ∈ E, v ≠ 0 → d ≤ hammingNorm v) :
    Set.hammingMinDist (E : Set (Fin n → F)) = d := by
  have hu_norm : hammingNorm (listVec z dec n u) = d :=
    (listWeightA_eq_hammingNorm z dec isNz hdec0 hdec_inj hisNz n u hu_len).trans hu_wt
  have hu_ne : listVec z dec n u ≠ 0 := by rw [← hammingNorm_pos_iff, hu_norm]; exact hd
  have hE_ne : E.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    apply hu_ne
    have hmem : listVec z dec n u ∈ (⊥ : AddSubgroup (Fin n → F)) := hbot ▸ hu
    exact AddSubgroup.mem_bot.mp hmem
  refine le_antisymm ?_
    ((Set.le_hammingMinDist_iff_hammingNorm (E := E.toAddSubgroup) hE_ne).mpr hlb)
  rw [← hu_norm]; exact Set.hammingMinDist_le_hammingNorm E.zero_mem hu hu_ne

private lemma hammingNorm_ge_of_piv_le_three {F A : Type*} [Field F] [DecidableEq F]
    [DecidableEq A]
    {n k d w : ℕ} (hdw : d ≤ w + 3) (z u1 : A) (dec : A → F) (isNz : A → Bool)
    (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G : List (List A)) (hG_len : G.length = k) (hG_row : ∀ r ∈ G, r.length = n)
    (hG_mem : ∀ r ∈ G, listVec z dec n r ∈ E) (piv : List ℕ)
    (hpiv : checkPivRows z u1 n G piv = true) (nonPivs : List ℕ)
    (hnp : checkNonPivs n nonPivs piv = true)
    (h12 : checkRowsPair isNz addA mulA nzA d G = true)
    (h3 : checkTripleRows isNz addA mulA nzA w (sliceCols z nonPivs G) = true)
    {v : Fin n → F} (hv : v ∈ E) (hv0 : v ≠ 0) :
    ((Finset.univ.filter fun j : Fin k ↦
        v (pivFunOf z u1 G hG_len piv hpiv j) ≠ 0).card ≤ 3) →
      d ≤ hammingNorm v := by
  intro hcard
  let pivF : Fin k → Fin n := pivFunOf z u1 G hG_len piv hpiv
  let S := Finset.univ.filter fun j : Fin k ↦ v (pivF j) ≠ 0
  by_cases h2 : S.card ≤ 2
  · exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj
      hisNz hdec_add hdec_mul hnzA hdim G hG_len hG_row hG_mem piv hpiv h12 hv hv0 h2
  · subst hG_len
    have hS3 : S.card = 3 := by dsimp [S, pivF] at hcard h2 ⊢; omega
    let pivF' : Fin G.length → Fin n := pivF
    have hpivF' := listVec_pivFunOf z u1 dec hdec0 hdec1 G piv hpiv
    have hv_eq := eq_sum_of_systematic_rows hdim (fun j : Fin G.length ↦ listVec z dec n G[j.1])
      (fun j ↦ hG_mem G[j.1] (List.getElem_mem j.2)) pivF' hpivF' v hv
    let c : Fin G.length → F := fun j ↦ v (pivF' j)
    have hvS : v = ∑ j ∈ S, c j • listVec z dec n G[j.1] := by
      conv_lhs => rw [hv_eq]
      exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        have hz : c j = 0 := by simpa [S, c] using hj
        change c j • listVec z dec n G[j.1] = 0; rw [hz, zero_smul]).symm
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ := S.min' hSne
    have hi₀_mem : i₀ ∈ S := S.min'_mem hSne
    let S' := S.erase i₀
    have hS'_card : S'.card = 2 := by rw [Finset.card_erase_of_mem hi₀_mem, hS3]
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    let i₁ := S'.min' hS'_ne
    have hi₁_mem' : i₁ ∈ S' := S'.min'_mem hS'_ne
    have hi₁_mem : i₁ ∈ S := Finset.mem_of_mem_erase hi₁_mem'
    have hlt01 : i₀ < i₁ :=
      lt_of_le_of_ne (S.min'_le i₁ hi₁_mem) (Finset.ne_of_mem_erase hi₁_mem').symm
    let S'' := S'.erase i₁
    have hS''_card : S''.card = 1 := by rw [Finset.card_erase_of_mem hi₁_mem', hS'_card]
    obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp hS''_card
    have hi₂_mem'' : i₂ ∈ S'' := hi₂ ▸ Finset.mem_singleton_self i₂
    have hi₂_mem' : i₂ ∈ S' := Finset.mem_of_mem_erase hi₂_mem''
    have hi₂_mem : i₂ ∈ S := Finset.mem_of_mem_erase hi₂_mem'
    have hlt12 : i₁ < i₂ :=
      lt_of_le_of_ne (S'.min'_le i₂ hi₂_mem') (Finset.ne_of_mem_erase hi₂_mem'').symm
    have hS_eq : S = insert i₀ (insert i₁ {i₂}) := by
      rw [← hi₂, Finset.insert_erase hi₁_mem', Finset.insert_erase hi₀_mem]
    have hi₀_not : i₀ ∉ insert i₁ ({i₂} : Finset (Fin G.length)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hlt01.ne, (hlt01.trans hlt12).ne⟩
    have hi₁_not : i₁ ∉ ({i₂} : Finset (Fin G.length)) := by simp [hlt12.ne]
    rw [hS_eq, Finset.sum_insert hi₀_not, Finset.sum_insert hi₁_not, Finset.sum_singleton] at hvS
    have hc₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hc₁ : c i₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
    have hc₂ : c i₂ ≠ 0 := (Finset.mem_filter.mp hi₂_mem).2
    obtain ⟨a, ha⟩ := hdec_surj ((c i₀)⁻¹ * c i₁)
    obtain ⟨b, hb⟩ := hdec_surj ((c i₀)⁻¹ * c i₂)
    have ha0 : a ≠ z := fun hz ↦ mul_ne_zero (inv_ne_zero hc₀) hc₁ (by rw [← ha, hz, hdec0])
    have hb0 : b ≠ z := fun hz ↦ mul_ne_zero (inv_ne_zero hc₀) hc₂ (by rw [← hb, hz, hdec0])
    have hsmul_wt : ∀ (r : F), r ≠ 0 → hammingNorm (r • v) = hammingNorm v := fun r hr ↦
      hammingNorm_smul (fun _ _ _ h ↦ mul_left_cancel₀ hr h) v
    have hlen₀ := hG_row G[i₀.1] (List.getElem_mem i₀.2)
    have hlen₁ := hG_row G[i₁.1] (List.getElem_mem i₁.2)
    have hlen₂ := hG_row G[i₂.1] (List.getElem_mem i₂.2)
    have hs1 := listMulAdd_spec z dec addA mulA hdec_add hdec_mul a n G[i₀.1] G[i₁.1] hlen₀ hlen₁
    have hs2 := listMulAdd_spec z dec addA mulA hdec_add hdec_mul b n
      (listMulAdd addA mulA a G[i₀.1] G[i₁.1]) G[i₂.1] hs1.1 hlen₂
    let wL := listMulAdd addA mulA b (listMulAdd addA mulA a G[i₀.1] G[i₁.1]) G[i₂.1]
    have hcv : (c i₀)⁻¹ • v = listVec z dec n wL := by
      rw [hs2.2, hs1.2]
      conv_lhs => rw [hvS]
      simp only [smul_add, inv_smul_smul₀ hc₀, smul_smul, ha, hb, add_assoc]
    rw [← hsmul_wt (c i₀)⁻¹ (inv_ne_zero hc₀), hcv,
      listWeightA_eq_hammingNorm z dec isNz hdec0 hdec_inj hisNz n wL hs2.1]
    simp only [checkNonPivs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hnp
    let npFin : List (Fin n) := nonPivs.attach.map fun ⟨x, hx⟩ ↦ ⟨x, (hnp.2 x hx).1⟩
    have hnp_nodup : npFin.Nodup := by
      refine List.Nodup.map ?_ (List.nodup_attach.mpr hnp.1)
      intro ⟨x₁, _⟩ ⟨x₂, _⟩ h; exact Subtype.ext (congrArg Fin.val h)
    have hnp_disj : ∀ x ∈ npFin, ∀ j : Fin G.length, x ≠ pivF' j := fun x hx j hxj ↦ by
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hx
      apply (hnp.2 y hy).2
      rw [show y = (pivF' j).1 from congrArg Fin.val hxj]
      exact pivFunOf_mem z u1 G rfl piv hpiv j
    have hi₀s : i₀.1 < (sliceCols z nonPivs G).length := by simp [sliceCols]
    have hi₁s : i₁.1 < (sliceCols z nonPivs G).length := by simp [sliceCols]
    have hi₂s : i₂.1 < (sliceCols z nonPivs G).length := by simp [sliceCols]
    have hslice := checkTripleRows_spec isNz addA mulA nzA w (sliceCols z nonPivs G) h3
      i₀.1 i₁.1 i₂.1 hi₀s hi₁s hi₂s hlt01 hlt12 a (hnzA a ha0) b (hnzA b hb0)
    have hmap_wL :
        listMulAdd addA mulA b
          (listMulAdd addA mulA a (sliceCols z nonPivs G)[i₀.1] (sliceCols z nonPivs G)[i₁.1])
          (sliceCols z nonPivs G)[i₂.1] =
          npFin.map fun x : Fin n ↦ wL.getD x.1 z := by
      simp only [sliceCols, List.getElem_map]
      rw [listMulAdd_map_getD z addA mulA a G[i₀.1] G[i₁.1] hlen₀ hlen₁ nonPivs
          (fun x hx ↦ (hnp.2 x hx).1),
        listMulAdd_map_getD z addA mulA b _ G[i₂.1] hs1.1 hlen₂ nonPivs
          (fun x hx ↦ (hnp.2 x hx).1)]
      refine (List.ext_getElem (by simp [npFin]) fun i hi1 hi2 ↦ ?_).symm
      simp [npFin, List.getElem_map, wL]
    have hw : w ≤ listWeightA isNz (npFin.map fun x : Fin n ↦ wL.getD x.1 z) :=
      (hasAtLeastK_iff isNz w _).mp (hmap_wL ▸ hslice)
    have hinj := pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G rfl piv hpiv
    have hpivNz : ∀ i : Fin G.length, i ∈ S → isNz (wL.getD (pivF' i).1 z) = true := fun i hi ↦ by
      rw [hisNz]; intro hzw
      have hval : dec (wL.getD (pivF' i).1 z) = (c i₀)⁻¹ * c i := by
        rw [← listVec_apply z dec n wL (pivF' i), ← hcv]; rfl
      rw [hzw, hdec0] at hval
      exact mul_ne_zero (inv_ne_zero hc₀) (Finset.mem_filter.mp hi).2 hval.symm
    have hnodup_all : (pivF' i₀ :: pivF' i₁ :: pivF' i₂ :: npFin).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnp_nodup⟩⟩⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h ↦ hlt01.ne (hinj h), fun h ↦ (hlt01.trans hlt12).ne (hinj h),
          fun h ↦ hnp_disj _ h i₀ rfl⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h ↦ hlt12.ne (hinj h), fun h ↦ hnp_disj _ h i₁ rfl⟩
      · exact fun h ↦ hnp_disj _ h i₂ rfl
    have hwt_all : listWeightA isNz ((pivF' i₀ :: pivF' i₁ :: pivF' i₂ :: npFin).map
        fun x : Fin n ↦ wL.getD x.1 z) =
        listWeightA isNz (npFin.map fun x : Fin n ↦ wL.getD x.1 z) + 3 := by
      simp only [List.map_cons, listWeightA, List.foldr_cons, hpivNz i₀ hi₀_mem,
        hpivNz i₁ hi₁_mem, hpivNz i₂ hi₂_mem, ↓reduceIte]
    have hle := listWeightA_sub_le isNz (List.finRange n)
      (pivF' i₀ :: pivF' i₁ :: pivF' i₂ :: npFin) hnodup_all (fun _ _ ↦ List.mem_finRange _)
      (fun x : Fin n ↦ wL.getD x.1 z)
    have heq_wL : (List.finRange n).map (fun x : Fin n ↦ wL.getD x.1 z) = wL := by
      refine List.ext_getElem (by simp [wL, hs2.1]) fun i hi1 hi2 ↦ by
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [heq_wL] at hle; omega

/-! ### Certified minimum-distance theorems -/

/-- Exact minimum Hamming distance certified by exhaustive span check over one systematic basis. -/
theorem hammingMinDist_oneMatrix {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    {n k d : ℕ} (hd : 0 < d) (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A)
    (allA : List A) (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hallA : ∀ a : A, a ∈ allA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G : List (List A)) (hG_len : G.length = k) (hG_row : ∀ r ∈ G, r.length = n)
    (hG_mem : ∀ r ∈ G, listVec z dec n r ∈ E)
    (piv : List ℕ) (hpiv : checkPivRows z u1 n G piv = true)
    (u : List A) (hu_len : u.length = n) (hu : listVec z dec n u ∈ E)
    (hu_wt : listWeightA isNz u = d)
    (hcert : checkMonicSpan isNz addA mulA allA d G = true) :
    Set.hammingMinDist (E : Set (Fin n → F)) = d := by
  subst hG_len
  let pivF : Fin G.length → Fin n := pivFunOf z u1 G rfl piv hpiv
  have hpivF := listVec_pivFunOf z u1 dec hdec0 hdec1 G piv hpiv
  refine hammingMinDist_eq_of_bounds hd z dec isNz hdec0 hdec_inj hisNz u hu_len hu hu_wt
    fun v hv hv0 ↦ ?_
  have hv_eq := eq_sum_of_systematic_rows hdim (fun j : Fin G.length ↦ listVec z dec n G[j.1])
    (fun j ↦ hG_mem G[j.1] (List.getElem_mem j.2)) pivF hpivF v hv
  have hne : ∃ j : Fin G.length, v (pivF j) ≠ 0 := by
    by_contra h0; push Not at h0; apply hv0; rw [hv_eq]; simp [h0]
  rw [hv_eq]
  exact checkMonicSpan_spec z dec isNz addA mulA allA hdec0 hdec_inj hdec_surj hisNz
    hdec_add hdec_mul hallA G hG_row hcert (fun j ↦ v (pivF j)) hne

/-- Exact minimum Hamming distance (`d ≤ 6`) certified by two disjoint systematic bases via
pairwise row checks. -/
theorem hammingMinDist_twoDisjoint {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    {n k d : ℕ} (hd : 0 < d) (hd6 : d ≤ 6) (z u1 : A) (dec : A → F) (isNz : A → Bool)
    (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G0 : List (List A)) (hG0_len : G0.length = k) (hG0_row : ∀ r ∈ G0, r.length = n)
    (hG0_mem : ∀ r ∈ G0, listVec z dec n r ∈ E) (piv0 : List ℕ)
    (hpiv0 : checkPivRows z u1 n G0 piv0 = true)
    (G1 : List (List A)) (hG1_len : G1.length = k) (hG1_row : ∀ r ∈ G1, r.length = n)
    (hG1_mem : ∀ r ∈ G1, listVec z dec n r ∈ E) (piv1 : List ℕ)
    (hpiv1 : checkPivRows z u1 n G1 piv1 = true)
    (hdisj : piv0.all (fun p ↦ !(p ∈ piv1)) = true)
    (u : List A) (hu_len : u.length = n) (hu : listVec z dec n u ∈ E)
    (hu_wt : listWeightA isNz u = d)
    (hcert0 : checkRowsPair isNz addA mulA nzA d G0 = true)
    (hcert1 : checkRowsPair isNz addA mulA nzA d G1 = true) :
    Set.hammingMinDist (E : Set (Fin n → F)) = d := by
  refine hammingMinDist_eq_of_bounds hd z dec isNz hdec0 hdec_inj hisNz u hu_len hu hu_wt
    fun v hv hv0 ↦ ?_
  by_cases h0 :
      (Finset.univ.filter fun j : Fin k ↦ v (pivFunOf z u1 G0 hG0_len piv0 hpiv0 j) ≠ 0).card ≤ 2
  · exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj
      hisNz hdec_add hdec_mul hnzA hdim G0 hG0_len hG0_row hG0_mem piv0 hpiv0 hcert0 hv hv0 h0
  · by_cases h1 : (Finset.univ.filter fun j : Fin k ↦
        v (pivFunOf z u1 G1 hG1_len piv1 hpiv1 j) ≠ 0).card ≤ 2
    · exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj
        hisNz hdec_add hdec_mul hnzA hdim G1 hG1_len hG1_row hG1_mem piv1 hpiv1 hcert1 hv hv0 h1
    · have h0' : 3 ≤ (Finset.univ.filter fun j : Fin k ↦
          v (pivFunOf z u1 G0 hG0_len piv0 hpiv0 j) ≠ 0).card := by omega
      have h1' : 3 ≤ (Finset.univ.filter fun j : Fin k ↦
          v (pivFunOf z u1 G1 hG1_len piv1 hpiv1 j) ≠ 0).card := by omega
      obtain ⟨T₀, h0c, h0nz, h0r⟩ := card_ge_three_pivot_finset
        (pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G0 hG0_len piv0 hpiv0) h0'
      obtain ⟨T₁, h1c, h1nz, h1r⟩ := card_ge_three_pivot_finset
        (pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G1 hG1_len piv1 hpiv1) h1'
      have hdisjT : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
        obtain ⟨j₀, hj₀⟩ := h0r x hx₀
        obtain ⟨j₁, hj₁⟩ := h1r x hx₁
        exact disjoint_pivFunOf_mem z u1 hG0_len hG1_len hpiv0 hpiv1 hdisj (hj₀.trans hj₁.symm)
      have hcard : (T₀ ∪ T₁).card = 6 := by
        rw [Finset.card_union_of_disjoint hdisjT, h0c, h1c]
      exact hd6.trans (hcard ▸ Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, (Finset.mem_union.mp hx).elim (h0nz x) (h1nz x)⟩)

/-- Exact minimum Hamming distance `4` certified by three systematic bases with no coordinate common
to all three pivot sets. -/
theorem hammingMinDist_threeCover {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    {n k : ℕ} (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G0 : List (List A)) (hG0_len : G0.length = k) (hG0_row : ∀ r ∈ G0, r.length = n)
    (hG0_mem : ∀ r ∈ G0, listVec z dec n r ∈ E) (piv0 : List ℕ)
    (hpiv0 : checkPivRows z u1 n G0 piv0 = true)
    (G1 : List (List A)) (hG1_len : G1.length = k) (hG1_row : ∀ r ∈ G1, r.length = n)
    (hG1_mem : ∀ r ∈ G1, listVec z dec n r ∈ E) (piv1 : List ℕ)
    (hpiv1 : checkPivRows z u1 n G1 piv1 = true)
    (G2 : List (List A)) (hG2_len : G2.length = k) (hG2_row : ∀ r ∈ G2, r.length = n)
    (hG2_mem : ∀ r ∈ G2, listVec z dec n r ∈ E) (piv2 : List ℕ)
    (hpiv2 : checkPivRows z u1 n G2 piv2 = true)
    (hcov : (List.range n).all (fun i ↦ !(i ∈ piv0 && i ∈ piv1 && i ∈ piv2)) = true)
    (u : List A) (hu_len : u.length = n) (hu : listVec z dec n u ∈ E)
    (hu_wt : listWeightA isNz u = 4)
    (hcert0 : checkRowsPair isNz addA mulA nzA 4 G0 = true)
    (hcert1 : checkRowsPair isNz addA mulA nzA 4 G1 = true)
    (hcert2 : checkRowsPair isNz addA mulA nzA 4 G2 = true) :
    Set.hammingMinDist (E : Set (Fin n → F)) = 4 := by
  refine hammingMinDist_eq_of_bounds (by decide) z dec isNz hdec0 hdec_inj hisNz u hu_len hu hu_wt
    fun v hv hv0 ↦ ?_
  by_cases h0 :
      (Finset.univ.filter fun j : Fin k ↦ v (pivFunOf z u1 G0 hG0_len piv0 hpiv0 j) ≠ 0).card ≤ 2
  · exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj
      hisNz hdec_add hdec_mul hnzA hdim G0 hG0_len hG0_row hG0_mem piv0 hpiv0 hcert0 hv hv0 h0
  · by_cases h1 : (Finset.univ.filter fun j : Fin k ↦
        v (pivFunOf z u1 G1 hG1_len piv1 hpiv1 j) ≠ 0).card ≤ 2
    · exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj
        hisNz hdec_add hdec_mul hnzA hdim G1 hG1_len hG1_row hG1_mem piv1 hpiv1 hcert1 hv hv0 h1
    · by_cases h2 : (Finset.univ.filter fun j : Fin k ↦
          v (pivFunOf z u1 G2 hG2_len piv2 hpiv2 j) ≠ 0).card ≤ 2
      · exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj
          hdec_surj hisNz hdec_add hdec_mul hnzA hdim G2 hG2_len hG2_row hG2_mem piv2 hpiv2
          hcert2 hv hv0 h2
      · have h0' : 3 ≤ (Finset.univ.filter fun j : Fin k ↦
            v (pivFunOf z u1 G0 hG0_len piv0 hpiv0 j) ≠ 0).card := by omega
        have h1' : 3 ≤ (Finset.univ.filter fun j : Fin k ↦
            v (pivFunOf z u1 G1 hG1_len piv1 hpiv1 j) ≠ 0).card := by omega
        have h2' : 3 ≤ (Finset.univ.filter fun j : Fin k ↦
            v (pivFunOf z u1 G2 hG2_len piv2 hpiv2 j) ≠ 0).card := by omega
        obtain ⟨T₀, h0c, h0nz, h0r⟩ := card_ge_three_pivot_finset
          (pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G0 hG0_len piv0 hpiv0) h0'
        obtain ⟨T₁, h1c, h1nz, h1r⟩ := card_ge_three_pivot_finset
          (pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G1 hG1_len piv1 hpiv1) h1'
        obtain ⟨T₂, h2c, h2nz, h2r⟩ := card_ge_three_pivot_finset
          (pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G2 hG2_len piv2 hpiv2) h2'
        have hun : 4 ≤ (T₀ ∪ T₁ ∪ T₂).card := by
          by_contra hlt
          have hsub1 : T₁ ⊆ T₀ := fun x hx ↦ by
            by_contra hx0
            have hle : (insert x T₀).card ≤ (T₀ ∪ T₁ ∪ T₂).card := Finset.card_le_card
              (Finset.insert_subset_iff.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx),
                  Finset.subset_union_left.trans Finset.subset_union_left⟩)
            rw [Finset.card_insert_of_notMem hx0, h0c] at hle; omega
          have hsub2 : T₂ ⊆ T₀ := fun x hx ↦ by
            by_contra hx0
            have hle : (insert x T₀).card ≤ (T₀ ∪ T₁ ∪ T₂).card := Finset.card_le_card
              (Finset.insert_subset_iff.mpr
                ⟨Finset.mem_union_right _ hx,
                  Finset.subset_union_left.trans Finset.subset_union_left⟩)
            rw [Finset.card_insert_of_notMem hx0, h0c] at hle; omega
          have heq1 : T₁ = T₀ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
          have heq2 : T₂ = T₀ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T₀.card)
          obtain ⟨j₀, hj₀⟩ := h0r a ha
          obtain ⟨j₁, hj₁⟩ := h1r a (heq1.symm ▸ ha)
          obtain ⟨j₂, hj₂⟩ := h2r a (heq2.symm ▸ ha)
          have hci := List.all_eq_true.mp hcov a.1 (List.mem_range.mpr a.2)
          have ha0 : a.1 ∈ piv0 :=
            congrArg Fin.val hj₀ ▸ pivFunOf_mem z u1 G0 hG0_len piv0 hpiv0 j₀
          have ha1 : a.1 ∈ piv1 :=
            congrArg Fin.val hj₁ ▸ pivFunOf_mem z u1 G1 hG1_len piv1 hpiv1 j₁
          have ha2 : a.1 ∈ piv2 :=
            congrArg Fin.val hj₂ ▸ pivFunOf_mem z u1 G2 hG2_len piv2 hpiv2 j₂
          simp [ha0, ha1, ha2] at hci
        exact hun.trans (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, (Finset.mem_union.mp hx).elim
            (fun hx01 ↦ (Finset.mem_union.mp hx01).elim (h0nz x) (h1nz x)) (h2nz x)⟩)

/-- Exact minimum Hamming distance (`d ≤ 8`) certified by two disjoint systematic bases via
pairwise full checks and non-pivot triple checks (`weight ≥ w` with `d ≤ w + 3`). -/
theorem hammingMinDist_twoDisjointTriple_of_le_eight {F A : Type*} [Field F] [DecidableEq F]
    [DecidableEq A] {n k d w : ℕ} (hd : 0 < d) (hd8 : d ≤ 8) (hdw : d ≤ w + 3)
    (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G0 : List (List A)) (hG0_len : G0.length = k) (hG0_row : ∀ r ∈ G0, r.length = n)
    (hG0_mem : ∀ r ∈ G0, listVec z dec n r ∈ E) (piv0 nonPivs0 : List ℕ)
    (hpiv0 : checkPivRows z u1 n G0 piv0 = true) (hnp0 : checkNonPivs n nonPivs0 piv0 = true)
    (G1 : List (List A)) (hG1_len : G1.length = k) (hG1_row : ∀ r ∈ G1, r.length = n)
    (hG1_mem : ∀ r ∈ G1, listVec z dec n r ∈ E) (piv1 nonPivs1 : List ℕ)
    (hpiv1 : checkPivRows z u1 n G1 piv1 = true) (hnp1 : checkNonPivs n nonPivs1 piv1 = true)
    (hdisj : piv0.all (fun p ↦ !(p ∈ piv1)) = true)
    (u : List A) (hu_len : u.length = n) (hu : listVec z dec n u ∈ E)
    (hu_wt : listWeightA isNz u = d)
    (h12_0 : checkRowsPair isNz addA mulA nzA d G0 = true)
    (h3_0 : checkTripleRows isNz addA mulA nzA w (sliceCols z nonPivs0 G0) = true)
    (h12_1 : checkRowsPair isNz addA mulA nzA d G1 = true)
    (h3_1 : checkTripleRows isNz addA mulA nzA w (sliceCols z nonPivs1 G1) = true) :
    Set.hammingMinDist (E : Set (Fin n → F)) = d := by
  refine hammingMinDist_eq_of_bounds hd z dec isNz hdec0 hdec_inj hisNz u hu_len hu hu_wt
    fun v hv hv0 ↦ ?_
  let piv0F := pivFunOf z u1 G0 hG0_len piv0 hpiv0
  let piv1F := pivFunOf z u1 G1 hG1_len piv1 hpiv1
  let S0 := Finset.univ.filter fun j : Fin k ↦ v (piv0F j) ≠ 0
  let S1 := Finset.univ.filter fun j : Fin k ↦ v (piv1F j) ≠ 0
  by_cases h0 : S0.card ≤ 3
  · exact hammingNorm_ge_of_piv_le_three hdw z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj
      hdec_surj hisNz hdec_add hdec_mul hnzA hdim G0 hG0_len hG0_row hG0_mem piv0 hpiv0 nonPivs0
      hnp0 h12_0 h3_0 hv hv0 h0
  · by_cases h1 : S1.card ≤ 3
    · exact hammingNorm_ge_of_piv_le_three hdw z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj
        hdec_surj hisNz hdec_add hdec_mul hnzA hdim G1 hG1_len hG1_row hG1_mem piv1 hpiv1 nonPivs1
        hnp1 h12_1 h3_1 hv hv0 h1
    · have hinj0 := pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G0 hG0_len piv0 hpiv0
      have hinj1 := pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 G1 hG1_len piv1 hpiv1
      have hdisjS : Disjoint (S0.map ⟨piv0F, hinj0⟩) (S1.map ⟨piv1F, hinj1⟩) := by
        rw [Finset.disjoint_left]; intro x hx0 hx1
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx0
        obtain ⟨b, -, hab⟩ := Finset.mem_map.mp hx1
        exact disjoint_pivFunOf_mem z u1 hG0_len hG1_len hpiv0 hpiv1 hdisj hab.symm
      have hsub : S0.map ⟨piv0F, hinj0⟩ ∪ S1.map ⟨piv1F, hinj1⟩ ⊆
          Finset.univ.filter (fun x : Fin n ↦ v x ≠ 0) := by
        refine Finset.union_subset ?_ ?_
        · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
        · intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisjS, Finset.card_map, Finset.card_map] at hle
      change _ ≤ hammingNorm v at hle; omega

/-- Exact minimum Hamming distance `8` certified by two disjoint systematic bases via pairwise full
checks and non-pivot triple checks (`weight ≥ 5`). -/
theorem hammingMinDist_twoDisjointTriple {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    {n k : ℕ} (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (G0 : List (List A)) (hG0_len : G0.length = k) (hG0_row : ∀ r ∈ G0, r.length = n)
    (hG0_mem : ∀ r ∈ G0, listVec z dec n r ∈ E) (piv0 nonPivs0 : List ℕ)
    (hpiv0 : checkPivRows z u1 n G0 piv0 = true) (hnp0 : checkNonPivs n nonPivs0 piv0 = true)
    (G1 : List (List A)) (hG1_len : G1.length = k) (hG1_row : ∀ r ∈ G1, r.length = n)
    (hG1_mem : ∀ r ∈ G1, listVec z dec n r ∈ E) (piv1 nonPivs1 : List ℕ)
    (hpiv1 : checkPivRows z u1 n G1 piv1 = true) (hnp1 : checkNonPivs n nonPivs1 piv1 = true)
    (hdisj : piv0.all (fun p ↦ !(p ∈ piv1)) = true)
    (u : List A) (hu_len : u.length = n) (hu : listVec z dec n u ∈ E)
    (hu_wt : listWeightA isNz u = 8)
    (h12_0 : checkRowsPair isNz addA mulA nzA 8 G0 = true)
    (h3_0 : checkTripleRows isNz addA mulA nzA 5 (sliceCols z nonPivs0 G0) = true)
    (h12_1 : checkRowsPair isNz addA mulA nzA 8 G1 = true)
    (h3_1 : checkTripleRows isNz addA mulA nzA 5 (sliceCols z nonPivs1 G1) = true) :
    Set.hammingMinDist (E : Set (Fin n → F)) = 8 :=
  hammingMinDist_twoDisjointTriple_of_le_eight (by decide) (by decide) (by decide) z u1 dec isNz
    addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj hisNz hdec_add hdec_mul hnzA hdim G0 hG0_len
    hG0_row hG0_mem piv0 nonPivs0 hpiv0 hnp0 G1 hG1_len hG1_row hG1_mem piv1 nonPivs1 hpiv1 hnp1
    hdisj u hu_len hu hu_wt h12_0 h3_0 h12_1 h3_1

/-- Exact minimum Hamming distance `5` certified by seven systematic bases with pairwise row
checks such that every coordinate belongs to at most `5` of the seven pivot sets. -/
theorem hammingMinDist_sevenCover5 {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    {n k : ℕ} (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A) (nzA : List A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hdec_inj : Function.Injective dec)
    (hdec_surj : Function.Surjective dec) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (hnzA : ∀ a : A, a ≠ z → a ∈ nzA)
    {E : LinearCode F (Fin n)} (hdim : Module.finrank F E = k)
    (Gs : List (List (List A))) (pivs : List (List ℕ)) (hGs_len : Gs.length = 7)
    (hGs_mem : ∀ G ∈ Gs, ∀ r ∈ G, listVec z dec n r ∈ E)
    (hcert : checkBasesPair z u1 isNz addA mulA nzA n k 5 Gs pivs = true)
    (hcov : checkPivCoverLe n 7 5 pivs = true)
    (u : List A) (hu_len : u.length = n) (hu : listVec z dec n u ∈ E)
    (hu_wt : listWeightA isNz u = 5) :
    Set.hammingMinDist (E : Set (Fin n → F)) = 5 := by
  obtain ⟨hlen_eq, hB_spec⟩ := checkBasesPair_spec z u1 isNz addA mulA nzA n k 5 Gs pivs hcert
  have hbG : ∀ b : Fin 7, b.1 < Gs.length := fun b ↦ by have := b.2; omega
  have hbP : ∀ b : Fin 7, b.1 < pivs.length := fun b ↦ by have := b.2; omega
  let pivF : Fin 7 → Fin k → Fin n := fun b ↦
    let hs := hB_spec b.1 (hbG b) (hbP b)
    pivFunOf z u1 Gs[b.1] hs.1 pivs[b.1] hs.2.2.1
  refine hammingMinDist_eq_of_bounds (by decide) z dec isNz hdec0 hdec_inj hisNz u hu_len hu hu_wt
    fun v hv hv0 ↦ ?_
  by_cases hex : ∃ b : Fin 7, (Finset.univ.filter fun j : Fin k ↦ v (pivF b j) ≠ 0).card ≤ 2
  · obtain ⟨b, hb⟩ := hex
    have hs := hB_spec b.1 (hbG b) (hbP b)
    exact hammingNorm_ge_of_piv_le_two z u1 dec isNz addA mulA nzA hdec0 hdec1 hdec_inj hdec_surj
      hisNz hdec_add hdec_mul hnzA hdim Gs[b.1] hs.1 hs.2.1 (hGs_mem _ (List.getElem_mem _))
      pivs[b.1] hs.2.2.1 hs.2.2.2 hv hv0 hb
  · push Not at hex
    let supp := Finset.univ.filter (fun x : Fin n ↦ v x ≠ 0)
    have hinj : ∀ b : Fin 7, Function.Injective (pivF b) := fun b ↦
      have hs := hB_spec b.1 (hbG b) (hbP b)
      pivFunInj_of_checkPivRows z u1 dec hdec0 hdec1 Gs[b.1] hs.1 pivs[b.1] hs.2.2.1
    have hsum21 : 21 ≤ ∑ b : Fin 7, (supp.filter fun x ↦ x ∈ Set.range (pivF b)).card := by
      have hcard_eq : ∀ b : Fin 7,
          (Finset.univ.filter fun j : Fin k ↦ v (pivF b j) ≠ 0).card =
          (supp.filter fun x ↦ x ∈ Set.range (pivF b)).card := fun b ↦ by
        refine Finset.card_bij (fun j _ ↦ pivF b j) ?_ (fun j₁ _ j₂ _ h ↦ hinj b h) ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, j, rfl⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, supp] at hx
          obtain ⟨hvx, j, rfl⟩ := hx
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩, rfl⟩
      calc 21 = ∑ _ : Fin 7, 3 := by simp
        _ ≤ ∑ b : Fin 7, (Finset.univ.filter fun j : Fin k ↦ v (pivF b j) ≠ 0).card :=
            Finset.sum_le_sum fun b _ ↦ hex b
        _ = ∑ b : Fin 7, (supp.filter fun x ↦ x ∈ Set.range (pivF b)).card :=
            Finset.sum_congr rfl fun b _ ↦ hcard_eq b
    have hswap : (∑ b : Fin 7, (supp.filter fun x ↦ x ∈ Set.range (pivF b)).card) =
        ∑ x ∈ supp, (Finset.univ.filter fun b : Fin 7 ↦ x ∈ Set.range (pivF b)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hle5 : ∀ x : Fin n,
        (Finset.univ.filter fun b : Fin 7 ↦ x ∈ Set.range (pivF b)).card ≤ 5 := fun x ↦ by
      have hnodup : ((List.finRange 7).filter fun b ↦
          decide (x.1 ∈ pivs.getD b.1 [])).Nodup :=
        (List.nodup_finRange 7).filter _
      have hsub : Finset.univ.filter (fun b : Fin 7 ↦ x ∈ Set.range (pivF b)) ⊆
          ((List.finRange 7).filter fun b ↦ decide (x.1 ∈ pivs.getD b.1 [])).toFinset := by
        intro b hb
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hb).2
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
          true_and]
        have hb7 : b.1 < pivs.length := by have := b.2; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb7, Option.getD_some,
          ← congrArg Fin.val hj]
        exact List.getElem_mem _
      have hcard_cov := List.all_eq_true.mp hcov x.1 (List.mem_range.mpr x.2)
      simp only [decide_eq_true_eq] at hcard_cov
      exact (Finset.card_le_card hsub).trans
        (by rw [List.toFinset_card_of_nodup hnodup]; exact hcard_cov)
    have h5supp : (∑ x ∈ supp, (Finset.univ.filter fun b : Fin 7 ↦ x ∈ Set.range (pivF b)).card) ≤
        5 * supp.card := by
      calc (∑ x ∈ supp, (Finset.univ.filter fun b : Fin 7 ↦ x ∈ Set.range (pivF b)).card)
          ≤ ∑ _ ∈ supp, 5 := Finset.sum_le_sum fun x _ ↦ hle5 x
        _ = 5 * supp.card := by simp [mul_comm]
    have hsupp_eq : supp.card = hammingNorm v := by simp [supp, hammingNorm]
    have hnorm : 21 ≤ 5 * hammingNorm v := hsupp_eq ▸ hsum21.trans (hswap ▸ h5supp)
    omega

end Papers.arxiv_2504_15231
