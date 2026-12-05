module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.FourFermiSparseDiff

/-!
# Monomial Contraction Signatures and Bucket Grouping

Defines monomial contraction signatures (`MonSig`, `monSig`, `groupBySig`), run-length collapse
functions (`collapsePairsRun`, `collapseOffsRun`, `collapseMon`), bucketed product operations
(`joinCollapsed`, `collapseMulBuckets`), operator splits (`pairsDiffOp`, `toffsDiffOp`,
`freeDiffOp`), total order properties of `cmpPairDiff`/`cmpSig`/`cmpYDs`, canonical signature
matching (`monSig_eq_negSig_iff`), and grouping invariants (`groupBySig_*`).

## Main declarations

* `MonSig`, `cmpPairDiff`, `cmpSig`, `negSig`, `insPairDiff`, `toggleOdd`, `monSigAux`, `monSig`,
  `insBySig`, `groupBySig`.
* `collapsePairsRun`, `collapseOffsRun`, `collapseMon`, `cmpYDs`, `joinCollapsed`,
  `collapseMulBucketsFuel`, `collapseMulBuckets`, `ydsToMvR`.
* `pairsDiffOp`, `toffsDiffOp`, `freeDiffOp`, `reducedDiffOp_eq_split`.
* `cmpPairDiff_*`, `cmpSig_*`, `cmpYDs_*`, `monSig_eq_negSig_iff`, `groupBySig_*`,
  `polyToMvR_groupBySig`.
-/

public section

namespace Papers.arxiv_2510_20398

section CollapseDefs

/-- Monomial parity/difference signature over the variables `< offLim`: net pair balance
`c(2r) - c(2r+1)` for `r < np` (`pairDiff`), and odd-multiplicity off-diagonal indices in
`[2*np, offLim)` (`oddOff`). -/
structure MonSig where
  /-- Sorted association list of `(r, count(2r) - count(2r+1))` with nonzero differences. -/
  pairDiff : List (ℕ × ℤ)
  /-- Strictly increasing list of off-diagonal indices with odd multiplicity. -/
  oddOff : List ℕ
  deriving BEq, DecidableEq

/-- Lexicographic comparator on `List (ℕ × ℤ)`. -/
@[expose] def cmpPairDiff : List (ℕ × ℤ) → List (ℕ × ℤ) → Ordering
  | [], ys => match ys with | [] => .eq | _ :: _ => .lt
  | (r₁, d₁) :: xs, ys =>
    match ys with
    | [] => .gt
    | (r₂, d₂) :: ys' =>
      if r₁ < r₂ then .lt else if r₂ < r₁ then .gt
      else if d₁ < d₂ then .lt else if d₂ < d₁ then .gt
      else cmpPairDiff xs ys'

/-- Total comparator on `MonSig`. -/
@[expose] def cmpSig (s₁ s₂ : MonSig) : Ordering :=
  match cmpPairDiff s₁.pairDiff s₂.pairDiff with
  | .eq => listLexCmp s₁.oddOff s₂.oddOff
  | o => o

/-- Conjugate signature negating all pair differences while keeping odd off-diagonals fixed. -/
@[expose] def negSig (s : MonSig) : MonSig :=
  ⟨s.pairDiff.map (fun (r, d) ↦ (r, -d)), s.oddOff⟩

/-- Definitional unfolding of `negSig`. -/
theorem negSig_def (s : MonSig) :
    negSig s = ⟨s.pairDiff.map (fun (r, d) ↦ (r, -d)), s.oddOff⟩ := by rfl

/-- Insert/update `(r, d)` into a sorted `pairDiff` association list, deleting cancellations. -/
@[expose] def insPairDiff (r : ℕ) (d : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(r, d)]
  | (r', d') :: rest =>
    if r == r' then
      let s := d' + d
      if s == 0 then rest else (r, s) :: rest
    else if r < r' then (r, d) :: (r', d') :: rest
    else (r', d') :: insPairDiff r d rest

/-- Toggle presence of `v` in a strictly increasing `List ℕ`. -/
@[expose] def toggleOdd (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | w :: rest =>
    if v == w then rest
    else if v < w then v :: w :: rest
    else w :: toggleOdd v rest

/-- Accumulator pass computing `MonSig` from a sorted monomial `List ℕ`. -/
@[expose] def monSigAux (twoNp offLim : ℕ) :
    List ℕ → List (ℕ × ℤ) → List ℕ → MonSig
  | [], pd, oo => ⟨pd, oo⟩
  | v :: vs, pd, oo =>
    if v < twoNp then
      let pd' := insPairDiff (v / 2) (if v % 2 == 0 then 1 else -1) pd
      monSigAux twoNp offLim vs pd' oo
    else if v < offLim then
      monSigAux twoNp offLim vs pd (toggleOdd v oo)
    else ⟨pd, oo⟩

/-- Contraction signature of a sorted monomial `m : List ℕ`. -/
@[expose] def monSig (twoNp offLim : ℕ) (m : List ℕ) : MonSig :=
  monSigAux twoNp offLim m [] []

/-- Definitional unfolding of `monSig`. -/
theorem monSig_def (twoNp offLim : ℕ) (m : List ℕ) :
    monSig twoNp offLim m = monSigAux twoNp offLim m [] [] := by rfl

/-- Insert an element into a `MonSig`-sorted list of signature buckets. -/
@[expose] def insBySig {β : Type*} (k : MonSig) (x : β) :
    List (MonSig × List β) → List (MonSig × List β)
  | [] => [(k, [x])]
  | (k', xs) :: rest =>
    match cmpSig k k' with
    | .lt => (k, [x]) :: (k', xs) :: rest
    | .eq => (k', x :: xs) :: rest
    | .gt => (k', xs) :: insBySig k x rest

/-- Partition a list into buckets sorted strictly by `cmpSig` according to `keyOf`. -/
@[expose] def groupBySig {β : Type*} (keyOf : β → MonSig) (l : List β) :
    List (MonSig × List β) :=
  l.foldr (fun x acc ↦ insBySig (keyOf x) x acc) []

/-- Run-length collapse of conjugate pairs `< twoNp` in a sorted monomial `List ℕ`. -/
@[expose] def collapsePairsRun (twoNp : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℤ → List ℕ → Option (ℕ × ℤ × List ℕ)
  | _, c0, c1, yDeg, acc, [] =>
    if c0 == c1 then
      let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
      some (yDeg + c0, acc', [])
    else none
  | curPair, c0, c1, yDeg, acc, v :: vs =>
    if v < twoNp then
      let r := v / 2
      if r == curPair then
        if v % 2 == 0 then
          if c1 == 0 then collapsePairsRun twoNp curPair (c0 + 1) 0 yDeg acc vs
          else none
        else
          collapsePairsRun twoNp curPair c0 (c1 + 1) yDeg acc vs
      else if curPair < r then
        if c0 == c1 then
          let y' := yDeg + c0
          let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
          if v % 2 == 0 then collapsePairsRun twoNp r 1 0 y' acc' vs else none
        else none
      else none
    else
      if c0 == c1 then
        let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
        some (yDeg + c0, acc', v :: vs)
      else none

/-- Run-length collapse of off-diagonal variables `< offLim` in a sorted monomial `List ℕ`. -/
@[expose] def collapseOffsRun (offLim : ℕ) :
    ℕ → ℕ → ℕ → ℤ → List ℕ → Option (ℕ × ℤ × List ℕ)
  | _, cnt, yDeg, acc, [] =>
    if cnt % 2 == 0 then
      let k := cnt / 2
      let fac := if k == 0 then 1 else intEvenPairFactor k
      some (yDeg + k, acc * fac, [])
    else none
  | curV, cnt, yDeg, acc, v :: vs =>
    if v < offLim then
      if v == curV then
        collapseOffsRun offLim curV (cnt + 1) yDeg acc vs
      else if cnt % 2 == 0 then
        let k := cnt / 2
        let fac := if k == 0 then 1 else intEvenPairFactor k
        collapseOffsRun offLim v 1 (yDeg + k) (acc * fac) vs
      else none
    else if cnt % 2 == 0 then
      let k := cnt / 2
      let fac := if k == 0 then 1 else intEvenPairFactor k
      some (yDeg + k, acc * fac, v :: vs)
    else none

/-- Collapse variables `< offLim` of a single sorted monomial term `(m, c)`, shifting remaining
variables by `· - offLim`. -/
@[expose] def collapseMon (twoNp offLim : ℕ) (m : List ℕ) (c : ℤ) :
    Option ((ℕ × List ℕ) × ℤ) :=
  match collapsePairsRun twoNp 0 0 0 0 c m with
  | none => none
  | some (y1, c1, rest1) =>
    match collapseOffsRun offLim 0 0 y1 c1 rest1 with
    | none => none
    | some (y2, c2, ds) =>
      if c2 == 0 then none else some ((y2, ds.map (· - offLim)), c2)

/-- Comparator on `(yDeg, ds)` sparse monomials. -/
@[expose] def cmpYDs : (ℕ × List ℕ) → (ℕ × List ℕ) → Ordering
  | (y₁, d₁), (y₂, d₂) =>
    if y₁ < y₂ then .lt else if y₂ < y₁ then .gt else listLexCmp d₁ d₂

/-- Multiply and collapse two matching-signature buckets `bP` and `bQ`. -/
@[expose] def joinCollapsed (twoNp offLim : ℕ) (bP bQ : List (List ℕ × ℤ)) :
    List ((ℕ × List ℕ) × ℤ) :=
  let rows := bP.map fun (m₁, c₁) ↦
    let rowTerms := bQ.filterMap fun (m₂, c₂) ↦
      match collapseMon twoNp offLim (mergeMon m₁ m₂) (c₁ * c₂) with
      | none => none
      | some term => some [term]
    mergeSortPolyBy cmpYDs rowTerms
  mergeSortPolyBy cmpYDs rows

/-- Fuel-bounded two-pointer join over sorted signature buckets `ps` and `qs`. -/
@[expose] def collapseMulBucketsFuel (twoNp offLim : ℕ) :
    ℕ → List (MonSig × List (List ℕ × ℤ)) → List (MonSig × List (List ℕ × ℤ)) →
      List ((ℕ × List ℕ) × ℤ)
  | 0, _, _ => []
  | fuel + 1, ps, qs =>
    match ps with
    | [] => []
    | (s₁, bP) :: ps' =>
      match qs with
      | [] => []
      | (s₂, bQ) :: qs' =>
        match cmpSig s₁ s₂ with
        | .lt => collapseMulBucketsFuel twoNp offLim fuel ps' qs
        | .gt => collapseMulBucketsFuel twoNp offLim fuel ps qs'
        | .eq =>
          addPolyBy cmpYDs (joinCollapsed twoNp offLim bP bQ)
            (collapseMulBucketsFuel twoNp offLim fuel ps' qs')

/-- Sorted two-pointer join over matching signature buckets `ps` and `qs`. -/
@[expose] def collapseMulBuckets (twoNp offLim : ℕ)
    (ps qs : List (MonSig × List (List ℕ × ℤ))) : List ((ℕ × List ℕ) × ℤ) :=
  collapseMulBucketsFuel twoNp offLim (ps.length + qs.length) ps qs

/-- Unfolding of `collapsePairsRun` on the empty list. -/
theorem collapsePairsRun_nil (twoNp curPair c0 c1 yDeg : ℕ) (acc : ℤ) :
    collapsePairsRun twoNp curPair c0 c1 yDeg acc [] =
      if c0 == c1 then
        let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
        some (yDeg + c0, acc', [])
      else none := by rfl

/-- Unfolding of `collapsePairsRun` on a cons cell. -/
theorem collapsePairsRun_cons (twoNp curPair c0 c1 yDeg : ℕ) (acc : ℤ) (v : ℕ)
    (vs : List ℕ) :
    collapsePairsRun twoNp curPair c0 c1 yDeg acc (v :: vs) =
      if v < twoNp then
        let r := v / 2
        if r == curPair then
          if v % 2 == 0 then
            if c1 == 0 then collapsePairsRun twoNp curPair (c0 + 1) 0 yDeg acc vs
            else none
          else
            collapsePairsRun twoNp curPair c0 (c1 + 1) yDeg acc vs
        else if curPair < r then
          if c0 == c1 then
            let y' := yDeg + c0
            let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
            if v % 2 == 0 then collapsePairsRun twoNp r 1 0 y' acc' vs else none
          else none
        else none
      else
        if c0 == c1 then
          let acc' := if c0 == 0 then acc else acc * intNegTwoPowFac c0
          some (yDeg + c0, acc', v :: vs)
        else none := by rfl

/-- Unfolding of `collapseOffsRun` on the empty list. -/
theorem collapseOffsRun_nil (offLim curV cnt yDeg : ℕ) (acc : ℤ) :
    collapseOffsRun offLim curV cnt yDeg acc [] =
      if cnt % 2 == 0 then
        let k := cnt / 2
        let fac := if k == 0 then 1 else intEvenPairFactor k
        some (yDeg + k, acc * fac, [])
      else none := by rfl

/-- Unfolding of `collapseOffsRun` on a cons cell. -/
theorem collapseOffsRun_cons (offLim curV cnt yDeg : ℕ) (acc : ℤ) (v : ℕ) (vs : List ℕ) :
    collapseOffsRun offLim curV cnt yDeg acc (v :: vs) =
      if v < offLim then
        if v == curV then
          collapseOffsRun offLim curV (cnt + 1) yDeg acc vs
        else if cnt % 2 == 0 then
          let k := cnt / 2
          let fac := if k == 0 then 1 else intEvenPairFactor k
          collapseOffsRun offLim v 1 (yDeg + k) (acc * fac) vs
        else none
      else if cnt % 2 == 0 then
        let k := cnt / 2
        let fac := if k == 0 then 1 else intEvenPairFactor k
        some (yDeg + k, acc * fac, v :: vs)
      else none := by rfl

/-- Definitional unfolding of `collapseMon`. -/
theorem collapseMon_def (twoNp offLim : ℕ) (m : List ℕ) (c : ℤ) :
    collapseMon twoNp offLim m c =
      match collapsePairsRun twoNp 0 0 0 0 c m with
      | none => none
      | some (y1, c1, rest1) =>
        match collapseOffsRun offLim 0 0 y1 c1 rest1 with
        | none => none
        | some (y2, c2, ds) =>
          if c2 == 0 then none else some ((y2, ds.map (· - offLim)), c2) := by rfl

/-- Definitional unfolding of `joinCollapsed`. -/
theorem joinCollapsed_def (twoNp offLim : ℕ) (bP bQ : List (List ℕ × ℤ)) :
    joinCollapsed twoNp offLim bP bQ =
      let rows := bP.map fun (m₁, c₁) ↦
        let rowTerms := bQ.filterMap fun (m₂, c₂) ↦
          match collapseMon twoNp offLim (mergeMon m₁ m₂) (c₁ * c₂) with
          | none => none
          | some term => some [term]
        mergeSortPolyBy cmpYDs rowTerms
      mergeSortPolyBy cmpYDs rows := by rfl

/-- Unfolding of `collapseMulBucketsFuel` at `fuel = 0`. -/
theorem collapseMulBucketsFuel_zero (twoNp offLim : ℕ)
    (ps qs : List (MonSig × List (List ℕ × ℤ))) :
    collapseMulBucketsFuel twoNp offLim 0 ps qs = [] := by rfl

/-- Unfolding of `collapseMulBucketsFuel` when `ps` is empty. -/
theorem collapseMulBucketsFuel_succ_nil (twoNp offLim fuel : ℕ)
    (qs : List (MonSig × List (List ℕ × ℤ))) :
    collapseMulBucketsFuel twoNp offLim (fuel + 1) [] qs = [] := by rfl

/-- Unfolding of `collapseMulBucketsFuel` when `qs` is empty. -/
theorem collapseMulBucketsFuel_succ_cons_nil (twoNp offLim fuel : ℕ)
    (p0 : MonSig × List (List ℕ × ℤ)) (ps : List (MonSig × List (List ℕ × ℤ))) :
    collapseMulBucketsFuel twoNp offLim (fuel + 1) (p0 :: ps) [] = [] := by rfl

/-- Unfolding of `collapseMulBucketsFuel` when both bucket lists are non-empty. -/
theorem collapseMulBucketsFuel_succ_cons_cons (twoNp offLim fuel : ℕ)
    (s₁ s₂ : MonSig) (bP bQ : List (List ℕ × ℤ))
    (ps' qs' : List (MonSig × List (List ℕ × ℤ))) :
    collapseMulBucketsFuel twoNp offLim (fuel + 1) ((s₁, bP) :: ps') ((s₂, bQ) :: qs') =
      match cmpSig s₁ s₂ with
      | .lt => collapseMulBucketsFuel twoNp offLim fuel ps' ((s₂, bQ) :: qs')
      | .gt => collapseMulBucketsFuel twoNp offLim fuel ((s₁, bP) :: ps') qs'
      | .eq =>
        addPolyBy cmpYDs (joinCollapsed twoNp offLim bP bQ)
          (collapseMulBucketsFuel twoNp offLim fuel ps' qs') := by rfl

/-- Definitional unfolding of `collapseMulBuckets`. -/
theorem collapseMulBuckets_def (twoNp offLim : ℕ)
    (ps qs : List (MonSig × List (List ℕ × ℤ))) :
    collapseMulBuckets twoNp offLim ps qs =
      collapseMulBucketsFuel twoNp offLim (ps.length + qs.length) ps qs := by rfl

noncomputable section

/-- Interpret a sparse `(yDeg, ds)` polynomial into `MvPolynomial ℕ R` with coupling `c` and
variable offset `offLim`. -/
def ydsToMvR (offLim : ℕ) {R : Type*} [CommRing R] (c : R)
    (L : List ((ℕ × List ℕ) × ℤ)) : MvPolynomial ℕ R :=
  evalList (fun yd ↦ MvPolynomial.C (c ^ yd.1) * monToMvR (yd.2.map (offLim + ·))) L

/-- Definitional unfolding of `ydsToMvR`. -/
theorem ydsToMvR_def (offLim : ℕ) {R : Type*} [CommRing R] (c : R)
    (L : List ((ℕ × List ℕ) × ℤ)) :
    ydsToMvR offLim c L =
      evalList (fun yd ↦ MvPolynomial.C (c ^ yd.1) * monToMvR (yd.2.map (offLim + ·))) L := by
  rfl

/-- Conjugate-pair part of `reducedDiffOp p c`. -/
def pairsDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  (-2 * c) • ∑ r ∈ Finset.range (pairsNat p).length,
    (MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (2 * r + 1)).toLinearMap

/-- Definitional unfolding of `pairsDiffOp`. -/
theorem pairsDiffOp_def (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    pairsDiffOp p c = (-2 * c) • ∑ r ∈ Finset.range (pairsNat p).length,
      (MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (2 * r + 1)).toLinearMap := by rfl

/-- Off-diagonal self-contraction part of `reducedDiffOp p c`. -/
def toffsDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  c • ∑ l ∈ Finset.range (toffNat p).length,
    (MvPolynomial.pderiv (2 * (pairsNat p).length + l)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (2 * (pairsNat p).length + l)).toLinearMap

/-- Definitional unfolding of `toffsDiffOp`. -/
theorem toffsDiffOp_def (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    toffsDiffOp p c = c • ∑ l ∈ Finset.range (toffNat p).length,
      (MvPolynomial.pderiv (2 * (pairsNat p).length + l)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (2 * (pairsNat p).length + l)).toLinearMap := by rfl

/-- Free-coordinate `offLim + i` contraction part of `reducedDiffOp p c`. -/
def freeDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  let offLim := 2 * (pairsNat p).length + (toffNat p).length
  (-2 * c) • ((pairsNat p).map fun ij ↦
    (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum

/-- Definitional unfolding of `freeDiffOp`. -/
theorem freeDiffOp_def (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    freeDiffOp p c =
      let offLim := 2 * (pairsNat p).length + (toffNat p).length
      (-2 * c) • ((pairsNat p).map fun ij ↦
        (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum := by rfl

/-- Decomposition of `reducedDiffOp` into pair, off-diagonal, and free differential pieces. -/
theorem reducedDiffOp_eq_split (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    reducedDiffOp p c = pairsDiffOp p c + toffsDiffOp p c + freeDiffOp p c := by
  rw [reducedDiffOp_def, pairsDiffOp_def, toffsDiffOp_def, freeDiffOp_def]

end

end CollapseDefs

section ComparatorsAndSignatures

/-- `cmpPairDiff a b = .eq ↔ a = b`. -/
theorem cmpPairDiff_eq_iff : ∀ a b : List (ℕ × ℤ), cmpPairDiff a b = .eq ↔ a = b
  | [], [] => by simp [cmpPairDiff]
  | [], _ :: _ => by simp [cmpPairDiff]
  | _ :: _, [] => by simp [cmpPairDiff]
  | (r₁, d₁) :: xs, (r₂, d₂) :: ys => by
    simp only [cmpPairDiff]; split_ifs with h1 h2 h3 h4
    · constructor
      · intro h; cases h
      · intro h; cases h; omega
    · constructor
      · intro h; cases h
      · intro h; cases h; omega
    · constructor
      · intro h; cases h
      · intro h; cases h; omega
    · constructor
      · intro h; cases h
      · intro h; cases h; omega
    · have hr : r₁ = r₂ := by omega
      have hd : d₁ = d₂ := by omega
      subst hr; subst hd; simpa using cmpPairDiff_eq_iff xs ys

/-- `cmpPairDiff a b = .lt ↔ cmpPairDiff b a = .gt`. -/
theorem cmpPairDiff_lt_gt :
    ∀ a b : List (ℕ × ℤ), cmpPairDiff a b = .lt ↔ cmpPairDiff b a = .gt
  | [], [] => by simp [cmpPairDiff]
  | [], _ :: _ => by simp [cmpPairDiff]
  | _ :: _, [] => by simp [cmpPairDiff]
  | (r₁, d₁) :: xs, (r₂, d₂) :: ys => by
    simp only [cmpPairDiff]; rcases lt_trichotomy r₁ r₂ with hr | rfl | hr
    · simp [hr, not_lt_of_gt hr]
    · rcases lt_trichotomy d₁ d₂ with hd | rfl | hd
      · simp [hd, not_lt_of_gt hd]
      · simp [cmpPairDiff_lt_gt xs ys]
      · simp [hd, not_lt_of_gt hd]
    · simp [hr, not_lt_of_gt hr]

/-- Transitivity of `cmpPairDiff _ _ = .lt`. -/
theorem cmpPairDiff_lt_trans :
    ∀ a b c : List (ℕ × ℤ),
      cmpPairDiff a b = .lt → cmpPairDiff b c = .lt → cmpPairDiff a c = .lt
  | [], _, [], _, hbc => by cases ‹List (ℕ × ℤ)› <;> simp [cmpPairDiff] at hbc
  | [], _, _ :: _, _, _ => by simp [cmpPairDiff]
  | _ :: _, [], _, hab, _ => by simp [cmpPairDiff] at hab
  | _ :: _, _ :: _, [], _, hbc => by simp [cmpPairDiff] at hbc
  | (r₁, d₁) :: xs, (r₂, d₂) :: ys, (r₃, d₃) :: zs, hab, hbc => by
    simp only [cmpPairDiff] at hab hbc ⊢
    rcases lt_trichotomy r₁ r₂ with hr12 | rfl | hr21
    · rcases lt_trichotomy r₂ r₃ with hr23 | rfl | hr32
      · simp [lt_trans hr12 hr23]
      · simp [hr12]
      · simp [hr32, not_lt_of_gt hr32] at hbc
    · rcases lt_trichotomy r₁ r₃ with hr13 | rfl | hr31
      · simp [hr13]
      · rcases lt_trichotomy d₁ d₂ with hd12 | rfl | hd21
        · rcases lt_trichotomy d₂ d₃ with hd23 | rfl | hd32
          · simp [lt_trans hd12 hd23]
          · simp [hd12]
          · simp [hd32, not_lt_of_gt hd32] at hbc
        · rcases lt_trichotomy d₁ d₃ with hd13 | rfl | hd31
          · simp [hd13]
          · simp only [lt_self_iff_false, ↓reduceIte] at hab hbc ⊢
            exact cmpPairDiff_lt_trans xs ys zs hab hbc
          · simp [hd31, not_lt_of_gt hd31] at hbc
        · simp [hd21, not_lt_of_gt hd21] at hab
      · simp [hr31, not_lt_of_gt hr31] at hbc
    · simp [hr21, not_lt_of_gt hr21] at hab

/-- `cmpSig a b = .eq ↔ a = b`. -/
theorem cmpSig_eq_iff (a b : MonSig) : cmpSig a b = .eq ↔ a = b := by
  rcases a with ⟨p1, o1⟩; rcases b with ⟨p2, o2⟩
  dsimp only [cmpSig]; rcases h : cmpPairDiff p1 p2 with _ | _ | _
  · constructor
    · intro h'; cases h'
    · intro h'; injection h' with hp _; subst hp
      exact absurd h (by simp [(cmpPairDiff_eq_iff _ _).mpr rfl])
  · have hp := (cmpPairDiff_eq_iff p1 p2).mp h; subst hp
    simpa [MonSig.mk.injEq] using listLexCmp_eq_iff o1 o2
  · constructor
    · intro h'; cases h'
    · intro h'; injection h' with hp _; subst hp
      exact absurd h (by simp [(cmpPairDiff_eq_iff _ _).mpr rfl])

/-- `cmpSig a b = .lt ↔ cmpSig b a = .gt`. -/
theorem cmpSig_lt_gt (a b : MonSig) : cmpSig a b = .lt ↔ cmpSig b a = .gt := by
  dsimp only [cmpSig]; rcases h : cmpPairDiff a.pairDiff b.pairDiff with _ | _ | _
  · have h' := (cmpPairDiff_lt_gt _ _).mp h; simp [h']
  · have hp := (cmpPairDiff_eq_iff _ _).mp h; rw [hp]
    simpa [(cmpPairDiff_eq_iff b.pairDiff b.pairDiff).mpr rfl] using
      listLexCmp_lt_gt a.oddOff b.oddOff
  · have h' := (cmpPairDiff_lt_gt b.pairDiff a.pairDiff).mpr h; simp [h']

/-- Transitivity of `cmpSig _ _ = .lt`. -/
theorem cmpSig_lt_trans (a b c : MonSig) :
    cmpSig a b = .lt → cmpSig b c = .lt → cmpSig a c = .lt := by
  dsimp only [cmpSig]
  rcases h1 : cmpPairDiff a.pairDiff b.pairDiff with _ | _ | _ <;>
    rcases h2 : cmpPairDiff b.pairDiff c.pairDiff with _ | _ | _ <;>
    intro hab hbc
  · simp [cmpPairDiff_lt_trans _ _ _ h1 h2]
  · rw [(cmpPairDiff_eq_iff _ _).mp h2] at h1; simp [h1]
  · cases hbc
  · rw [(cmpPairDiff_eq_iff _ _).mp h1] at *; simp [h2]
  · have h1' := (cmpPairDiff_eq_iff _ _).mp h1; have h2' := (cmpPairDiff_eq_iff _ _).mp h2
    rw [h1', h2', (cmpPairDiff_eq_iff c.pairDiff c.pairDiff).mpr rfl]
    exact listLexCmp_lt_trans _ _ _ hab hbc
  · cases hbc
  · cases hab
  · cases hab
  · cases hab

/-- `cmpYDs a b = .eq ↔ a = b`. -/
theorem cmpYDs_eq_iff (a b : ℕ × List ℕ) : cmpYDs a b = .eq ↔ a = b := by
  rcases a with ⟨y₁, d₁⟩; rcases b with ⟨y₂, d₂⟩
  simp only [cmpYDs]; split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h; cases h; omega
  · constructor
    · intro h; cases h
    · intro h; cases h; omega
  · have hy : y₁ = y₂ := by omega
    subst hy; simpa using listLexCmp_eq_iff d₁ d₂

/-- `cmpYDs a b = .lt ↔ cmpYDs b a = .gt`. -/
theorem cmpYDs_lt_gt (a b : ℕ × List ℕ) : cmpYDs a b = .lt ↔ cmpYDs b a = .gt := by
  rcases a with ⟨y₁, d₁⟩; rcases b with ⟨y₂, d₂⟩
  dsimp only [cmpYDs]; rcases lt_trichotomy y₁ y₂ with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp [listLexCmp_lt_gt]
  · simp [h, not_lt_of_gt h]

/-- Transitivity of `cmpYDs _ _ = .lt`. -/
theorem cmpYDs_lt_trans (a b c : ℕ × List ℕ) :
    cmpYDs a b = .lt → cmpYDs b c = .lt → cmpYDs a c = .lt := by
  rcases a with ⟨y₁, d₁⟩; rcases b with ⟨y₂, d₂⟩; rcases c with ⟨y₃, d₃⟩
  dsimp only [cmpYDs]
  rcases lt_trichotomy y₁ y₂ with h12 | rfl | h21
  · rcases lt_trichotomy y₂ y₃ with h23 | rfl | h32 <;> intro hab hbc
    · simp [lt_trans h12 h23]
    · simp [h12]
    · simp [h32, not_lt_of_gt h32] at hbc
  · rcases lt_trichotomy y₁ y₃ with h13 | rfl | h31 <;> intro hab hbc
    · simp [h13]
    · simp only [lt_self_iff_false, ↓reduceIte] at hab hbc ⊢
      exact listLexCmp_lt_trans d₁ d₂ d₃ hab hbc
    · simp [h31, not_lt_of_gt h31] at hbc
  · intro hab _; simp [h21, not_lt_of_gt h21] at hab

private def lookupZ : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (r', d) :: rest, r => if r = r' then d else lookupZ rest r

private lemma lookupZ_eq_zero_of_lt :
    ∀ (pd : List (ℕ × ℤ)) (r : ℕ), pd.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ x ∈ pd, r < x.1) → lookupZ pd r = 0
  | [], _, _, _ => rfl
  | (r', d) :: rest, r, hpw, hlt => by
    have hlt' := hlt (r', d) (List.mem_cons_self ..)
    dsimp only [lookupZ]
    rw [ite_eq_right (by dsimp only at hlt'; omega)]
    exact lookupZ_eq_zero_of_lt rest r (List.pairwise_cons.mp hpw).2
      fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)

private def GoodPD (pd : List (ℕ × ℤ)) : Prop :=
  pd.Pairwise (fun a b ↦ a.1 < b.1) ∧ ∀ x ∈ pd, x.2 ≠ 0

private lemma goodPD_eq_of_lookupZ :
    ∀ {p₁ p₂ : List (ℕ × ℤ)}, GoodPD p₁ → GoodPD p₂ →
      (∀ r, lookupZ p₁ r = lookupZ p₂ r) → p₁ = p₂
  | [], [], _, _, _ => rfl
  | [], (r₂, d₂) :: _, _, h₂, hl => by
    have h0 := hl r₂
    have hne := h₂.2 (r₂, d₂) (List.mem_cons_self ..)
    simp only [lookupZ, ↓reduceIte] at h0; exact absurd h0.symm hne
  | (r₁, d₁) :: _, [], h₁, _, hl => by
    have h0 := hl r₁
    have hne := h₁.2 (r₁, d₁) (List.mem_cons_self ..)
    simp only [lookupZ, ↓reduceIte] at h0; exact absurd h0 hne
  | (r₁, d₁) :: q₁, (r₂, d₂) :: q₂, h₁, h₂, hl => by
    rcases lt_trichotomy r₁ r₂ with hr | rfl | hr
    · have h0 := hl r₁
      have hne := h₁.2 (r₁, d₁) (List.mem_cons_self ..)
      have hz := lookupZ_eq_zero_of_lt ((r₂, d₂) :: q₂) r₁ h₂.1 fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hr
        · exact lt_trans hr ((List.pairwise_cons.mp h₂.1).1 x hx')
      simp only [lookupZ, ↓reduceIte] at h0 hz; exact absurd (h0.trans hz) hne
    · have hd : d₁ = d₂ := by simpa [lookupZ] using hl r₁
      subst hd
      have hq : q₁ = q₂ := goodPD_eq_of_lookupZ
        ⟨(List.pairwise_cons.mp h₁.1).2, fun x hx ↦ h₁.2 x (List.mem_cons_of_mem _ hx)⟩
        ⟨(List.pairwise_cons.mp h₂.1).2, fun x hx ↦ h₂.2 x (List.mem_cons_of_mem _ hx)⟩
        fun r ↦ by
          by_cases hrr₁ : r = r₁
          · subst hrr₁
            rw [lookupZ_eq_zero_of_lt q₁ r (List.pairwise_cons.mp h₁.1).2
                (List.pairwise_cons.mp h₁.1).1,
              lookupZ_eq_zero_of_lt q₂ r (List.pairwise_cons.mp h₂.1).2
                (List.pairwise_cons.mp h₂.1).1]
          · simpa [lookupZ, hrr₁] using hl r
      rw [hq]
    · have h0 := hl r₂
      have hne := h₂.2 (r₂, d₂) (List.mem_cons_self ..)
      have hz := lookupZ_eq_zero_of_lt ((r₁, d₁) :: q₁) r₂ h₁.1 fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hr
        · exact lt_trans hr ((List.pairwise_cons.mp h₁.1).1 x hx')
      simp only [lookupZ, ↓reduceIte] at h0 hz; exact absurd (h0.symm.trans hz) hne

private lemma insPairDiff_mem_lt {r : ℕ} {d : ℤ} {pd : List (ℕ × ℤ)} {k : ℕ}
    (hk : k < r) (hpd : ∀ x ∈ pd, k < x.1) :
    ∀ x ∈ insPairDiff r d pd, k < x.1 := by
  induction pd with
  | nil => intro x hx; simp only [insPairDiff, List.mem_singleton] at hx; rw [hx]; exact hk
  | cons p rest ih =>
    rcases p with ⟨r', d'⟩; dsimp only [insPairDiff]
    have hk' := hpd (r', d') (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, k < x.1 := fun x hx ↦ hpd x (List.mem_cons_of_mem _ hx)
    split_ifs
    · exact hrest
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk
      · exact hrest x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk
      · exact hpd x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk'
      · exact ih hrest x hx'

private lemma insPairDiff_spec {r : ℕ} {d : ℤ} (hd : d ≠ 0) :
    ∀ {pd : List (ℕ × ℤ)}, GoodPD pd →
      GoodPD (insPairDiff r d pd) ∧
        ∀ x, lookupZ (insPairDiff r d pd) x = lookupZ pd x + if x = r then d else 0
  | [], _ => ⟨⟨List.pairwise_singleton _ _, fun x hx ↦ by
      simp only [insPairDiff, List.mem_singleton] at hx; rw [hx]; exact hd⟩,
    fun x ↦ by simp [insPairDiff, lookupZ, eq_comm]⟩
  | (r', d') :: rest, hpd => by
    have hrest_pw := (List.pairwise_cons.mp hpd.1).2
    have hrest_lt := (List.pairwise_cons.mp hpd.1).1
    have hrest_ne : ∀ x ∈ rest, x.2 ≠ 0 := fun x hx ↦ hpd.2 x (List.mem_cons_of_mem _ hx)
    have hr'_ne : d' ≠ 0 := hpd.2 (r', d') (List.mem_cons_self ..)
    dsimp only [insPairDiff]
    by_cases hrr' : r = r'
    · subst hrr'; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : d' + d = 0
      · simp only [hs, beq_self_eq_true, ↓reduceIte]
        refine ⟨⟨hrest_pw, hrest_ne⟩, fun x ↦ ?_⟩
        by_cases hxr : x = r
        · subst hxr; rw [lookupZ_eq_zero_of_lt rest x hrest_pw hrest_lt]
          simp [lookupZ, hs]
        · simp [lookupZ, hxr]
      · have hs' : (d' + d == 0) = false := beq_false_of_ne hs
        rw [ite_eq_right (by simp [hs])]
        refine ⟨⟨List.pairwise_cons.mpr ⟨hrest_lt, hrest_pw⟩, fun y hy ↦ ?_⟩, fun x ↦ ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hs
          · exact hrest_ne y hy'
        · by_cases hxr : x = r
          · subst hxr; simp [lookupZ]
          · simp [lookupZ, hxr]
    · have hbeq : (r == r') = false := beq_false_of_ne hrr'
      rw [ite_eq_right (by simp [hrr'])]
      by_cases hlt : r < r'
      · rw [ite_eq_left hlt]
        refine ⟨⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpd.1⟩, fun y hy ↦ ?_⟩, fun x ↦ ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hlt
          · exact lt_trans hlt (hrest_lt y hy')
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hd
          · exact hpd.2 y hy'
        · by_cases hxr : x = r
          · subst hxr
            rw [lookupZ_eq_zero_of_lt ((r', d') :: rest) x hpd.1 fun y hy ↦ by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hlt
              · exact lt_trans hlt (hrest_lt y hy')]
            simp [lookupZ]
          · simp [lookupZ, hxr]
      · rw [ite_eq_right hlt]
        have hgt : r' < r := by omega
        obtain ⟨ih_good, ih_look⟩ := insPairDiff_spec (r := r) (d := d) hd (pd := rest)
          ⟨hrest_pw, hrest_ne⟩
        refine ⟨⟨List.pairwise_cons.mpr ⟨insPairDiff_mem_lt hgt hrest_lt, ih_good.1⟩,
          fun y hy ↦ ?_⟩, fun x ↦ ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact hr'_ne
          · exact ih_good.2 y hy'
        · by_cases hxr' : x = r'
          · subst hxr'; simp [lookupZ, Ne.symm hrr']
          · simp [lookupZ, hxr', ih_look x]

private lemma toggleOdd_mem_gt {v k : ℕ} {oo : List ℕ} (hk : k < v) (hoo : ∀ x ∈ oo, k < x) :
    ∀ x ∈ toggleOdd v oo, k < x := by
  induction oo with
  | nil => intro x hx; simp only [toggleOdd, List.mem_singleton] at hx; rw [hx]; exact hk
  | cons w rest ih =>
    dsimp only [toggleOdd]
    have hkw := hoo w (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, k < x := fun x hx ↦ hoo x (List.mem_cons_of_mem _ hx)
    split_ifs
    · exact hrest
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk
      · exact hoo x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hkw
      · exact ih hrest x hx'

private lemma toggleOdd_spec (v : ℕ) :
    ∀ {oo : List ℕ}, oo.Pairwise (· < ·) →
      (toggleOdd v oo).Pairwise (· < ·) ∧
        ∀ x, x ∈ toggleOdd v oo ↔ if x = v then v ∉ oo else x ∈ oo
  | [], _ => ⟨List.pairwise_singleton _ _, fun x ↦ by simp [toggleOdd]⟩
  | w :: rest, hoo => by
    have hpw := (List.pairwise_cons.mp hoo).2
    have hlt := (List.pairwise_cons.mp hoo).1
    dsimp only [toggleOdd]
    by_cases hvw : v = w
    · subst hvw; simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨hpw, fun x ↦ ?_⟩
      by_cases hxw : x = v
      · subst hxw
        have hnot : x ∉ rest := fun hmem ↦ (lt_irrefl x) (hlt x hmem)
        simp [hnot]
      · simp [hxw]
    · rw [ite_eq_right (by simp [hvw])]
      by_cases hltvw : v < w
      · rw [ite_eq_left hltvw]
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hoo⟩, fun x ↦ ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hltvw
          · exact lt_trans hltvw (hlt x hx')
        · by_cases hxv : x = v
          · subst hxv
            have hnot : x ∉ w :: rest := fun hm ↦ by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hvw rfl
              · exact lt_irrefl x (lt_trans hltvw (hlt x hm'))
            simp [hnot]
          · simp [hxv]
      · rw [ite_eq_right hltvw]
        have hgt : w < v := by omega
        obtain ⟨ih_pw, ih_mem⟩ := toggleOdd_spec v hpw
        refine ⟨List.pairwise_cons.mpr ⟨toggleOdd_mem_gt hgt hlt, ih_pw⟩, fun x ↦ ?_⟩
        by_cases hxv : x = v
        · subst hxv; simp [hvw, ih_mem x]
        · simp [hxv, ih_mem x]

private lemma eq_of_pairwise_lt_mem :
    ∀ {o₁ o₂ : List ℕ}, o₁.Pairwise (· < ·) → o₂.Pairwise (· < ·) →
      (∀ x, x ∈ o₁ ↔ x ∈ o₂) → o₁ = o₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hm => absurd ((hm y).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: _, [], _, _, hm => absurd ((hm x).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: xs, y :: ys, h₁, h₂, hm => by
    have hxy : x = y := by
      have hx := (hm x).mp (List.mem_cons_self ..)
      have hy := (hm y).mpr (List.mem_cons_self ..)
      have h1' : x = y ∨ x ∈ ys := List.mem_cons.mp hx
      have h2' : y = x ∨ y ∈ xs := List.mem_cons.mp hy
      rcases h1' with rfl | hxs
      · rfl
      · rcases h2' with rfl | hys
        · rfl
        · exfalso
          exact lt_irrefl x (lt_trans ((List.pairwise_cons.mp h₁).1 y hys)
            ((List.pairwise_cons.mp h₂).1 x hxs))
    have hx1 : x ∉ xs := fun h ↦ lt_irrefl x ((List.pairwise_cons.mp h₁).1 x h)
    have hy2 : y ∉ ys := fun h ↦ lt_irrefl y ((List.pairwise_cons.mp h₂).1 y h)
    have hx2 : x ∉ ys := hxy ▸ hy2
    have hsub := eq_of_pairwise_lt_mem (List.pairwise_cons.mp h₁).2
      (List.pairwise_cons.mp h₂).2 fun z ↦ by
        by_cases hzx : z = x
        · rw [hzx]; simp [hx1, hx2]
        · have hzy : z ≠ y := hxy ▸ hzx
          simpa [hzx, hzy] using hm z
    rw [hxy, hsub]

private lemma goodPD_negPairDiff {pd : List (ℕ × ℤ)} (h : GoodPD pd) :
    GoodPD (pd.map fun (r, d) ↦ (r, -d)) ∧
      ∀ r, lookupZ (pd.map fun (r, d) ↦ (r, -d)) r = -lookupZ pd r := by
  induction pd with
  | nil => simp [GoodPD, lookupZ]
  | cons x rest ih =>
    rcases x with ⟨r', d'⟩
    obtain ⟨ih_good, ih_look⟩ := ih ⟨(List.pairwise_cons.mp h.1).2,
      fun y hy ↦ h.2 y (List.mem_cons_of_mem _ hy)⟩
    refine ⟨⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih_good.1⟩, fun y hy ↦ ?_⟩, fun r ↦ ?_⟩
    · simp only [List.mem_map] at hy
      rcases hy with ⟨⟨a, b⟩, hab, rfl⟩
      exact (List.pairwise_cons.mp h.1).1 (a, b) hab
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact neg_ne_zero.mpr (h.2 (r', d') (List.mem_cons_self ..))
      · exact ih_good.2 y hy'
    · by_cases hrr' : r = r'
      · subst hrr'; simp [lookupZ]
      · simp [lookupZ, hrr', ih_look r]

private lemma monSigAux_spec (np offLim : ℕ) (hoff : 2 * np ≤ offLim) :
    ∀ (m : List ℕ) (pd : List (ℕ × ℤ)) (oo : List ℕ),
      m.Pairwise (· ≤ ·) → GoodPD pd → oo.Pairwise (· < ·) →
      let res := monSigAux (2 * np) offLim m pd oo
      GoodPD res.pairDiff ∧ res.oddOff.Pairwise (· < ·) ∧
        (∀ r, lookupZ res.pairDiff r = lookupZ pd r +
          if r < np then (m.count (2 * r) : ℤ) - (m.count (2 * r + 1) : ℤ) else 0) ∧
        (∀ v, v ∈ res.oddOff ↔
          if 2 * np ≤ v ∧ v < offLim then (m.count v % 2 = 1 ↔ v ∉ oo) else v ∈ oo)
  | [], pd, oo, _, hpd, hoo => by
    refine ⟨hpd, hoo, fun r ↦ by simp [monSigAux], fun v ↦ ?_⟩
    split_ifs <;> simp [monSigAux]
  | v :: vs, pd, oo, hm, hpd, hoo => by
    have hvs_pw := (List.pairwise_cons.mp hm).2
    have hvs_le := (List.pairwise_cons.mp hm).1
    dsimp only [monSigAux]
    by_cases hv1 : v < 2 * np
    · rw [ite_eq_left hv1]
      let d : ℤ := if v % 2 == 0 then 1 else -1
      have hd : d ≠ 0 := by dsimp only [d]; split_ifs <;> decide
      obtain ⟨hpd', hlook'⟩ := insPairDiff_spec (r := v / 2) hd hpd
      obtain ⟨gpd, goo, hl, hmem⟩ :=
        monSigAux_spec np offLim hoff vs (insPairDiff (v / 2) d pd) oo hvs_pw hpd' hoo
      refine ⟨gpd, goo, fun r ↦ ?_, fun w ↦ ?_⟩
      · rw [hl r, hlook' r]
        by_cases hrnp : r < np
        · rw [ite_eq_left hrnp, ite_eq_left hrnp, List.count_cons, List.count_cons]
          by_cases h2r : v = 2 * r
          · subst h2r
            have hd1 : d = 1 := by simp [d]
            have hvr : (2 * r) / 2 = r := by omega
            simp [hd1, hvr]; omega
          · by_cases h2r1 : v = 2 * r + 1
            · subst h2r1
              have hd1 : d = -1 := by simp [d]
              have hvr : (2 * r + 1) / 2 = r := by omega
              simp [hd1, hvr]; omega
            · have hvr : r ≠ v / 2 := by omega
              simp [hvr, beq_false_of_ne h2r, beq_false_of_ne h2r1]
        · have hvr : r ≠ v / 2 := by omega
          simp [hrnp, hvr]
      · rw [hmem w]
        by_cases hw : 2 * np ≤ w ∧ w < offLim
        · have hne : w ≠ v := by omega
          simp [hw, Ne.symm hne]
        · simp [hw]
    · rw [ite_eq_right hv1]
      by_cases hv2 : v < offLim
      · rw [ite_eq_left hv2]
        obtain ⟨hoo', htog⟩ := toggleOdd_spec v hoo
        obtain ⟨gpd, goo, hl, hmem⟩ :=
          monSigAux_spec np offLim hoff vs pd (toggleOdd v oo) hvs_pw hpd hoo'
        refine ⟨gpd, goo, fun r ↦ ?_, fun w ↦ ?_⟩
        · rw [hl r]
          by_cases hrnp : r < np
          · have hne1 : v ≠ 2 * r := by omega
            have hne2 : v ≠ 2 * r + 1 := by omega
            simp [hrnp, List.count_cons, beq_false_of_ne hne1, beq_false_of_ne hne2]
          · simp [hrnp]
        · rw [hmem w, htog w]
          by_cases hw : 2 * np ≤ w ∧ w < offLim
          · rw [ite_eq_left hw, List.count_cons]; by_cases hwv : w = v
            · subst hwv; by_cases hoo_w : w ∈ oo <;> simp [hoo_w] <;> omega
            · simp [hw, hwv, Ne.symm hwv]
          · have hwv : w ≠ v := fun heq ↦ hw (heq ▸ ⟨by omega, hv2⟩)
            simp [hw, hwv]
      · rw [ite_eq_right hv2]
        refine ⟨hpd, hoo, fun r ↦ ?_, fun w ↦ ?_⟩
        · by_cases hrnp : r < np
          · have hc0 : (v :: vs).count (2 * r) = 0 := List.count_eq_zero.mpr fun hm0 ↦ by
              rcases List.mem_cons.mp hm0 with h0 | h0
              · omega
              · have := hvs_le _ h0; omega
            have hc1 : (v :: vs).count (2 * r + 1) = 0 := List.count_eq_zero.mpr fun hm0 ↦ by
              rcases List.mem_cons.mp hm0 with h0 | h0
              · omega
              · have := hvs_le _ h0; omega
            simp [hrnp, hc0, hc1]
          · simp [hrnp]
        · by_cases hw : 2 * np ≤ w ∧ w < offLim
          · have hc : (v :: vs).count w = 0 := List.count_eq_zero.mpr fun hm0 ↦ by
              rcases List.mem_cons.mp hm0 with h0 | h0
              · omega
              · have := hvs_le _ h0; omega
            simp [hw, hc]
          · simp [hw]

/-- Canonical signature match characterization:
`monSig (2 * np) offLim m₁ = negSig (monSig (2 * np) offLim m₂)` iff the merged monomial
`mergeMon m₁ m₂` balances every pair `< np` and has even multiplicity at every off-diagonal
variable in `[2 * np, offLim)`. -/
theorem monSig_eq_negSig_iff (np offLim : ℕ) (hoff : 2 * np ≤ offLim)
    {m₁ m₂ : List ℕ} (h₁ : m₁.Pairwise (· ≤ ·)) (h₂ : m₂.Pairwise (· ≤ ·)) :
    monSig (2 * np) offLim m₁ = negSig (monSig (2 * np) offLim m₂) ↔
      (∀ r < np, (mergeMon m₁ m₂).count (2 * r) = (mergeMon m₁ m₂).count (2 * r + 1)) ∧
        (∀ v, 2 * np ≤ v → v < offLim → (mergeMon m₁ m₂).count v % 2 = 0) := by
  obtain ⟨gpd1, goo1, hl1, hm1⟩ := monSigAux_spec np offLim hoff m₁ [] [] h₁
    ⟨List.Pairwise.nil, by simp⟩ List.Pairwise.nil
  obtain ⟨gpd2, goo2, hl2, hm2⟩ := monSigAux_spec np offLim hoff m₂ [] [] h₂
    ⟨List.Pairwise.nil, by simp⟩ List.Pairwise.nil
  obtain ⟨gpd2', hl2'⟩ := goodPD_negPairDiff gpd2
  change monSigAux (2 * np) offLim m₁ [] [] =
    ⟨(monSigAux (2 * np) offLim m₂ [] []).pairDiff.map (fun (r, d) ↦ (r, -d)),
     (monSigAux (2 * np) offLim m₂ [] []).oddOff⟩ ↔ _
  constructor
  · intro heq
    have hpd_eq : (monSigAux (2 * np) offLim m₁ [] []).pairDiff =
        (monSigAux (2 * np) offLim m₂ [] []).pairDiff.map (fun (r, d) ↦ (r, -d)) :=
      congrArg MonSig.pairDiff heq
    have hoo_eq : (monSigAux (2 * np) offLim m₁ [] []).oddOff =
        (monSigAux (2 * np) offLim m₂ [] []).oddOff := by
      simpa using congrArg MonSig.oddOff heq
    refine ⟨fun r hr ↦ ?_, fun v hv1 hv2 ↦ ?_⟩
    · have h0 := congrArg (fun l ↦ lookupZ l r) hpd_eq
      rw [hl1 r, hl2' r, hl2 r, ite_eq_left hr] at h0
      simp only [lookupZ, zero_add] at h0
      rw [mergeMon_count, mergeMon_count]
      omega
    · have h0 := iff_of_eq (congrArg (fun l ↦ v ∈ l) hoo_eq)
      rw [hm1 v, hm2 v, ite_eq_left ⟨hv1, hv2⟩, ite_eq_left ⟨hv1, hv2⟩] at h0
      simp only [List.not_mem_nil, not_false_eq_true, iff_true] at h0
      rw [mergeMon_count]; omega
  · rintro ⟨hpair, hoffv⟩
    rw [show monSigAux (2 * np) offLim m₁ [] [] =
      ⟨(monSigAux (2 * np) offLim m₁ [] []).pairDiff,
        (monSigAux (2 * np) offLim m₁ [] []).oddOff⟩ from rfl]
    congr 1
    · refine goodPD_eq_of_lookupZ gpd1 gpd2' fun r ↦ ?_
      rw [hl1 r, hl2' r, hl2 r]
      by_cases hr : r < np
      · have hp := hpair r hr
        rw [mergeMon_count, mergeMon_count] at hp
        simp only [hr, ↓reduceIte, lookupZ, zero_add]; omega
      · simp [hr, lookupZ]
    · refine eq_of_pairwise_lt_mem goo1 goo2 fun v ↦ ?_
      rw [hm1 v, hm2 v]
      by_cases hv : 2 * np ≤ v ∧ v < offLim
      · have hp := hoffv v hv.1 hv.2
        rw [mergeMon_count] at hp
        rw [ite_eq_left hv, ite_eq_left hv]
        simp only [List.not_mem_nil, not_false_eq_true, iff_true]
        constructor <;> intro h <;> omega
      · simp [hv]

private lemma insBySig_pairwise {β : Type*} (k : MonSig) (x : β) :
    ∀ ps : List (MonSig × List β),
      ps.Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt) →
      (insBySig k x ps).Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt) ∧
        ∀ m, (∀ a ∈ ps, cmpSig m a.1 = .lt) → cmpSig m k = .lt →
          ∀ a ∈ insBySig k x ps, cmpSig m a.1 = .lt
  | [], _ => ⟨List.pairwise_singleton _ _, fun m _ hmk a ha ↦ by
      simp only [insBySig, List.mem_singleton] at ha; rw [ha]; exact hmk⟩
  | (k', xs) :: rest, hps => by
    have hpw := (List.pairwise_cons.mp hps).2
    have hlt := (List.pairwise_cons.mp hps).1
    dsimp only [insBySig]
    rcases hc : cmpSig k k' with _ | _ | _
    · refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ ?_, hps⟩, fun m hm hmk a ha ↦ ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hc
        · exact cmpSig_lt_trans k k' a.1 hc (hlt a ha')
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hmk
        · exact hm a ha'
    · have hk : k = k' := (cmpSig_eq_iff k k').mp hc
      subst hk; refine ⟨List.pairwise_cons.mpr ⟨hlt, hpw⟩, fun m hm _ a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hm (k, xs) (List.mem_cons_self ..)
      · exact hm a (List.mem_cons_of_mem _ ha')
    · obtain ⟨ih_pw, ih_all⟩ := insBySig_pairwise k x rest hpw
      have hk' : cmpSig k' k = .lt := (cmpSig_lt_gt k' k).mpr hc
      refine ⟨List.pairwise_cons.mpr ⟨ih_all k' hlt hk', ih_pw⟩, fun m hm hmk a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hm (k', xs) (List.mem_cons_self ..)
      · exact ih_all m (fun b hb ↦ hm b (List.mem_cons_of_mem _ hb)) hmk a ha'

private lemma insBySig_evalList {A : Type*} [CommRing A] (ev : (List ℕ) → A)
    (k : MonSig) (x : List ℕ × ℤ) :
    ∀ ps : List (MonSig × List (List ℕ × ℤ)),
      ((insBySig k x ps).map fun b ↦ evalList ev b.2).sum =
        (x.2 : A) * ev x.1 + (ps.map fun b ↦ evalList ev b.2).sum
  | [] => by rcases x with ⟨m, c⟩; simp [insBySig]
  | (k', xs) :: rest => by
    rcases x with ⟨m, c⟩
    dsimp only [insBySig]; rcases cmpSig k k' with _ | _ | _
    · simp
    · simp only [List.map_cons, List.sum_cons, evalList_cons]; ring
    · simp only [List.map_cons, List.sum_cons, insBySig_evalList ev k (m, c) rest]; ring

private lemma insBySig_mem_key {β : Type*} (k : MonSig) (x : β) :
    ∀ (ps : List (MonSig × List β)),
      (∀ b ∈ ps, ∀ y ∈ b.2, ∃ ok, ok = b.1) →
      ∀ b ∈ insBySig k x ps, ∀ y ∈ b.2, y = x ∨ ∃ b' ∈ ps, y ∈ b'.2
  | [], _, b, hb, y, hy => by
    simp only [insBySig, List.mem_singleton] at hb; rw [hb] at hy
    simp only [List.mem_singleton] at hy; exact Or.inl hy
  | (k', xs) :: rest, hps, b, hb, y, hy => by
    dsimp only [insBySig] at hb; split at hb
    · rcases List.mem_cons.mp hb with rfl | hb'
      · simp only [List.mem_singleton] at hy; exact Or.inl hy
      · exact Or.inr ⟨b, hb', hy⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl rfl
        · exact Or.inr ⟨(k', xs), List.mem_cons_self .., hy'⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb', hy⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr ⟨(k', xs), List.mem_cons_self .., hy⟩
      · rcases insBySig_mem_key k x rest (fun z hz ↦ hps z (List.mem_cons_of_mem _ hz)) b hb' y hy
          with rfl | ⟨b', hb'', hy'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'', hy'⟩

private lemma insBySig_key_inv {β : Type*} (keyOf : β → MonSig) (x : β) :
    ∀ ps : List (MonSig × List β),
      (∀ b ∈ ps, ∀ y ∈ b.2, keyOf y = b.1) →
      ∀ b ∈ insBySig (keyOf x) x ps, ∀ y ∈ b.2, keyOf y = b.1
  | [], _, b, hb, y, hy => by
    simp only [insBySig, List.mem_singleton] at hb; rw [hb] at hy
    simp only [List.mem_singleton] at hy; subst hy; rw [hb]
  | (k', xs) :: rest, hps, b, hb, y, hy => by
    dsimp only [insBySig] at hb; rcases hc : cmpSig (keyOf x) k' with _ | _ | _ <;>
      rw [hc] at hb
    · rcases List.mem_cons.mp hb with rfl | hb'
      · simp only [List.mem_singleton] at hy; subst hy; rfl
      · exact hps b hb' y hy
    · have hk : keyOf x = k' := (cmpSig_eq_iff _ _).mp hc
      rcases List.mem_cons.mp hb with rfl | hb'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hk
        · exact hps (k', xs) (List.mem_cons_self ..) y hy'
      · exact hps b (List.mem_cons_of_mem _ hb') y hy
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hps (k', xs) (List.mem_cons_self ..) y hy
      · exact insBySig_key_inv keyOf x rest (fun z hz ↦ hps z (List.mem_cons_of_mem _ hz))
          b hb' y hy

/-- Buckets returned by `groupBySig` are strictly sorted by `cmpSig`. -/
theorem groupBySig_pairwise {β : Type*} (keyOf : β → MonSig) (l : List β) :
    (groupBySig keyOf l).Pairwise (fun a b ↦ cmpSig a.1 b.1 = .lt) := by
  dsimp only [groupBySig]; induction l with
  | nil => simp
  | cons x l ih => exact (insBySig_pairwise (keyOf x) x _ ih).1

/-- Every element in a bucket of `groupBySig` has the bucket's signature. -/
theorem groupBySig_key {β : Type*} (keyOf : β → MonSig) (l : List β) :
    ∀ b ∈ groupBySig keyOf l, ∀ x ∈ b.2, keyOf x = b.1 := by
  dsimp only [groupBySig]; induction l with
  | nil => simp
  | cons x l ih => exact insBySig_key_inv keyOf x _ ih

/-- Every element in a bucket of `groupBySig` belongs to the input list `l`. -/
theorem groupBySig_mem {β : Type*} (keyOf : β → MonSig) (l : List β) :
    ∀ b ∈ groupBySig keyOf l, ∀ x ∈ b.2, x ∈ l := by
  dsimp only [groupBySig]; induction l with
  | nil => simp
  | cons x l ih =>
    intro b hb y hy
    rcases insBySig_mem_key (keyOf x) x _ (fun z _ _ _ ↦ ⟨z.1, rfl⟩) b hb y hy
      with rfl | ⟨b', hb', hy'⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih b' hb' y hy')

/-- Bucket summation preserves `polyToMvR`. -/
theorem polyToMvR_groupBySig {R : Type*} [CommRing R] (keyOf : (List ℕ × ℤ) → MonSig)
    (l : List (List ℕ × ℤ)) :
    ((groupBySig keyOf l).map fun b ↦ (polyToMvR b.2 : MvPolynomial ℕ R)).sum = polyToMvR l := by
  dsimp only [groupBySig]; simp only [polyToMvR_def]; induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons, insBySig_evalList monToMvR, ih, evalList_cons]

end ComparatorsAndSignatures

end Papers.arxiv_2510_20398
