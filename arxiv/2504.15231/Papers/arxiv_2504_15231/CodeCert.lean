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

public import Papers.arxiv_2504_15231.OneGenAndQT

/-!
# LCP Witness, Generator, Dual, and Linear-Combination Certificates (`arXiv:2504.15231v2`, Sec. 6)

Shared polynomial normal-form / LCP witness lemmas and kernel-decidable `List (List A)` membership,
linear-combination, systematic-pivot, and orthogonality certificate checkers used by the Section
6 examples.

## Main declarations

* `Papers.arxiv_2504_15231.degree_lt_of_natDegree_lt`,
  `Papers.arxiv_2504_15231.isQCIndexTwoNormalForm_of_witnesses`,
  `Papers.arxiv_2504_15231.isCompl_qcIndexTwoCode_of_witnesses`,
  `Papers.arxiv_2504_15231.isCompl_qtIndexTwoCode_of_parts`,
  `Papers.arxiv_2504_15231.isCompl_qtIndexTwoCode_coprime_mul`: polynomial normal-form and LCP
  witness lemmas from Bézout and divisibility data.
* `Papers.arxiv_2504_15231.mem_qtIndexTwoCode_of_qtRows`,
  `Papers.arxiv_2504_15231.mem_qcIndexTwoCode_of_qtRows`,
  `Papers.arxiv_2504_15231.mem_of_checkLinCombRows`,
  `Papers.arxiv_2504_15231.mem_of_listLinComb`,
  `Papers.arxiv_2504_15231.mem_euclideanDual_of_checkOrthRows`: certified matrix-row
  membership and dual-orthogonality criteria.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset Polynomial TauCeti InformationTheory

/-! ### Polynomial normal-form and LCP witness lemmas -/

/-- Strict polynomial degree inequality deduced from `natDegree` when `0 < q.natDegree`. -/
theorem degree_lt_of_natDegree_lt {R : Type*} [Semiring R] {p q : R[X]}
    (hq : 0 < q.natDegree) (hlt : p.natDegree < q.natDegree) : p.degree < q.degree := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  by_cases hp : p = 0
  · rw [hp, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hq0]; exact WithBot.bot_lt_coe _
  · exact Polynomial.degree_lt_degree hlt

/-- Normal-form witness lemma for `IsQCIndexTwoNormalForm m g₁₁ g₁₂ g₂₂`. -/
theorem isQCIndexTwoNormalForm_of_witnesses {F : Type*} [Field F] {m : ℕ}
    {g₁₁ g₁₂ g₂₂ : F[X]} (q₁ q₂ qmul : F[X]) (d₁ d₂ : ℕ)
    (hq₁ : g₁₁ * q₁ = X ^ m - 1) (hq₂ : g₂₂ * q₂ = X ^ m - 1)
    (hqmul : g₁₁ * g₂₂ * qmul = (X ^ m - 1) * g₁₂)
    (hdeg₁₂ : g₁₂.degree ≤ (d₁ : WithBot ℕ)) (hdeg₂₂ : g₂₂.degree = (d₂ : WithBot ℕ))
    (hlt : d₁ < d₂) : IsQCIndexTwoNormalForm m g₁₁ g₁₂ g₂₂ :=
  isQCIndexTwoNormalForm_iff.mpr
    ⟨⟨q₁, hq₁.symm⟩, ⟨q₂, hq₂.symm⟩,
      lt_of_le_of_lt hdeg₁₂ (by rw [hdeg₂₂]; exact Nat.cast_lt.mpr hlt), ⟨qmul, hqmul.symm⟩⟩

private lemma polyGcd_and_polyLcm_of_coprime_parts {F : Type*} [Field F]
    {a b d a' b' : F[X]} (hd : d.Monic) (ha' : a'.Monic) (hb' : b'.Monic)
    (ha : d * a' = a) (hb : d * b' = b) (hcop : polyGcd a' b' = 1) :
    polyGcd a b = d ∧ polyLcm a b = d * a' * b' ∧ b / polyGcd a b = b' := by
  have hgcd : polyGcd a b = d := by
    rw [← ha, ← hb, polyGcd_mul_left, polyNormalize_eq_self_of_monic hd, hcop, mul_one]
  have hlcm : polyLcm a b = d * a' * b' := by
    apply mul_left_cancel₀ hd.ne_zero
    calc d * polyLcm a b = polyGcd a b * polyLcm a b := by rw [hgcd]
      _ = polyNormalize (a * b) := polyGcd_mul_polyLcm a b
      _ = a * b := polyNormalize_eq_self_of_monic ((ha ▸ hd.mul ha').mul (hb ▸ hd.mul hb'))
      _ = d * (d * a' * b') := by rw [← ha, ← hb]; ring
  exact ⟨hgcd, hlcm, hgcd ▸ (EuclideanDomain.eq_div_of_mul_eq_right hd.ne_zero hb).symm⟩

/-- LCP witness lemma for index-2 quasi-cyclic codes using coprime factor decompositions. -/
theorem isCompl_qcIndexTwoCode_of_witnesses {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ g g₁₁' g₂₂' f f₁₁' f₂₂' : F[X]}
    (hg₁₁ : g₁₁ ∣ X ^ m - 1) (hg₂₂ : g₂₂ ∣ X ^ m - 1) (hgdvd : g₁₁ * g₂₂ ∣ (X ^ m - 1) * g₁₂)
    (hf₁₁ : f₁₁ ∣ X ^ m - 1) (hf₂₂ : f₂₂ ∣ X ^ m - 1) (hfdvd : f₁₁ * f₂₂ ∣ (X ^ m - 1) * f₁₂)
    (hg_mon : g.Monic) (hg₁₁'_mon : g₁₁'.Monic) (hg₂₂'_mon : g₂₂'.Monic)
    (hf_mon : f.Monic) (hf₁₁'_mon : f₁₁'.Monic) (hf₂₂'_mon : f₂₂'.Monic)
    (hg₁₁_eq : g * g₁₁' = g₁₁) (hg₂₂_eq : g * g₂₂' = g₂₂)
    (hf₁₁_eq : f * f₁₁' = f₁₁) (hf₂₂_eq : f * f₂₂' = f₂₂)
    (hI : polyGcd f₁₁ g₁₁ = 1) (hg_cop : polyGcd g₁₁' g₂₂' = 1)
    (hf_cop : polyGcd f₁₁' f₂₂' = 1) (hprod_f : (f * f₁₁' * f₂₂') * g = X ^ m - 1)
    (hprod_g : (g * g₁₁' * g₂₂') * f = X ^ m - 1)
    (hIV : polyGcd (polyGcd g₂₂' f₂₂') (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1) :
    IsCompl (qcIndexTwoCode F m g₁₁ g₁₂ g₂₂) (qcIndexTwoCode F m f₁₁ f₁₂ f₂₂) := by
  obtain ⟨hgcd_g, hlcm_g, hdiv_g⟩ :=
    polyGcd_and_polyLcm_of_coprime_parts hg_mon hg₁₁'_mon hg₂₂'_mon hg₁₁_eq hg₂₂_eq hg_cop
  obtain ⟨hgcd_f, hlcm_f, hdiv_f⟩ :=
    polyGcd_and_polyLcm_of_coprime_parts hf_mon hf₁₁'_mon hf₂₂'_mon hf₁₁_eq hf₂₂_eq hf_cop
  refine (isCompl_qcIndexTwoCode_iff_of_dvd hm hg₁₁ hg₂₂ hgdvd hf₁₁ hf₂₂ hfdvd).mpr
    ⟨hI, ?_, ?_, ?_⟩
  · rw [hgcd_g, hlcm_f]
    exact EuclideanDomain.eq_div_of_mul_eq_right ((hf_mon.mul hf₁₁'_mon).mul hf₂₂'_mon).ne_zero
      hprod_f
  · rw [hgcd_f, hlcm_g]
    exact EuclideanDomain.eq_div_of_mul_eq_right ((hg_mon.mul hg₁₁'_mon).mul hg₂₂'_mon).ne_zero
      hprod_g
  · rwa [hdiv_g, hdiv_f]

/-- LCP and normal-form witness lemma for index-2 $\lambda$-quasi-twisted codes using coprime
factor decompositions. -/
theorem isCompl_qtIndexTwoCode_of_parts {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ g g₁₁' g₂₂' f f₁₁' f₂₂' : F[X]}
    (hg_deg : g₁₂.degree < g₂₂.degree) (hf_deg : f₁₂.degree < f₂₂.degree)
    (hg₁₁P : g₁₁ ∣ X ^ m - C lam) (hg₂₂P : g₂₂ ∣ X ^ m - C lam)
    (hgdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂)
    (hf₁₁P : f₁₁ ∣ X ^ m - C lam) (hf₂₂P : f₂₂ ∣ X ^ m - C lam)
    (hfdvd : f₁₁ * f₂₂ ∣ (X ^ m - C lam) * f₁₂)
    (hg_mon : g.Monic) (hg₁₁'_mon : g₁₁'.Monic) (hg₂₂'_mon : g₂₂'.Monic)
    (hf_mon : f.Monic) (hf₁₁'_mon : f₁₁'.Monic) (hf₂₂'_mon : f₂₂'.Monic)
    (hg₁₁_eq : g * g₁₁' = g₁₁) (hg₂₂_eq : g * g₂₂' = g₂₂)
    (hf₁₁_eq : f * f₁₁' = f₁₁) (hf₂₂_eq : f * f₂₂' = f₂₂)
    (hI : polyGcd f₁₁ g₁₁ = 1) (hg_cop : polyGcd g₁₁' g₂₂' = 1)
    (hf_cop : polyGcd f₁₁' f₂₂' = 1) (hprod_f : (f * f₁₁' * f₂₂') * g = X ^ m - C lam)
    (hprod_g : (g * g₁₁' * g₂₂') * f = X ^ m - C lam)
    (hIV : polyGcd (polyGcd g₂₂' f₂₂') (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1) :
    IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂ ∧
      IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂ ∧
      IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) := by
  have hnf_g : IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂ :=
    isIndexTwoQTNormalForm_iff.mpr ⟨hg₁₁P, hg₂₂P, hg_deg, hgdvd⟩
  have hnf_f : IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂ :=
    isIndexTwoQTNormalForm_iff.mpr ⟨hf₁₁P, hf₂₂P, hf_deg, hfdvd⟩
  obtain ⟨hgcd_g, hlcm_g, hdiv_g⟩ :=
    polyGcd_and_polyLcm_of_coprime_parts hg_mon hg₁₁'_mon hg₂₂'_mon hg₁₁_eq hg₂₂_eq hg_cop
  obtain ⟨hgcd_f, hlcm_f, hdiv_f⟩ :=
    polyGcd_and_polyLcm_of_coprime_parts hf_mon hf₁₁'_mon hf₂₂'_mon hf₁₁_eq hf₂₂_eq hf_cop
  refine ⟨hnf_g, hnf_f, (isCompl_qtIndexTwoCode_iff hm hlam hnf_g hnf_f).mpr ⟨hI, ?_, ?_, ?_⟩⟩
  · rw [hgcd_g, hlcm_f]
    exact EuclideanDomain.eq_div_of_mul_eq_right ((hf_mon.mul hf₁₁'_mon).mul hf₂₂'_mon).ne_zero
      hprod_f
  · rw [hgcd_f, hlcm_g]
    exact EuclideanDomain.eq_div_of_mul_eq_right ((hg_mon.mul hg₁₁'_mon).mul hg₂₂'_mon).ne_zero
      hprod_g
  · rwa [hdiv_g, hdiv_f]

/-- Specialization of `isCompl_qtIndexTwoCode_of_parts` when `g = 1` and `f = 1`. -/
theorem isCompl_qtIndexTwoCode_coprime_mul {F : Type*} [Field F] {m : ℕ} [NeZero m]
    (hm : (m : F) ≠ 0) {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ : F[X]}
    (hg_deg : g₁₂.degree < g₂₂.degree) (hf_deg : f₁₂.degree < f₂₂.degree)
    (hg_mul : g₁₁ * g₂₂ = X ^ m - C lam) (hf_mul : f₁₁ * f₂₂ = X ^ m - C lam)
    (hg₁₁_mon : g₁₁.Monic) (hg₂₂_mon : g₂₂.Monic) (hf₁₁_mon : f₁₁.Monic) (hf₂₂_mon : f₂₂.Monic)
    (hI : polyGcd f₁₁ g₁₁ = 1) (hg1 : polyGcd g₁₁ g₂₂ = 1) (hf1 : polyGcd f₁₁ f₂₂ = 1)
    (hIV : polyGcd (polyGcd g₂₂ f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1) :
    IsIndexTwoQTNormalForm (X ^ m - C lam) g₁₁ g₁₂ g₂₂ ∧
      IsIndexTwoQTNormalForm (X ^ m - C lam) f₁₁ f₁₂ f₂₂ ∧
      IsCompl (qtIndexTwoCode F m lam g₁₁ g₁₂ g₂₂) (qtIndexTwoCode F m lam f₁₁ f₁₂ f₂₂) :=
  isCompl_qtIndexTwoCode_of_parts hm hlam (g := 1) (g₁₁' := g₁₁) (g₂₂' := g₂₂)
    (f := 1) (f₁₁' := f₁₁) (f₂₂' := f₂₂) hg_deg hf_deg
    ⟨g₂₂, hg_mul.symm⟩ ⟨g₁₁, by rw [← hg_mul, mul_comm]⟩ ⟨g₁₂, by rw [hg_mul]⟩
    ⟨f₂₂, hf_mul.symm⟩ ⟨f₁₁, by rw [← hf_mul, mul_comm]⟩ ⟨f₁₂, by rw [hf_mul]⟩
    monic_one hg₁₁_mon hg₂₂_mon monic_one hf₁₁_mon hf₂₂_mon
    (one_mul _) (one_mul _) (one_mul _) (one_mul _) hI hg1 hf1
    (by simpa [one_mul, mul_one] using hf_mul) (by simpa [one_mul, mul_one] using hg_mul) hIV

/-! ### Computational list-matrix operations and certificate predicates -/

/-- Lift a `ℕ`-indexed matrix literal into `List (List A)`. -/
@[expose] def mkMat {A : Type*} (f : ℕ → A) (rows : List (List ℕ)) : List (List A) :=
  rows.map (List.map f)

/-- Lift a `ℕ`-indexed vector literal into `List A`. -/
@[expose] def mkVec {A : Type*} (f : ℕ → A) (xs : List ℕ) : List A := xs.map f

/-- Pointwise addition of two lists, treating missing tail entries as `0`. -/
@[expose] def listAdd {A : Type*} (addA : A → A → A) : List A → List A → List A
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addA x y :: listAdd addA xs ys

/-- Pointwise `c * xs + ys` on lists, treating missing tail entries as `0`. -/
@[expose] def listScaleAdd {A : Type*} (addA mulA : A → A → A) (c : A) :
    List A → List A → List A
  | [], ys => ys
  | x :: xs, [] => mulA c x :: listScaleAdd addA mulA c xs []
  | x :: xs, y :: ys => addA (mulA c x) y :: listScaleAdd addA mulA c xs ys

/-- Pointwise `xs + a * ys` truncated to the common length. -/
@[expose] def listMulAdd {A : Type*} (addA mulA : A → A → A) (a : A) :
    List A → List A → List A
  | x :: xs, y :: ys => addA x (mulA a y) :: listMulAdd addA mulA a xs ys
  | _, _ => []

/-- Cons equation for `listMulAdd`. -/
theorem listMulAdd_cons {A : Type*} (addA mulA : A → A → A) (a x y : A) (xs ys : List A) :
    listMulAdd addA mulA a (x :: xs) (y :: ys) =
      addA x (mulA a y) :: listMulAdd addA mulA a xs ys := rfl

/-- Schoolbook polynomial multiplication on coefficient lists. -/
@[expose] def polyMulL {A : Type*} (z : A) (addA mulA : A → A → A) :
    List A → List A → List A
  | [], _ => []
  | a :: p, g => listScaleAdd addA mulA a g (z :: polyMulL z addA mulA p g)

/-- Bounded-fuel helper reducing a coefficient list modulo `x ^ m - lam`. -/
@[expose] def foldModXmLamAux {A : Type*} (addA mulA : A → A → A) (lam : A) (m : ℕ) :
    ℕ → List A → List A
  | 0, xs => xs
  | fuel + 1, xs =>
      if xs.length ≤ m then xs
      else listScaleAdd addA mulA lam (foldModXmLamAux addA mulA lam m fuel (xs.drop m)) (xs.take m)

/-- Reduce a coefficient list modulo `x ^ m - lam`. -/
@[expose] def foldModXmLam {A : Type*} (addA mulA : A → A → A) (lam : A) (m : ℕ) (_hm : 0 < m)
    (xs : List A) : List A :=
  foldModXmLamAux addA mulA lam m xs.length xs

/-- Even-indexed coordinates `xs[0], xs[2], ...` of an interleaved length-`2m` vector. -/
@[expose] def deintEven {A : Type*} : List A → List A
  | x :: _ :: xs => x :: deintEven xs
  | [x] => [x]
  | [] => []

/-- Odd-indexed coordinates `xs[1], xs[3], ...` of an interleaved length-`2m` vector. -/
@[expose] def deintOdd {A : Type*} : List A → List A
  | _ :: y :: xs => y :: deintOdd xs
  | _ => []

/-- Check whether every element of a list equals `z`. -/
@[expose] def listAllZ {A : Type*} [DecidableEq A] (z : A) : List A → Bool
  | [] => true
  | x :: xs => decide (x = z) && listAllZ z xs

/-- Equality of lists up to trailing `z` padding. -/
@[expose] def listEqZ {A : Type*} [DecidableEq A] (z : A) : List A → List A → Bool
  | [], ys => listAllZ z ys
  | x :: xs, [] => decide (x = z) && listAllZ z xs
  | x :: xs, y :: ys => decide (x = y) && listEqZ z xs ys

/-- Euclidean dot product of two lists. -/
@[expose] def listDot {A : Type*} (z : A) (addA mulA : A → A → A) : List A → List A → A
  | x :: xs, y :: ys => addA (mulA x y) (listDot z addA mulA xs ys)
  | _, _ => z

/-- Linear combination of rows `rs` with coefficients `cs` initialized to `n` copies of `z`. -/
@[expose] def listLinComb {A : Type*} (n : ℕ) (z : A) (addA mulA : A → A → A) :
    List A → List (List A) → List A
  | c :: cs, r :: rs => listMulAdd addA mulA c (listLinComb n z addA mulA cs rs) r
  | _, _ => List.replicate n z

/-- Check that every row in `G` has length `n`. -/
@[expose] def checkRowsLen {A : Type*} (n : ℕ) (G : List (List A)) : Bool :=
  G.all fun r ↦ decide (r.length = n)

/-- Verify that each row of `G` matches `(p * g11, p * g12 + q * g22) mod (x^m - lam)`. -/
@[expose] def checkQTRows {A : Type*} [DecidableEq A] (z : A) (addA mulA : A → A → A) (lam : A)
    (m : ℕ) (hm : 0 < m) (g11 g12 g22 : List A) :
    List (List A) → List (List A) → List (List A) → Bool
  | [], [], [] => true
  | row :: G, p :: P, q :: Q =>
      decide (row.length = m * 2) &&
        listEqZ z (deintEven row) (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA p g11)) &&
        listEqZ z (deintOdd row) (listAdd addA
          (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA p g12))
          (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA q g22))) &&
        checkQTRows z addA mulA lam m hm g11 g12 g22 G P Q
  | _, _, _ => false

/-- Verify that every row of `G1` equals the linear combination of `G0` with corresponding row of
`C`, and has length `n`. -/
@[expose] def checkLinCombRows {A : Type*} [DecidableEq A] (n : ℕ) (z : A)
    (addA mulA : A → A → A) (G0 : List (List A)) :
    List (List A) → List (List A) → Bool
  | [], [] => true
  | r :: G1, c :: C =>
      decide (r.length = n) && listEqZ z r (listLinComb n z addA mulA c G0) &&
        checkLinCombRows n z addA mulA G0 G1 C
  | _, _ => false

/-- Verify that every row of `GD` is orthogonal to every row of `HD`. -/
@[expose] def checkOrthRows {A : Type*} (z : A) (isNz : A → Bool) (addA mulA : A → A → A)
    (GD HD : List (List A)) : Bool :=
  GD.all fun r ↦ HD.all fun s ↦ !(isNz (listDot z addA mulA r s))

/-- Verify that `G` is systematic on pivot columns `piv`
(`G[j][piv[j']] = if j = j' then u1 else z`) and every pivot index is `< n`. -/
@[expose] def checkPivRows {A : Type*} [DecidableEq A] (z u1 : A) (n : ℕ) (G : List (List A))
    (piv : List ℕ) : Bool :=
  decide (G.length = piv.length) && piv.all (fun p ↦ decide (p < n)) &&
    (G.zipIdx.all fun (r, j) ↦ piv.zipIdx.all fun (p, j') ↦
      decide (r.getD p z = if j = j' then u1 else z))

/-- Decode a list of concrete field elements as a codeword `Fin n → F`. -/
@[expose] def listVec {F A : Type*} (z : A) (dec : A → F) (n : ℕ) (xs : List A)
    (i : Fin n) : F :=
  dec (xs.getD i.1 z)

/-- Evaluation equation for `listVec`. -/
@[simp]
theorem listVec_apply {F A : Type*} (z : A) (dec : A → F) (n : ℕ) (xs : List A) (i : Fin n) :
    listVec z dec n xs i = dec (xs.getD i.1 z) := rfl

/-- Decode a list of concrete field elements as a polynomial over `F`. -/
@[expose] noncomputable def listToPoly {F A : Type*} [Semiring F] (dec : A → F) :
    List A → F[X]
  | [] => 0
  | x :: xs => Polynomial.C (dec x) + X * listToPoly dec xs

/-- Empty-list equation for `listToPoly`. -/
@[simp]
theorem listToPoly_nil {F A : Type*} [Semiring F] (dec : A → F) :
    listToPoly dec [] = 0 := rfl

/-- Cons equation for `listToPoly`. -/
@[simp]
theorem listToPoly_cons {F A : Type*} [Semiring F] (dec : A → F) (x : A) (xs : List A) :
    listToPoly dec (x :: xs) = Polynomial.C (dec x) + X * listToPoly dec xs := rfl

/-! ### Soundness proofs for generator, linear-combination, pivot, and dual certificates -/

private lemma listToPoly_append {F A : Type*} [CommRing F] (dec : A → F) (xs ys : List A) :
    listToPoly dec (xs ++ ys) = listToPoly dec xs + X ^ xs.length * listToPoly dec ys := by
  induction xs with
  | nil => simp [listToPoly]
  | cons x xs ih => simp only [List.cons_append, listToPoly, ih, List.length_cons, pow_succ']; ring

private lemma listToPoly_listAdd {F A : Type*} [CommRing F] (dec : A → F) (addA : A → A → A)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b) :
    ∀ xs ys : List A, listToPoly dec (listAdd addA xs ys) = listToPoly dec xs + listToPoly dec ys
  | [], ys => by simp [listAdd, listToPoly]
  | _ :: _, [] => by simp [listAdd, listToPoly]
  | x :: xs, y :: ys => by
      simp only [listAdd, listToPoly, hdec_add, map_add, listToPoly_listAdd dec addA hdec_add]
      ring

private lemma listToPoly_listScaleAdd {F A : Type*} [CommRing F] (dec : A → F)
    (addA mulA : A → A → A) (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (c : A) :
    ∀ xs ys : List A, listToPoly dec (listScaleAdd addA mulA c xs ys) =
      Polynomial.C (dec c) * listToPoly dec xs + listToPoly dec ys
  | [], ys => by simp [listScaleAdd, listToPoly]
  | x :: xs, [] => by
      simp only [listScaleAdd, listToPoly, hdec_mul, map_mul,
        listToPoly_listScaleAdd dec addA mulA hdec_add hdec_mul c xs []]
      ring
  | x :: xs, y :: ys => by
      simp only [listScaleAdd, listToPoly, hdec_add, hdec_mul, map_add, map_mul,
        listToPoly_listScaleAdd dec addA mulA hdec_add hdec_mul c xs ys]
      ring

private lemma listToPoly_polyMulL {F A : Type*} [CommRing F] (z : A) (dec : A → F)
    (addA mulA : A → A → A) (hdec0 : dec z = 0)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) :
    ∀ p g : List A, listToPoly dec (polyMulL z addA mulA p g) = listToPoly dec p * listToPoly dec g
  | [], _ => by simp [polyMulL, listToPoly]
  | a :: p, g => by
      simp only [polyMulL, listToPoly_listScaleAdd dec addA mulA hdec_add hdec_mul,
        listToPoly, hdec0, map_zero, zero_add,
        listToPoly_polyMulL z dec addA mulA hdec0 hdec_add hdec_mul]
      ring

private lemma dvd_listToPoly_foldModXmLamAux_sub {F A : Type*} [CommRing F] (dec : A → F)
    (addA mulA : A → A → A) (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (lam : A) (m : ℕ) (hm : 0 < m) :
    ∀ (fuel : ℕ) (xs : List A), xs.length ≤ fuel →
      X ^ m - C (dec lam) ∣
        listToPoly dec (foldModXmLamAux addA mulA lam m fuel xs) - listToPoly dec xs
  | 0, xs, hlen => by
      have h0 : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      simp [foldModXmLamAux, h0]
  | fuel + 1, xs, hlen => by
      rw [foldModXmLamAux]
      split_ifs with hle
      · rw [sub_self]; exact dvd_zero _
      · have hdrop : (xs.drop m).length ≤ fuel := by simp only [List.length_drop]; omega
        have ih := dvd_listToPoly_foldModXmLamAux_sub dec addA mulA hdec_add hdec_mul lam m hm
          fuel (xs.drop m) hdrop
        have hlen_take : (xs.take m).length = m := List.length_take_of_le (Nat.le_of_not_le hle)
        have hsplit : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
        have hpoly : listToPoly dec xs =
            listToPoly dec (xs.take m) + X ^ m * listToPoly dec (xs.drop m) := by
          conv_lhs => rw [hsplit, listToPoly_append, hlen_take]
        rw [listToPoly_listScaleAdd dec addA mulA hdec_add hdec_mul, hpoly,
          show C (dec lam) * listToPoly dec (foldModXmLamAux addA mulA lam m fuel (xs.drop m)) +
                listToPoly dec (xs.take m) -
              (listToPoly dec (xs.take m) + X ^ m * listToPoly dec (xs.drop m)) =
            C (dec lam) * (listToPoly dec (foldModXmLamAux addA mulA lam m fuel (xs.drop m)) -
              listToPoly dec (xs.drop m)) -
              (X ^ m - C (dec lam)) * listToPoly dec (xs.drop m) by ring]
        exact dvd_sub (ih.mul_left _) (dvd_mul_right _ _)

private lemma dvd_listToPoly_foldModXmLam_sub {F A : Type*} [CommRing F] (dec : A → F)
    (addA mulA : A → A → A) (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (lam : A) (m : ℕ) (hm : 0 < m)
    (xs : List A) :
    X ^ m - C (dec lam) ∣ listToPoly dec (foldModXmLam addA mulA lam m hm xs) - listToPoly dec xs :=
  dvd_listToPoly_foldModXmLamAux_sub dec addA mulA hdec_add hdec_mul lam m hm xs.length xs le_rfl

private lemma deintEven_getD {A : Type*} (z : A) :
    ∀ (xs : List A) (j : ℕ), (deintEven xs).getD j z = xs.getD (2 * j) z
  | [], _ => by simp [deintEven]
  | [_], 0 => by simp [deintEven]
  | [_], j + 1 => by simp [deintEven, Nat.mul_add]
  | _ :: _ :: _, 0 => by simp [deintEven]
  | _ :: _ :: xs, j + 1 => by simpa [deintEven, Nat.mul_add] using deintEven_getD z xs j

private lemma deintOdd_getD {A : Type*} (z : A) :
    ∀ (xs : List A) (j : ℕ), (deintOdd xs).getD j z = xs.getD (2 * j + 1) z
  | [], _ => by simp [deintOdd]
  | [_], _ => by simp [deintOdd]
  | _ :: _ :: _, 0 => by simp [deintOdd]
  | _ :: _ :: xs, j + 1 => by
      simpa [deintOdd, Nat.mul_add, Nat.add_assoc] using deintOdd_getD z xs j

private lemma deintEven_length {A : Type*} :
    ∀ xs : List A, (deintEven xs).length ≤ (xs.length + 1) / 2
  | [] => by simp [deintEven]
  | [_] => by simp [deintEven]
  | _ :: _ :: xs => by
      have ih := deintEven_length xs
      simp only [deintEven, List.length_cons] at ih ⊢; omega

private lemma deintOdd_length {A : Type*} :
    ∀ xs : List A, (deintOdd xs).length ≤ xs.length / 2
  | [] => by simp [deintOdd]
  | [_] => by simp [deintOdd]
  | _ :: _ :: xs => by
      have ih := deintOdd_length xs
      simp only [deintOdd, List.length_cons] at ih ⊢; omega

private lemma listAllZ_listToPoly {F A : Type*} [Semiring F] [DecidableEq A] (z : A) (dec : A → F)
    (hdec0 : dec z = 0) :
    ∀ xs : List A, listAllZ z xs = true → listToPoly dec xs = 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [listAllZ, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [listToPoly, h.1, hdec0, listAllZ_listToPoly z dec hdec0 xs h.2]

private lemma listAllZ_listVec {F A : Type*} [DecidableEq A] (z : A) (dec : A → F) :
    ∀ (n : ℕ) (xs : List A), listAllZ z xs = true → listVec z dec n xs = listVec z dec n []
  | 0, _, _ => funext fun i ↦ Fin.elim0 i
  | _ + 1, [], _ => rfl
  | n + 1, x :: xs, h => by
      simp only [listAllZ, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := listAllZ_listVec z dec n xs h.2
      refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · simp [listVec, h.1]
      · simpa [listVec] using congr_fun ih j

private lemma listEqZ_listToPoly {F A : Type*} [Semiring F] [DecidableEq A] (z : A) (dec : A → F)
    (hdec0 : dec z = 0) :
    ∀ xs ys : List A, listEqZ z xs ys = true → listToPoly dec xs = listToPoly dec ys
  | [], ys, h => by simpa [listToPoly] using (listAllZ_listToPoly z dec hdec0 ys h).symm
  | x :: xs, [], h => by
      simp only [listEqZ, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [listToPoly, h.1, hdec0, listAllZ_listToPoly z dec hdec0 xs h.2]
  | x :: xs, y :: ys, h => by
      simp only [listEqZ, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [listToPoly, h.1, listEqZ_listToPoly z dec hdec0 xs ys h.2]

/-- Two `listEqZ`-equivalent lists decode to the exact same vector in `Fin n → F`. -/
theorem listEqZ_listVec {F A : Type*} [DecidableEq A] (z : A) (dec : A → F) :
    ∀ (n : ℕ) (xs ys : List A), listEqZ z xs ys = true →
      listVec z dec n xs = listVec z dec n ys
  | n, [], ys, h => (listAllZ_listVec z dec n ys h).symm
  | 0, _ :: _, [], _ => funext fun i ↦ Fin.elim0 i
  | n + 1, x :: xs, [], h => by
      simp only [listEqZ, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := listAllZ_listVec z dec n xs h.2
      refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · simp [listVec, h.1]
      · simpa [listVec] using congr_fun ih j
  | 0, _ :: _, _ :: _, _ => funext fun i ↦ Fin.elim0 i
  | n + 1, x :: xs, y :: ys, h => by
      simp only [listEqZ, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := listEqZ_listVec z dec n xs ys h.2
      refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · simp [listVec, h.1]
      · simpa [listVec] using congr_fun ih j

/-- Polynomial conversion of a bounded-length list equals `codewordToPoly` of its `Fin m` vector. -/
theorem listToPoly_eq_codewordToPoly {F A : Type*} [CommRing F] (z : A) (dec : A → F)
    (hdec0 : dec z = 0) :
    ∀ (m : ℕ) (xs : List A), xs.length ≤ m →
      codewordToPoly (fun j : Fin m ↦ dec (xs.getD j.1 z)) = listToPoly dec xs
  | 0, [], _ => by
      change (∑ j : Fin 0, Polynomial.monomial (j : ℕ) (dec ([].getD j.1 z))) = listToPoly dec []
      simp [listToPoly]
  | m + 1, [], _ => by
      change (∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ) (dec ([].getD j.1 z))) =
        listToPoly dec []
      simp [List.getD_eq_getElem?_getD, hdec0, listToPoly]
  | m + 1, x :: xs, hlen => by
      have ih := listToPoly_eq_codewordToPoly z dec hdec0 m xs (by simpa using hlen)
      change (∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ) (dec ((x :: xs).getD j.1 z))) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
        ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_succ']
      have hmul : (∑ i : Fin m, Polynomial.C (dec (xs.getD i.1 z)) * (X * X ^ i.1)) =
          X * codewordToPoly (fun j : Fin m ↦ dec (xs.getD j.1 z)) := by
        change _ = X * ∑ i : Fin m, Polynomial.monomial (i : ℕ) (dec (xs.getD i.1 z))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
      rw [hmul, ih]; rfl

/-- Certified membership in `qtIndexTwoCode F m lamF g₁₁ g₁₂ g₂₂` via `checkQTRows` with
`dec lam = lamF`. -/
theorem mem_qtIndexTwoCode_of_qtRows {F A : Type*} [Field F] [DecidableEq A] {m : ℕ}
    (hm : 0 < m) [NeZero m] (z : A) (dec : A → F) (addA mulA : A → A → A) (lam : A) (lamF : F)
    (hdec0 : dec z = 0) (hlam : dec lam = lamF)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b)
    {g₁₁ g₁₂ g₂₂ : F[X]} (g11L g12L g22L : List A)
    (hg₁₁ : X ^ m - C lamF ∣ listToPoly dec g11L - g₁₁)
    (hg₁₂ : X ^ m - C lamF ∣ listToPoly dec g12L - g₁₂)
    (hg₂₂ : X ^ m - C lamF ∣ listToPoly dec g22L - g₂₂)
    (G P Q : List (List A))
    (hcert : checkQTRows z addA mulA lam m hm g11L g12L g22L G P Q = true) :
    ∀ r ∈ G, listVec z dec (m * 2) r ∈ qtIndexTwoCode F m lamF g₁₁ g₁₂ g₂₂ := by
  subst hlam
  induction G generalizing P Q with
  | nil => intro _ h; cases h
  | cons row G' ih =>
    cases P with
    | nil => simp [checkQTRows] at hcert
    | cons p P' =>
      cases Q with
      | nil => simp [checkQTRows] at hcert
      | cons q Q' =>
        simp only [checkQTRows, Bool.and_eq_true, decide_eq_true_eq] at hcert
        intro s hs; rw [List.mem_cons] at hs
        rcases hs with hrow | hr'
        · rw [hrow]
          have hrow_len : row.length = m * 2 := hcert.1.1.1
          have hde0 : codewordToPoly (qtDeinterleave F m 2 (listVec z dec (m * 2) row) 0) =
              listToPoly dec (deintEven row) := by
            have hev_eq : qtDeinterleave F m 2 (listVec z dec (m * 2) row) 0 =
                fun j : Fin m ↦ dec ((deintEven row).getD j.1 z) := by
              ext j; rw [qtDeinterleave_apply]; dsimp [listVec, finProdFinEquiv]
              rw [zero_add, deintEven_getD]
            rw [hev_eq]
            exact listToPoly_eq_codewordToPoly z dec hdec0 m (deintEven row)
              (by have := deintEven_length row; rw [hrow_len] at this; omega)
          have hde1 : codewordToPoly (qtDeinterleave F m 2 (listVec z dec (m * 2) row) 1) =
              listToPoly dec (deintOdd row) := by
            have hod_eq : qtDeinterleave F m 2 (listVec z dec (m * 2) row) 1 =
                fun j : Fin m ↦ dec ((deintOdd row).getD j.1 z) := by
              ext j; rw [qtDeinterleave_apply]; dsimp [listVec, finProdFinEquiv]
              rw [Nat.add_comm, deintOdd_getD]
            rw [hod_eq]
            exact listToPoly_eq_codewordToPoly z dec hdec0 m (deintOdd row)
              (by have := deintOdd_length row; rw [hrow_len] at this; omega)
          refine mem_qtIndexTwoCode_of_dvd (listToPoly dec p) (listToPoly dec q) ?_ ?_
          · rw [hde0, listEqZ_listToPoly z dec hdec0 _ _ hcert.1.1.2]
            have hm1 := dvd_listToPoly_foldModXmLam_sub dec addA mulA hdec_add hdec_mul lam m hm
              (polyMulL z addA mulA p g11L)
            rw [listToPoly_polyMulL z dec addA mulA hdec0 hdec_add hdec_mul] at hm1
            rw [show listToPoly dec
                    (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA p g11L)) -
                  listToPoly dec p * g₁₁ =
                (listToPoly dec
                    (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA p g11L)) -
                  listToPoly dec p * listToPoly dec g11L) +
                listToPoly dec p * (listToPoly dec g11L - g₁₁) by ring]
            exact dvd_add hm1 (hg₁₁.mul_left _)
          · rw [hde1, listEqZ_listToPoly z dec hdec0 _ _ hcert.1.2,
              listToPoly_listAdd dec addA hdec_add]
            have hm12 := dvd_listToPoly_foldModXmLam_sub dec addA mulA hdec_add hdec_mul lam m hm
              (polyMulL z addA mulA p g12L)
            have hm22 := dvd_listToPoly_foldModXmLam_sub dec addA mulA hdec_add hdec_mul lam m hm
              (polyMulL z addA mulA q g22L)
            rw [listToPoly_polyMulL z dec addA mulA hdec0 hdec_add hdec_mul] at hm12 hm22
            rw [show listToPoly dec
                    (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA p g12L)) +
                  listToPoly dec
                    (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA q g22L)) -
                  (listToPoly dec p * g₁₂ + listToPoly dec q * g₂₂) =
                ((listToPoly dec
                      (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA p g12L)) -
                    listToPoly dec p * listToPoly dec g12L) +
                  listToPoly dec p * (listToPoly dec g12L - g₁₂)) +
                ((listToPoly dec
                      (foldModXmLam addA mulA lam m hm (polyMulL z addA mulA q g22L)) -
                    listToPoly dec q * listToPoly dec g22L) +
                  listToPoly dec q * (listToPoly dec g22L - g₂₂)) by ring]
            exact dvd_add (dvd_add hm12 (hg₁₂.mul_left _)) (dvd_add hm22 (hg₂₂.mul_left _))
        · exact ih P' Q' hcert.2 _ hr'

/-- Certified membership in `qcIndexTwoCode F m g₁₁ g₁₂ g₂₂` via `checkQTRows` with `dec lam = 1`.
-/
theorem mem_qcIndexTwoCode_of_qtRows {F A : Type*} [Field F] [DecidableEq A] {m : ℕ}
    (hm : 0 < m) [NeZero m] (z : A) (dec : A → F) (addA mulA : A → A → A) (u1 : A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b)
    {g₁₁ g₁₂ g₂₂ : F[X]} (g11L g12L g22L : List A)
    (hg₁₁ : X ^ m - 1 ∣ listToPoly dec g11L - g₁₁)
    (hg₁₂ : X ^ m - 1 ∣ listToPoly dec g12L - g₁₂)
    (hg₂₂ : X ^ m - 1 ∣ listToPoly dec g22L - g₂₂)
    (G P Q : List (List A))
    (hcert : checkQTRows z addA mulA u1 m hm g11L g12L g22L G P Q = true) :
    ∀ r ∈ G, listVec z dec (m * 2) r ∈ qcIndexTwoCode F m g₁₁ g₁₂ g₂₂ := by
  rw [qcIndexTwoCode_def]
  have h1 : X ^ m - C (1 : F) = X ^ m - 1 := by rw [C_1]
  exact mem_qtIndexTwoCode_of_qtRows hm z dec addA mulA u1 1 hdec0 hdec1 hdec_add hdec_mul
    g11L g12L g22L (h1 ▸ hg₁₁) (h1 ▸ hg₁₂) (h1 ▸ hg₂₂) G P Q hcert

/-- Vector interpretation of `listMulAdd`. -/
theorem listMulAdd_spec {F A : Type*} [CommRing F] (z : A) (dec : A → F)
    (addA mulA : A → A → A) (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) (a : A) :
    ∀ (n : ℕ) (xs ys : List A), xs.length = n → ys.length = n →
      (listMulAdd addA mulA a xs ys).length = n ∧
        listVec z dec n (listMulAdd addA mulA a xs ys) =
          listVec z dec n xs + dec a • listVec z dec n ys
  | 0, [], [], _, _ => ⟨rfl, funext fun i ↦ Fin.elim0 i⟩
  | n + 1, x :: xs, y :: ys, hxs, hys => by
      obtain ⟨hlen, hvec⟩ := listMulAdd_spec z dec addA mulA hdec_add hdec_mul a n xs ys
        (by simpa using hxs) (by simpa using hys)
      refine ⟨by simpa [listMulAdd] using hlen, funext fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [listVec, listMulAdd, hdec_add, hdec_mul]
      · simpa [listVec, listMulAdd] using congr_fun hvec j

private lemma listVec_replicate_zero {F A : Type*} [Zero F] (n : ℕ) (z : A) (dec : A → F)
    (hdec0 : dec z = 0) : listVec z dec n (List.replicate n z) = 0 := by
  ext i; simp [listVec_apply, List.getD_eq_getElem?_getD, hdec0]

private lemma listMulAdd_length {A : Type*} (addA mulA : A → A → A) (c : A) :
    ∀ (xs ys : List A) (n : ℕ), xs.length = n → ys.length = n →
      (listMulAdd addA mulA c xs ys).length = n
  | [], [], 0, _, _ => rfl
  | x :: xs, y :: ys, n + 1, hx, hy => by
      rw [listMulAdd_cons, List.length_cons]
      exact congrArg Nat.succ
        (listMulAdd_length addA mulA c xs ys n (by simpa using hx) (by simpa using hy))
  | [], _ :: _, _, hx, hy => by cases hx; cases hy
  | _ :: _, [], _, hx, hy => by cases hx; cases hy
  | [], [], _ + 1, hx, _ => by simp at hx
  | _ :: _, _ :: _, 0, hx, _ => by simp at hx

private lemma listLinComb_length {A : Type*} (n : ℕ) (z : A) (addA mulA : A → A → A) :
    ∀ (cs : List A) (rs : List (List A)), (∀ r ∈ rs, r.length = n) →
      (listLinComb n z addA mulA cs rs).length = n := by
  intro cs
  induction cs with
  | nil =>
    intro rs _
    cases rs <;> { change (List.replicate n z).length = n; exact List.length_replicate }
  | cons c cs ih =>
    intro rs hlen
    cases rs with
    | nil => change (List.replicate n z).length = n; exact List.length_replicate
    | cons r rs =>
      exact listMulAdd_length addA mulA c _ r n
        (ih rs fun s hs ↦ hlen s (List.mem_cons_of_mem r hs))
        (hlen r List.mem_cons_self)

/-- Membership in `E` of `listVec z dec n (listLinComb n z addA mulA cs rs)`. -/
theorem listLinComb_mem {F A : Type*} [Field F] (n : ℕ) (z : A) (dec : A → F)
    (addA mulA : A → A → A) (hdec0 : dec z = 0)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b)
    {E : LinearCode F (Fin n)} :
    ∀ (cs : List A) (rs : List (List A)),
      (∀ r ∈ rs, r.length = n) → (∀ r ∈ rs, listVec z dec n r ∈ E) →
      listVec z dec n (listLinComb n z addA mulA cs rs) ∈ E := by
  intro cs
  induction cs with
  | nil =>
    intro rs _ _
    cases rs <;> {
      change listVec z dec n (List.replicate n z) ∈ E
      rw [listVec_replicate_zero n z dec hdec0]; exact E.zero_mem }
  | cons c cs ih =>
    intro rs hlen hmem
    cases rs with
    | nil =>
      change listVec z dec n (List.replicate n z) ∈ E
      rw [listVec_replicate_zero n z dec hdec0]; exact E.zero_mem
    | cons r rs =>
      have hacc_len := listLinComb_length n z addA mulA cs rs
        (fun s hs ↦ hlen s (List.mem_cons_of_mem r hs))
      have hr_len := hlen r List.mem_cons_self
      have hvec := (listMulAdd_spec z dec addA mulA hdec_add hdec_mul c n
        (listLinComb n z addA mulA cs rs) r hacc_len hr_len).2
      change listVec z dec n (listMulAdd addA mulA c (listLinComb n z addA mulA cs rs) r) ∈ E
      rw [hvec]
      exact E.add_mem
        (ih rs (fun s hs ↦ hlen s (List.mem_cons_of_mem r hs))
          (fun s hs ↦ hmem s (List.mem_cons_of_mem r hs)))
        (E.smul_mem (dec c) (hmem r List.mem_cons_self))

/-- Membership of a single vector `u` certified equal (`listEqZ`) to
`listLinComb n z addA mulA cs G0`. -/
theorem mem_of_listLinComb {F A : Type*} [Field F] [DecidableEq A] (n : ℕ) (z : A) (dec : A → F)
    (addA mulA : A → A → A) (hdec0 : dec z = 0)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b)
    {E : LinearCode F (Fin n)} (G0 : List (List A))
    (hG0_len : ∀ r ∈ G0, r.length = n) (hG0_mem : ∀ r ∈ G0, listVec z dec n r ∈ E)
    (cs u : List A) (hu : listEqZ z u (listLinComb n z addA mulA cs G0) = true) :
    listVec z dec n u ∈ E := by
  rw [listEqZ_listVec z dec n u _ hu]
  exact listLinComb_mem n z dec addA mulA hdec0 hdec_add hdec_mul cs G0 hG0_len hG0_mem

/-- Membership of every row of `G1` in `E` certified via `checkLinCombRows`. -/
theorem mem_of_checkLinCombRows {F A : Type*} [Field F] [DecidableEq A] (n : ℕ) (z : A)
    (dec : A → F) (addA mulA : A → A → A) (hdec0 : dec z = 0)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b)
    {E : LinearCode F (Fin n)} (G0 : List (List A))
    (hG0_len : ∀ r ∈ G0, r.length = n) (hG0_mem : ∀ r ∈ G0, listVec z dec n r ∈ E) :
    ∀ (G1 C : List (List A)),
      checkLinCombRows n z addA mulA G0 G1 C = true →
      ∀ r ∈ G1, r.length = n ∧ listVec z dec n r ∈ E
  | [], [], _ => fun _ h ↦ by cases h
  | r :: G1, c :: C, hcert => by
      simp only [checkLinCombRows, Bool.and_eq_true, decide_eq_true_eq] at hcert
      intro s hs; rw [List.mem_cons] at hs
      rcases hs with hrow | hr'
      · rw [hrow]
        exact ⟨hcert.1.1,
          mem_of_listLinComb n z dec addA mulA hdec0 hdec_add hdec_mul G0 hG0_len hG0_mem c r
            hcert.1.2⟩
      · exact mem_of_checkLinCombRows n z dec addA mulA hdec0 hdec_add hdec_mul G0 hG0_len
          hG0_mem G1 C hcert.2 _ hr'
  | [], _ :: _, hcert => by simp [checkLinCombRows] at hcert
  | _ :: _, [], hcert => by simp [checkLinCombRows] at hcert

private lemma listDot_spec {F A : Type*} [CommRing F] (z : A) (dec : A → F)
    (addA mulA : A → A → A) (hdec0 : dec z = 0)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b) :
    ∀ (n : ℕ) (xs ys : List A), xs.length = n → ys.length = n →
      listVec z dec n xs ⬝ᵥ listVec z dec n ys = dec (listDot z addA mulA xs ys)
  | 0, [], [], _, _ => by simp [dotProduct, listDot, hdec0]
  | n + 1, x :: xs, y :: ys, hxs, hys => by
      have ih := listDot_spec z dec addA mulA hdec0 hdec_add hdec_mul n xs ys
        (by simpa using hxs) (by simpa using hys)
      rw [dotProduct, Fin.sum_univ_succ]
      simp only [listVec_apply, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, listDot, hdec_add, hdec_mul]
      change dec x * dec y + (listVec z dec n xs ⬝ᵥ listVec z dec n ys) = _
      rw [ih]

/-- Pivot bounds extracted from `checkPivRows`. -/
theorem checkPivRows_piv_lt {A : Type*} [DecidableEq A] (z u1 : A) {n : ℕ}
    (G : List (List A)) (piv : List ℕ) (h : checkPivRows z u1 n G piv = true) :
    G.length = piv.length ∧ ∀ j : Fin piv.length, piv[j.1] < n := by
  simp only [checkPivRows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun j ↦ h.1.2 piv[j.1] (List.getElem_mem j.2)⟩

/-- Systematic identity property extracted from `checkPivRows`. -/
theorem checkPivRows_pivFun {A : Type*} [DecidableEq A] (z u1 : A) {n : ℕ}
    (G : List (List A)) (piv : List ℕ) (h : checkPivRows z u1 n G piv = true) :
    let pivF : Fin G.length → Fin n := fun j ↦
      ⟨piv[j.1]'((checkPivRows_piv_lt z u1 G piv h).1 ▸ j.2),
       (checkPivRows_piv_lt z u1 G piv h).2 ⟨j.1, (checkPivRows_piv_lt z u1 G piv h).1 ▸ j.2⟩⟩
    ∀ j j' : Fin G.length, G[j.1].getD (pivF j').1 z = if j = j' then u1 else z := by
  simp only [checkPivRows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro pivF j j'
  have hj := h.2 (G[j.1], j.1) (List.mem_iff_getElem.mpr ⟨j.1, by simp, by simp⟩)
  have hj'_lt : j'.1 < piv.length := h.1.1 ▸ j'.2
  have hj' := hj (piv[j'.1]'hj'_lt, j'.1)
    (List.mem_iff_getElem.mpr ⟨j'.1, by simp [hj'_lt], by simp⟩)
  change G[j.1].getD (piv[j'.1]'hj'_lt) z = _
  rw [hj']
  by_cases heq : j = j'
  · simp [heq]
  · simp [heq, Fin.val_injective.ne heq]

/-- Certified membership in `D.euclideanDual` for every row of `HD` via `checkOrthRows`. -/
theorem mem_euclideanDual_of_checkOrthRows {F A : Type*} [Field F] [DecidableEq A]
    (z u1 : A) (dec : A → F) (isNz : A → Bool) (addA mulA : A → A → A)
    (hdec0 : dec z = 0) (hdec1 : dec u1 = 1) (hisNz : ∀ a, isNz a = true ↔ a ≠ z)
    (hdec_add : ∀ a b, dec (addA a b) = dec a + dec b)
    (hdec_mul : ∀ a b, dec (mulA a b) = dec a * dec b)
    {n r : ℕ} {D : LinearCode F (Fin n)} (hdim : Module.finrank F D = r)
    (GD : List (List A)) (hGD_len : GD.length = r) (hGD_row : ∀ row ∈ GD, row.length = n)
    (hGD_mem : ∀ row ∈ GD, listVec z dec n row ∈ D)
    (pivD : List ℕ) (hpivD : checkPivRows z u1 n GD pivD = true)
    (HD : List (List A)) (hHD_row : ∀ row ∈ HD, row.length = n)
    (horth : checkOrthRows z isNz addA mulA GD HD = true) :
    ∀ row ∈ HD, listVec z dec n row ∈ D.euclideanDual := by
  subst hGD_len
  let pivF : Fin GD.length → Fin n := fun j ↦
    ⟨pivD[j.1]'((checkPivRows_piv_lt z u1 GD pivD hpivD).1 ▸ j.2),
     (checkPivRows_piv_lt z u1 GD pivD hpivD).2
       ⟨j.1, (checkPivRows_piv_lt z u1 GD pivD hpivD).1 ▸ j.2⟩⟩
  have hpivF : ∀ j j' : Fin GD.length,
      listVec z dec n GD[j.1] (pivF j') = if j = j' then (1 : F) else 0 := fun j j' ↦ by
    dsimp [listVec]; rw [checkPivRows_pivFun z u1 GD pivD hpivD j j']
    split_ifs <;> simp [hdec0, hdec1]
  have hli : LinearIndependent F (fun j : Fin GD.length ↦ listVec z dec n GD[j.1]) :=
    (Fintype.linearIndependent_iff (R := F)
      (v := fun j : Fin GD.length ↦ listVec z dec n GD[j.1])).mpr fun g hg j' ↦ by
      have h0 := congr_fun hg (pivF j')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpivF, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h0
      exact h0
  simp only [checkOrthRows, List.all_eq_true, Bool.not_eq_true'] at horth
  intro row hrow
  refine mem_euclideanDual_of_forall_dotProduct_eq_zero
    (fun j : Fin GD.length ↦ listVec z dec n GD[j.1])
    (fun j ↦ hGD_mem GD[j.1] (List.getElem_mem j.2)) hli hdim fun j ↦ ?_
  rw [listDot_spec z dec addA mulA hdec0 hdec_add hdec_mul n GD[j.1] row
    (hGD_row GD[j.1] (List.getElem_mem j.2)) (hHD_row row hrow)]
  have hnz := horth GD[j.1] (List.getElem_mem j.2) row hrow
  have hz : listDot z addA mulA GD[j.1] row = z := by
    by_contra hne; exact Bool.noConfusion (hnz.symm.trans ((hisNz _).mpr hne))
  rw [hz, hdec0]

end Papers.arxiv_2504_15231
