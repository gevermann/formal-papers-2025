module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.LinearFencePosets

import Mathlib.Tactic.LinearCombination

/-!
# Continued-Fraction Polynomial Matches for `F(a)` and `F'(a)` (Appendix A, Part 2)

Constructs the linear fence posets `F(a)` and `F'(a)` associated to an odd-length positive
continued fraction `a` with `3 ≤ a.length` and `∀ x ∈ a, 1 ≤ x`, proves the block
decompositions of `stepsF` and `stepsFPrime`, and establishes the Bapat--Becker--Licata
polynomial identities:

* `lowerIdealGenFun (FenceVert (stepsF a) true) = posCFNumFlat a`
* `lowerIdealGenFun (FPrimeVert a) = posCFDenFlat a.dropLast`

## Main declarations

* `stepsPairs`, `stepsFTail`, `stepsF`, `stepsFPrefix`, `stepsFPrimeTail`, `stepsFPrime`.
* `fPrimeNonEmpty`, `FPrimeVert`, `fPrimeVertOrderIsoFence`, `fPrimeVertOrderIsoEmpty`.
* `stepsF_eq_stepsFPrefix_append`, `stepsFPrefix_decomp_nonEmpty`,
  `stepsFPrefix_decomp_empty`.
* `lowerIdealGenFun_fenceF`, `lowerIdealGenFun_fenceFPrime`.

## Source correspondence

* Appendix A (lines 1667–1752): Posets `F` and `F'` and generating-function identities of
  `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix

/-! ### 1. Block Transfer Identities and Fence Step Sequences `F(a)` and `F'(a)` -/

theorem fenceVec_append_replicate_true (s : List Bool) (a b : ℤ[X]) (c : ℕ)
    (hs : fenceVec s = (a, b)) :
    fenceVec (s ++ List.replicate c true) = (a + polyQRight c * b, X ^ c * b) := by
  have hv := fenceVec_append s (List.replicate c true)
  rw [hs, fenceMat_replicate_true] at hv
  exact Prod.ext (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0)
    (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1)

theorem fenceVec_append_replicate_false (s : List Bool) (a b : ℤ[X]) (c : ℕ)
    (hs : fenceVec s = (a, b)) :
    fenceVec (s ++ List.replicate c false) = (a, X * polyQRight c * a + X ^ c * b) := by
  have hv := fenceVec_append s (List.replicate c false)
  rw [hs, fenceMat_replicate_false] at hv
  exact Prod.ext (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0)
    (by have h1 := congrFun hv 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h1
        linear_combination h1)

/-- Alternating UP/DOWN blocks for an even-length list `[b₁, c₁, ...]`. -/
def stepsPairs : List ℤ → List Bool
  | b :: c :: rest =>
    List.replicate b.toNat true ++ List.replicate c.toNat false ++ stepsPairs rest
  | _ => []

/-- Tail of `stepsF` after the first two entries `(a₁, a₂)`. -/
def stepsFTail : List ℤ → List Bool
  | [] => []
  | [aₘ] => List.replicate (aₘ.toNat - 1) true
  | b :: c :: rest =>
    List.replicate b.toNat true ++ List.replicate c.toNat false ++ stepsFTail rest

/-- Step sequence for the linear fence poset `F(a)`. -/
def stepsF : List ℤ → List Bool
  | [] => []
  | [a₁] => List.replicate (a₁.toNat - 1) true
  | a₁ :: a₂ :: rest =>
    List.replicate (a₁.toNat - 1) true ++ List.replicate a₂.toNat false ++ stepsFTail rest

/-- Prefix of `stepsF` on an even-length list `a.dropLast`, ending at the valley vertex. -/
def stepsFPrefix : List ℤ → List Bool
  | a₁ :: a₂ :: rest =>
    List.replicate (a₁.toNat - 1) true ++ List.replicate a₂.toNat false ++ stepsPairs rest
  | _ => []

/-- Tail of `stepsFPrime` after `a₂`. -/
def stepsFPrimeTail : List ℤ → List Bool
  | [b, c] => List.replicate b.toNat true ++ List.replicate (c.toNat - 1) false
  | b :: c :: rest =>
    List.replicate b.toNat true ++ List.replicate c.toNat false ++ stepsFPrimeTail rest
  | _ => []

/-- Step sequence on `a.tail.dropLast` for the auxiliary fence poset `F'(a)`. -/
def stepsFPrime : List ℤ → List Bool
  | [] => []
  | [a₂] => List.replicate (a₂.toNat - 2) false
  | a₂ :: rest => List.replicate (a₂.toNat - 1) false ++ stepsFPrimeTail rest

/-- Boolean flag indicating whether `F'(a)` is nontrivial (`a ≠ [a₁, 1, a₃]`). -/
def fPrimeNonEmpty (a : List ℤ) : Bool :=
  decide (2 ≤ a.tail.dropLast.length) ||
    (decide (a.tail.dropLast.length = 1) && decide (2 ≤ a.tail.dropLast.headD 0))

theorem stepsPairs_nil : stepsPairs [] = [] := by rfl

theorem stepsPairs_cons_cons (b c : ℤ) (rest : List ℤ) :
    stepsPairs (b :: c :: rest) =
      List.replicate b.toNat true ++ List.replicate c.toNat false ++ stepsPairs rest := by rfl

theorem stepsFTail_nil : stepsFTail [] = [] := by rfl

theorem stepsFTail_singleton (aₘ : ℤ) :
    stepsFTail [aₘ] = List.replicate (aₘ.toNat - 1) true := by rfl

theorem stepsFTail_cons_cons (b c : ℤ) (rest : List ℤ) :
    stepsFTail (b :: c :: rest) =
      List.replicate b.toNat true ++ List.replicate c.toNat false ++ stepsFTail rest := by rfl

theorem stepsF_nil : stepsF [] = [] := by rfl

theorem stepsF_singleton (a₁ : ℤ) :
    stepsF [a₁] = List.replicate (a₁.toNat - 1) true := by rfl

theorem stepsF_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    stepsF (a₁ :: a₂ :: rest) =
      List.replicate (a₁.toNat - 1) true ++ List.replicate a₂.toNat false ++ stepsFTail rest := by
  rfl

theorem stepsFPrefix_nil : stepsFPrefix [] = [] := by rfl

theorem stepsFPrefix_singleton (a₁ : ℤ) : stepsFPrefix [a₁] = [] := by rfl

theorem stepsFPrefix_cons_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    stepsFPrefix (a₁ :: a₂ :: rest) =
      List.replicate (a₁.toNat - 1) true ++ List.replicate a₂.toNat false ++ stepsPairs rest := by
  rfl

theorem stepsFPrime_nil : stepsFPrime [] = [] := by rfl

theorem stepsFPrime_singleton (a₂ : ℤ) :
    stepsFPrime [a₂] = List.replicate (a₂.toNat - 2) false := by rfl

theorem fPrimeNonEmpty_def (a : List ℤ) :
    fPrimeNonEmpty a =
      (decide (2 ≤ a.tail.dropLast.length) ||
        (decide (a.tail.dropLast.length = 1) && decide (2 ≤ a.tail.dropLast.headD 0))) := by rfl

/-- Vertex type of the auxiliary fence poset `F'(a)` (`Empty` when `a = [a₁, 1, a₃]`). -/
@[ext]
structure FPrimeVert (a : List ℤ) : Type where
  /-- Underlying vertex in the shifted linear fence poset. -/
  toFence : FenceVert (stepsFPrime a.tail.dropLast) true
  /-- Witness that `F'(a)` is nonempty (not the empty `[a₁, 1, a₃]` degenerate case). -/
  nonEmpty : fPrimeNonEmpty a = true
  deriving DecidableEq

instance instPreorderFPrimeVert (a : List ℤ) : Preorder (FPrimeVert a) where
  le x y := x.toFence ≤ y.toFence
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

@[simp]
theorem fPrimeVert_le_iff {a : List ℤ} (x y : FPrimeVert a) :
    x ≤ y ↔ x.toFence ≤ y.toFence := Iff.rfl

instance instDecidableLEFPrimeVert (a : List ℤ) :
    DecidableRel (· ≤ · : FPrimeVert a → FPrimeVert a → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.toFence ≤ y.toFence))

instance instFintypeFPrimeVert (a : List ℤ) : Fintype (FPrimeVert a) :=
  Fintype.ofEquiv {_v : FenceVert (stepsFPrime a.tail.dropLast) true // fPrimeNonEmpty a = true}
    { toFun := fun ⟨v, h⟩ ↦ ⟨v, h⟩
      invFun := fun x ↦ ⟨x.toFence, x.nonEmpty⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Order isomorphism `FPrimeVert a ≃o FenceVert (stepsFPrime a.tail.dropLast) true` when
`fPrimeNonEmpty a = true`. -/
def fPrimeVertOrderIsoFence {a : List ℤ} (h : fPrimeNonEmpty a = true) :
    FPrimeVert a ≃o FenceVert (stepsFPrime a.tail.dropLast) true where
  toFun := FPrimeVert.toFence
  invFun v := ⟨v, h⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

/-- Order isomorphism `FPrimeVert a ≃o Empty` when `fPrimeNonEmpty a = false`. -/
def fPrimeVertOrderIsoEmpty {a : List ℤ} (h : fPrimeNonEmpty a = false) :
    FPrimeVert a ≃o Empty where
  toFun x := absurd x.nonEmpty (by simp [h])
  invFun e := e.elim
  left_inv x := absurd x.nonEmpty (by simp [h])
  right_inv e := e.elim
  map_rel_iff' {x} := absurd x.nonEmpty (by simp [h])

/-! ### 2. Structural Block Decompositions of `stepsF` and `stepsFPrefix` -/

theorem stepsPairs_append_pair :
    ∀ (p : List ℤ) (b c : ℤ), Even p.length →
      stepsPairs (p ++ [b, c]) =
        stepsPairs p ++ List.replicate b.toNat true ++ List.replicate c.toNat false
  | [], _, _, _ => by simp [stepsPairs]
  | [_], _, _, hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | d :: e :: rest, b, c, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    simp only [List.cons_append, stepsPairs, List.append_assoc]
    rw [stepsPairs_append_pair rest b c hrest, List.append_assoc]

theorem stepsFTail_append_singleton :
    ∀ (p : List ℤ) (c : ℤ), Even p.length →
      stepsFTail (p ++ [c]) = stepsPairs p ++ List.replicate (c.toNat - 1) true
  | [], _, _ => rfl
  | [_], _, hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | b :: c :: rest, d, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    simp only [List.cons_append, stepsFTail, stepsPairs, List.append_assoc]
    rw [stepsFTail_append_singleton rest d hrest]

theorem stepsFPrimeTail_append_pair :
    ∀ (p : List ℤ) (b c : ℤ), Even p.length →
      stepsFPrimeTail (p ++ [b, c]) =
        stepsPairs p ++ List.replicate b.toNat true ++ List.replicate (c.toNat - 1) false
  | [], _, _, _ => rfl
  | [_], _, _, hev => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | d :: e :: rest, b, c, hev => by
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have ih := stepsFPrimeTail_append_pair rest b c hrest
    rcases rest with _ | ⟨x, xs⟩
    · simp [stepsFPrimeTail, stepsPairs, List.append_assoc]
    · simp only [List.cons_append, stepsFPrimeTail, stepsPairs, List.append_assoc] at ih ⊢
      rw [ih]

private lemma stepsFPrime_cons_ne_nil {x : ℤ} {xs : List ℤ} (h : xs ≠ []) :
    stepsFPrime (x :: xs) = List.replicate (x.toNat - 1) false ++ stepsFPrimeTail xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => rfl

private lemma tail_dropLast_cons_append (a₁ a₂ : ℤ) (r : List ℤ) (c : ℤ) :
    ((a₁ :: a₂ :: r) ++ [c]).tail.dropLast = a₂ :: r := by
  rw [List.cons_append, List.tail_cons, dropLast_append_singleton_eq]

private lemma getLastD_append_singleton {α : Type*} :
    ∀ (l : List α) (c d : α), (l ++ [c]).getLastD d = c
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: ys, c, d => by
    simpa [List.cons_append] using getLastD_append_singleton (y :: ys) c d

theorem stepsF_eq_stepsFPrefix_append {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length) :
    stepsF a = stepsFPrefix a.dropLast ++ List.replicate ((a.getLastD 1).toNat - 1) true := by
  obtain ⟨l, c, hl_ev, rfl⟩ := list_odd_split hodd
  have hl_len : 2 ≤ l.length := by simp at hlen; omega
  rcases l with _ | ⟨a₁, _ | ⟨a₂, r⟩⟩
  · simp at hl_len
  · simp at hl_len
  · have hr_ev : Even r.length := by
      rcases hl_ev with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hlast : ((a₁ :: a₂ :: r) ++ [c]).getLastD 1 = c :=
      getLastD_append_singleton (a₁ :: a₂ :: r) c 1
    rw [dropLast_append_singleton_eq, hlast]
    simp only [List.cons_append, stepsF, stepsFPrefix, stepsFTail_append_singleton r c hr_ev,
      List.append_assoc]

theorem stepsFPrefix_decomp_nonEmpty {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hne : fPrimeNonEmpty a = true) :
    stepsFPrefix a.dropLast =
      List.replicate ((a.headD 1).toNat - 1) true ++ [false] ++
        stepsFPrime a.tail.dropLast ++ [false] := by
  obtain ⟨l, c, hl_ev, rfl⟩ := list_odd_split hodd
  have hl_len : 2 ≤ l.length := by simp at hlen; omega
  rw [dropLast_append_singleton_eq]
  rcases list_even_split hl_ev with rfl | ⟨p, d, e, hp_ev, rfl⟩
  · simp at hl_len
  · rcases p with _ | ⟨a₁, _ | ⟨a₂, r⟩⟩
    · have he : 1 ≤ e := hpos e (by simp)
      have htail : ([d, e, c] : List ℤ).tail.dropLast = [e] := rfl
      have he2 : 2 ≤ e := by simp [fPrimeNonEmpty] at hne; omega
      have hrep : List.replicate e.toNat false =
          [false] ++ List.replicate (e.toNat - 2) false ++ [false] := by
        conv_lhs => rw [show e.toNat = (e.toNat - 2 + 1) + 1 by omega, List.replicate_succ',
          List.replicate_succ]
        rfl
      simp only [List.nil_append, List.cons_append, List.headD_cons]
      rw [htail]
      simp only [stepsFPrefix, stepsPairs, List.append_nil, stepsFPrime, hrep, List.append_assoc]
    · rcases hp_ev with ⟨k, hk⟩; simp at hk; omega
    · rcases hp_ev with ⟨k, hk⟩
      have hr_ev : Even r.length := ⟨k - 1, by simp at hk ⊢; omega⟩
      have ha₂ : 1 ≤ a₂ := hpos a₂ (by simp)
      have he : 1 ≤ e := hpos e (by simp)
      have htail : ((a₁ :: a₂ :: r ++ [d, e]) ++ [c]).tail.dropLast =
          a₂ :: (r ++ [d, e]) :=
        tail_dropLast_cons_append a₁ a₂ (r ++ [d, e]) c
      have hrepa₂ : List.replicate a₂.toNat false =
          [false] ++ List.replicate (a₂.toNat - 1) false := by
        conv_lhs => rw [show a₂.toNat = (a₂.toNat - 1) + 1 by omega, List.replicate_succ]
        rfl
      have hrepe : List.replicate e.toNat false =
          List.replicate (e.toNat - 1) false ++ [false] := by
        conv_lhs => rw [show e.toNat = (e.toNat - 1) + 1 by omega, List.replicate_succ']
      rw [htail, stepsFPrime_cons_ne_nil (by simp), stepsFPrimeTail_append_pair r d e hr_ev]
      simp only [List.cons_append, List.headD_cons, stepsFPrefix,
        stepsPairs_append_pair r d e hr_ev, hrepa₂, hrepe, List.append_assoc]

theorem stepsFPrefix_decomp_empty {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hemp : fPrimeNonEmpty a = false) :
    stepsFPrefix a.dropLast = List.replicate ((a.headD 1).toNat - 1) true ++ [false] := by
  obtain ⟨l, c, hl_ev, rfl⟩ := list_odd_split hodd
  have hl_len : 2 ≤ l.length := by simp at hlen; omega
  rw [dropLast_append_singleton_eq]
  rcases list_even_split hl_ev with rfl | ⟨p, d, e, hp_ev, rfl⟩
  · simp at hl_len
  · rcases p with _ | ⟨a₁, _ | ⟨a₂, r⟩⟩
    · have he : 1 ≤ e := hpos e (by simp)
      have he1 : e = 1 := by simp [fPrimeNonEmpty] at hemp; omega
      subst he1
      simp [stepsFPrefix, stepsPairs]
    · rcases hp_ev with ⟨k, hk⟩; simp at hk; omega
    · exfalso
      simp [fPrimeNonEmpty] at hemp

/-! ### 3. Continued-Fraction Polynomial Matches for `F(a)` and `F'(a)` -/

private lemma fenceVec_append_stepsPairs (s : List Bool) (u₂ v₂ u₁ v₁ : ℤ[X])
    (hs : fenceVec s = (u₁, X * u₂)) :
    ∀ (rest : List ℤ), Even rest.length → (∀ x ∈ rest, 1 ≤ x) →
      let q := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      fenceVec (s ++ stepsPairs rest) = (q.2.2.1, X * q.1)
  | [], _, _ => by simpa [stepsPairs, posCFSharpPairAux_nil] using hs
  | [_], hev, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | b :: c :: rest, hev, hpos => by
    have hb : 1 ≤ b := hpos b (by simp)
    have hc : 1 ≤ c := hpos c (by simp)
    have hrest : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have hrp : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx))
    set u₃ := X * polyQRight b.toNat * u₂ + u₁
    set v₃ := X * polyQRight b.toNat * v₂ + v₁
    set u₄ := polyQRight c.toNat * u₃ + X ^ (b.toNat + c.toNat) * u₂
    set v₄ := polyQRight c.toNat * v₃ + X ^ (b.toNat + c.toNat) * v₂
    have h1 := fenceVec_append_replicate_true s u₁ (X * u₂) b.toNat hs
    rw [show u₁ + polyQRight b.toNat * (X * u₂) = u₃ from by simp only [u₃]; ring,
      show (X : ℤ[X]) ^ b.toNat * (X * u₂) = X ^ (b.toNat + 1) * u₂ from
        by rw [pow_succ']; ring] at h1
    have h2 := fenceVec_append_replicate_false _ u₃ (X ^ (b.toNat + 1) * u₂) c.toNat h1
    have hu₄_eq : X * polyQRight c.toNat * u₃ + X ^ c.toNat * (X ^ (b.toNat + 1) * u₂) =
        X * u₄ := by
      simp only [u₄]
      calc X * polyQRight c.toNat * u₃ + X ^ c.toNat * (X ^ (b.toNat + 1) * u₂)
          = X * (polyQRight c.toNat * u₃) + (X ^ c.toNat * X ^ b.toNat * X) * u₂ := by
              rw [pow_succ]; ring
        _ = X * (polyQRight c.toNat * u₃ + X ^ (b.toNat + c.toNat) * u₂) := by
              rw [← pow_add, add_comm c.toNat b.toNat]; ring
    rw [hu₄_eq] at h2
    have ih := fenceVec_append_stepsPairs
      (s ++ List.replicate b.toNat true ++ List.replicate c.toNat false) u₄ v₄ u₃ v₃ h2
      rest hrest hrp
    simpa [stepsPairs, List.append_assoc, posCFSharpPairAux_cons_cons] using ih

private lemma posCFSharpPairAux_snd_indep :
    ∀ (rest : List ℤ) (u₂ u₂' v₂ u₁ u₁' v₁ : ℤ[X]),
      let q := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      let q' := posCFSharpPairAux u₂' v₂ u₁' v₁ rest
      q.2.1 = q'.2.1 ∧ q.2.2.2 = q'.2.2.2
  | [], _, _, _, _, _, _ => by simp [posCFSharpPairAux_nil]
  | [a], _, _, _, _, _, _ => by simp [posCFSharpPairAux_singleton]
  | _ :: _ :: rest, _, _, _, _, _, _ => by
    simp only [posCFSharpPairAux_cons_cons]
    exact posCFSharpPairAux_snd_indep rest _ _ _ _ _ _

private lemma posCFSharpPairAux_fst_eq_snd :
    ∀ (rest : List ℤ) (v₂ v₁ : ℤ[X]),
      let q := posCFSharpPairAux v₂ v₂ v₁ v₁ rest
      q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2
  | [], _, _ => by simp [posCFSharpPairAux_nil]
  | [a], _, _ => by simp [posCFSharpPairAux_singleton]
  | _ :: _ :: rest, _, _ => by
    simp only [posCFSharpPairAux_cons_cons]
    exact posCFSharpPairAux_fst_eq_snd rest _ _

/-- Generating function of lower ideals of `F(a)` equals `posCFNumFlat a` (BBL / Appendix A). -/
theorem lowerIdealGenFun_fenceF {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    lowerIdealGenFun (FenceVert (stepsF a) true) = posCFNumFlat a := by
  obtain ⟨l, c, hl_ev, rfl⟩ := list_odd_split hodd
  have hl_len : 2 ≤ l.length := by simp at hlen; omega
  rcases l with _ | ⟨a₁, _ | ⟨a₂, r⟩⟩
  · simp at hl_len
  · simp at hl_len
  · have ha₁ : 1 ≤ a₁ := hpos a₁ (by simp)
    have hc : 1 ≤ c := hpos c (by simp)
    have hr_ev : Even r.length := by
      rcases hl_ev with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hr_pos : ∀ x ∈ r, 1 ≤ x := fun x hx ↦ hpos x (by simp [hx])
    have hsteps : stepsF ((a₁ :: a₂ :: r) ++ [c]) =
        (([] ++ List.replicate (a₁.toNat - 1) true ++ List.replicate a₂.toNat false) ++
          stepsPairs r) ++ List.replicate (c.toNat - 1) true := by
      simp only [List.cons_append, List.nil_append, stepsF,
        stepsFTail_append_singleton r c hr_ev, List.append_assoc]
    have h0 := fenceVec_append_replicate_true [] 1 X (a₁.toNat - 1) fenceVec_nil
    have hq₁ : 1 + polyQRight (a₁.toNat - 1) * X = polyQRight a₁.toNat := by
      have h := polyQRight_succ' (a₁.toNat - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a₁.toNat)] at h
      linear_combination -h
    have hx₁ : (X : ℤ[X]) ^ (a₁.toNat - 1) * X = X ^ a₁.toNat := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a₁.toNat)]
    rw [hq₁, hx₁] at h0
    have h1 := fenceVec_append_replicate_false _ (polyQRight a₁.toNat) (X ^ a₁.toNat) a₂.toNat h0
    set p₁ := posCFSharpHead a₁
    have hp₁ : p₁ = (polyQRight a₁.toNat, 1) := posCFSharpHead_nonneg (by omega)
    set u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
    set v₂ := polyQRight a₂.toNat * p₁.2
    have hu₂_eq : X * polyQRight a₂.toNat * polyQRight a₁.toNat + X ^ a₂.toNat * X ^ a₁.toNat =
        X * u₂ := by
      have hpow : (X : ℤ[X]) ^ a₂.toNat * X ^ a₁.toNat =
          X * X ^ (a₁.toNat + a₂.toNat - 1) := by
        rw [← pow_add, add_comm a₂.toNat a₁.toNat, ← pow_succ',
          Nat.sub_add_cancel (by omega : 1 ≤ a₁.toNat + a₂.toNat)]
      rw [hpow]; dsimp only [u₂]; rw [hp₁]; ring
    rw [hu₂_eq] at h1
    have h2 := fenceVec_append_stepsPairs
      ([] ++ List.replicate (a₁.toNat - 1) true ++ List.replicate a₂.toNat false)
      u₂ v₂ p₁.1 p₁.2 (by simpa [hp₁] using h1) r hr_ev hr_pos
    set q := posCFSharpPairAux u₂ v₂ p₁.1 p₁.2 r
    have h3 := fenceVec_append_replicate_true _ q.2.2.1 (X * q.1) (c.toNat - 1) h2
    have hxc : (X : ℤ[X]) ^ (c.toNat - 1) * (X * q.1) = X ^ c.toNat * q.1 := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c.toNat)]
    rw [hxc] at h3
    rw [hsteps, lowerIdealGenFun_fenceVert_true, h3]
    have hprev := congrArg Prod.fst (posCFSharpPair_prev_eq_dropLast a₁ a₂ r)
    dsimp only [p₁, u₂, v₂, q] at hprev ⊢
    rw [posCF_odd_flat_num hl_ev hl_len c, posCFNumSharp_cons_cons, posCFNumSharp_def, ← hprev,
      polyQLeft_def]
    ring

/-- Generating function of lower ideals of `F'(a)` equals `posCFDenFlat a.dropLast`. -/
theorem lowerIdealGenFun_fenceFPrime {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    lowerIdealGenFun (FPrimeVert a) = posCFDenFlat a.dropLast := by
  obtain ⟨l, c, hl_ev, rfl⟩ := list_odd_split hodd
  have hl_len : 2 ≤ l.length := by simp at hlen; omega
  rw [dropLast_append_singleton_eq]
  rcases list_even_split hl_ev with rfl | ⟨p, d, e, hp_ev, rfl⟩
  · simp at hl_len
  · rcases p with _ | ⟨a₁, _ | ⟨a₂, r⟩⟩
    · have hd : 1 ≤ d := hpos d (by simp)
      have he : 1 ≤ e := hpos e (by simp)
      have hden : posCFDenFlat [d, e] = X * polyQRight e.toNat + (1 - X) := by
        rw [posCF_bbl_den (by simp) (by simp)]
        have hdrop : ([d, e] : List ℤ).dropLast = [d] := rfl
        rw [hdrop, posCFDenSharp_singleton_nonneg (by omega),
          posCFDenSharp_cons_cons, posCFSharpPairAux_nil,
          posCFSharpHead_nonneg (by omega)]
        simp
      have htail : ([d, e, c] : List ℤ).tail.dropLast = [e] := rfl
      simp only [List.nil_append, List.cons_append]
      by_cases he1 : e = 1
      · subst he1
        have hiso := fPrimeVertOrderIsoEmpty (by simp [fPrimeNonEmpty] :
          fPrimeNonEmpty [d, 1, c] = false)
        rw [lowerIdealGenFun_orderIso hiso, lowerIdealGenFun_empty, hden,
          show (1 : ℤ).toNat = 1 from rfl, polyQRight_one]
        ring
      · have hiso := fPrimeVertOrderIsoFence (by simp [fPrimeNonEmpty]; omega :
          fPrimeNonEmpty [d, e, c] = true)
        rw [lowerIdealGenFun_orderIso hiso, htail, lowerIdealGenFun_fenceVert_true]
        have h0 := fenceVec_append_replicate_false [] 1 X (e.toNat - 2) fenceVec_nil
        have hpoly : X * polyQRight (e.toNat - 2) * 1 + (X : ℤ[X]) ^ (e.toNat - 2) * X =
            X * polyQRight (e.toNat - 1) := by
          have hs := polyQRight_succ (e.toNat - 2)
          rw [show e.toNat - 2 + 1 = e.toNat - 1 by omega] at hs
          rw [hs]; ring
        rw [hpoly] at h0
        simp only [stepsFPrime, List.nil_append] at h0 ⊢
        rw [h0, hden]
        have hs := polyQRight_succ' (e.toNat - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ e.toNat)] at hs
        rw [hs]; ring
    · rcases hp_ev with ⟨k, hk⟩; simp at hk; omega
    · have hp_len : 2 ≤ (a₁ :: a₂ :: r).length := by simp
      rcases hp_ev with ⟨k, hk⟩
      have hr_ev : Even r.length := ⟨k - 1, by simp at hk ⊢; omega⟩
      have ha₁ : 1 ≤ a₁ := hpos a₁ (by simp)
      have ha₂ : 1 ≤ a₂ := hpos a₂ (by simp)
      have hd : 1 ≤ d := hpos d (by simp)
      have he : 1 ≤ e := hpos e (by simp)
      have hr_pos : ∀ x ∈ r, 1 ≤ x := fun x hx ↦ hpos x (by simp [hx])
      have htail_drop : ((a₁ :: a₂ :: r ++ [d, e]) ++ [c]).tail.dropLast =
          a₂ :: (r ++ [d, e]) :=
        tail_dropLast_cons_append a₁ a₂ (r ++ [d, e]) c
      have hiso := fPrimeVertOrderIsoFence (by simp [fPrimeNonEmpty] :
        fPrimeNonEmpty ((a₁ :: a₂ :: r ++ [d, e]) ++ [c]) = true)
      rw [lowerIdealGenFun_orderIso hiso, htail_drop, lowerIdealGenFun_fenceVert_true]
      have hsteps : stepsFPrime (a₂ :: (r ++ [d, e])) =
          (([] ++ List.replicate (a₂.toNat - 1) false) ++ stepsPairs r) ++
            List.replicate d.toNat true ++ List.replicate (e.toNat - 1) false := by
        rw [stepsFPrime_cons_ne_nil (by simp), stepsFPrimeTail_append_pair r d e hr_ev]
        simp [List.append_assoc]
      have h0 := fenceVec_append_replicate_false [] 1 X (a₂.toNat - 1) fenceVec_nil
      have hq₂ : X * polyQRight (a₂.toNat - 1) * 1 + (X : ℤ[X]) ^ (a₂.toNat - 1) * X =
          X * polyQRight a₂.toNat := by
        have ha₂1 : 1 ≤ a₂.toNat := by omega
        have hmul : (X : ℤ[X]) ^ (a₂.toNat - 1) * X = X * X ^ (a₂.toNat - 1) := by ring
        rw [mul_one, hmul, ← mul_add, ← polyQRight_succ, Nat.sub_add_cancel ha₂1]
      rw [hq₂] at h0
      set p₁ := posCFSharpHead a₁
      have hp₁ : p₁ = (polyQRight a₁.toNat, 1) := posCFSharpHead_nonneg (by omega)
      set u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
      set v₂ := polyQRight a₂.toNat * p₁.2
      have hv₂_eq : v₂ = polyQRight a₂.toNat := by simp [v₂, hp₁]
      have h1 := fenceVec_append_stepsPairs
        ([] ++ List.replicate (a₂.toNat - 1) false) v₂ v₂ p₁.2 p₁.2
        (by simpa [hp₁, hv₂_eq] using h0) r hr_ev hr_pos
      set q := posCFSharpPairAux u₂ v₂ p₁.1 p₁.2 r
      set qv := posCFSharpPairAux v₂ v₂ p₁.2 p₁.2 r
      have h1_ind := posCFSharpPairAux_snd_indep r v₂ u₂ v₂ p₁.2 p₁.1 p₁.2
      have h1_eq := posCFSharpPairAux_fst_eq_snd r v₂ p₁.2
      have h1' : fenceVec (([] ++ List.replicate (a₂.toNat - 1) false) ++ stepsPairs r) =
          (q.2.2.2, X * q.2.1) := by
        simpa [qv, h1_eq.1.trans h1_ind.1, h1_eq.2.trans h1_ind.2] using h1
      have h2 := fenceVec_append_replicate_true _ q.2.2.2 (X * q.2.1) d.toNat h1'
      have h2' : fenceVec ((([] ++ List.replicate (a₂.toNat - 1) false) ++ stepsPairs r) ++
          List.replicate d.toNat true) =
          (X * polyQRight d.toNat * q.2.1 + q.2.2.2, X ^ (d.toNat + 1) * q.2.1) := by
        rw [h2, pow_succ']; congr 1 <;> ring
      have h3 := fenceVec_append_replicate_false _
        (X * polyQRight d.toNat * q.2.1 + q.2.2.2) (X ^ (d.toNat + 1) * q.2.1) (e.toNat - 1) h2'
      have he1 : 1 ≤ e.toNat := by omega
      have hxe : (X : ℤ[X]) ^ (e.toNat - 1) * (X ^ (d.toNat + 1) * q.2.1) =
          X ^ (d.toNat + e.toNat) * q.2.1 := by
        rw [← mul_assoc, ← pow_add,
          show e.toNat - 1 + (d.toNat + 1) = d.toNat + e.toNat by omega]
      rw [hsteps, h3, hxe]
      have hprev := congrArg Prod.snd (posCFSharpPair_prev_eq_dropLast a₁ a₂ r)
      have hp_ev' : Even (a₁ :: a₂ :: r).length := ⟨k, by simp at hk ⊢; omega⟩
      have hden_bbl := posCF_bbl_den (l := (a₁ :: a₂ :: r) ++ [d, e])
        (by simpa [List.length_append] using hp_ev'.add (by decide : Even 2)) (by simp)
      have hdrop_de : (((a₁ :: a₂ :: r) ++ [d, e]) : List ℤ).dropLast = (a₁ :: a₂ :: r) ++ [d] := by
        rw [show (a₁ :: a₂ :: r) ++ [d, e] = ((a₁ :: a₂ :: r) ++ [d]) ++ [e] by simp,
          dropLast_append_singleton_eq]
      have heven_d := posCF_even_sharp_den hp_ev' hp_len d e
      have hodd_d := posCF_odd_sharp_den hp_ev' hp_len d
      have hqsub : polyQRight e.toNat = 1 + X * polyQRight (e.toNat - 1) := by
        have hs := polyQRight_succ' (e.toNat - 1)
        rwa [Nat.sub_add_cancel he1] at hs
      dsimp only [p₁, u₂, v₂, q] at hprev ⊢
      rw [hden_bbl, hdrop_de, heven_d, hodd_d, posCFDenSharp_cons_cons, posCFDenSharp_def,
        ← hprev, hqsub]
      ring

end Papers.arxiv_2503_02122
