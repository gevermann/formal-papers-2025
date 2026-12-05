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

public import Papers.arxiv_2510_20398.FourFermiSparse
public import Papers.arxiv_2510_20398.FourFermiWick

import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Soundness Bridge from `transPartitionFnRing` to `evalZPolyFast`

Connects the matrix-variable Pfaffian–Wick exponential differential representation on
`MvPolynomial (Fin 3 × Fin p × Fin p) R` (`FourFermiWick`) to the reduced-coordinate sparse
polynomial evaluator `evalZPolyFast` (`FourFermiSparse`), establishing exact agreement
`transPartitionFnRing p m c = evalIntPoly c (evalZPolyFast p m)` for all `p, m : ℕ` and
`c : R` over any commutative `ℚ`-algebra `R` (and over `ℝ`).

## Main declarations

* `Papers.arxiv_2510_20398.bridgeVar`, `Papers.arxiv_2510_20398.bridgeVar_def`.
* `Papers.arxiv_2510_20398.transPartitionFnRing_eq_evalZPolyFast`,
  `Papers.arxiv_2510_20398.transPartitionFn_eq_evalZPolyFast`.

## Source correspondence & errata

* `arXiv:2510.20398v1`, Section 5.4 (`main.tex:937-1006`).
* Errata: None in this module (see `FourFermiPolynomials.lean` for Erratum 2 at `main.tex:994`).
-/

public section

namespace Papers.arxiv_2510_20398

section SparseBridge

noncomputable section

private lemma idxOf_lt_of_mem {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {x : α}, x ∈ l → l.idxOf x < l.length
  | [], _, hx => by simp at hx
  | a :: l, x, hx => by
    by_cases h : a = x
    · subst h; simp
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      rw [List.idxOf_cons_ne _ h]; exact Nat.succ_lt_succ (idxOf_lt_of_mem hx')

private lemma getElem_idxOf_of_mem {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {x : α} (hx : x ∈ l), l[l.idxOf x]'(idxOf_lt_of_mem hx) = x
  | [], _, hx => by simp at hx
  | a :: l, x, hx => by
    by_cases h : a = x
    · subst h; simp
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      have hi : (a :: l).idxOf x = l.idxOf x + 1 := List.idxOf_cons_ne _ h
      simp only [hi, List.getElem_cons_succ]; exact getElem_idxOf_of_mem hx'

private lemma idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {k : ℕ} (hk : k < l.length), l.idxOf (l[k]'hk) = k
  | [], _, _, hk => by simp at hk
  | a :: l, hl, 0, _ => by simp
  | a :: l, hl, k + 1, hk => by
    obtain ⟨hna, hnl⟩ := List.nodup_cons.mp hl
    have hk' : k < l.length := by simp at hk; omega
    have hmem : l[k]'hk' ∈ l := List.getElem_mem hk'
    have hne : a ≠ l[k]'hk' := fun h ↦ hna (h ▸ hmem)
    simpa [List.getElem_cons_succ, List.idxOf_cons_ne _ hne] using
      idxOf_getElem_of_nodup hnl hk'

private lemma list_map_sum_eq_sum_fin {α M : Type*} [AddCommMonoid M] (f : α → M) :
    ∀ l : List α, (l.map f).sum = ∑ r : Fin l.length, f l[r.1]
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    congr 1; exact list_map_sum_eq_sum_fin f l

private lemma eq_zero_of_eq_neg_q {R A : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup A] [Module R A] {x : A} (h : x = -x) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  have h2' : algebraMap ℚ R 2 • x = 0 := by
    simpa [map_ofNat] using h2
  have hin : algebraMap ℚ R (2 : ℚ)⁻¹ • (algebraMap ℚ R 2 • x) = x := by
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_smul]
  rw [← hin, h2', smul_zero]

private lemma neg_smul_two_smul_eq {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (c : R) (x : A) : (-c) • (2 • x) = (-2 * c) • x := by
  rw [two_smul, smul_add, ← add_smul, show (-c) + (-c) = -2 * c by ring]

/-- Algebra-map variable assignment reducing `(kBar, k, kTilde) : Fin 3 × Fin p × Fin p` to
strictly upper-triangular, off-diagonal, and diagonal coordinates in `MvPolynomial ℕ R`. -/
def bridgeVar (p : ℕ) (R : Type*) [CommRing R] :
    Fin 3 × Fin p × Fin p → MvPolynomial ℕ R :=
  let pairs := pairsNat p
  let toffs := toffNat p
  let twoNp := 2 * pairs.length
  let offLim := twoNp + toffs.length
  fun ⟨k, i, j⟩ ↦
    if k = 0 then
      if j.1 < i.1 then MvPolynomial.X (2 * pairs.idxOf (j.1, i.1)) else 0
    else if k = 1 then
      if j.1 < i.1 then MvPolynomial.X (2 * pairs.idxOf (j.1, i.1) + 1) else 0
    else
      if i.1 = j.1 then MvPolynomial.X (offLim + i.1)
      else MvPolynomial.X (twoNp + toffs.idxOf (i.1, j.1))

/-- Definitional unfolding of `bridgeVar`. -/
theorem bridgeVar_def (p : ℕ) (R : Type*) [CommRing R] :
    bridgeVar p R =
      let pairs := pairsNat p
      let toffs := toffNat p
      let twoNp := 2 * pairs.length
      let offLim := twoNp + toffs.length
      fun ⟨k, i, j⟩ ↦
        if k = 0 then
          if j.1 < i.1 then MvPolynomial.X (2 * pairs.idxOf (j.1, i.1)) else 0
        else if k = 1 then
          if j.1 < i.1 then MvPolynomial.X (2 * pairs.idxOf (j.1, i.1) + 1) else 0
        else
          if i.1 = j.1 then MvPolynomial.X (offLim + i.1)
          else MvPolynomial.X (twoNp + toffs.idxOf (i.1, j.1)) := by rfl

private lemma bridgeVar_zero {p : ℕ} {R : Type*} [CommRing R] (i j : Fin p) :
    bridgeVar p R (0, i, j) =
      if j.1 < i.1 then MvPolynomial.X (2 * (pairsNat p).idxOf (j.1, i.1)) else 0 := rfl

private lemma bridgeVar_one {p : ℕ} {R : Type*} [CommRing R] (i j : Fin p) :
    bridgeVar p R (1, i, j) =
      if j.1 < i.1 then MvPolynomial.X (2 * (pairsNat p).idxOf (j.1, i.1) + 1) else 0 := by
  rw [bridgeVar_def]; simp

private lemma bridgeVar_two {p : ℕ} {R : Type*} [CommRing R] (i j : Fin p) :
    bridgeVar p R (2, i, j) =
      if i.1 = j.1 then
        MvPolynomial.X (2 * (pairsNat p).length + (toffNat p).length + i.1)
      else MvPolynomial.X (2 * (pairsNat p).length + (toffNat p).idxOf (i.1, j.1)) := by
  rw [bridgeVar_def]; simp

private lemma eval_reducedEvalFree_bridgeVar {p : ℕ} {R : Type*} [CommRing R]
    (x : Fin 3 × Fin p × Fin p) :
    (bridgeVar p R x).eval (reducedEvalFree p) = evalAtFree p x := by
  rcases x with ⟨k, i, j⟩
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [bridgeVar_zero, evalAtFree_def]
    dsimp only
    rw [show (if (0 : Fin 3) = 2 ∧ i = j then (1 : R) else 0) = 0 from
      ite_eq_right fun h ↦ absurd h.1 (by decide)]
    split_ifs with hij
    · have hmem : (j.1, i.1) ∈ pairsNat p := mem_pairsNat.mpr ⟨j.2, i.2, hij⟩
      have hidx := idxOf_lt_of_mem hmem
      simp only [MvPolynomial.eval_X, reducedEvalFree_def]
      rw [ite_eq_left (by omega)]
    · simp
  · rw [bridgeVar_one, evalAtFree_def]
    dsimp only
    rw [show (if (1 : Fin 3) = 2 ∧ i = j then (1 : R) else 0) = 0 from
      ite_eq_right fun h ↦ absurd h.1 (by decide)]
    split_ifs with hij
    · have hmem : (j.1, i.1) ∈ pairsNat p := mem_pairsNat.mpr ⟨j.2, i.2, hij⟩
      have hidx := idxOf_lt_of_mem hmem
      simp only [MvPolynomial.eval_X, reducedEvalFree_def]
      rw [ite_eq_left (by omega)]
    · simp
  · rw [bridgeVar_two, evalAtFree_def]
    by_cases hij : i = j
    · subst hij
      simp only [Fin.isValue, ↓reduceIte, MvPolynomial.eval_X, reducedEvalFree_def, and_self]
      rw [ite_eq_right (by omega)]
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have hmem : (i.1, j.1) ∈ toffNat p := mem_toffNat.mpr ⟨i.2, j.2, hne⟩
      have hidx := idxOf_lt_of_mem hmem
      simp only [Fin.isValue, hne, hij, and_false, ↓reduceIte, MvPolynomial.eval_X,
        reducedEvalFree_def]
      rw [ite_eq_left (by omega)]

private lemma eval_reducedEvalFree_aeval_bridgeVar {p : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3 × Fin p × Fin p) R) :
    (MvPolynomial.aeval (bridgeVar p R) P).eval (reducedEvalFree p) =
      P.eval (evalAtFree p) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P x hP =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      hP, eval_reducedEvalFree_bridgeVar]

private lemma aeval_bridgeVar_pfaffianSourceMat {p : ℕ} {R : Type*} [CommRing R] :
    (MvPolynomial.aeval (bridgeVar p R)).toRingHom.mapMatrix
        (pfaffianSourceMat p
          (Matrix.of fun i j ↦ (MvPolynomial.X (0, i, j) :
            MvPolynomial (Fin 3 × Fin p × Fin p) R))
          (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
          (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))) =
      reducedSkewMat p R := by
  refine Matrix.ext fun r c ↦ ?_
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (by omega))
  have hr := r.isLt; have hc := c.isLt
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    pfaffianSourceMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, reducedSkewMat_apply]
  have he_inv_left {a : Fin (2 * p)} (ha : a.1 < p) :
      e.symm a = Sum.inl ⟨a.1, ha⟩ := e.symm_apply_eq.mpr (Fin.ext (by simp [e]))
  have he_inv_right {a : Fin (2 * p)} (ha : ¬ a.1 < p) :
      e.symm a = Sum.inr ⟨a.1 - p, by omega⟩ :=
    e.symm_apply_eq.mpr (Fin.ext (by simp [e]; omega))
  by_cases hrp : r.1 < p <;> by_cases hcp : c.1 < p
  · rw [he_inv_left hrp, he_inv_left hcp]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.of_apply, map_sub, MvPolynomial.aeval_X, bridgeVar_zero, hrp, hcp, ↓reduceIte]
    rcases lt_trichotomy r.1 c.1 with h1 | h1 | h1
    · simp [h1, not_lt_of_gt h1]
    · simp [h1]
    · simp [h1, not_lt_of_gt h1]
  · rw [he_inv_left hrp, he_inv_right hcp]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.of_apply, map_neg,
      MvPolynomial.aeval_X, bridgeVar_two, hrp, hcp, ↓reduceIte]
    split_ifs <;> rfl
  · rw [he_inv_right hrp, he_inv_left hcp]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply,
      MvPolynomial.aeval_X, bridgeVar_two, hrp, hcp, ↓reduceIte]
  · rw [he_inv_right hrp, he_inv_right hcp]
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.of_apply, map_sub, MvPolynomial.aeval_X, bridgeVar_one, hrp, hcp, ↓reduceIte]
    rcases lt_trichotomy (r.1 - p) (c.1 - p) with h1 | h1 | h1
    · simp [h1, not_lt_of_gt h1]
    · simp [h1]
    · simp [h1, not_lt_of_gt h1]

private lemma aeval_bridgeVar_pfaffian {p : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial.aeval (bridgeVar p R)
        (isAlternating_pfaffianSourceMat p
          (Matrix.of fun i j ↦ (MvPolynomial.X (0, i, j) :
            MvPolynomial (Fin 3 × Fin p × Fin p) R))
          (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
          (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))).pfaffian =
      (isAlternating_reducedSkewMat p R).pfaffian := by
  let φ : MvPolynomial (Fin 3 × Fin p × Fin p) R →+* MvPolynomial ℕ R :=
    (MvPolynomial.aeval (bridgeVar p R)).toRingHom
  let hK := isAlternating_pfaffianSourceMat p
    (Matrix.of fun i j : Fin p ↦ (MvPolynomial.X (0, i, j) :
      MvPolynomial (Fin 3 × Fin p × Fin p) R))
    (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
    (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))
  change φ hK.pfaffian = _
  rw [← hK.pfaffian_ringHom_mapMatrix φ]
  exact Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦
    congrFun (congrFun aeval_bridgeVar_pfaffianSourceMat i) j

private lemma pderiv_aeval_chain {σ R : Type*} [CommRing R] [Fintype σ]
    (φ : σ → MvPolynomial ℕ R) (k : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv k (MvPolynomial.aeval φ P) =
      ∑ x : σ, MvPolynomial.aeval φ (MvPolynomial.pderiv x P) * MvPolynomial.pderiv k (φ x) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P y hP =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hP, Finset.sum_mul]
    simp_rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib]
    have hfirst : (∑ x : σ, MvPolynomial.aeval φ P *
          MvPolynomial.aeval φ (if y = x then (1 : MvPolynomial σ R) else 0) *
          MvPolynomial.pderiv k (φ x)) =
        MvPolynomial.aeval φ P * MvPolynomial.pderiv k (φ y) := by
      rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [hxy.symm]) (by simp)]
      simp
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma pderiv_bridgeVar_pair0 {p : ℕ} {R : Type*} [CommRing R]
    {r : ℕ} (hr : r < (pairsNat p).length)
    (P : MvPolynomial (Fin 3 × Fin p × Fin p) R) :
    let ab := (pairsNat p)[r]
    have hab := mem_pairsNat.mp (List.getElem_mem hr)
    MvPolynomial.pderiv (2 * r) (MvPolynomial.aeval (bridgeVar p R) P) =
      MvPolynomial.aeval (bridgeVar p R)
        (MvPolynomial.pderiv (0, ⟨ab.2, hab.2.1⟩, ⟨ab.1, hab.1⟩) P) := by
  intro ab hab
  rw [pderiv_aeval_chain]
  let tgt : Fin 3 × Fin p × Fin p := (0, ⟨ab.2, hab.2.1⟩, ⟨ab.1, hab.1⟩)
  rw [Finset.sum_eq_single tgt]
  · have hidx : (pairsNat p).idxOf (ab.1, ab.2) = r :=
      idxOf_getElem_of_nodup (pairsNat_nodup p) hr
    have hlt : (⟨ab.1, hab.1⟩ : Fin p).1 < (⟨ab.2, hab.2.1⟩ : Fin p).1 := hab.2.2
    dsimp only [tgt]
    rw [bridgeVar_zero, ite_eq_left hlt, hidx, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
  · intro ⟨k, i, j⟩ _ hne
    have hz : MvPolynomial.pderiv (2 * r) (bridgeVar p R (k, i, j)) = 0 := by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [bridgeVar_zero]; split_ifs with hji
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
          intro heq
          have heq' : (pairsNat p).idxOf (j.1, i.1) = r := by omega
          have hmem : (j.1, i.1) ∈ pairsNat p := mem_pairsNat.mpr ⟨j.2, i.2, hji⟩
          have hget : (pairsNat p)[r]'hr = (j.1, i.1) := by
            have hc := congrArg (fun k : Fin (pairsNat p).length ↦ (pairsNat p)[k.1]'k.2)
              (Fin.ext heq' : (⟨(pairsNat p).idxOf (j.1, i.1), idxOf_lt_of_mem hmem⟩ :
                Fin (pairsNat p).length) = ⟨r, hr⟩)
            exact hc.symm.trans (getElem_idxOf_of_mem hmem)
          exact hne (Prod.ext rfl (Prod.ext (Fin.ext (congrArg Prod.snd hget).symm)
            (Fin.ext (congrArg Prod.fst hget).symm)))
        · simp
      · rw [bridgeVar_one]; split_ifs with hji
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · simp
      · rw [bridgeVar_two]; split_ifs with hij
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
    rw [hz, mul_zero]
  · intro htgt; exact absurd (Finset.mem_univ tgt) htgt

private lemma pderiv_bridgeVar_pair1 {p : ℕ} {R : Type*} [CommRing R]
    {r : ℕ} (hr : r < (pairsNat p).length)
    (P : MvPolynomial (Fin 3 × Fin p × Fin p) R) :
    let ab := (pairsNat p)[r]
    have hab := mem_pairsNat.mp (List.getElem_mem hr)
    MvPolynomial.pderiv (2 * r + 1) (MvPolynomial.aeval (bridgeVar p R) P) =
      MvPolynomial.aeval (bridgeVar p R)
        (MvPolynomial.pderiv (1, ⟨ab.2, hab.2.1⟩, ⟨ab.1, hab.1⟩) P) := by
  intro ab hab
  rw [pderiv_aeval_chain]
  let tgt : Fin 3 × Fin p × Fin p := (1, ⟨ab.2, hab.2.1⟩, ⟨ab.1, hab.1⟩)
  rw [Finset.sum_eq_single tgt]
  · have hidx : (pairsNat p).idxOf (ab.1, ab.2) = r :=
      idxOf_getElem_of_nodup (pairsNat_nodup p) hr
    have hlt : (⟨ab.1, hab.1⟩ : Fin p).1 < (⟨ab.2, hab.2.1⟩ : Fin p).1 := hab.2.2
    dsimp only [tgt]
    rw [bridgeVar_one, ite_eq_left hlt, hidx, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
  · intro ⟨k, i, j⟩ _ hne
    have hz : MvPolynomial.pderiv (2 * r + 1) (bridgeVar p R (k, i, j)) = 0 := by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [bridgeVar_zero]; split_ifs with hji
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · simp
      · rw [bridgeVar_one]; split_ifs with hji
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
          intro heq
          have heq' : (pairsNat p).idxOf (j.1, i.1) = r := by omega
          have hmem : (j.1, i.1) ∈ pairsNat p := mem_pairsNat.mpr ⟨j.2, i.2, hji⟩
          have hget : (pairsNat p)[r]'hr = (j.1, i.1) := by
            have hc := congrArg (fun k : Fin (pairsNat p).length ↦ (pairsNat p)[k.1]'k.2)
              (Fin.ext heq' : (⟨(pairsNat p).idxOf (j.1, i.1), idxOf_lt_of_mem hmem⟩ :
                Fin (pairsNat p).length) = ⟨r, hr⟩)
            exact hc.symm.trans (getElem_idxOf_of_mem hmem)
          exact hne (Prod.ext rfl (Prod.ext (Fin.ext (congrArg Prod.snd hget).symm)
            (Fin.ext (congrArg Prod.fst hget).symm)))
        · simp
      · rw [bridgeVar_two]; split_ifs with hij
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
    rw [hz, mul_zero]
  · intro htgt; exact absurd (Finset.mem_univ tgt) htgt

private lemma pderiv_bridgeVar_toff {p : ℕ} {R : Type*} [CommRing R]
    {l : ℕ} (hl : l < (toffNat p).length)
    (P : MvPolynomial (Fin 3 × Fin p × Fin p) R) :
    let ab := (toffNat p)[l]
    have hab := mem_toffNat.mp (List.getElem_mem hl)
    MvPolynomial.pderiv (2 * (pairsNat p).length + l)
        (MvPolynomial.aeval (bridgeVar p R) P) =
      MvPolynomial.aeval (bridgeVar p R)
        (MvPolynomial.pderiv (2, ⟨ab.1, hab.1⟩, ⟨ab.2, hab.2.1⟩) P) := by
  intro ab hab
  rw [pderiv_aeval_chain]
  let tgt : Fin 3 × Fin p × Fin p := (2, ⟨ab.1, hab.1⟩, ⟨ab.2, hab.2.1⟩)
  rw [Finset.sum_eq_single tgt]
  · have hidx : (toffNat p).idxOf (ab.1, ab.2) = l :=
      idxOf_getElem_of_nodup (toffNat_nodup p) hl
    have hne : (⟨ab.1, hab.1⟩ : Fin p).1 ≠ (⟨ab.2, hab.2.1⟩ : Fin p).1 := hab.2.2
    dsimp only [tgt]
    rw [bridgeVar_two, ite_eq_right hne, hidx, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
  · intro ⟨k, i, j⟩ _ hne
    have hz : MvPolynomial.pderiv (2 * (pairsNat p).length + l)
        (bridgeVar p R (k, i, j)) = 0 := by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [bridgeVar_zero]; split_ifs with hji
        · have hidx := idxOf_lt_of_mem (mem_pairsNat.mpr ⟨j.2, i.2, hji⟩)
          rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · simp
      · rw [bridgeVar_one]; split_ifs with hji
        · have hidx := idxOf_lt_of_mem (mem_pairsNat.mpr ⟨j.2, i.2, hji⟩)
          rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · simp
      · rw [bridgeVar_two]; split_ifs with hij
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
          intro heq
          have heq' : (toffNat p).idxOf (i.1, j.1) = l := by omega
          have hmem : (i.1, j.1) ∈ toffNat p := mem_toffNat.mpr ⟨i.2, j.2, hij⟩
          have hget : (toffNat p)[l]'hl = (i.1, j.1) := by
            have hc := congrArg (fun k : Fin (toffNat p).length ↦ (toffNat p)[k.1]'k.2)
              (Fin.ext heq' : (⟨(toffNat p).idxOf (i.1, j.1), idxOf_lt_of_mem hmem⟩ :
                Fin (toffNat p).length) = ⟨l, hl⟩)
            exact hc.symm.trans (getElem_idxOf_of_mem hmem)
          exact hne (Prod.ext rfl (Prod.ext (Fin.ext (congrArg Prod.fst hget).symm)
            (Fin.ext (congrArg Prod.snd hget).symm)))
    rw [hz, mul_zero]
  · intro htgt; exact absurd (Finset.mem_univ tgt) htgt

private lemma pderiv_bridgeVar_diag {p : ℕ} {R : Type*} [CommRing R] (u : Fin p)
    (P : MvPolynomial (Fin 3 × Fin p × Fin p) R) :
    MvPolynomial.pderiv (2 * (pairsNat p).length + (toffNat p).length + u.1)
        (MvPolynomial.aeval (bridgeVar p R) P) =
      MvPolynomial.aeval (bridgeVar p R) (MvPolynomial.pderiv (2, u, u) P) := by
  rw [pderiv_aeval_chain]
  let tgt : Fin 3 × Fin p × Fin p := (2, u, u)
  rw [Finset.sum_eq_single tgt]
  · simp [tgt, bridgeVar_two]
  · intro ⟨k, i, j⟩ _ hne
    have hz : MvPolynomial.pderiv (2 * (pairsNat p).length + (toffNat p).length + u.1)
        (bridgeVar p R (k, i, j)) = 0 := by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [bridgeVar_zero]; split_ifs with hji
        · have hidx := idxOf_lt_of_mem (mem_pairsNat.mpr ⟨j.2, i.2, hji⟩)
          rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · simp
      · rw [bridgeVar_one]; split_ifs with hji
        · have hidx := idxOf_lt_of_mem (mem_pairsNat.mpr ⟨j.2, i.2, hji⟩)
          rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
        · simp
      · rw [bridgeVar_two]; split_ifs with hij
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne]
          intro heq
          have hui : i = u := Fin.ext (by omega)
          have huj : j = u := Fin.ext (by omega)
          exact hne (Prod.ext rfl (Prod.ext hui huj))
        · have hidx := idxOf_lt_of_mem (mem_toffNat.mpr ⟨i.2, j.2, hij⟩)
          rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by omega)]
    rw [hz, mul_zero]
  · intro htgt; exact absurd (Finset.mem_univ tgt) htgt

private def AntisymPoly (p : ℕ) {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3 × Fin p × Fin p) R) : Prop :=
  (∀ i j : Fin p, MvPolynomial.pderiv (0, j, i) P = -MvPolynomial.pderiv (0, i, j) P) ∧
    (∀ i j : Fin p, MvPolynomial.pderiv (1, j, i) P = -MvPolynomial.pderiv (1, i, j) P)

private lemma antisymPoly_C {p : ℕ} {R : Type*} [CommRing R] (r : R) :
    AntisymPoly p (MvPolynomial.C r) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma antisymPoly_neg {p : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3 × Fin p × Fin p) R} (hP : AntisymPoly p P) :
    AntisymPoly p (-P) :=
  ⟨fun i j ↦ by simp [hP.1 i j], fun i j ↦ by simp [hP.2 i j]⟩

private lemma antisymPoly_add {p : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin 3 × Fin p × Fin p) R}
    (hP : AntisymPoly p P) (hQ : AntisymPoly p Q) : AntisymPoly p (P + Q) :=
  ⟨fun i j ↦ by simp [map_add, hP.1 i j, hQ.1 i j]; ring,
   fun i j ↦ by simp [map_add, hP.2 i j, hQ.2 i j]; ring⟩

private lemma antisymPoly_sub {p : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin 3 × Fin p × Fin p) R}
    (hP : AntisymPoly p P) (hQ : AntisymPoly p Q) : AntisymPoly p (P - Q) := by
  rw [sub_eq_add_neg]; exact antisymPoly_add hP (antisymPoly_neg hQ)

private lemma antisymPoly_sum {p : ℕ} {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3 × Fin p × Fin p) R)
    (hf : ∀ x ∈ s, AntisymPoly p (f x)) : AntisymPoly p (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using antisymPoly_C (R := R) 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact antisymPoly_add (hf a (Finset.mem_insert_self _ _))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma antisymPoly_smul {p : ℕ} {R : Type*} [CommRing R] (c : R)
    {P : MvPolynomial (Fin 3 × Fin p × Fin p) R} (hP : AntisymPoly p P) :
    AntisymPoly p (c • P) := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact ⟨fun i j ↦ by simp [hP.1 i j], fun i j ↦ by simp [hP.2 i j]⟩

private lemma antisymPoly_mul {p : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin 3 × Fin p × Fin p) R}
    (hP : AntisymPoly p P) (hQ : AntisymPoly p Q) : AntisymPoly p (P * Q) :=
  ⟨fun i j ↦ by simp [hP.1 i j, hQ.1 i j]; ring,
   fun i j ↦ by simp [hP.2 i j, hQ.2 i j]; ring⟩

private lemma antisymPoly_pow {p : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3 × Fin p × Fin p) R} (hP : AntisymPoly p P) :
    ∀ m : ℕ, AntisymPoly p (P ^ m)
  | 0 => by
    rw [pow_zero, ← (MvPolynomial.C : R →+* MvPolynomial (Fin 3 × Fin p × Fin p) R).map_one]
    exact antisymPoly_C 1
  | m + 1 => by rw [pow_succ]; exact antisymPoly_mul (antisymPoly_pow hP m) hP

private lemma antisymPoly_pderiv {p : ℕ} {R : Type*} [CommRing R]
    (x : Fin 3 × Fin p × Fin p)
    {P : MvPolynomial (Fin 3 × Fin p × Fin p) R} (hP : AntisymPoly p P) :
    AntisymPoly p (MvPolynomial.pderiv x P) :=
  ⟨fun i j ↦ by rw [MvPolynomial.pderiv_comm, hP.1 i j, map_neg, MvPolynomial.pderiv_comm],
   fun i j ↦ by rw [MvPolynomial.pderiv_comm, hP.2 i j, map_neg, MvPolynomial.pderiv_comm]⟩

private lemma antisymPoly_pfaffian_submatrix {p : ℕ} {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin 3 × Fin p × Fin p) R))
      (hM : M.IsAlternating), (∀ r c, AntisymPoly p (M r c)) →
      AntisymPoly p hM.pfaffian
  | 0, M, hM, _ => by rw [hM.pfaffian_zero]; exact antisymPoly_C 1
  | n + 1, M, hM, hE => by
    rw [hM.pfaffian_succ]
    refine antisymPoly_sum Finset.univ _ fun k _ ↦ ?_
    refine antisymPoly_mul (antisymPoly_mul ?_ (hE _ _)) ?_
    · rw [show (-1 : MvPolynomial (Fin 3 × Fin p × Fin p) R) ^ (k : ℕ) =
          MvPolynomial.C ((-1 : R) ^ (k : ℕ)) by simp]
      exact antisymPoly_C _
    · exact antisymPoly_pfaffian_submatrix n _ (hM.submatrix _) fun r c ↦ hE _ _

private lemma antisymPoly_pfaffianSourceMat {p : ℕ} {R : Type*} [CommRing R] :
    AntisymPoly p
      (isAlternating_pfaffianSourceMat p
        (Matrix.of fun i j ↦ (MvPolynomial.X (0, i, j) :
          MvPolynomial (Fin 3 × Fin p × Fin p) R))
        (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
        (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))).pfaffian := by
  refine antisymPoly_pfaffian_submatrix p _ _ fun r c ↦ ?_
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (by omega))
  simp only [pfaffianSourceMat_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases e.symm r with a | a <;> rcases e.symm c with b | b
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [map_sub, MvPolynomial.pderiv_X, Pi.single_apply, Prod.ext_iff, Fin.isValue,
        true_and]
      rcases eq_or_ne i j with rfl | hij
      · by_cases hai : a = i <;> by_cases hbi : b = i <;> simp [hai, hbi]
      · by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
          by_cases hbj : b = j <;> simp [hij, hij.symm, hai, haj, hbi, hbj]
    · simp [map_sub, MvPolynomial.pderiv_X]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.of_apply]
    refine antisymPoly_neg ⟨fun i j ↦ by simp, fun i j ↦ by simp⟩
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]
    exact ⟨fun i j ↦ by simp, fun i j ↦ by simp⟩
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp [map_sub, MvPolynomial.pderiv_X]
    · simp only [map_sub, MvPolynomial.pderiv_X, Pi.single_apply, Prod.ext_iff, Fin.isValue,
        true_and]
      rcases eq_or_ne i j with rfl | hij
      · by_cases hai : a = i <;> by_cases hbi : b = i <;> simp [hai, hbi]
      · by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
          by_cases hbj : b = j <;> simp [hij, hij.symm, hai, haj, hbi, hbj]

private lemma antisymPoly_fourFermiDiffOp {p : ℕ} {R : Type*} [CommRing R] (c : R)
    {P : MvPolynomial (Fin 3 × Fin p × Fin p) R} (hP : AntisymPoly p P) :
    AntisymPoly p (fourFermiDiffOp p c P) := by
  rw [fourFermiDiffOp_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  refine antisymPoly_smul (-c) (antisymPoly_sum Finset.univ _ fun i _ ↦
    antisymPoly_sum Finset.univ _ fun j _ ↦ ?_)
  exact antisymPoly_sub
    (antisymPoly_add
      (antisymPoly_pderiv _ (antisymPoly_pderiv _ hP))
      (antisymPoly_pderiv _ (antisymPoly_pderiv _ hP)))
    (antisymPoly_pderiv _ (antisymPoly_pderiv _ hP))

private lemma aeval_bridgeVar_fourFermiDiffOp {p : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : R) {P : MvPolynomial (Fin 3 × Fin p × Fin p) R} (hP : AntisymPoly p P) :
    MvPolynomial.aeval (bridgeVar p R) (fourFermiDiffOp p c P) =
      reducedDiffOp p c (MvPolynomial.aeval (bridgeVar p R) P) := by
  let pairs := pairsNat p
  let toffs := toffNat p
  let twoNp := 2 * pairs.length
  let offLim := twoNp + toffs.length
  have hp_lm₁ (u : Fin 3 × Fin p × Fin p) (Q : MvPolynomial (Fin 3 × Fin p × Fin p) R) :
      (MvPolynomial.pderiv u).toLinearMap Q = MvPolynomial.pderiv u Q := rfl
  rw [fourFermiDiffOp_def, reducedDiffOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.sub_apply]
  simp_rw [hp_lm₁, show ∀ (k : ℕ) (Q : MvPolynomial ℕ R),
    (MvPolynomial.pderiv k).toLinearMap Q = MvPolynomial.pderiv k Q from fun _ _ ↦ rfl]
  simp_rw [map_smul, map_sum, map_sub, map_add]
  have hp1 : (-c) • ∑ i : Fin p, ∑ j : Fin p, MvPolynomial.aeval (bridgeVar p R)
        (MvPolynomial.pderiv (0, i, j) (MvPolynomial.pderiv (1, i, j) P)) =
      (-2 * c) • ∑ r ∈ Finset.range pairs.length,
        MvPolynomial.pderiv (2 * r)
          (MvPolynomial.pderiv (2 * r + 1) (MvPolynomial.aeval (bridgeVar p R) P)) := by
    let g (i j : Fin p) : MvPolynomial ℕ R := MvPolynomial.aeval (bridgeVar p R)
      (MvPolynomial.pderiv (0, i, j) (MvPolynomial.pderiv (1, i, j) P))
    have hdiag (i : Fin p) : g i i = 0 := by
      dsimp only [g]
      have h0 : MvPolynomial.pderiv (0, i, i) (MvPolynomial.pderiv (1, i, i) P) = 0 :=
        eq_zero_of_eq_neg_q (R := R) ((antisymPoly_pderiv (1, i, i) hP).1 i i)
      rw [h0, map_zero]
    have hsym (i j : Fin p) : g i j = g j i := by
      dsimp only [g]
      rw [hP.2 j i, map_neg, (antisymPoly_pderiv (1, j, i) hP).1 j i, neg_neg]
    have hsplit : (∑ i : Fin p, ∑ j : Fin p, g i j) =
        2 • ∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), g x.1 x.2 := by
      rw [← Fintype.sum_prod_type (f := fun x : Fin p × Fin p ↦ g x.1 x.2)]
      have htri : (∑ x : Fin p × Fin p, g x.1 x.2) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), g x.1 x.2) +
            (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 < x.2), g x.1 x.2) := by
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p × Fin p))
          (fun x ↦ x.2 < x.1) (fun x ↦ g x.1 x.2)).symm
        rw [hpart]; congr 1
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun x : Fin p × Fin p ↦ ¬ x.2 < x.1)) (fun x ↦ x.1 < x.2)]
        have hnil : (∑ x ∈ (Finset.univ.filter (fun x : Fin p × Fin p ↦ ¬ x.2 < x.1)).filter
            (fun x ↦ ¬ x.1 < x.2), g x.1 x.2) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp only [Finset.mem_filter, not_lt] at hx
            have heq : x.1 = x.2 := le_antisymm hx.1.2 hx.2
            rw [heq, hdiag]
        rw [hnil, add_zero, Finset.filter_filter]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt.mpr h.le, h⟩⟩
      have hswap : (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 < x.2), g x.1 x.2) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), g x.1 x.2 := by
        refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
          (fun x _ y _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun x hx ↦ ⟨(x.2, x.1), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx, rfl⟩)
          fun x _ ↦ hsym x.1 x.2
      rw [htri, hswap, two_smul]
    have hbij : (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), g x.1 x.2) =
        ∑ r ∈ Finset.range pairs.length,
          MvPolynomial.pderiv (2 * r)
            (MvPolynomial.pderiv (2 * r + 1) (MvPolynomial.aeval (bridgeVar p R) P)) := by
      symm
      refine Finset.sum_bij
        (fun r hr ↦ let hr' : r < pairs.length := Finset.mem_range.mp hr
          let ab := pairs[r]'hr'
          have hab := mem_pairsNat.mp (List.getElem_mem hr')
          (⟨ab.2, hab.2.1⟩, ⟨ab.1, hab.1⟩))
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (mem_pairsNat.mp (List.getElem_mem (Finset.mem_range.mp hr))).2.2)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by
          have h1 : r₁ < pairs.length := Finset.mem_range.mp hr₁
          have h2 : r₂ < pairs.length := Finset.mem_range.mp hr₂
          have hfst : pairs[r₁].1 = pairs[r₂].1 := congrArg Fin.val (congrArg Prod.snd heq)
          have hsnd : pairs[r₁].2 = pairs[r₂].2 := congrArg Fin.val (congrArg Prod.fst heq)
          have hp_eq : pairs[r₁] = pairs[r₂] := Prod.ext hfst hsnd
          have hidx := congrArg pairs.idxOf hp_eq
          rwa [idxOf_getElem_of_nodup (pairsNat_nodup p) h1,
            idxOf_getElem_of_nodup (pairsNat_nodup p) h2] at hidx)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          have hmem : (j.1, i.1) ∈ pairs := mem_pairsNat.mpr ⟨j.2, i.2, hij⟩
          refine ⟨pairs.idxOf (j.1, i.1), Finset.mem_range.mpr (idxOf_lt_of_mem hmem), ?_⟩
          have hget := getElem_idxOf_of_mem hmem
          exact Prod.ext (Fin.ext (congrArg Prod.snd hget)) (Fin.ext (congrArg Prod.fst hget)))
        fun r hr ↦ by
          have hr' : r < pairs.length := Finset.mem_range.mp hr
          rw [pderiv_bridgeVar_pair1 hr', pderiv_bridgeVar_pair0 hr']
    change (-c) • ∑ i : Fin p, ∑ j : Fin p, g i j = _
    rw [hsplit, hbij, neg_smul_two_smul_eq]
  have hp23 : (-c) • (∑ i : Fin p, ∑ j : Fin p, MvPolynomial.aeval (bridgeVar p R)
          (MvPolynomial.pderiv (2, i, i) (MvPolynomial.pderiv (2, j, j) P)) -
        ∑ i : Fin p, ∑ j : Fin p, MvPolynomial.aeval (bridgeVar p R)
          (MvPolynomial.pderiv (2, i, j) (MvPolynomial.pderiv (2, i, j) P))) =
      c • ∑ l ∈ Finset.range toffs.length,
          MvPolynomial.pderiv (twoNp + l)
            (MvPolynomial.pderiv (twoNp + l) (MvPolynomial.aeval (bridgeVar p R) P)) +
        (-2 * c) • (pairs.map fun ij ↦
          (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum
          (MvPolynomial.aeval (bridgeVar p R) P) := by
    let fDiag (i j : Fin p) : MvPolynomial ℕ R :=
      MvPolynomial.aeval (bridgeVar p R)
        (MvPolynomial.pderiv (2, i, i) (MvPolynomial.pderiv (2, j, j) P))
    let fOff (i j : Fin p) : MvPolynomial ℕ R :=
      MvPolynomial.aeval (bridgeVar p R)
        (MvPolynomial.pderiv (2, i, j) (MvPolynomial.pderiv (2, i, j) P))
    have hdiag_cancel : (∑ i : Fin p, ∑ j : Fin p, fDiag i j) -
          (∑ i : Fin p, ∑ j : Fin p, fOff i j) =
        (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, fDiag i j) -
          (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, fOff i j) := by
      have h1 : ∀ i : Fin p, ∑ j : Fin p, (fDiag i j - fOff i j) =
          ∑ j ∈ Finset.univ.erase i, (fDiag i j - fOff i j) := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp [fDiag, fOff]
      simp_rw [← Finset.sum_sub_distrib, h1]
    have hdiag_sym (i j : Fin p) : fDiag i j = fDiag j i := by
      dsimp only [fDiag]; rw [MvPolynomial.pderiv_comm]
    have hdiag_pair : (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, fDiag i j) =
        2 • ∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 < x.2), fDiag x.1 x.2 := by
      have hsplit1 : (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, fDiag i j) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 ≠ x.2), fDiag x.1 x.2 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (∑ j : Fin p, if i ≠ j then fDiag i j else 0) =
            ∑ j ∈ Finset.univ.erase i, fDiag i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ite_eq_right (not_not.mpr rfl), zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_erase.mp hj).1.symm
        exact hi.symm
      have htri : (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 ≠ x.2), fDiag x.1 x.2) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 < x.2), fDiag x.1 x.2) +
            (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), fDiag x.1 x.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 ≠ x.2)) (fun x ↦ x.1 < x.2)]
        congr 1
        · refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter,
            Finset.mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩)
            (fun _ _ ↦ rfl)
        · refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter,
            Finset.mem_univ, true_and]; exact ⟨fun h ↦ (lt_or_gt_of_ne h.1).resolve_left h.2,
            fun h ↦ ⟨ne_of_gt h, not_lt_of_gt h⟩⟩) (fun _ _ ↦ rfl)
      have hswap : (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), fDiag x.1 x.2) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 < x.2), fDiag x.1 x.2 := by
        refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
          (fun x _ y _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun x hx ↦ ⟨(x.2, x.1), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx, rfl⟩)
          fun x _ ↦ hdiag_sym x.1 x.2
      rw [hsplit1, htri, hswap, two_smul]
    have hdiag_list :
        (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 < x.2), fDiag x.1 x.2) =
        (pairs.map fun ij ↦
          (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum
          (MvPolynomial.aeval (bridgeVar p R) P) := by
      have hsum_apply : ∀ ls : List (MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R),
          ls.sum (MvPolynomial.aeval (bridgeVar p R) P) =
            (ls.map fun D ↦ D (MvPolynomial.aeval (bridgeVar p R) P)).sum := fun ls ↦ by
        induction ls with
        | nil => simp
        | cons D ls ih =>
          rw [List.sum_cons, LinearMap.add_apply, ih, List.map_cons, List.sum_cons]
      rw [hsum_apply, List.map_map, list_map_sum_eq_sum_fin]
      symm
      refine Finset.sum_bij
        (fun r _ ↦ let ab := pairs[r.1]
          have hab := mem_pairsNat.mp (List.getElem_mem r.2)
          (⟨ab.1, hab.1⟩, ⟨ab.2, hab.2.1⟩))
        (fun r _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (mem_pairsNat.mp (List.getElem_mem r.2)).2.2)
        (fun r₁ _ r₂ _ heq ↦ by
          have hfst : pairs[r₁.1].1 = pairs[r₂.1].1 := congrArg Fin.val (congrArg Prod.fst heq)
          have hsnd : pairs[r₁.1].2 = pairs[r₂.1].2 := congrArg Fin.val (congrArg Prod.snd heq)
          have hp_eq : pairs[r₁.1] = pairs[r₂.1] := Prod.ext hfst hsnd
          have hidx := congrArg pairs.idxOf hp_eq
          rw [idxOf_getElem_of_nodup (pairsNat_nodup p) r₁.2,
            idxOf_getElem_of_nodup (pairsNat_nodup p) r₂.2] at hidx
          exact Fin.ext hidx)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          have hmem : (i.1, j.1) ∈ pairs := mem_pairsNat.mpr ⟨i.2, j.2, hij⟩
          refine ⟨⟨pairs.idxOf (i.1, j.1), idxOf_lt_of_mem hmem⟩, Finset.mem_univ _, ?_⟩
          have hget := getElem_idxOf_of_mem hmem
          exact Prod.ext (Fin.ext (congrArg Prod.fst hget)) (Fin.ext (congrArg Prod.snd hget)))
        fun r _ ↦ by
          simp only [Function.comp_apply, LinearMap.comp_apply]
          have hr' := r.2
          have hab := mem_pairsNat.mp (List.getElem_mem hr')
          dsimp only [offLim, twoNp]
          change MvPolynomial.pderiv (2 * (pairsNat p).length + (toffNat p).length + pairs[r.1].1)
              (MvPolynomial.pderiv (2 * (pairsNat p).length + (toffNat p).length + pairs[r.1].2)
                (MvPolynomial.aeval (bridgeVar p R) P)) =
            MvPolynomial.aeval (bridgeVar p R)
              (MvPolynomial.pderiv (2, ⟨pairs[r.1].1, hab.1⟩, ⟨pairs[r.1].1, hab.1⟩)
                (MvPolynomial.pderiv (2, ⟨pairs[r.1].2, hab.2.1⟩, ⟨pairs[r.1].2, hab.2.1⟩) P))
          rw [pderiv_bridgeVar_diag ⟨pairs[r.1].2, hab.2.1⟩ P,
            pderiv_bridgeVar_diag ⟨pairs[r.1].1, hab.1⟩]
    have hoff_bij : (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, fOff i j) =
        ∑ l ∈ Finset.range toffs.length,
          MvPolynomial.pderiv (twoNp + l)
            (MvPolynomial.pderiv (twoNp + l) (MvPolynomial.aeval (bridgeVar p R) P)) := by
      have hsplit2 : (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, fOff i j) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.1 ≠ x.2), fOff x.1 x.2 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (∑ j : Fin p, if i ≠ j then fOff i j else 0) =
            ∑ j ∈ Finset.univ.erase i, fOff i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ite_eq_right (not_not.mpr rfl), zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_erase.mp hj).1.symm
        exact hi.symm
      rw [hsplit2]; symm
      refine Finset.sum_bij
        (fun l hl ↦ let hl' : l < toffs.length := Finset.mem_range.mp hl
          let ab := toffs[l]'hl'
          have hab := mem_toffNat.mp (List.getElem_mem hl')
          (⟨ab.1, hab.1⟩, ⟨ab.2, hab.2.1⟩))
        (fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.val_ne_iff.mp
            (mem_toffNat.mp (List.getElem_mem (Finset.mem_range.mp hl))).2.2)
        (fun l₁ hl₁ l₂ hl₂ heq ↦ by
          have h1 : l₁ < toffs.length := Finset.mem_range.mp hl₁
          have h2 : l₂ < toffs.length := Finset.mem_range.mp hl₂
          have hfst : toffs[l₁].1 = toffs[l₂].1 := congrArg Fin.val (congrArg Prod.fst heq)
          have hsnd : toffs[l₁].2 = toffs[l₂].2 := congrArg Fin.val (congrArg Prod.snd heq)
          have ht_eq : toffs[l₁] = toffs[l₂] := Prod.ext hfst hsnd
          have hidx := congrArg toffs.idxOf ht_eq
          rwa [idxOf_getElem_of_nodup (toffNat_nodup p) h1,
            idxOf_getElem_of_nodup (toffNat_nodup p) h2] at hidx)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          have hmem : (i.1, j.1) ∈ toffs := mem_toffNat.mpr ⟨i.2, j.2, Fin.val_ne_of_ne hij⟩
          refine ⟨toffs.idxOf (i.1, j.1), Finset.mem_range.mpr (idxOf_lt_of_mem hmem), ?_⟩
          have hget := getElem_idxOf_of_mem hmem
          exact Prod.ext (Fin.ext (congrArg Prod.fst hget)) (Fin.ext (congrArg Prod.snd hget)))
        fun l hl ↦ by
          have hl' : l < toffs.length := Finset.mem_range.mp hl
          dsimp only [twoNp]
          rw [pderiv_bridgeVar_toff hl', pderiv_bridgeVar_toff hl']
    change (-c) • ((∑ i : Fin p, ∑ j : Fin p, fDiag i j) -
        ∑ i : Fin p, ∑ j : Fin p, fOff i j) = _
    rw [hdiag_cancel, smul_sub, hdiag_pair, hdiag_list, hoff_bij, neg_smul_two_smul_eq,
      neg_smul, sub_neg_eq_add, add_comm]
  have hreorg : (-c) • (∑ i : Fin p, ∑ j : Fin p,
        ((MvPolynomial.aeval (bridgeVar p R))
            (MvPolynomial.pderiv (0, i, j) (MvPolynomial.pderiv (1, i, j) P)) +
          (MvPolynomial.aeval (bridgeVar p R))
            (MvPolynomial.pderiv (2, i, i) (MvPolynomial.pderiv (2, j, j) P)) -
          (MvPolynomial.aeval (bridgeVar p R))
            (MvPolynomial.pderiv (2, i, j) (MvPolynomial.pderiv (2, i, j) P)))) =
      ((-c) • ∑ i : Fin p, ∑ j : Fin p, MvPolynomial.aeval (bridgeVar p R)
          (MvPolynomial.pderiv (0, i, j) (MvPolynomial.pderiv (1, i, j) P))) +
        ((-c) • (∑ i : Fin p, ∑ j : Fin p, MvPolynomial.aeval (bridgeVar p R)
            (MvPolynomial.pderiv (2, i, i) (MvPolynomial.pderiv (2, j, j) P)) -
          ∑ i : Fin p, ∑ j : Fin p, MvPolynomial.aeval (bridgeVar p R)
            (MvPolynomial.pderiv (2, i, j) (MvPolynomial.pderiv (2, i, j) P)))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_add, smul_sub]
    abel
  rw [hreorg, hp1, hp23, add_assoc]

private lemma aeval_bridgeVar_expDiffOp_fourFermiDiffOp {p : ℕ} {R : Type*} [CommRing R]
    [Algebra ℚ R] (c : R) (n : ℕ) {P : MvPolynomial (Fin 3 × Fin p × Fin p) R}
    (hP : AntisymPoly p P) :
    MvPolynomial.aeval (bridgeVar p R) (expDiffOp (fourFermiDiffOp p c) n P) =
      expDiffOp (reducedDiffOp p c) n (MvPolynomial.aeval (bridgeVar p R) P) := by
  have hpow : ∀ k : ℕ, AntisymPoly p ((fourFermiDiffOp p c ^ k) P) ∧
      MvPolynomial.aeval (bridgeVar p R) ((fourFermiDiffOp p c ^ k) P) =
        (reducedDiffOp p c ^ k) (MvPolynomial.aeval (bridgeVar p R) P) := fun k ↦ by
    induction k with
    | zero => exact ⟨hP, rfl⟩
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      refine ⟨antisymPoly_fourFermiDiffOp c ih.1, ?_⟩
      rw [aeval_bridgeVar_fourFermiDiffOp c ih.1, ih.2]
  simp only [expDiffOp_def, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hpow k).2]

/-- **Exact bridge from matrix-variable Pfaffian–Wick partition function to sparse evaluator**
over any commutative `ℚ`-algebra `R`. -/
theorem transPartitionFnRing_eq_evalZPolyFast {R : Type*} [CommRing R] [Algebra ℚ R]
    (p m : ℕ) (c : R) :
    transPartitionFnRing p m c = evalIntPoly c (evalZPolyFast p m) := by
  rw [transPartitionFnRing_eq_diffOp_pfaffian p m c le_rfl,
    ← eval_reducedEvalFree_aeval_bridgeVar (R := R)]
  have hsrc : AntisymPoly p
      ((-1 : MvPolynomial (Fin 3 × Fin p × Fin p) R) ^ (m * p * (p + 1) / 2) *
        (isAlternating_pfaffianSourceMat p
          (Matrix.of fun i j ↦ MvPolynomial.X (0, i, j))
          (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
          (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))).pfaffian ^ m) := by
    rw [show (-1 : MvPolynomial (Fin 3 × Fin p × Fin p) R) ^ (m * p * (p + 1) / 2) =
        MvPolynomial.C ((-1 : R) ^ (m * p * (p + 1) / 2)) by simp]
    exact antisymPoly_mul (antisymPoly_C _) (antisymPoly_pow antisymPoly_pfaffianSourceMat m)
  rw [aeval_bridgeVar_expDiffOp_fourFermiDiffOp c (p * m) hsrc]
  simp_rw [map_mul, map_pow, map_neg, map_one]
  rw [aeval_bridgeVar_pfaffian, reducedDiffOp_pfaffian_eq_evalZPolyFast p m c]

/-- **Exact bridge from real transverse four-fermion partition function `Z_⊥` to sparse
evaluator `evalZPolyFast`**. -/
theorem transPartitionFn_eq_evalZPolyFast (p m : ℕ) (c : ℝ) :
    transPartitionFn p m c = evalIntPoly c (evalZPolyFast p m) := by
  rw [transPartitionFn_def, ← transPartitionFnRing_def, transPartitionFnRing_eq_evalZPolyFast]

end

end SparseBridge

end Papers.arxiv_2510_20398
