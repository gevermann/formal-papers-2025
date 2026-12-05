module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2509_17016.Compound
public import Papers.arxiv_2509_17016.Guardian

import Mathlib.Order.Prod.Lex.Basic

/-!
# The Bialternate Sum and Equivalence with the Second Additive Compound

Formalization of the bialternate sum $A \diamondplus A$ from Section III of Bar-Shalom, Ovseevich,
and Margaliot, *Guardian maps for continuous-time systems: A Lie-algebraic approach*
(`arXiv:2509.17016v1`), its identification with the second additive compound $A^{[2]}$, its
eigenvalue multiset, and the verification that $A \mapsto A \diamondplus A$ is a guardian
representation, together with a counterexample and repair for the compiled `Corollary` statement.

## Main declarations

* `BialtPair`, `bialtPairOrderIsoLexSubseq`, `card_bialtPair`, `bialtPairOrderIsoFin`,
  `bialtPairOrderIsoFin_trans_finCongr`: index pairs `(p, q)` with `q < p` matching the
  bialternate list $L(n)$, order isomorphism with `LexSubseq n 2` and `Fin (n * (n - 1) / 2)`,
  and uniqueness of the canonical enumeration.
* `bialternateSumIdx`, `bialternateSum`, `bialternateSumLinearMap`, `card_bialt_two`,
  `bialternateSum_fin_two`: the bialternate sum $A \diamondplus A$, its `ℝ`-linear map bundle,
  and the explicit $n = 2$ calculation `A 1 1 + A 0 0`.
* `bialternateSumIdx_eq_lexAddCompoundIdx`, `bialternateSum_eq_lexAddCompound`,
  `lexAddCompound_eq_bialternateSum`, `det_bialternateSum_eq_det_lexAddCompound`,
  `charpoly_bialternateSum_eq_charpoly_lexAddCompound`: identification of $A \diamondplus A$
  with $A^{[2]}$.
* `exists_charpoly_bialternateSum_real`, `exists_roots_charpoly_bialternateSum_real`: complex
  eigenvalues $\lambda_i + \lambda_j$ ($i < j$) of $A \diamondplus A$ counted with multiplicity.
* `det_bialternateSum_isWeakGuardianMap`, `bialternateSum_isLieAlgebraRep`,
  `bialternateSum_isGuardianRep`: weak guardian map property of $\det(A \diamondplus A)$ and
  guardian representation property of $A \mapsto A \diamondplus A$.
* `det_bialternateSum_one_fin_three`, `det_bialternateSum_two_smul_one_fin_three`,
  `not_additive_det_bialternateSum_fin_three`, `not_homog_det_bialternateSum_fin_three`,
  `not_exists_linearMap_det_bialternateSum_fin_three`,
  `not_exists_isLieAlgebraRep_det_bialternateSum_fin_three`,
  `not_exists_isGuardianRep_det_bialternateSum_fin_three`,
  `not_exists_isGuardianRep_det_bialternateSum_smul_one_fin_three`: `Fin 3` counterexample to
  the compiled nonlinear corollary statement.
* `det_bialternateSum_hurwitzWitness2_ne_zero`, `det_bialternateSum_imagWitness2_eq_zero`,
  `det_bialternateSum_hurwitzWitness3_ne_zero`, `det_bialternateSum_imagWitness3_eq_zero`,
  `bialternateSum_witnesses`: concrete `Fin 2` and `Fin 3` witnesses.

## Source correspondence

- Lines 1200–1222 and `\eqref{eq:xylist}`: `BialtPair`, `bialternateSumIdx`, `bialternateSum`,
  `card_bialt_two`, `bialternateSum_fin_two`.
- Lines 1224–1228: `exists_roots_charpoly_bialternateSum_real`,
  `det_bialternateSum_isWeakGuardianMap`.
- `Proposition \ref{prop:new}` (lines 1233–1270): `bialternateSumIdx_eq_lexAddCompoundIdx`,
  `bialternateSum_eq_lexAddCompound`, `lexAddCompound_eq_bialternateSum`.
- Repaired `Corollary` (lines 1273–1280): `bialternateSum_isGuardianRep`.

## Formalization Notes

- `arXiv:2509.17016v1`, `Corollary` (line 1274): the compiled text reads
  "The mapping $\rho(A) = \det(A \diamondplus A)$ is a guardian representation," whereas the proof
  on lines 1277–1279 invokes `Proposition \ref{prop:2comp}` ($A \mapsto A^{[2]}$) and
  `Proposition \ref{prop:new}` ($A \diamondplus A = A^{[2]}$), establishing the matrix-valued
  statement $\rho(A) = A \diamondplus A$ (`bialternateSum_isGuardianRep`). For $n = 3$,
  $A \mapsto \det(A \diamondplus A)$ is homogeneous of degree $3$, taking value $8$ at $I_3$ and
  $64 \neq 2 \cdot 8$ at $2 I_3$, so it is neither additive nor $\mathbb{R}$-linear and cannot
  form a `1 × 1` or scalar-matrix guardian representation.
-/

public section

namespace Papers.arxiv_2509_17016

open Polynomial
open scoped Matrix

/-! ### 1. Bialternate index pairs and enumeration -/

section BialtPair

/-- An ordered pair `(p, q)` of indices in `Fin n` with `q < p`, matching the bialternate index
list `L(n)` ordered primarily by `q` and secondarily by `p`. -/
@[ext]
structure BialtPair (n : ℕ) where
  /-- Larger index `p` of the bialternate pair `(p, q)`. -/
  p : Fin n
  /-- Smaller index `q` of the bialternate pair `(p, q)`. -/
  q : Fin n
  /-- Strict ordering constraint `q < p`. -/
  lt' : q < p
  deriving DecidableEq

/-- Equivalence between `BialtPair n` and `{ x : Fin n × Fin n // x.2 < x.1 }`. -/
@[expose] def bialtPairEquivSubtype (n : ℕ) :
    BialtPair n ≃ { x : Fin n × Fin n // x.2 < x.1 } where
  toFun α := ⟨(α.p, α.q), α.lt'⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (BialtPair n) :=
  Fintype.ofEquiv { x : Fin n × Fin n // x.2 < x.1 } (bialtPairEquivSubtype n).symm

/-- Linear order on `BialtPair n` matching `L(n) = {(2,1), (3,1), ..., (n,1), (3,2), ...}`:
`α < β ↔ α.q < β.q ∨ (α.q = β.q ∧ α.p < β.p)`. -/
instance (n : ℕ) : LinearOrder (BialtPair n) :=
  LinearOrder.lift' (fun α : BialtPair n ↦ toLex (α.q, α.p)) fun α β h ↦ by
    have h' : (α.q, α.p) = (β.q, β.p) := toLex.injective h
    exact BialtPair.ext (congrArg Prod.snd h') (congrArg Prod.fst h')

/-- Explicit lexicographic order characterization on `BialtPair n`. -/
@[simp]
theorem bialtPair_lt_iff {n : ℕ} (α β : BialtPair n) :
    α < β ↔ α.q < β.q ∨ (α.q = β.q ∧ α.p < β.p) :=
  Prod.Lex.lt_iff

/-- Order isomorphism between `BialtPair n` and `LexSubseq n 2`, swapping `(p, q)` with
`q < p` to the increasing `2`-tuple `(q, p)`. -/
@[expose] def bialtPairOrderIsoLexSubseq (n : ℕ) : BialtPair n ≃o LexSubseq n 2 where
  toFun α := lexSubseqPair α.lt'
  invFun α := ⟨α.toOrderEmb 1, α.toOrderEmb 0, α.toOrderEmb.strictMono (by decide)⟩
  left_inv _ := rfl
  right_inv α := (eq_lexSubseqPair α).symm
  map_rel_iff' {α β} := by
    change lexSubseqPair α.lt' ≤ lexSubseqPair β.lt' ↔ α ≤ β
    simp only [le_iff_lt_or_eq, lexSubseqPair_lt_iff, lexSubseqPair_eq_iff, bialtPair_lt_iff,
      BialtPair.ext_iff]
    tauto

/-- Evaluating `bialtPairOrderIsoLexSubseq n α` at `0` yields `α.q`. -/
@[simp]
theorem bialtPairOrderIsoLexSubseq_apply_zero {n : ℕ} (α : BialtPair n) :
    (bialtPairOrderIsoLexSubseq n α).toOrderEmb 0 = α.q := rfl

/-- Evaluating `bialtPairOrderIsoLexSubseq n α` at `1` yields `α.p`. -/
@[simp]
theorem bialtPairOrderIsoLexSubseq_apply_one {n : ℕ} (α : BialtPair n) :
    (bialtPairOrderIsoLexSubseq n α).toOrderEmb 1 = α.p := rfl

/-- The number of bialternate pairs of order `n` is `n * (n - 1) / 2`. -/
@[simp]
theorem card_bialtPair (n : ℕ) : Fintype.card (BialtPair n) = n * (n - 1) / 2 := by
  rw [Fintype.card_congr (bialtPairOrderIsoLexSubseq n).toEquiv, card_lexSubseq,
    Nat.choose_two_right]

/-- Order isomorphism between `BialtPair n` and `Fin (n * (n - 1) / 2)`. -/
@[expose] noncomputable def bialtPairOrderIsoFin (n : ℕ) :
    BialtPair n ≃o Fin (n * (n - 1) / 2) :=
  (Fintype.orderIsoFinOfCardEq (BialtPair n) (card_bialtPair n)).symm

/-- Order isomorphism between `Fin m` and `Fin n` induced by `h : m = n`. -/
@[expose] def finCongrOrderIso {m n : ℕ} (h : m = n) : Fin m ≃o Fin n where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

/-- Uniqueness of finite-linear-order enumerations: transporting `bialtPairOrderIsoFin n` along
`Nat.choose_two_right n` equals `bialtPairOrderIsoLexSubseq n` composed with
`lexSubseqOrderIsoFin n 2`. -/
theorem bialtPairOrderIsoFin_trans_finCongr (n : ℕ) :
    (bialtPairOrderIsoFin n).trans (finCongrOrderIso (Nat.choose_two_right n).symm) =
      (bialtPairOrderIsoLexSubseq n).trans (lexSubseqOrderIsoFin n 2) :=
  Subsingleton.elim _ _

end BialtPair

/-! ### 2. The bialternate sum `A ⋄₊ A` and `n = 2` example -/

section BialternateSum

/-- The bialternate sum `A ⋄₊ A` indexed directly by `BialtPair n`. -/
@[expose] def bialternateSumIdx {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (BialtPair n) (BialtPair n) R :=
  fun ⟨p, q, _⟩ ⟨r, s, _⟩ ↦
    (if q = s then A p r else 0) + (if p = r then A q s else 0) -
      (if q = r then A p s else 0) - (if p = s then A q r else 0)

/-- Definitional unfolding of `bialternateSumIdx`. -/
theorem bialternateSumIdx_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    bialternateSumIdx A = fun ⟨p, q, _⟩ ⟨r, s, _⟩ ↦
      (if q = s then A p r else 0) + (if p = r then A q s else 0) -
        (if q = r then A p s else 0) - (if p = s then A q r else 0) := rfl

/-- Entrywise evaluation of `bialternateSumIdx`. -/
@[simp, grind =]
theorem bialternateSumIdx_apply {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : BialtPair n) :
    bialternateSumIdx A α β =
      (if α.q = β.q then A α.p β.p else 0) + (if α.p = β.p then A α.q β.q else 0) -
        (if α.q = β.p then A α.p β.q else 0) - (if α.p = β.q then A α.q β.p else 0) := by
  rcases α with ⟨p, q, _⟩
  rcases β with ⟨r, s, _⟩
  rfl

/-- The bialternate sum `A ⋄₊ A` of `A : Matrix (Fin n) (Fin n) R`, indexed by
`Fin (n * (n - 1) / 2)`. -/
@[expose] noncomputable def bialternateSum {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) R :=
  Matrix.reindex (bialtPairOrderIsoFin n).toEquiv (bialtPairOrderIsoFin n).toEquiv
    (bialternateSumIdx A)

/-- Definitional unfolding of `bialternateSum`. -/
theorem bialternateSum_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    bialternateSum A =
      Matrix.reindex (bialtPairOrderIsoFin n).toEquiv (bialtPairOrderIsoFin n).toEquiv
        (bialternateSumIdx A) := rfl

/-- Entrywise evaluation of `bialternateSum`. -/
@[simp, grind =]
theorem bialternateSum_apply {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n * (n - 1) / 2)) :
    bialternateSum A i j =
      bialternateSumIdx A ((bialtPairOrderIsoFin n).symm i)
        ((bialtPairOrderIsoFin n).symm j) := rfl

/-- Additivity of `bialternateSumIdx`. -/
theorem bialternateSumIdx_add {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    bialternateSumIdx (A + B) = bialternateSumIdx A + bialternateSumIdx B := by
  ext α β
  simp only [bialternateSumIdx_apply, Matrix.add_apply]
  split_ifs <;> ring

/-- Scalar homogeneity of `bialternateSumIdx`. -/
theorem bialternateSumIdx_smul {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (A : Matrix (Fin n) (Fin n) R) :
    bialternateSumIdx (c • A) = c • bialternateSumIdx A := by
  ext α β
  simp only [bialternateSumIdx_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Additivity of `bialternateSum`. -/
theorem bialternateSum_add {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    bialternateSum (A + B) = bialternateSum A + bialternateSum B := by
  ext i j
  simp only [bialternateSum_apply, bialternateSumIdx_add, Matrix.add_apply]

/-- Scalar homogeneity of `bialternateSum`. -/
theorem bialternateSum_smul {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (A : Matrix (Fin n) (Fin n) R) :
    bialternateSum (c • A) = c • bialternateSum A := by
  ext i j
  simp only [bialternateSum_apply, bialternateSumIdx_smul, Matrix.smul_apply]

/-- Bialternate sum of the identity matrix: `1 ⋄₊ 1 = (2 : R) • 1`. -/
@[simp]
theorem bialternateSumIdx_one {R : Type*} [CommRing R] (n : ℕ) :
    bialternateSumIdx (1 : Matrix (Fin n) (Fin n) R) = (2 : R) • 1 := by
  ext α β
  by_cases hαβ : α = β
  · subst hαβ
    rcases α with ⟨p, q, hpq⟩
    simp only [bialternateSumIdx_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_true, hpq.ne, hpq.ne', ite_false]
    ring
  · rcases α with ⟨p, q, hpq⟩
    rcases β with ⟨r, s, hrs⟩
    have hne : ¬ (p = r ∧ q = s) := fun ⟨hp, hq⟩ ↦ hαβ (BialtPair.ext hp hq)
    have hcross : ¬ (q = r ∧ p = s) := fun ⟨hqr, hps⟩ ↦ by
      subst hqr hps
      exact lt_asymm hpq hrs
    simp only [bialternateSumIdx_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hαβ, ite_false, mul_zero]
    split_ifs <;> simp_all

/-- Bialternate sum of the identity matrix in `Fin (n * (n - 1) / 2)` coordinates:
`bialternateSum 1 = (2 : R) • 1`. -/
@[simp]
theorem bialternateSum_one {R : Type*} [CommRing R] (n : ℕ) :
    bialternateSum (1 : Matrix (Fin n) (Fin n) R) = (2 : R) • 1 := by
  ext i j
  rw [bialternateSum_apply, bialternateSumIdx_one]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    (bialtPairOrderIsoFin n).symm.injective.eq_iff]

/-- The bialternate sum `A ↦ A ⋄₊ A` bundled as an `ℝ`-linear map. -/
@[expose] noncomputable def bialternateSumLinearMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      Matrix (Fin (n * (n - 1) / 2)) (Fin (n * (n - 1) / 2)) ℝ where
  toFun := bialternateSum
  map_add' := bialternateSum_add
  map_smul' := bialternateSum_smul

/-- Definitional unfolding of `bialternateSumLinearMap`. -/
theorem bialternateSumLinearMap_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    bialternateSumLinearMap n A = bialternateSum A := rfl

/-- Evaluation of `bialternateSumLinearMap`. -/
@[simp, grind =]
theorem bialternateSumLinearMap_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    bialternateSumLinearMap n A = bialternateSum A := rfl

/-- For `n = 2`, the bialternate dimension is `2 * (2 - 1) / 2 = 1`. -/
theorem card_bialt_two : 2 * (2 - 1) / 2 = 1 := by decide

/-- Concrete `n = 2` example: `A ⋄₊ A` is the `1 × 1` matrix with single entry `A 1 1 + A 0 0`. -/
theorem bialternateSum_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    bialternateSum A ⟨0, by decide⟩ ⟨0, by decide⟩ = A 1 1 + A 0 0 := by
  have hsub : Subsingleton (BialtPair 2) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_bialtPair])
  have h0 : (bialtPairOrderIsoFin 2).symm ⟨0, by decide⟩ = ⟨1, 0, by decide⟩ :=
    Subsingleton.elim _ _
  rw [bialternateSum_apply, h0, bialternateSumIdx_apply]
  simp

end BialternateSum

/-! ### 3. Equivalence `A ⋄₊ A = A^{[2]}` and eigenvalue multiset -/

section EquivalenceAndSpectrum

/-- Indexed identification `A ⋄₊ A = A^{[2]}` between `BialtPair n` and `LexSubseq n 2`. -/
theorem bialternateSumIdx_eq_lexAddCompoundIdx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.reindex (bialtPairOrderIsoLexSubseq n).toEquiv
        (bialtPairOrderIsoLexSubseq n).toEquiv (bialternateSumIdx A) =
      lexAddCompoundIdx 2 n A := by
  ext α β
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsα : (bialtPairOrderIsoLexSubseq n).toEquiv.symm α =
      ⟨α.toOrderEmb 1, α.toOrderEmb 0, α.toOrderEmb.strictMono (by decide)⟩ := rfl
  have hsβ : (bialtPairOrderIsoLexSubseq n).toEquiv.symm β =
      ⟨β.toOrderEmb 1, β.toOrderEmb 0, β.toOrderEmb.strictMono (by decide)⟩ := rfl
  rw [hsα, hsβ, bialternateSumIdx_apply]
  dsimp only
  conv_rhs => rw [eq_lexSubseqPair α, eq_lexSubseqPair β, lexAddCompoundIdx_two_apply]

/-- Identification of the bialternate sum `A ⋄₊ A` with the second additive compound `A^{[2]}`
under the canonical dimension equality `n.choose 2 = n * (n - 1) / 2`. -/
theorem bialternateSum_eq_lexAddCompound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.reindex (finCongr (Nat.choose_two_right n).symm)
        (finCongr (Nat.choose_two_right n).symm) (bialternateSum A) =
      lexAddCompound 2 n A := by
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, bialternateSum_apply, lexAddCompound_apply]
  have hsymm (k : Fin (n.choose 2)) :
      (bialtPairOrderIsoFin n).symm ((finCongr (Nat.choose_two_right n).symm).symm k) =
        (bialtPairOrderIsoLexSubseq n).symm ((lexSubseqOrderIsoFin n 2).symm k) := by
    have h1 := congrArg (fun e : BialtPair n ≃o Fin (n.choose 2) ↦ e.symm k)
      (bialtPairOrderIsoFin_trans_finCongr n)
    exact h1
  rw [hsymm r, hsymm c]
  have hid := congrFun (congrFun (bialternateSumIdx_eq_lexAddCompoundIdx A)
    ((lexSubseqOrderIsoFin n 2).symm r)) ((lexSubseqOrderIsoFin n 2).symm c)
  simpa [Matrix.reindex_apply] using hid

/-- Converse identification: reindexing `lexAddCompound 2 n A` along `Nat.choose_two_right n`
gives `bialternateSum A`. -/
theorem lexAddCompound_eq_bialternateSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.reindex (finCongr (Nat.choose_two_right n))
        (finCongr (Nat.choose_two_right n)) (lexAddCompound 2 n A) =
      bialternateSum A := by
  rw [← bialternateSum_eq_lexAddCompound A]
  ext i j
  simp [Matrix.reindex_apply]

/-- The determinant of `bialternateSum A` equals the determinant of `lexAddCompound 2 n A`. -/
@[simp, grind =]
theorem det_bialternateSum_eq_det_lexAddCompound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (bialternateSum A).det = (lexAddCompound 2 n A).det := by
  rw [← bialternateSum_eq_lexAddCompound A, Matrix.det_reindex_self]

/-- The characteristic polynomial of `bialternateSum A` equals that of `lexAddCompound 2 n A`. -/
@[simp, grind =]
theorem charpoly_bialternateSum_eq_charpoly_lexAddCompound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (bialternateSum A).charpoly = (lexAddCompound 2 n A).charpoly := by
  rw [← bialternateSum_eq_lexAddCompound A, Matrix.charpoly_reindex]

/-- Spectral polynomial factorization of `(bialternateSum A).charpoly.map (algebraMap ℝ ℂ)`
over the pairwise eigenvalue sums `lam α.q + lam α.p` (`α.q < α.p`). -/
theorem exists_charpoly_bialternateSum_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      (bialternateSum A).charpoly.map (algebraMap ℝ ℂ) =
        ∏ α : BialtPair n, (X - C (lam α.q + lam α.p)) := by
  obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_lexAddCompound_real 2 A
  refine ⟨lam, hroots, ?_⟩
  rw [charpoly_bialternateSum_eq_charpoly_lexAddCompound, hchar]
  refine (Fintype.prod_equiv (bialtPairOrderIsoLexSubseq n).toEquiv _ _ fun α ↦ ?_).symm
  simp [Fin.sum_univ_two]

/-- Eigenvalue multiset of `bialternateSum A`: the complex eigenvalues of `A ⋄₊ A` counted with
multiplicity are `lam α.q + lam α.p` over all `α : BialtPair n` (`α.q < α.p`). -/
theorem exists_roots_charpoly_bialternateSum_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      ((bialternateSum A).charpoly.map (algebraMap ℝ ℂ)).roots =
        Finset.univ.val.map fun α : BialtPair n ↦ lam α.q + lam α.p := by
  obtain ⟨lam, hroots, hchar⟩ := exists_charpoly_bialternateSum_real A
  refine ⟨lam, hroots, ?_⟩
  rw [hchar]
  have hprod : (∏ α : BialtPair n, (X - C (lam α.q + lam α.p))) =
      ((Finset.univ.val.map fun α : BialtPair n ↦ lam α.q + lam α.p).map
        fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

end EquivalenceAndSpectrum

/-! ### 4. Guardian map, repaired corollary, and `n = 3` counterexample -/

section GuardianAndCounterexample

/-- The determinant `A ↦ (bialternateSum A).det` is a weak guardian map for continuous-time
Hurwitz stability. -/
theorem det_bialternateSum_isWeakGuardianMap (n : ℕ) :
    IsWeakGuardianMap (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (bialternateSum A).det) := by
  have h : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (bialternateSum A).det) =
      fun A ↦ (lexAddCompound 2 n A).det :=
    funext det_bialternateSum_eq_det_lexAddCompound
  rw [h]
  exact det_lexAddCompound_two_isWeakGuardianMap n

/-- The bialternate sum `A ↦ A ⋄₊ A` is a Lie algebra representation, deduced from the Lie
algebra representation property of `A^{[2]}` and `A ⋄₊ A = A^{[2]}`. -/
theorem bialternateSum_isLieAlgebraRep (n : ℕ) :
    IsLieAlgebraRep (bialternateSumLinearMap n) := by
  rw [isLieAlgebraRep_iff]
  intro A B
  let φ := Matrix.reindexRingEquiv ℝ (finCongr (Nat.choose_two_right n))
  have hre : ∀ M : Matrix (Fin (n.choose 2)) (Fin (n.choose 2)) ℝ,
      M.reindex (finCongr (Nat.choose_two_right n)) (finCongr (Nat.choose_two_right n)) = φ M :=
    fun _ ↦ rfl
  have hrep2 : IsLieAlgebraRep (lexAddCompoundLinearMap 2 n) :=
    (isGuardianRep_iff.mp (lexAddCompound_two_isGuardianRep n)).1
  rw [isLieAlgebraRep_iff] at hrep2
  calc bialternateSumLinearMap n (A * B - B * A)
      = bialternateSum (A * B - B * A) := rfl
    _ = φ (lexAddCompoundLinearMap 2 n (A * B - B * A)) := by
          rw [← hre, lexAddCompoundLinearMap_apply, lexAddCompound_eq_bialternateSum]
    _ = φ (lexAddCompound 2 n A * lexAddCompound 2 n B -
          lexAddCompound 2 n B * lexAddCompound 2 n A) := by
          rw [hrep2 A B, lexAddCompoundLinearMap_apply, lexAddCompoundLinearMap_apply]
    _ = bialternateSumLinearMap n A * bialternateSumLinearMap n B -
          bialternateSumLinearMap n B * bialternateSumLinearMap n A := by
          rw [map_sub, map_mul, map_mul, ← hre, ← hre, lexAddCompound_eq_bialternateSum,
            lexAddCompound_eq_bialternateSum]
          rfl

/-- **Repaired Corollary**: the bialternate sum representation `bialternateSumLinearMap n`
(`A ↦ A ⋄₊ A`) is a guardian representation. -/
theorem bialternateSum_isGuardianRep (n : ℕ) :
    IsGuardianRep (bialternateSumLinearMap n) :=
  IsGuardianRep.of_weak (bialternateSum_isLieAlgebraRep n)
    (det_bialternateSum_isWeakGuardianMap n)

/-- For `n = 3`, `(bialternateSum (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8`. -/
theorem det_bialternateSum_one_fin_three :
    (bialternateSum (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 := by
  rw [bialternateSum_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  norm_num

/-- For `n = 3`, `(bialternateSum ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).det = 64`. -/
theorem det_bialternateSum_two_smul_one_fin_three :
    (bialternateSum ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).det = 64 := by
  rw [bialternateSum_smul, bialternateSum_one, smul_smul, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin]
  norm_num

/-- For `n = 3`, `A ↦ (bialternateSum A).det` is not additive (`64 ≠ 8 + 8`). -/
theorem not_additive_det_bialternateSum_fin_three :
    (bialternateSum ((1 : Matrix (Fin 3) (Fin 3) ℝ) + 1)).det ≠
      (bialternateSum (1 : Matrix (Fin 3) (Fin 3) ℝ)).det +
        (bialternateSum (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) + 1 = (2 : ℝ) • 1 by rw [two_smul],
    det_bialternateSum_two_smul_one_fin_three, det_bialternateSum_one_fin_three]
  norm_num

/-- For `n = 3`, `A ↦ (bialternateSum A).det` is not homogeneous (`64 ≠ 2 * 8`). -/
theorem not_homog_det_bialternateSum_fin_three :
    (bialternateSum ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).det ≠
      2 * (bialternateSum (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
  rw [det_bialternateSum_two_smul_one_fin_three, det_bialternateSum_one_fin_three]
  norm_num

/-- For `n = 3`, no `ℝ`-linear map into `1 × 1` matrices can realize `A ↦ (bialternateSum A).det`.
-/
theorem not_exists_linearMap_det_bialternateSum_fin_three :
    ¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ,
      ∀ A, ρ A 0 0 = (bialternateSum A).det := by
  rintro ⟨ρ, hρ⟩
  have h2 := hρ ((2 : ℝ) • 1)
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, hρ 1,
    det_bialternateSum_one_fin_three, det_bialternateSum_two_smul_one_fin_three] at h2
  norm_num at h2

/-- For `n = 3`, no `1 × 1` Lie algebra representation realizes `A ↦ (bialternateSum A).det`. -/
theorem not_exists_isLieAlgebraRep_det_bialternateSum_fin_three :
    ¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ,
      (∀ A, ρ A 0 0 = (bialternateSum A).det) ∧ IsLieAlgebraRep ρ :=
  fun ⟨ρ, hρ, _⟩ ↦ not_exists_linearMap_det_bialternateSum_fin_three ⟨ρ, hρ⟩

/-- For `n = 3`, no `1 × 1` guardian representation realizes `A ↦ (bialternateSum A).det`. -/
theorem not_exists_isGuardianRep_det_bialternateSum_fin_three :
    ¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ,
      (∀ A, ρ A 0 0 = (bialternateSum A).det) ∧ IsGuardianRep ρ :=
  fun ⟨ρ, hρ, _⟩ ↦ not_exists_linearMap_det_bialternateSum_fin_three ⟨ρ, hρ⟩

/-- For `n = 3` and any nonempty finite index type `ι`, no guardian representation
`ρ : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix ι ι ℝ` satisfies `ρ A = (bialternateSum A).det • 1`. -/
theorem not_exists_isGuardianRep_det_bialternateSum_smul_one_fin_three
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ¬ ∃ ρ : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix ι ι ℝ,
      (∀ A, ρ A = (bialternateSum A).det • (1 : Matrix ι ι ℝ)) ∧ IsGuardianRep ρ := by
  rintro ⟨ρ, hρ, _⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h2 := congrFun (congrFun (hρ ((2 : ℝ) • 1)) i) i
  rw [map_smul, hρ 1, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    det_bialternateSum_one_fin_three, det_bialternateSum_two_smul_one_fin_three] at h2
  norm_num at h2

end GuardianAndCounterexample

/-! ### 5. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- The determinant of `bialternateSum hurwitzWitness2` is nonzero. -/
theorem det_bialternateSum_hurwitzWitness2_ne_zero :
    (bialternateSum hurwitzWitness2).det ≠ 0 :=
  (isWeakGuardianMap_iff.mp (det_bialternateSum_isWeakGuardianMap 2)).1 hurwitzWitness2
    hurwitzWitness2_isHurwitzStable

/-- The determinant of `bialternateSum imagWitness2` vanishes. -/
theorem det_bialternateSum_imagWitness2_eq_zero :
    (bialternateSum imagWitness2).det = 0 :=
  (isWeakGuardianMap_iff.mp (det_bialternateSum_isWeakGuardianMap 2)).2 imagWitness2
    ⟨1, one_ne_zero, by simpa using aeval_I_charpoly_imagWitness2⟩

/-- The determinant of `bialternateSum hurwitzWitness3` is nonzero. -/
theorem det_bialternateSum_hurwitzWitness3_ne_zero :
    (bialternateSum hurwitzWitness3).det ≠ 0 :=
  (isWeakGuardianMap_iff.mp (det_bialternateSum_isWeakGuardianMap 3)).1 hurwitzWitness3
    hurwitzWitness3_isHurwitzStable

/-- The determinant of `bialternateSum imagWitness3` vanishes. -/
theorem det_bialternateSum_imagWitness3_eq_zero :
    (bialternateSum imagWitness3).det = 0 :=
  (isWeakGuardianMap_iff.mp (det_bialternateSum_isWeakGuardianMap 3)).2 imagWitness3
    ⟨1, one_ne_zero, by simpa using aeval_I_charpoly_imagWitness3⟩

/-- Non-vacuity witness bundling `IsGuardianRep (bialternateSumLinearMap n)` for `n = 2, 3`
together with `hurwitzWitness2`, `imagWitness2`, `hurwitzWitness3`, and `imagWitness3`. -/
theorem bialternateSum_witnesses :
    IsGuardianRep (bialternateSumLinearMap 2) ∧
      IsGuardianRep (bialternateSumLinearMap 3) ∧
      (bialternateSum hurwitzWitness2).det ≠ 0 ∧
      (bialternateSum imagWitness2).det = 0 ∧
      (bialternateSum hurwitzWitness3).det ≠ 0 ∧
      (bialternateSum imagWitness3).det = 0 :=
  ⟨bialternateSum_isGuardianRep 2,
    bialternateSum_isGuardianRep 3,
    det_bialternateSum_hurwitzWitness2_ne_zero,
    det_bialternateSum_imagWitness2_eq_zero,
    det_bialternateSum_hurwitzWitness3_ne_zero,
    det_bialternateSum_imagWitness3_eq_zero⟩

end Witnesses

end Papers.arxiv_2509_17016
