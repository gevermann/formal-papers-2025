module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouha Oualha, "Anonymous Authentication
   using Attribute-based Encryption", arXiv:2506.14566, https://arxiv.org/abs/2506.14566.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Core Definitions for Anonymous Authentication using Attribute-based Encryption

This module formalizes the foundational cryptographic structures and algorithms of
Nouha Oualha, *Anonymous Authentication using Attribute-based Encryption* (`arXiv:2506.14566`):

* Bilinear pairing system parameters (Section 3.1, Equation (1), `main.tex:70-73`), written
  additively as `ZMod p`-modules to match `Cslib.Crypto.PairingGroupFamily` (so textbook `g ^ a`
  is `a • g`, `u · v` is `u + v`, and `u / v` is `u - v`), together with a canonical bridge
  `BilinearPairingParams.ofPairingGroupFamily` from `Cslib.Crypto.PairingGroupFamily`.
* Row-labeled Monotone Span Programs `LabeledMSP` (Section 3.1, `main.tex:64, 96-99, 114-117`),
  bridged to `Cslib.Circuits.MonotoneSpanProgram`, plus the Lewko–Waters conversion from monotone
  Boolean formulas (`AND`/`OR`) into `{0, 1, -1}`-valued MSPs (`MonotoneFormula.toLabeledMSP`).
* Waters' CP-ABKEM algorithms (`setup`, `keyGen`, `keyEncap`, `keyDecapWithWitness`, `keyDecap`,
  Equations (2)–(11), `main.tex:75-123`) and the paper's modified `CP-ABKEM*` encapsulation
  (`keyEncapStar`, Section 4.3, `main.tex:154-163`).
* Direct links to the upstream DDH and Decision BDH hardness assumptions in `CslibFrontier`
  (Section 4.2, `main.tex:147-152`, and Section 5.1, `main.tex:203-204`).

## Main definitions

* `Papers.arxiv_2506_14566.BilinearPairingParams`: fixed prime-order pairing parameters
  `(p, G₁, G₂, GT, e, g₁, g₂, H)`.
* `Papers.arxiv_2506_14566.LabeledMSP`: row-labeled monotone span program `(M_P, label_P)`.
* `Papers.arxiv_2506_14566.MonotoneFormula`: monotone Boolean access formulas (`AND`/`OR`) and
  their `{0, 1, -1}`-valued MSP compilation `MonotoneFormula.toLabeledMSP`.
* `Papers.arxiv_2506_14566.setup`, `keyGen`, `keyEncap`, `keyEncapStar`,
  `keyDecapWithWitness`, `keyDecap`: Waters' CP-ABKEM and proposed CP-ABKEM*.
* `Papers.arxiv_2506_14566.DDHAssumption`, `DBDHAssumption`: upstream hardness assumptions.

## Main results

* `Papers.arxiv_2506_14566.LabeledMSP.satisfies_iff_mspAccepts`: equivalence between
  row-labeled MSP satisfaction (Equation (10)) and `Cslib.Circuits.MonotoneSpanProgram.Accepts`.
* `Papers.arxiv_2506_14566.MonotoneFormula.toLabeledMSP_entries`: the Lewko–Waters MSP matrix
  has entries in `{0, 1, -1}`.
* `Papers.arxiv_2506_14566.MonotoneFormula.toLabeledMSP_satisfies_iff`: exact equivalence
  between Boolean formula evaluation and MSP satisfaction.
* `Papers.arxiv_2506_14566.symmetric_pairing_not_ddh`: direct recall of
  `Cslib.Crypto.PairingGroupFamily.not_ddh_of_symmetric`.
-/

public section

namespace Papers.arxiv_2506_14566

open scoped BigOperators

/-! ### Section 3.1 (Equation 1): Bilinear Pairing Parameters -/

/-- Public bilinear pairing system parameters `params = (p, G₁, G₂, G_T, e, g₁, g₂, H)`
(Section 3.1, Equation (1), `main.tex:70-73`). Following `Cslib.Crypto.PairingGroupFamily`,
groups are written additively as `ZMod p`-modules: `a • g` corresponds to `g ^ a`, `u + v`
to `u · v`, and `u - v` to `u / v`. -/
structure BilinearPairingParams (p : ℕ) (G₁ G₂ GT Attr : Type*)
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT] where
  /-- Bilinear pairing map `e : G₁ × G₂ → G_T`. -/
  pair : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] GT
  /-- Generator `g₁` of `G₁`. -/
  g₁ : G₁
  /-- Generator `g₂` of `G₂`. -/
  g₂ : G₂
  /-- Attribute hash function `H : Attr → G₁`. -/
  hash : Attr → G₁
  /-- Non-degeneracy: `e(g₁, g₂)` is nontrivial in `G_T`. -/
  pair_generators_ne_zero : pair g₁ g₂ ≠ 0

namespace BilinearPairingParams

variable {p : ℕ} {G₁ G₂ GT Attr : Type*}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]

/-- The canonical target-group generator `g_T = e(g₁, g₂)`. -/
@[expose] def gT (params : BilinearPairingParams p G₁ G₂ GT Attr) : GT :=
  params.pair params.g₁ params.g₂

/-- Express `gT` as the pairing of `g₁` and `g₂`. -/
theorem gT_eq_pair (params : BilinearPairingParams p G₁ G₂ GT Attr) :
    params.gT = params.pair params.g₁ params.g₂ :=
  rfl

/-- Target-group generator `e(g₁, g₂)` is nonzero. -/
theorem gT_ne_zero (params : BilinearPairingParams p G₁ G₂ GT Attr) :
    params.gT ≠ 0 :=
  params.pair_generators_ne_zero

/-- Bilinearity on scalar multiples: `e(α • u, β • v) = (α * β) • e(u, v)`. -/
theorem pair_smul_smul (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (α β : ZMod p) (u : G₁) (v : G₂) :
    params.pair (α • u) (β • v) = (α * β) • params.pair u v := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

/-- Pairing of multiples of the generators: `e(α • g₁, β • g₂) = (α * β) • g_T`. -/
theorem pair_smul_g₁_smul_g₂ (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (α β : ZMod p) :
    params.pair (α • params.g₁) (β • params.g₂) = (α * β) • params.gT :=
  params.pair_smul_smul α β params.g₁ params.g₂

/-- Instantiate `BilinearPairingParams` from a canonical upstream
`Cslib.Crypto.PairingGroupFamily` at parameters `d`, equipped with an attribute hash `hash`. -/
@[expose] def ofPairingGroupFamily {Attr : Type*}
    (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)
    (hash : Attr → P.G₀.Carrier d) :
    BilinearPairingParams (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d)
      (P.GT.Carrier d) Attr where
  pair := P.pair d
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  hash := hash
  pair_generators_ne_zero := P.pair_generator_ne_zero

/-- For a pairing constructed from `P : PairingGroupFamily`, `gT` equals `P.GT.generator d`. -/
@[simp] theorem ofPairingGroupFamily_gT {Attr : Type*}
    (P : Cslib.Crypto.PairingGroupFamily) (d : P.G₀.Desc)
    (hash : Attr → P.G₀.Carrier d) :
    (ofPairingGroupFamily P d hash).gT = P.GT.generator d :=
  P.pair_generator d

end BilinearPairingParams

/-! ### Section 3.1: Row-Labeled Monotone Span Programs & `Cslib` Bridge -/

/-- A row-labeled Monotone Span Program `(M_P, label_P)` over `ZMod p` with `n` rows and
`tailDim + 1` columns (Section 3.1, `main.tex:64, 96-99, 114-117`). -/
@[ext] structure LabeledMSP (p : ℕ) (Attr : Type*) (n tailDim : ℕ) where
  /-- The `n × (tailDim + 1)` policy matrix `M_P` modulo `p`. -/
  matrix : Matrix (Fin n) (Fin (tailDim + 1)) (ZMod p)
  /-- Row-labeling function assigning an attribute `label_P[i]` to each row `i`. -/
  label : Fin n → Attr

namespace LabeledMSP

variable {p : ℕ} {Attr : Type*} {n tailDim : ℕ}

/-- The target vector `(1, 0, …, 0) ∈ (ZMod p)^(tailDim + 1)` (Equation (10), `main.tex:116`). -/
@[expose] def target (_ : LabeledMSP p Attr n tailDim) : Fin (tailDim + 1) → ZMod p :=
  Pi.single 0 1

/-- Dot product with `msp.target` extracts the leading coordinate `v 0`. -/
theorem dotProduct_target (msp : LabeledMSP p Attr n tailDim)
    (v : Fin (tailDim + 1) → ZMod p) :
    dotProduct msp.target v = v 0 := by
  rw [target, single_one_dotProduct]

/-- Index subset `I` and reconstruction coefficients `d` witness satisfaction of `msp` by attribute
set `S` when every row in `I` is labeled by an attribute in `S` and
`∑ i ∈ I, d i • M_P[i] = (1, 0, …, 0)` (Equation (10), `main.tex:114-117`). -/
def HasReconstruction (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr)
    (I : Finset (Fin n)) (d : Fin n → ZMod p) : Prop :=
  (∀ i ∈ I, msp.label i ∈ S) ∧ ∑ i ∈ I, d i • msp.matrix i = msp.target

/-- An attribute set `S` satisfies the row-labeled MSP `msp` iff there exist an index set `I`
and coefficients `d` satisfying Equation (10). -/
def Satisfies (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr) : Prop :=
  ∃ I d, msp.HasReconstruction S I d

/-- Characterization of `HasReconstruction`. -/
theorem hasReconstruction_iff (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr)
    (I : Finset (Fin n)) (d : Fin n → ZMod p) :
    msp.HasReconstruction S I d ↔
      (∀ i ∈ I, msp.label i ∈ S) ∧ ∑ i ∈ I, d i • msp.matrix i = msp.target :=
  Iff.rfl

/-- Every row index in a valid reconstruction witness is labeled by an attribute in `S`. -/
theorem HasReconstruction.label_mem {msp : LabeledMSP p Attr n tailDim} {S : Finset Attr}
    {I : Finset (Fin n)} {d : Fin n → ZMod p} (h : msp.HasReconstruction S I d) :
    ∀ i ∈ I, msp.label i ∈ S :=
  h.1

/-- The weighted row sum of a valid reconstruction witness equals `msp.target`. -/
theorem HasReconstruction.sum_eq_target {msp : LabeledMSP p Attr n tailDim} {S : Finset Attr}
    {I : Finset (Fin n)} {d : Fin n → ZMod p} (h : msp.HasReconstruction S I d) :
    ∑ i ∈ I, d i • msp.matrix i = msp.target :=
  h.2

/-- Characterization of `Satisfies`. -/
theorem satisfies_iff (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr) :
    msp.Satisfies S ↔ ∃ I d, msp.HasReconstruction S I d :=
  Iff.rfl

/-- Satisfaction is equivalent to the existence of weights over all rows supported on `S`. -/
theorem satisfies_iff_exists_total (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr) :
    msp.Satisfies S ↔
      ∃ d : Fin n → ZMod p, (∀ i, d i ≠ 0 → msp.label i ∈ S) ∧
        ∑ i : Fin n, d i • msp.matrix i = msp.target := by
  classical
  constructor
  · rintro ⟨I, d, hI, hsum⟩
    refine ⟨fun i => if i ∈ I then d i else 0, ?_, ?_⟩
    · intro i hi
      by_cases hmem : i ∈ I
      · exact hI i hmem
      · simp [hmem] at hi
    · rw [← hsum, ← Finset.sum_subset (Finset.subset_univ I)]
      · exact Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi
        simp [hi]
  · rintro ⟨d, hsupp, hsum⟩
    refine ⟨Finset.univ.filter (fun i => d i ≠ 0), d, ?_, ?_⟩
    · intro i hi
      exact hsupp i (Finset.mem_filter.mp hi).2
    · rw [← hsum]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h0 : d i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]

private theorem sum_subtype_eq_filter {α M : Type*} [Fintype α] [AddCommMonoid M]
    (q : α → Prop) [DecidablePred q] (f : α → M) :
    ∑ x : { a : α // q a }, f x.1 = ∑ a ∈ Finset.univ.filter q, f a := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter q) f]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl

/-- Canonical conversion of a row-labeled MSP `LabeledMSP` to the upstream
`Cslib.Circuits.MonotoneSpanProgram` carrier, grouping rows by their attribute label. -/
@[expose] noncomputable def toMonotoneSpanProgram [DecidableEq Attr]
    (msp : LabeledMSP p Attr n tailDim) :
    Cslib.Circuits.MonotoneSpanProgram (ZMod p) Attr where
  tailDim := tailDim
  rowDim a := Fintype.card { i : Fin n // msp.label i = a }
  matrix a r := msp.matrix ((Fintype.equivFin { i : Fin n // msp.label i = a }).symm r).1

/-- Row-labeled MSP satisfaction (Equation (10)) coincides with upstream
`Cslib.Circuits.MonotoneSpanProgram.Accepts`. -/
theorem satisfies_iff_mspAccepts [Fact p.Prime] [DecidableEq Attr]
    (msp : LabeledMSP p Attr n tailDim) (S : Finset Attr) :
    msp.Satisfies S ↔ msp.toMonotoneSpanProgram.Accepts S := by
  classical
  rw [satisfies_iff_exists_total, Cslib.Circuits.MonotoneSpanProgram.accepts_iff_exists_vecMul]
  have htarget : msp.toMonotoneSpanProgram.target = msp.target := rfl
  rw [htarget]
  constructor
  · rintro ⟨d, hsupp, hsum⟩
    refine ⟨fun a r =>
      d ((Fintype.equivFin { i : Fin n // msp.label i = a.1 }).symm r).1, ?_⟩
    have hinner : ∀ a : S,
        Matrix.vecMul
          (fun r : Fin (msp.toMonotoneSpanProgram.rowDim a.1) =>
            d ((Fintype.equivFin { i : Fin n // msp.label i = a.1 }).symm r).1)
          (msp.toMonotoneSpanProgram.matrix a.1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a.1), d i • msp.matrix i := by
      intro a
      rw [Matrix.vecMul_eq_sum]
      let e := Fintype.equivFin { i : Fin n // msp.label i = a.1 }
      have h1 :
          ∑ r : Fin (Fintype.card { i : Fin n // msp.label i = a.1 }),
              d (e.symm r).1 • msp.matrix (e.symm r).1 =
          ∑ x : { i : Fin n // msp.label i = a.1 }, d x.1 • msp.matrix x.1 :=
        Equiv.sum_comp e.symm (fun x => d x.1 • msp.matrix x.1)
      have h2 :
          ∑ x : { i : Fin n // msp.label i = a.1 }, d x.1 • msp.matrix x.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a.1),
            d i • msp.matrix i :=
        sum_subtype_eq_filter (fun i : Fin n => msp.label i = a.1) (fun i => d i • msp.matrix i)
      exact h1.trans h2
    simp_rw [hinner]
    change (∑ a : S,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a.1),
        d i • (fun j => msp.matrix i j)) = msp.target
    rw [Finset.sum_coe_sort S (fun a =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a),
        d i • (fun j => msp.matrix i j))]
    rw [← Finset.sum_biUnion]
    · rw [← hsum]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hnot : msp.label i ∉ S := by
        intro hmem
        exact hi (Finset.mem_biUnion.mpr ⟨msp.label i, hmem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
      have h0 : d i = 0 := by
        by_contra hne
        exact hnot (hsupp i hne)
      simp [h0]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun i hia hib => ?_
      exact hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  · rintro ⟨w, hw⟩
    let d : Fin n → ZMod p := fun i =>
      if h : msp.label i ∈ S then
        w ⟨msp.label i, h⟩
          (Fintype.equivFin { j : Fin n // msp.label j = msp.label i } ⟨i, rfl⟩)
      else 0
    refine ⟨d, ?_, ?_⟩
    · intro i hi
      by_contra hnot
      simp [d, hnot] at hi
    · rw [← hw]
      have hinner : ∀ a : S,
          Matrix.vecMul (w a) (msp.toMonotoneSpanProgram.matrix a.1) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a.1), d i • msp.matrix i := by
        rintro ⟨a, ha⟩
        rw [Matrix.vecMul_eq_sum]
        let e := Fintype.equivFin { i : Fin n // msp.label i = a }
        have h1 :
            ∑ r : Fin (Fintype.card { i : Fin n // msp.label i = a }),
                w ⟨a, ha⟩ r • msp.matrix (e.symm r).1 =
            ∑ x : { i : Fin n // msp.label i = a }, w ⟨a, ha⟩ (e x) • msp.matrix x.1 := by
          have := Equiv.sum_comp e.symm (fun x => w ⟨a, ha⟩ (e x) • msp.matrix x.1)
          simpa using this
        have h2 :
            ∑ x : { i : Fin n // msp.label i = a }, w ⟨a, ha⟩ (e x) • msp.matrix x.1 =
            ∑ x : { i : Fin n // msp.label i = a }, d x.1 • msp.matrix x.1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rcases x with ⟨i, hi⟩
          dsimp only [d, e]
          cases hi
          simp [ha]
        have h3 :
            ∑ x : { i : Fin n // msp.label i = a }, d x.1 • msp.matrix x.1 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a),
              d i • msp.matrix i :=
          sum_subtype_eq_filter (fun i : Fin n => msp.label i = a) (fun i => d i • msp.matrix i)
        exact (h1.trans h2).trans h3
      simp_rw [hinner]
      change (∑ i : Fin n, d i • (fun j => msp.matrix i j)) =
        ∑ a : S, ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a.1),
          d i • (fun j => msp.matrix i j)
      rw [Finset.sum_coe_sort S (fun a =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => msp.label i = a),
          d i • (fun j => msp.matrix i j))]
      rw [← Finset.sum_biUnion]
      · refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have hnot : msp.label i ∉ S := by
          intro hmem
          exact hi (Finset.mem_biUnion.mpr ⟨msp.label i, hmem,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
        simp [d, hnot]
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun i hia hib => ?_
        exact hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)

/-- Satisfaction of a row-labeled MSP is monotone in the attribute set `S`. -/
theorem satisfies_mono [Fact p.Prime] (msp : LabeledMSP p Attr n tailDim) :
    Monotone msp.Satisfies := by
  classical
  intro S T hST hS
  rw [satisfies_iff_mspAccepts] at hS ⊢
  exact msp.toMonotoneSpanProgram.accepts_mono hST hS

/-- The empty attribute set never satisfies a row-labeled MSP over `ZMod p` for prime `p`. -/
theorem not_satisfies_empty [Fact p.Prime] (msp : LabeledMSP p Attr n tailDim) :
    ¬ msp.Satisfies ∅ := by
  classical
  rw [satisfies_iff_mspAccepts]
  exact msp.toMonotoneSpanProgram.not_accepts_empty

/-- For every unauthorized attribute set `S` (`¬ msp.Satisfies S`), there exists a column vector
`u : Fin (tailDim + 1) → ZMod p` with `u 0 = 1` orthogonal to every row labeled in `S`. -/
theorem exists_nullVector_of_not_satisfies [Fact p.Prime]
    (msp : LabeledMSP p Attr n tailDim) {S : Finset Attr} (hS : ¬ msp.Satisfies S) :
    ∃ u : Fin (tailDim + 1) → ZMod p,
      u 0 = 1 ∧ ∀ i : Fin n, msp.label i ∈ S → dotProduct (msp.matrix i) u = 0 := by
  classical
  rw [satisfies_iff_mspAccepts] at hS
  obtain ⟨u, hu0, hunull⟩ := msp.toMonotoneSpanProgram.exists_nullVector_of_not_accepts hS
  refine ⟨u, hu0, fun i hi => ?_⟩
  have hrow := congrFun (hunull (msp.label i) hi)
    (Fintype.equivFin { j : Fin n // msp.label j = msp.label i } ⟨i, rfl⟩)
  change dotProduct
    (msp.matrix ((Fintype.equivFin { j : Fin n // msp.label j = msp.label i }).symm
      (Fintype.equivFin { j : Fin n // msp.label j = msp.label i } ⟨i, rfl⟩)).1) u = 0 at hrow
  simpa only [Equiv.symm_apply_apply] using hrow

/-- Sufficient certificate of non-satisfaction: a vector `u` with `u 0 = 1` orthogonal to all
rows labeled in `S` witnesses `¬ msp.Satisfies S`. -/
theorem not_satisfies_of_exists_nullVector [Fact p.Prime]
    (msp : LabeledMSP p Attr n tailDim) {S : Finset Attr}
    (u : Fin (tailDim + 1) → ZMod p) (hu0 : u 0 = 1)
    (hu : ∀ i : Fin n, msp.label i ∈ S → dotProduct (msp.matrix i) u = 0) :
    ¬ msp.Satisfies S := by
  rintro ⟨I, d, hI, hsum⟩
  have h0 : dotProduct msp.target u = 0 := by
    rw [← hsum, sum_dotProduct]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [smul_dotProduct, hu i (hI i hi), smul_zero]
  rw [target, single_one_dotProduct, hu0] at h0
  exact one_ne_zero h0

end LabeledMSP

/-! ### Section 3.1 (`main.tex:64`): Lewko–Waters Boolean Formula to `{0, 1, -1}`-MSP -/

/-- A monotone Boolean access formula built from attributes, `AND`, and `OR` gates
(Section 3.1, `main.tex:64`). -/
inductive MonotoneFormula (Attr : Type*) where
  /-- Leaf attribute check. -/
  | attr (a : Attr)
  /-- Conjunction (`AND`) gate. -/
  | and (φ ψ : MonotoneFormula Attr)
  /-- Disjunction (`OR`) gate. -/
  | or (φ ψ : MonotoneFormula Attr)

namespace MonotoneFormula

variable {Attr : Type*}

/-- Semantics of a monotone Boolean access formula on an attribute set `S`. -/
@[expose] def eval (S : Finset Attr) : MonotoneFormula Attr → Prop
  | .attr a => a ∈ S
  | .and φ ψ => φ.eval S ∧ ψ.eval S
  | .or φ ψ => φ.eval S ∨ ψ.eval S

/-- Leaf evaluation lemma for `MonotoneFormula.eval`. -/
theorem eval_attr (S : Finset Attr) (a : Attr) :
    (MonotoneFormula.attr a).eval S ↔ a ∈ S :=
  Iff.rfl

/-- Conjunction evaluation lemma for `MonotoneFormula.eval`. -/
theorem eval_and (S : Finset Attr) (φ ψ : MonotoneFormula Attr) :
    (φ.and ψ).eval S ↔ φ.eval S ∧ ψ.eval S :=
  Iff.rfl

/-- Disjunction evaluation lemma for `MonotoneFormula.eval`. -/
theorem eval_or (S : Finset Attr) (φ ψ : MonotoneFormula Attr) :
    (φ.or ψ).eval S ↔ φ.eval S ∨ ψ.eval S :=
  Iff.rfl

/-- Number of rows in the compiled MSP matrix. -/
@[expose] def numRows : MonotoneFormula Attr → ℕ
  | .attr _ => 1
  | .and φ ψ => φ.numRows + ψ.numRows
  | .or φ ψ => φ.numRows + ψ.numRows

/-- Number of auxiliary columns (beyond column `0`) in the compiled MSP matrix. -/
@[expose] def tailDim : MonotoneFormula Attr → ℕ
  | .attr _ => 0
  | .and φ ψ => φ.tailDim + ψ.tailDim + 1
  | .or φ ψ => φ.tailDim + ψ.tailDim

/-- Helper for `AND` gate compilation: places `φ` in columns `(0, left, new)` with column `0`
copied into the new column, and `ψ` in columns `(right, new)` with column `0` negated into the
new column. -/
private def andMSP {p n₁ n₂ t₁ t₂ : ℕ}
    (M₁ : LabeledMSP p Attr n₁ t₁) (M₂ : LabeledMSP p Attr n₂ t₂) :
    LabeledMSP p Attr (n₁ + n₂) (t₁ + t₂ + 1) where
  matrix := fun i j =>
    Fin.addCases
      (fun i₁ =>
        Fin.cases (M₁.matrix i₁ 0)
          (fun j' =>
            Fin.addCases
              (fun j₁₂ =>
                Fin.addCases
                  (fun j₁ => M₁.matrix i₁ j₁.succ)
                  (fun _ => 0) j₁₂)
              (fun _ => M₁.matrix i₁ 0) j') j)
      (fun i₂ =>
        Fin.cases 0
          (fun j' =>
            Fin.addCases
              (fun j₁₂ =>
                Fin.addCases
                  (fun _ => 0)
                  (fun j₂ => M₂.matrix i₂ j₂.succ) j₁₂)
              (fun _ => -M₂.matrix i₂ 0) j') j) i
  label := Fin.addCases M₁.label M₂.label

/-- Helper for `OR` gate compilation: stacks `φ` and `ψ` sharing column `0` and using disjoint
auxiliary columns. -/
private def orMSP {p n₁ n₂ t₁ t₂ : ℕ}
    (M₁ : LabeledMSP p Attr n₁ t₁) (M₂ : LabeledMSP p Attr n₂ t₂) :
    LabeledMSP p Attr (n₁ + n₂) (t₁ + t₂) where
  matrix := fun i j =>
    Fin.addCases
      (fun i₁ =>
        Fin.cases (M₁.matrix i₁ 0)
          (fun j' =>
            Fin.addCases (fun j₁ => M₁.matrix i₁ j₁.succ) (fun _ => 0) j') j)
      (fun i₂ =>
        Fin.cases (M₂.matrix i₂ 0)
          (fun j' =>
            Fin.addCases (fun _ => 0) (fun j₂ => M₂.matrix i₂ j₂.succ) j') j) i
  label := Fin.addCases M₁.label M₂.label

/-- Compilation of a monotone Boolean access formula into a `{0, 1, -1}`-valued row-labeled MSP
(after Lewko–Waters [Lewko2011], Appendix G; Section 3.1, `main.tex:64`). -/
def toLabeledMSP (p : ℕ) : (φ : MonotoneFormula Attr) → LabeledMSP p Attr φ.numRows φ.tailDim
  | .attr a => ⟨fun _ _ => 1, fun _ => a⟩
  | .and φ ψ => andMSP (φ.toLabeledMSP p) (ψ.toLabeledMSP p)
  | .or φ ψ => orMSP (φ.toLabeledMSP p) (ψ.toLabeledMSP p)

/-- Every entry of the compiled MSP matrix lies in `{0, 1, -1}` (Section 3.1, `main.tex:64`). -/
theorem toLabeledMSP_entries (p : ℕ) (φ : MonotoneFormula Attr)
    (i : Fin φ.numRows) (j : Fin (φ.tailDim + 1)) :
    (φ.toLabeledMSP p).matrix i j = 0 ∨
      (φ.toLabeledMSP p).matrix i j = 1 ∨
      (φ.toLabeledMSP p).matrix i j = -1 := by
  induction φ with
  | attr a => exact Or.inr (Or.inl rfl)
  | and φ ψ ih₁ ih₂ =>
      dsimp only [toLabeledMSP, andMSP, numRows, tailDim] at i j ⊢
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simp only [Fin.addCases_left]
        refine Fin.cases (by simpa only [Fin.cases_zero] using ih₁ i₁ 0) (fun j' => ?_) j
        refine Fin.addCases (fun j₁₂ => ?_) (fun _ => ?_) j'
        · refine Fin.addCases (fun j₁ => ?_) (fun _ => ?_) j₁₂
          · simpa only [Fin.cases_succ, Fin.addCases_left] using ih₁ i₁ j₁.succ
          · exact Or.inl (by simp only [Fin.cases_succ, Fin.addCases_left, Fin.addCases_right])
        · simpa only [Fin.cases_succ, Fin.addCases_right] using ih₁ i₁ 0
      · simp only [Fin.addCases_right]
        refine Fin.cases (Or.inl (by simp only [Fin.cases_zero])) (fun j' => ?_) j
        refine Fin.addCases (fun j₁₂ => ?_) (fun _ => ?_) j'
        · refine Fin.addCases (fun _ => ?_) (fun j₂ => ?_) j₁₂
          · exact Or.inl (by simp only [Fin.cases_succ, Fin.addCases_left])
          · simpa only [Fin.cases_succ, Fin.addCases_left, Fin.addCases_right] using ih₂ i₂ j₂.succ
        · rcases ih₂ i₂ 0 with h | h | h
          · exact Or.inl (by simp only [Fin.cases_succ, Fin.addCases_right, h, neg_zero])
          · exact Or.inr (Or.inr (by simp only [Fin.cases_succ, Fin.addCases_right, h]))
          · exact Or.inr (Or.inl (by simp only [Fin.cases_succ, Fin.addCases_right, h, neg_neg]))
  | or φ ψ ih₁ ih₂ =>
      dsimp only [toLabeledMSP, orMSP, numRows, tailDim] at i j ⊢
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simp only [Fin.addCases_left]
        refine Fin.cases (by simpa only [Fin.cases_zero] using ih₁ i₁ 0) (fun j' => ?_) j
        refine Fin.addCases (fun j₁ => ?_) (fun _ => ?_) j'
        · simpa only [Fin.cases_succ, Fin.addCases_left] using ih₁ i₁ j₁.succ
        · exact Or.inl (by simp only [Fin.cases_succ, Fin.addCases_right])
      · simp only [Fin.addCases_right]
        refine Fin.cases (by simpa only [Fin.cases_zero] using ih₂ i₂ 0) (fun j' => ?_) j
        refine Fin.addCases (fun _ => ?_) (fun j₂ => ?_) j'
        · exact Or.inl (by simp only [Fin.cases_succ, Fin.addCases_left])
        · simpa only [Fin.cases_succ, Fin.addCases_right] using ih₂ i₂ j₂.succ

private theorem andMSP_satisfies_iff {p : ℕ} [Fact p.Prime] {n₁ n₂ t₁ t₂ : ℕ}
    (M₁ : LabeledMSP p Attr n₁ t₁) (M₂ : LabeledMSP p Attr n₂ t₂) (S : Finset Attr) :
    (andMSP M₁ M₂).Satisfies S ↔ M₁.Satisfies S ∧ M₂.Satisfies S := by
  rw [LabeledMSP.satisfies_iff_exists_total, LabeledMSP.satisfies_iff_exists_total,
    LabeledMSP.satisfies_iff_exists_total]
  constructor
  · rintro ⟨d, hsupp, hsum⟩
    let d₁ : Fin n₁ → ZMod p := fun i₁ => d (Fin.castAdd n₂ i₁)
    let d₂ : Fin n₂ → ZMod p := fun i₂ => d (Fin.natAdd n₁ i₂)
    have hsplit : ∀ j,
        (∑ i : Fin (n₁ + n₂), d i • (andMSP M₁ M₂).matrix i) j =
          ∑ i₁ : Fin n₁, d₁ i₁ * (andMSP M₁ M₂).matrix (Fin.castAdd n₂ i₁) j +
          ∑ i₂ : Fin n₂, d₂ i₂ * (andMSP M₁ M₂).matrix (Fin.natAdd n₁ i₂) j := by
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_add, d₁, d₂]
    refine ⟨⟨d₁, fun i₁ hi => by simpa [andMSP] using hsupp (Fin.castAdd n₂ i₁) hi, ?_⟩,
      ⟨d₂, fun i₂ hi => by simpa [andMSP] using hsupp (Fin.natAdd n₁ i₂) hi, ?_⟩⟩
    · ext j
      have hj := congrFun hsum
      refine Fin.cases ?_ (fun j₁ => ?_) j
      · have h0 := hj 0
        rw [hsplit 0] at h0
        simpa [andMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
      · have h1 := hj (Fin.succ (Fin.castAdd 1 (Fin.castAdd t₂ j₁)))
        rw [hsplit] at h1
        simpa [andMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    · ext j
      have hj := congrFun hsum
      refine Fin.cases ?_ (fun j₂ => ?_) j
      · have h0 := hj 0
        have ht := hj (Fin.succ (Fin.natAdd (t₁ + t₂) 0))
        rw [hsplit 0] at h0
        rw [hsplit] at ht
        simp only [andMSP, LabeledMSP.target, Fin.addCases_left, Fin.addCases_right,
          Fin.cases_zero, Fin.cases_succ, Pi.single_eq_same, Pi.single_eq_of_ne
          (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero, mul_neg,
          Finset.sum_neg_distrib] at h0 ht
        have hneg : ∑ i₂ : Fin n₂, d₂ i₂ * M₂.matrix i₂ 0 = 1 := by
          rw [h0] at ht
          exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using ht)).symm
        simpa [LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hneg
      · have h2 := hj (Fin.succ (Fin.castAdd 1 (Fin.natAdd t₁ j₂)))
        rw [hsplit] at h2
        simpa [andMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
  · rintro ⟨⟨d₁, hs₁, hsum₁⟩, ⟨d₂, hs₂, hsum₂⟩⟩
    refine ⟨Fin.addCases d₁ d₂, ?_, ?_⟩
    · intro i hi
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i hi
      · intro h; simpa [andMSP] using hs₁ i₁ (by simpa using h)
      · intro h; simpa [andMSP] using hs₂ i₂ (by simpa using h)
    · ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right]
      refine Fin.cases ?_ (fun j' => ?_) j
      · have h1 := congrFun hsum₁ 0
        simpa [andMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
      · refine Fin.addCases (fun j₁₂ => ?_) (fun k => ?_) j'
        · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j₁₂
          · have h1 := congrFun hsum₁ j₁.succ
            simpa [andMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using h1
          · have h2 := congrFun hsum₂ j₂.succ
            simpa [andMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using h2
        · have h1 := congrFun hsum₁ 0
          have h2 := congrFun hsum₂ 0
          simp only [LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same] at h1 h2
          simp only [andMSP, LabeledMSP.target, Fin.addCases_left, Fin.addCases_right,
            Fin.cases_succ, mul_neg, Finset.sum_neg_distrib, h1, h2, add_neg_cancel,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _)]

private theorem orMSP_satisfies_iff {p : ℕ} [Fact p.Prime] {n₁ n₂ t₁ t₂ : ℕ}
    (M₁ : LabeledMSP p Attr n₁ t₁) (M₂ : LabeledMSP p Attr n₂ t₂) (S : Finset Attr) :
    (orMSP M₁ M₂).Satisfies S ↔ M₁.Satisfies S ∨ M₂.Satisfies S := by
  rw [LabeledMSP.satisfies_iff_exists_total, LabeledMSP.satisfies_iff_exists_total,
    LabeledMSP.satisfies_iff_exists_total]
  constructor
  · rintro ⟨d, hsupp, hsum⟩
    let d₁ : Fin n₁ → ZMod p := fun i₁ => d (Fin.castAdd n₂ i₁)
    let d₂ : Fin n₂ → ZMod p := fun i₂ => d (Fin.natAdd n₁ i₂)
    set α : ZMod p := ∑ i₁ : Fin n₁, d₁ i₁ * M₁.matrix i₁ 0
    set β : ZMod p := ∑ i₂ : Fin n₂, d₂ i₂ * M₂.matrix i₂ 0
    have hαβ : α + β = 1 := by
      have h0 := congrFun hsum 0
      simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_add, d₁, d₂, α, β] using h0
    by_cases hα : α ≠ 0
    · left
      refine ⟨fun i₁ => α⁻¹ * d₁ i₁, fun i₁ hi => ?_, ?_⟩
      · have hd : d₁ i₁ ≠ 0 := fun h0 => hi (by simp [h0])
        simpa [orMSP] using hsupp (Fin.castAdd n₂ i₁) hd
      · ext j
        refine Fin.cases ?_ (fun j₁ => ?_) j
        · simp only [LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, mul_assoc, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hα
        · have hj := congrFun hsum (Fin.succ (Fin.castAdd t₂ j₁))
          have hj' : ∑ i₁ : Fin n₁, d₁ i₁ * M₁.matrix i₁ j₁.succ = 0 := by
            simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Fin.sum_univ_add, d₁] using hj
          simp only [LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_assoc, ← Finset.mul_sum, hj', mul_zero]
    · push Not at hα
      have hβ : β = 1 := by simpa [hα] using hαβ
      right
      refine ⟨d₂, fun i₂ hi => by simpa [orMSP] using hsupp (Fin.natAdd n₁ i₂) hi, ?_⟩
      ext j
      refine Fin.cases ?_ (fun j₂ => ?_) j
      · simpa [LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, β] using hβ
      · have hj := congrFun hsum (Fin.succ (Fin.natAdd t₁ j₂))
        simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_add, d₂] using hj
  · rintro (⟨d₁, hs₁, hsum₁⟩ | ⟨d₂, hs₂, hsum₂⟩)
    · refine ⟨Fin.addCases d₁ 0, ?_, ?_⟩
      · intro i hi
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i hi
        · intro h; simpa [orMSP] using hs₁ i₁ (by simpa using h)
        · intro h; simp at h
      · ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_add,
          Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          add_zero]
        refine Fin.cases ?_ (fun j' => ?_) j
        · have h0 := congrFun hsum₁ 0
          simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
        · refine Fin.addCases (fun j₁ => ?_) (fun _ => ?_) j'
          · have hj := congrFun hsum₁ j₁.succ
            simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using hj
          · simp [orMSP, LabeledMSP.target]
    · refine ⟨Fin.addCases 0 d₂, ?_, ?_⟩
      · intro i hi
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i hi
        · intro h; simp at h
        · intro h; simpa [orMSP] using hs₂ i₂ (by simpa using h)
      · ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_add,
          Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add]
        refine Fin.cases ?_ (fun j' => ?_) j
        · have h0 := congrFun hsum₂ 0
          simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
        · refine Fin.addCases (fun _ => ?_) (fun j₂ => ?_) j'
          · simp [orMSP, LabeledMSP.target]
          · have hj := congrFun hsum₂ j₂.succ
            simpa [orMSP, LabeledMSP.target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using hj

/-- Exact soundness and completeness of Lewko–Waters Boolean-formula-to-MSP compilation
(Section 3.1, `main.tex:64`). -/
theorem toLabeledMSP_satisfies_iff {p : ℕ} [Fact p.Prime] (φ : MonotoneFormula Attr)
    (S : Finset Attr) :
    (φ.toLabeledMSP p).Satisfies S ↔ φ.eval S := by
  induction φ with
  | attr a =>
      dsimp only [toLabeledMSP, eval, numRows, tailDim]
      rw [LabeledMSP.satisfies_iff_exists_total]
      constructor
      · rintro ⟨d, hsupp, hsum⟩
        have h0 : d 0 = 1 := by
          have := congrFun hsum 0
          simpa [LabeledMSP.target] using this
        have hne : d 0 ≠ 0 := by rw [h0]; exact one_ne_zero
        exact hsupp 0 hne
      · intro ha
        refine ⟨fun _ => 1, fun _ _ => ha, ?_⟩
        ext j
        fin_cases j
        simp [LabeledMSP.target]
  | and φ ψ ih₁ ih₂ =>
      dsimp only [toLabeledMSP, eval, numRows, tailDim]
      rw [andMSP_satisfies_iff, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
      dsimp only [toLabeledMSP, eval, numRows, tailDim]
      rw [orMSP_satisfies_iff, ih₁, ih₂]

end MonotoneFormula

/-! ### Section 3.1 (Equations 2–11) & Section 4.3: Waters' CP-ABKEM and CP-ABKEM* -/

/-- Master public key `mpk = (mpk₁, mpk₂) = (b • g₁, a • e(g₁, g₂))`
(Section 3.1, Equation (2), `main.tex:77`). -/
@[ext] structure MasterPublicKey (G₁ GT : Type*) where
  /-- First component `mpk₁ = g₁ ^ b` (written `b • g₁`). -/
  mpk₁ : G₁
  /-- Second component `mpk₂ = e(g₁, g₂) ^ a` (written `a • e(g₁, g₂)`). -/
  mpk₂ : GT

/-- Master secret key `msk = g₁ ^ a` (written `a • g₁`)
(Section 3.1, Equation (3), `main.tex:80`). -/
@[ext] structure MasterSecretKey (G₁ : Type*) where
  /-- The master secret element `a • g₁`. -/
  msk : G₁

/-- User secret key `sk_S = (x₁, x₂, {sk_s}_{s ∈ S})` for an attribute set `S`
(Section 3.1, Equations (4)–(5), `main.tex:85-94`). -/
structure UserSecretKey (G₁ G₂ Attr : Type*) where
  /-- The user's attribute set `S`. -/
  attrs : Finset Attr
  /-- First key component `x₁ = msk + r • mpk₁ = (a + b * r) • g₁`. -/
  x₁ : G₁
  /-- Second key component `x₂ = r • g₂`. -/
  x₂ : G₂
  /-- Per-attribute secret key components `sk_s = r • H(s)` for `s ∈ S`. -/
  skAttr : (a : Attr) → a ∈ attrs → G₁

/-- Extensionality lemma for `UserSecretKey` when attribute sets and all components agree. -/
theorem UserSecretKey.ext_of_attrs_eq {G₁ G₂ Attr : Type*}
    {k₁ k₂ : UserSecretKey G₁ G₂ Attr}
    (hattrs : k₁.attrs = k₂.attrs) (hx₁ : k₁.x₁ = k₂.x₁) (hx₂ : k₁.x₂ = k₂.x₂)
    (hsk : ∀ a (h₁ : a ∈ k₁.attrs) (h₂ : a ∈ k₂.attrs), k₁.skAttr a h₁ = k₂.skAttr a h₂) :
    k₁ = k₂ := by
  cases k₁; cases k₂
  dsimp only at hattrs hx₁ hx₂ hsk
  subst hattrs; subst hx₁; subst hx₂
  congr 1
  funext a h
  exact hsk a h h

/-- Ciphertext `C_P = (z, c₁, …, c_n)` encapsulating a symmetric key under an `n`-row MSP
(Section 3.1, Equations (7)–(9), `main.tex:100-111`). -/
@[ext] structure Ciphertext (G₁ G₂ : Type*) (n : ℕ) where
  /-- Ephemeral element `z = s • g₂`. -/
  z : G₂
  /-- First per-row ciphertext components `c_{i,1} = μ_i • mpk₁ - r_i • H(label[i])`. -/
  c₁ : Fin n → G₁
  /-- Second per-row ciphertext components `c_{i,2} = r_i • g₂`. -/
  c₂ : Fin n → G₂

/-- Output `(K, C_P)` of Waters' `KeyEncap` algorithm (Section 3.1, `main.tex:96-112`). -/
@[ext] structure EncapResult (G₁ G₂ GT : Type*) (n : ℕ) where
  /-- Encapsulated symmetric key `K = s • mpk₂ = (a * s) • e(g₁, g₂)`. -/
  key : GT
  /-- Encapsulation ciphertext `C_P`. -/
  ciphertext : Ciphertext G₁ G₂ n

/-- Output `(K, C_P, s)` of the paper's modified `KeyEncap*` algorithm (`CP-ABKEM*`),
which additionally returns the ephemeral secret `s` (Section 4.3, `main.tex:157-163`). -/
@[ext] structure EncapStarResult (p : ℕ) (G₁ G₂ GT : Type*) (n : ℕ) where
  /-- Encapsulated symmetric key `K = s • mpk₂`. -/
  key : GT
  /-- Encapsulation ciphertext `C_P`. -/
  ciphertext : Ciphertext G₁ G₂ n
  /-- Retained ephemeral secret scalar `s ∈ ZMod p`. -/
  secret : ZMod p

section WatersAlgorithms

variable {p : ℕ} {G₁ G₂ GT Attr : Type*}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]

/-- `Setup(params; a, b) → (mpk, msk)` (Section 3.1, Equations (2)–(3), `main.tex:75-83`):
sets `mpk = (b • g₁, a • e(g₁, g₂))` and `msk = a • g₁`. -/
@[expose] def setup (params : BilinearPairingParams p G₁ G₂ GT Attr) (a b : ZMod p) :
    MasterPublicKey G₁ GT × MasterSecretKey G₁ :=
  (⟨b • params.g₁, a • params.gT⟩, ⟨a • params.g₁⟩)

/-- First master public key component `mpk₁ = b • g₁` (Equation (2), `main.tex:77`). -/
@[simp] theorem setup_mpk₁ (params : BilinearPairingParams p G₁ G₂ GT Attr) (a b : ZMod p) :
    (setup params a b).1.mpk₁ = b • params.g₁ :=
  rfl

/-- Second master public key component `mpk₂ = a • g_T` (Equation (2), `main.tex:77`). -/
@[simp] theorem setup_mpk₂ (params : BilinearPairingParams p G₁ G₂ GT Attr) (a b : ZMod p) :
    (setup params a b).1.mpk₂ = a • params.gT :=
  rfl

/-- Master secret key component `msk = a • g₁` (Equation (3), `main.tex:80`). -/
@[simp] theorem setup_msk (params : BilinearPairingParams p G₁ G₂ GT Attr) (a b : ZMod p) :
    (setup params a b).2.msk = a • params.g₁ :=
  rfl

/-- `KeyGen(params, mpk, msk, S; r) → sk_S` (Section 3.1, Equations (4)–(5), `main.tex:85-94`):
sets `x₁ = msk + r • mpk₁`, `x₂ = r • g₂`, and `sk_s = r • H(s)` for each `s ∈ S`. -/
@[expose] def keyGen (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msk : MasterSecretKey G₁)
    (S : Finset Attr) (r : ZMod p) : UserSecretKey G₁ G₂ Attr where
  attrs := S
  x₁ := msk.msk + r • mpk.mpk₁
  x₂ := r • params.g₂
  skAttr a _ := r • params.hash a

/-- Attribute set projection of `keyGen`. -/
@[simp] theorem keyGen_attrs (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msk : MasterSecretKey G₁) (S : Finset Attr) (r : ZMod p) :
    (keyGen params mpk msk S r).attrs = S :=
  rfl

/-- First secret key component `x₁` of `keyGen`. -/
@[simp] theorem keyGen_x₁ (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msk : MasterSecretKey G₁) (S : Finset Attr) (r : ZMod p) :
    (keyGen params mpk msk S r).x₁ = msk.msk + r • mpk.mpk₁ :=
  rfl

/-- Second secret key component `x₂ = r • g₂` of `keyGen`. -/
@[simp] theorem keyGen_x₂ (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msk : MasterSecretKey G₁) (S : Finset Attr) (r : ZMod p) :
    (keyGen params mpk msk S r).x₂ = r • params.g₂ :=
  rfl

/-- Per-attribute secret key component `sk_a = r • H(a)` of `keyGen`. -/
@[simp] theorem keyGen_skAttr (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msk : MasterSecretKey G₁) (S : Finset Attr) (r : ZMod p)
    (a : Attr) (ha : a ∈ S) :
    (keyGen params mpk msk S r).skAttr a ha = r • params.hash a :=
  rfl

/-- Linear secret-sharing vector `μ = M_P · (s, v₂, …, v_m) mod p`
(Section 3.1, Equation (6), `main.tex:98`). -/
@[expose] def shareVector {n tailDim : ℕ} (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) : Fin n → ZMod p :=
  Matrix.mulVec msp.matrix (Fin.cons s v)

/-- Coordinate formula for the linear share vector `μ_i = M_P[i] · (s, v)`. -/
theorem shareVector_eq_dotProduct {n tailDim : ℕ} (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (i : Fin n) :
    shareVector msp s v i = dotProduct (msp.matrix i) (Fin.cons s v) :=
  rfl

/-- Expansion of `shareVector msp s v i` into its secret term and auxiliary terms. -/
theorem shareVector_eq_add_sum {n tailDim : ℕ} (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (i : Fin n) :
    shareVector msp s v i =
      msp.matrix i 0 * s + ∑ j : Fin tailDim, msp.matrix i j.succ * v j := by
  rw [shareVector_eq_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- `KeyEncap*(params, mpk, MSP; s, v, rVec) → (K, C_P, s)` (Section 3.1, Equations (6)–(9),
and Section 4.3, `main.tex:96-112, 161`). -/
@[expose] def keyEncapStar {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    EncapStarResult p G₁ G₂ GT n :=
  let μ := shareVector msp s v
  { key := s • mpk.mpk₂
    ciphertext :=
      { z := s • params.g₂
        c₁ := fun i => μ i • mpk.mpk₁ - rVec i • params.hash (msp.label i)
        c₂ := fun i => rVec i • params.g₂ }
    secret := s }

/-- Encapsulated key projection of `keyEncapStar`. -/
@[simp] theorem keyEncapStar_key {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    (keyEncapStar params mpk msp s v rVec).key = s • mpk.mpk₂ :=
  rfl

/-- Retained ephemeral secret projection of `keyEncapStar`. -/
@[simp] theorem keyEncapStar_secret {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    (keyEncapStar params mpk msp s v rVec).secret = s :=
  rfl

/-- Ciphertext `z` component of `keyEncapStar`. -/
@[simp] theorem keyEncapStar_ciphertext_z {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    (keyEncapStar params mpk msp s v rVec).ciphertext.z = s • params.g₂ :=
  rfl

/-- Ciphertext `c₁` component of `keyEncapStar`. -/
@[simp] theorem keyEncapStar_ciphertext_c₁ {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) (i : Fin n) :
    (keyEncapStar params mpk msp s v rVec).ciphertext.c₁ i =
      shareVector msp s v i • mpk.mpk₁ - rVec i • params.hash (msp.label i) :=
  rfl

/-- Ciphertext `c₂` component of `keyEncapStar`. -/
@[simp] theorem keyEncapStar_ciphertext_c₂ {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) (i : Fin n) :
    (keyEncapStar params mpk msp s v rVec).ciphertext.c₂ i = rVec i • params.g₂ :=
  rfl

/-- Original Waters `KeyEncap(params, mpk, MSP; s, v, rVec) → (K, C_P)`
(Section 3.1, Equations (6)–(9), `main.tex:96-112`), obtained from `keyEncapStar` by
discarding `s`. -/
@[expose] def keyEncap {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    EncapResult G₁ G₂ GT n :=
  let res := keyEncapStar params mpk msp s v rVec
  ⟨res.key, res.ciphertext⟩

/-- Explicit decapsulation computation `KeyDecap` given an MSP reconstruction witness `(I, d)`
(Section 3.1, Equation (11), `main.tex:118-122`): computes
`w = ∑ i ∈ I, d_i • c_{i,1}` and
`K = e(x₁, z) - (e(w, x₂) + ∑ i ∈ I, e(sk_{label[i]}, d_i • c_{i,2}))`. -/
@[expose] def keyDecapWithWitness {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) (ct : Ciphertext G₁ G₂ n)
    (sk : UserSecretKey G₁ G₂ Attr) (I : Finset (Fin n)) (d : Fin n → ZMod p)
    (hI : ∀ i ∈ I, msp.label i ∈ sk.attrs) : GT :=
  let w : G₁ := ∑ i ∈ I, d i • ct.c₁ i
  params.pair sk.x₁ ct.z -
    (params.pair w sk.x₂ +
      ∑ i : I, params.pair (sk.skAttr (msp.label i.1) (hI i.1 i.2)) (d i.1 • ct.c₂ i.1))

/-- Pairing-formula expansion of `keyDecapWithWitness` (Equation (11), `main.tex:120`). -/
theorem keyDecapWithWitness_eq_sub {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) (ct : Ciphertext G₁ G₂ n)
    (sk : UserSecretKey G₁ G₂ Attr) (I : Finset (Fin n)) (d : Fin n → ZMod p)
    (hI : ∀ i ∈ I, msp.label i ∈ sk.attrs) :
    keyDecapWithWitness params msp ct sk I d hI =
      params.pair sk.x₁ ct.z -
        (params.pair (∑ i ∈ I, d i • ct.c₁ i) sk.x₂ +
          ∑ i : I, params.pair (sk.skAttr (msp.label i.1) (hI i.1 i.2)) (d i.1 • ct.c₂ i.1)) :=
  rfl

/-- Full `KeyDecap(params, MSP, C_P, S, sk_S) → Option GT` returning `some K` when `sk.attrs`
satisfies `msp` and `none` (`⊥`) otherwise (Section 3.1, `main.tex:114-123`). -/
noncomputable def keyDecap {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) (ct : Ciphertext G₁ G₂ n)
    (sk : UserSecretKey G₁ G₂ Attr) : Option GT := by
  classical
  exact if h : msp.Satisfies sk.attrs then
    let I := Classical.choose h
    let hd := Classical.choose_spec h
    let d := Classical.choose hd
    let hrec := Classical.choose_spec hd
    some (keyDecapWithWitness params msp ct sk I d hrec.1)
  else
    none

/-- When `sk.attrs` satisfies `msp`, `keyDecap` evaluates `keyDecapWithWitness` at a valid
reconstruction witness `(I, d)`. -/
theorem keyDecap_exists_witness_of_satisfies {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) (ct : Ciphertext G₁ G₂ n)
    (sk : UserSecretKey G₁ G₂ Attr) (hS : msp.Satisfies sk.attrs) :
    ∃ (I : Finset (Fin n)) (d : Fin n → ZMod p) (hrec : msp.HasReconstruction sk.attrs I d),
      keyDecap params msp ct sk =
        some (keyDecapWithWitness params msp ct sk I d hrec.label_mem) := by
  classical
  refine ⟨Classical.choose hS, Classical.choose (Classical.choose_spec hS),
    Classical.choose_spec (Classical.choose_spec hS), ?_⟩
  simp only [keyDecap, hS, ↓reduceDIte]

/-- **Rejection of Unauthorized Users** (Section 3.1, `main.tex:114`): whenever `¬ msp.Satisfies
sk.attrs`, `keyDecap` returns `none` (`⊥`). -/
theorem keyDecap_eq_none_of_not_satisfies {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim) (ct : Ciphertext G₁ G₂ n)
    (sk : UserSecretKey G₁ G₂ Attr) (hnot : ¬ msp.Satisfies sk.attrs) :
    keyDecap params msp ct sk = none := by
  classical
  simp only [keyDecap, hnot, ↓reduceDIte]

/-- In `setup`, `keyGen` produces `x₁ = (a + b * r) • g₁` (Equation (4), `main.tex:87`). -/
theorem keyGen_x₁_eq (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (a b r : ZMod p) (S : Finset Attr) :
    let (mpk, msk) := setup params a b
    (keyGen params mpk msk S r).x₁ = (a + b * r) • params.g₁ := by
  simp only [setup, keyGen, smul_smul, ← add_smul, mul_comm r b]

/-- In `keyEncapStar`, the encapsulated key is `(a * s) • g_T` (Equation (7), `main.tex:102`). -/
theorem keyEncapStar_key_eq {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    (keyEncapStar params (setup params a b).1 msp s v rVec).key = (a * s) • params.gT := by
  simp only [keyEncapStar, setup, smul_smul, mul_comm s a]

/-- `keyEncapStar` preserves the key and ciphertext of `keyEncap` while returning `s`
(Section 4.3, `main.tex:161`). -/
theorem keyEncapStar_agrees_with_keyEncap {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    let resStar := keyEncapStar params mpk msp s v rVec
    let res := keyEncap params mpk msp s v rVec
    resStar.key = res.key ∧ resStar.ciphertext = res.ciphertext ∧ resStar.secret = s :=
  ⟨rfl, rfl, rfl⟩

end WatersAlgorithms

/-! ### Section 4.2 & Section 5.1: Upstream DDH and DBDH Hardness Assumptions -/

/-- Decisional Diffie–Hellman assumption over a prime-order group family
(Section 4.2, `main.tex:150`), recalling `Cslib.Crypto.PrimeOrderGroupFamily.DDH`. -/
public abbrev DDHAssumption := @Cslib.Crypto.PrimeOrderGroupFamily.DDH

/-- Decisional Bilinear Diffie–Hellman assumption over a pairing group family
(Section 4.2, `main.tex:151`; Section 5.1, `main.tex:204`), recalling
`Cslib.Crypto.PairingGroupFamily.DecisionBDH`. -/
public abbrev DBDHAssumption := @Cslib.Crypto.PairingGroupFamily.DecisionBDH

/-- Fixed-group DDH real experiment (`Cslib.Crypto.ddhRealExperiment`). -/
public noncomputable abbrev ddhRealExperiment := @Cslib.Crypto.ddhRealExperiment

/-- Fixed-group DDH random experiment (`Cslib.Crypto.ddhRandomExperiment`). -/
public noncomputable abbrev ddhRandomExperiment := @Cslib.Crypto.ddhRandomExperiment

/-- Fixed-group DDH advantage (`Cslib.Crypto.ddhAdvantage`). -/
public noncomputable abbrev ddhAdvantage := @Cslib.Crypto.ddhAdvantage

/-- Fixed-group DBDH real experiment (`Cslib.Crypto.dbdhRealExperiment`). -/
public noncomputable abbrev dbdhRealExperiment := @Cslib.Crypto.dbdhRealExperiment

/-- Fixed-group DBDH random experiment (`Cslib.Crypto.dbdhRandomExperiment`). -/
public noncomputable abbrev dbdhRandomExperiment := @Cslib.Crypto.dbdhRandomExperiment

/-- Fixed-group DBDH advantage (`Cslib.Crypto.dbdhAdvantage`). -/
public noncomputable abbrev dbdhAdvantage := @Cslib.Crypto.dbdhAdvantage

/-- Structural remark on Section 4.2 (`main.tex:150-151`): in any symmetric pairing group
(`P.G₁ = P.G₀.self`), DDH cannot hold in the source group `P.G₀` (decided via the pairing),
recalling `Cslib.Crypto.PairingGroupFamily.not_ddh_of_symmetric`. Consequently, DDH-based
ephemeral key agreement over a symmetric pairing must operate in the target group `P.GT`
(or an asymmetric pairing where SXDH holds). -/
theorem symmetric_pairing_not_ddh (P : Cslib.Crypto.PairingGroupFamily)
    (hsym : P.G₁ = P.G₀.self) (setupLaw : ℕ → PMF P.G₀.Desc) :
    ¬ DDHAssumption P.G₀ setupLaw :=
  P.not_ddh_of_symmetric hsym setupLaw

end Papers.arxiv_2506_14566
