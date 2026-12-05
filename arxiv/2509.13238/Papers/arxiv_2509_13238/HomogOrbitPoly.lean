module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2509_13238.BinaryEdgePoly
public import Papers.arxiv_2509_13238.HajosRank
public import Papers.arxiv_2509_13238.WallHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# ROABP Equivalence Problems and Homogeneous Orbit-Hardness Polynomial (Section 4.1, Lemma 4.4)

This module formalizes Problem 1.4 (`\label{prob:orbit}`, `intro.tex:69-72`: `ROABP-Equivalence`
and its homogeneous restriction on sparse polynomial inputs), documents two formal counterexamples
(`paperHomogOrbitPoly_K2_counterexample`, `paperHomogOrbitPoly_K13_counterexample`) to the literal
formula at `hardness.tex:54` (which omits the `+ ∑_{j=1}^n x_j^{2|E|+1}` term invoked at
`hardness.tex:91`), and establishes the exact ROABP width and Lemma 4.4 (`\label{lem:width}`,
`hardness.tex:74-79`) for the repaired homogeneous polynomial `homogOrbitPoly`.

## Main definitions

* `Papers.arxiv_2509_13238.SparsePoly`, `encSparsePoly`, `ROABPEquivInstance`, `encROABPEquiv`:
  sparse polynomial representation (`intro.tex:9`) and `ROABP-Equivalence` input encoding.
* `Papers.arxiv_2509_13238.ROABPEquivalence`, `HomogeneousROABPEquivalence`,
  `ROABPEquivalenceInt`, `HomogeneousROABPEquivalenceInt`: Problem 1.4.
* `Papers.arxiv_2509_13238.paperHomogOrbitPoly`, `homogOrbitPoly`: literal and repaired
  homogeneous orbit-hardness polynomials.

## Main results

* `Papers.arxiv_2509_13238.paperHomogOrbitPoly_K2_counterexample`,
  `Papers.arxiv_2509_13238.paperHomogOrbitPoly_K13_counterexample`: refutation of literal
  `hardness.tex:54`.
* `Papers.arxiv_2509_13238.roWidthInOrder_affineSubst_homogOrbitPoly_ge`: Lemma 4.4.
* `Papers.arxiv_2509_13238.nisanRank_homogOrbitPoly`,
  `Papers.arxiv_2509_13238.roWidth_homogOrbitPoly`: exact Nisan rank and ROABP width.
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Sparse Polynomial Representation and `ROABP-Equivalence` (Problem 1.4) -/

section ROABPEquivalenceProblems

/-- Sparse representation of an `n`-variate polynomial over `R` (`intro.tex:9`):
the number of variables `numVars` (in unary) and a list of `(coeff, exps)` terms where `exps` is a
list of `(varIdx, exponent)` pairs (in binary). -/
structure SparsePoly (R : Type) where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- List of monomial terms `(coeff, [(varIdx, exp), …])`. -/
  terms : List (R × List (ℕ × ℕ))
  deriving DecidableEq

/-- Binary encoding of `SparsePoly R`: `numVars` in unary and `terms` as a framed list. -/
def encSparsePoly {R : Type} (encR : R ↪ List Bool) : SparsePoly R ↪ List Bool :=
  ⟨fun p => encPair encUnary (encList (encPair encR (encList (encPair encNat encNat))))
      (p.numVars, p.terms),
    fun a b h => by
      have h1 := (encPair encUnary
        (encList (encPair encR (encList (encPair encNat encNat))))).injective h
      cases a; cases b
      dsimp only at h1
      cases h1; rfl⟩

/-- Interpret a sparse polynomial `p : SparsePoly R` as an element of
`MvPolynomial (Fin p.numVars) F` via a coefficient map `cast : R → F`. -/
@[expose] noncomputable def SparsePoly.toMvPolyWith {R : Type} {F : Type*} [CommSemiring F]
    (cast : R → F) (p : SparsePoly R) : MvPolynomial (Fin p.numVars) F :=
  (p.terms.map fun t =>
    C (cast t.1) *
      (t.2.map fun ve =>
        if h : ve.1 < p.numVars then (X (⟨ve.1, h⟩ : Fin p.numVars) : MvPolynomial _ F) ^ ve.2
        else 1).prod).sum

/-- Polynomial in `MvPolynomial (Fin p.numVars) F` represented by `p : SparsePoly F`. -/
noncomputable abbrev SparsePoly.toMvPoly {F : Type} [Field F] (p : SparsePoly F) :
    MvPolynomial (Fin p.numVars) F :=
  p.toMvPolyWith id

/-- Polynomial in `MvPolynomial (Fin p.numVars) F` represented by an integer sparse polynomial. -/
noncomputable abbrev SparsePoly.toMvPolyOver (F : Type*) [Field F] (p : SparsePoly ℤ) :
    MvPolynomial (Fin p.numVars) F :=
  p.toMvPolyWith Int.cast

theorem SparsePoly.toMvPolyWith_eq_sum {R : Type} {F : Type*} [CommSemiring F]
    (cast : R → F) (p : SparsePoly R) :
    p.toMvPolyWith cast =
      (p.terms.map fun t =>
        C (cast t.1) *
          (t.2.map fun ve =>
            if h : ve.1 < p.numVars then
              (X (⟨ve.1, h⟩ : Fin p.numVars) : MvPolynomial _ F) ^ ve.2
            else 1).prod).sum :=
  rfl

theorem SparsePoly.toMvPolyWith_singleton_empty {R : Type} {F : Type*} [CommSemiring F]
    (cast : R → F) (n : ℕ) (c : R) :
    ({ numVars := n, terms := [(c, [])] } : SparsePoly R).toMvPolyWith cast = C (cast c) := by
  simp [SparsePoly.toMvPolyWith]

theorem SparsePoly.toMvPoly_eq_toMvPolyWith {F : Type} [Field F] (p : SparsePoly F) :
    p.toMvPoly = p.toMvPolyWith id :=
  rfl

theorem SparsePoly.toMvPolyOver_eq_toMvPolyWith (F : Type*) [Field F] (p : SparsePoly ℤ) :
    p.toMvPolyOver F = p.toMvPolyWith Int.cast :=
  rfl

theorem encSparsePoly_mk_polyTime {α R : Type} {encA : α ↪ List Bool} {encR : R ↪ List Bool}
    {f : α → ℕ} {g : α → List (R × List (ℕ × ℕ))}
    (hf : ComputableInPolyTime f encA encUnary)
    (hg : ComputableInPolyTime g encA (encList (encPair encR (encList (encPair encNat encNat))))) :
    ComputableInPolyTime (fun x => (⟨f x, g x⟩ : SparsePoly R)) encA (encSparsePoly encR) :=
  (hf.prod hg).of_enc_eq fun _ => rfl

/-- An instance of **`ROABP-Equivalence`** (Problem 1.4, `intro.tex:69-72`):
a sparse polynomial `poly` and a binary width threshold `bound`. -/
structure ROABPEquivInstance (R : Type) where
  /-- Input polynomial in sparse representation. -/
  poly : SparsePoly R
  /-- Binary ROABP width threshold `w`. -/
  bound : ℕ
  deriving DecidableEq

/-- Binary encoding of `ROABPEquivInstance R`. -/
def encROABPEquiv {R : Type} (encR : R ↪ List Bool) : ROABPEquivInstance R ↪ List Bool :=
  ⟨fun x => encPair (encSparsePoly encR) encNat (x.poly, x.bound),
    fun a b h => by
      have h1 := (encPair (encSparsePoly encR) encNat).injective h
      cases a; cases b
      dsimp only at h1
      cases h1; rfl⟩

theorem encROABPEquiv_mk_polyTime {α R : Type} {encA : α ↪ List Bool} {encR : R ↪ List Bool}
    {f : α → SparsePoly R} {g : α → ℕ}
    (hf : ComputableInPolyTime f encA (encSparsePoly encR))
    (hg : ComputableInPolyTime g encA encNat) :
    ComputableInPolyTime (fun x => (⟨f x, g x⟩ : ROABPEquivInstance R)) encA (encROABPEquiv encR) :=
  (hf.prod hg).of_enc_eq fun _ => rfl

/-- **`ROABP-Equivalence`** over an encodable field `F` (Problem 1.4). -/
def ROABPEquivalence (F : Type) [Field F] : Set (ROABPEquivInstance F) :=
  { x | InROABPOrbit x.bound x.poly.toMvPoly }

theorem mem_ROABPEquivalence {F : Type} [Field F] {x : ROABPEquivInstance F} :
    x ∈ ROABPEquivalence F ↔ InROABPOrbit x.bound x.poly.toMvPoly := by
  rfl

/-- **`ROABP-Equivalence`** restricted to homogeneous inputs over an encodable field `F`. -/
def HomogeneousROABPEquivalence (F : Type) [Field F] : Set (ROABPEquivInstance F) :=
  { x | (∃ d, x.poly.toMvPoly.IsHomogeneous d) ∧ InROABPOrbit x.bound x.poly.toMvPoly }

theorem mem_HomogeneousROABPEquivalence {F : Type} [Field F] {x : ROABPEquivInstance F} :
    x ∈ HomogeneousROABPEquivalence F ↔
      (∃ d, x.poly.toMvPoly.IsHomogeneous d) ∧ InROABPOrbit x.bound x.poly.toMvPoly := by
  rfl

/-- **`ROABP-Equivalence`** with `ℤ`-coefficient sparse inputs over any field `F : Type*`. -/
def ROABPEquivalenceInt (F : Type*) [Field F] : Set (ROABPEquivInstance ℤ) :=
  { x | InROABPOrbit x.bound (x.poly.toMvPolyOver F) }

theorem mem_ROABPEquivalenceInt {F : Type*} [Field F] {x : ROABPEquivInstance ℤ} :
    x ∈ ROABPEquivalenceInt F ↔ InROABPOrbit x.bound (x.poly.toMvPolyOver F) := by
  rfl

/-- Homogeneous **`ROABP-Equivalence`** with `ℤ`-coefficient sparse inputs over any field `F`. -/
def HomogeneousROABPEquivalenceInt (F : Type*) [Field F] : Set (ROABPEquivInstance ℤ) :=
  { x | (∃ d, (x.poly.toMvPolyOver F).IsHomogeneous d) ∧
      InROABPOrbit x.bound (x.poly.toMvPolyOver F) }

theorem mem_HomogeneousROABPEquivalenceInt {F : Type*} [Field F] {x : ROABPEquivInstance ℤ} :
    x ∈ HomogeneousROABPEquivalenceInt F ↔
      (∃ d, (x.poly.toMvPolyOver F).IsHomogeneous d) ∧
        InROABPOrbit x.bound (x.poly.toMvPolyOver F) := by
  rfl

end ROABPEquivalenceProblems

/-! ### Counterexamples to `hardness.tex:54` and Repaired Homogeneous Construction -/

section HomogeneousOrbitPoly

variable (F : Type*) [Field F] {n : ℕ}

/-- Prefix monomial `Π_S(x) = ∏_{j ∈ S} x_j^{m + 2}` (`hardness.tex:54`). -/
@[expose] noncomputable def piMonomial (m : ℕ) (S : Finset (Fin n)) : MvPolynomial (Fin n) F :=
  ∏ j ∈ S, (X j : MvPolynomial (Fin n) F) ^ (m + 2)

theorem piMonomial_eq_prod (m : ℕ) (S : Finset (Fin n)) :
    piMonomial F m S = ∏ j ∈ S, (X j : MvPolynomial (Fin n) F) ^ (m + 2) :=
  rfl

/-- The literal polynomial written in `hardness.tex:54` (omitting `+ ∑_{j=1}^n x_j^{2|E|+1}`):
`Π_{[n]}(x) * ∑_{k=0}^{m-1} x_{e_k.1}^{k+1} x_{e_k.2}^{2m-k}`. -/
noncomputable def paperHomogOrbitPoly (es : List (Fin n × Fin n)) : MvPolynomial (Fin n) F :=
  piMonomial F es.length Finset.univ *
    ∑ k : Fin es.length,
      (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
        (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)

/-- **Counterexample 1 to literal `hardness.tex:54`**: on `K_2` (`n = 2`, `es = [(0, 1)]`,
`cutwidth K_2 = 1 > 0`), `paperHomogOrbitPoly F [(0, 1)]` is a single monomial of ROABP width
`1 ≤ 0 + 2`, so `(paperHomogOrbitPoly, 0 + 2)` is a YES-instance of `ROABP-Equivalence` even
though `(K_2, 0)` is a NO-instance of `CutWidth`. -/
theorem paperHomogOrbitPoly_K2_counterexample :
    let K2 : SimpleGraph (Fin 2) := ⊤
    0 < cutwidth K2 ∧
      InROABPOrbit (0 + 2) (paperHomogOrbitPoly F ([(0, 1)] : List (Fin 2 × Fin 2))) := by
  intro K2
  constructor
  · by_contra h0
    have hcw : cutwidth K2 ≤ 0 := by omega
    obtain ⟨π, hπ⟩ := (cutwidth_le_iff K2).mp hcw
    have h1 := (cutwidthOfOrder_le_iff K2 π).mp hπ 1 (by simp)
    have hc1 : (layoutPrefix π 1).card = 1 := card_layoutPrefix π (by simp)
    have hpos : 0 < cutSize K2 (layoutPrefix π 1) := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (layoutPrefix π 1).card)
      have hv_ex : ∃ v : Fin 2, v ∉ layoutPrefix π 1 := by
        by_contra hall; push Not at hall
        have : layoutPrefix π 1 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hc1; omega
      obtain ⟨v, hv⟩ := hv_ex
      have huv : u ≠ v := fun h => hv (h ▸ hu)
      exact Finset.card_pos.mpr ⟨(u, v), by
        rw [SimpleGraph.mem_interedges_iff]
        exact ⟨hu, Finset.mem_compl.mpr hv, huv⟩⟩
    omega
  · -- `paperHomogOrbitPoly F [(0, 1)]` is a single monomial, so Nisan rank ≤ 1 on every cut.
    let f := paperHomogOrbitPoly F ([(0, 1)] : List (Fin 2 × Fin 2))
    have hf_mon : ∃ m : Fin 2 →₀ ℕ, f = monomial m (1 : F) := by
      refine ⟨Finsupp.single 0 4 + Finsupp.single 1 5, ?_⟩
      dsimp only [f, paperHomogOrbitPoly, piMonomial]
      simp only [List.length_singleton, Fin.sum_univ_one, Fin.val_zero, Fin.prod_univ_two,
        List.getElem_cons_zero]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
      simp only [MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun d => monomial d (1 : F)) ?_
      ext i; fin_cases i <;> simp
    obtain ⟨m, hfm⟩ := hf_mon
    have hf_ne : f ≠ 0 := by rw [hfm]; exact mt MvPolynomial.monomial_eq_zero.mp one_ne_zero
    obtain ⟨R, _, heval, hlw⟩ :=
      exists_roabp_layerWidth_eq_nisanRank (by omega) hf_ne (Equiv.refl _)
    rw [inROABPOrbit_iff]
    refine ⟨1, 0, R, ?_, (ROABP.width_le_iff R).mpr fun k => ?_⟩
    · rw [heval, Units.val_one, affineSubst_one_zero, AlgHom.id_apply]
    · rw [hlw k, hfm]
      exact (nisanRank_monomial_le_one m 1 _).trans (by omega)

/-- **Counterexample 2 to literal `hardness.tex:54`**: on `K_{1,3}` (`n = 4`, `m = 3`,
`cutwidth K_{1,3} = 2 > 1`), `paperHomogOrbitPoly F [(0, 1), (0, 2), (0, 3)]` has ROABP width
at most `3 = 1 + 2` in the order `(1, 0, 2, 3)`, refuting soundness even for `w ≥ 1`. -/
theorem paperHomogOrbitPoly_K13_counterexample :
    1 < cutwidth starK13 ∧
      InROABPOrbit (1 + 2)
        (paperHomogOrbitPoly F ([(0, 1), (0, 2), (0, 3)] : List (Fin 4 × Fin 4))) := by
  constructor
  · by_contra hle1
    have hcw : cutwidth starK13 ≤ 1 := by omega
    obtain ⟨π, hπ⟩ := (cutwidth_le_iff starK13).mp hcw
    -- Look at `k = 2`: `|P| = 2`, `|Pᶜ| = 2`, center `0` is in either `P` or `Pᶜ` and has ≥ 2
    -- neighbors on the opposite side!
    have h2 := (cutwidthOfOrder_le_iff starK13 π).mp hπ 2 (by simp)
    have hc2 : (layoutPrefix π 2).card = 2 := card_layoutPrefix π (by simp)
    have hc2c : (layoutPrefix π 2)ᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hc2]
    have hge2 : 2 ≤ cutSize starK13 (layoutPrefix π 2) := by
      by_cases h0 : (0 : Fin 4) ∈ layoutPrefix π 2
      · -- Every `v ∈ (layoutPrefix π 2)ᶜ` is `≠ 0`, hence adjacent to `0`.
        have hinj : (layoutPrefix π 2)ᶜ.card ≤ cutSize starK13 (layoutPrefix π 2) :=
          Finset.card_le_card_of_injOn (fun v => (0, v))
            (fun v hv => by
              rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff]
              have hv0 : v ≠ 0 := fun heq => (Finset.mem_compl.mp hv) (heq ▸ h0)
              exact ⟨h0, hv, Or.inl ⟨rfl, hv0⟩⟩)
            (fun _ _ _ _ h => congrArg Prod.snd h)
        omega
      · have hinj : (layoutPrefix π 2).card ≤ cutSize starK13 (layoutPrefix π 2) :=
          Finset.card_le_card_of_injOn (fun u => (u, 0))
            (fun u hu => by
              rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff]
              have hu0 : u ≠ 0 := fun heq => h0 (heq ▸ hu)
              exact ⟨hu, Finset.mem_compl.mpr h0, Or.inr ⟨rfl, hu0⟩⟩)
            (fun _ _ _ _ h => congrArg Prod.fst h)
        omega
    omega
  · let es : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3)]
    let f := paperHomogOrbitPoly F es
    -- Order `σ` placing vertex `1` first, then `0, 2, 3`.
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1
    have hrank_le : ∀ k : Fin 5, nisanRank f (prefixSet σ k.val) ≤ 3 := by
      intro k
      have hf_sum : f =
          piMonomial F 3 Finset.univ * ((X 0 : MvPolynomial (Fin 4) F) ^ 1 * X 1 ^ 6) +
          piMonomial F 3 Finset.univ * ((X 0 : MvPolynomial (Fin 4) F) ^ 2 * X 2 ^ 5) +
          piMonomial F 3 Finset.univ * ((X 0 : MvPolynomial (Fin 4) F) ^ 3 * X 3 ^ 4) := by
        change piMonomial F 3 Finset.univ *
          (∑ k : Fin 3, (X (es[k.val]).1 : MvPolynomial (Fin 4) F) ^ (k.val + 1) *
            (X (es[k.val]).2 : MvPolynomial (Fin 4) F) ^ (6 - k.val)) = _
        rw [Fin.sum_univ_three]
        simp only [es, Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
          List.getElem_cons_succ, mul_add]
      have hmon : ∀ a b c d : ℕ, ∃ m : Fin 4 →₀ ℕ,
          piMonomial F 3 Finset.univ *
            ((X 0 : MvPolynomial (Fin 4) F) ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) =
          monomial m 1 := by
        intro a b c d
        refine ⟨Finsupp.single 0 (5 + a) + Finsupp.single 1 (5 + b) +
          Finsupp.single 2 (5 + c) + Finsupp.single 3 (5 + d), ?_⟩
        dsimp only [piMonomial]
        simp only [Fin.prod_univ_four]
        repeat rw [MvPolynomial.X_pow_eq_monomial]
        simp only [MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun m => monomial m (1 : F)) ?_
        ext i; fin_cases i <;> simp
      have h1 : nisanRank (piMonomial F 3 Finset.univ *
          ((X 0 : MvPolynomial (Fin 4) F) ^ 1 * X 1 ^ 6)) (prefixSet σ k.val) ≤ 1 := by
        obtain ⟨m, hm⟩ := hmon 1 6 0 0
        have heq : piMonomial F 3 Finset.univ * ((X 0 : MvPolynomial (Fin 4) F) ^ 1 * X 1 ^ 6) =
            monomial m 1 := by simpa using hm
        rw [heq]; exact nisanRank_monomial_le_one m 1 _
      have h2 : nisanRank (piMonomial F 3 Finset.univ *
          ((X 0 : MvPolynomial (Fin 4) F) ^ 2 * X 2 ^ 5)) (prefixSet σ k.val) ≤ 1 := by
        obtain ⟨m, hm⟩ := hmon 2 0 5 0
        have heq : piMonomial F 3 Finset.univ * ((X 0 : MvPolynomial (Fin 4) F) ^ 2 * X 2 ^ 5) =
            monomial m 1 := by simpa using hm
        rw [heq]; exact nisanRank_monomial_le_one m 1 _
      have h3 : nisanRank (piMonomial F 3 Finset.univ *
          ((X 0 : MvPolynomial (Fin 4) F) ^ 3 * X 3 ^ 4)) (prefixSet σ k.val) ≤ 1 := by
        obtain ⟨m, hm⟩ := hmon 3 0 0 4
        have heq : piMonomial F 3 Finset.univ * ((X 0 : MvPolynomial (Fin 4) F) ^ 3 * X 3 ^ 4) =
            monomial m 1 := by simpa using hm
        rw [heq]; exact nisanRank_monomial_le_one m 1 _
      rw [hf_sum]
      exact (nisanRank_add_le _ _ _).trans (Nat.add_le_add
        ((nisanRank_add_le _ _ _).trans (Nat.add_le_add h1 h2)) h3)
    have hf_ne : f ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 4) F =>
        p.coeff (Finsupp.single 0 6 + Finsupp.single 1 11 + Finsupp.single 2 5 +
          Finsupp.single 3 5)) h0
      have hf_sum : f =
          monomial (Finsupp.single 0 6 + Finsupp.single 1 11 + Finsupp.single 2 5 +
            Finsupp.single 3 5) (1 : F) +
          monomial (Finsupp.single 0 7 + Finsupp.single 1 5 + Finsupp.single 2 10 +
            Finsupp.single 3 5) 1 +
          monomial (Finsupp.single 0 8 + Finsupp.single 1 5 + Finsupp.single 2 5 +
            Finsupp.single 3 9) 1 := by
        change piMonomial F 3 Finset.univ *
          (∑ k : Fin 3, (X (es[k.val]).1 : MvPolynomial (Fin 4) F) ^ (k.val + 1) *
            (X (es[k.val]).2 : MvPolynomial (Fin 4) F) ^ (6 - k.val)) = _
        rw [Fin.sum_univ_three]
        dsimp only [piMonomial, es]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
          List.getElem_cons_succ, Fin.prod_univ_four, mul_add]
        repeat rw [MvPolynomial.X_pow_eq_monomial]
        simp only [MvPolynomial.monomial_mul_monomial, one_mul]
        congr 1
        · congr 1
          · refine congrArg (fun m => monomial m (1 : F)) ?_; ext i; fin_cases i <;> simp
          · refine congrArg (fun m => monomial m (1 : F)) ?_; ext i; fin_cases i <;> simp
        · refine congrArg (fun m => monomial m (1 : F)) ?_; ext i; fin_cases i <;> simp
      rw [hf_sum, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      have hne1 : Finsupp.single (0 : Fin 4) 7 + Finsupp.single 1 5 + Finsupp.single 2 10 +
          Finsupp.single 3 5 ≠ Finsupp.single 0 6 + Finsupp.single 1 11 + Finsupp.single 2 5 +
          Finsupp.single 3 5 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      have hne2 : Finsupp.single (0 : Fin 4) 8 + Finsupp.single 1 5 + Finsupp.single 2 5 +
          Finsupp.single 3 9 ≠ Finsupp.single 0 6 + Finsupp.single 1 11 + Finsupp.single 2 5 +
          Finsupp.single 3 5 := fun h => by
        have := congrFun (congrArg DFunLike.coe h) 0; simp at this
      rw [ite_eq_right hne1, ite_eq_right hne2] at hc
      simp at hc
    obtain ⟨R, _, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank (by omega) hf_ne σ
    rw [inROABPOrbit_iff]
    refine ⟨1, 0, R, ?_, (ROABP.width_le_iff R).mpr fun k => ?_⟩
    · rw [heval, Units.val_one, affineSubst_one_zero, AlgHom.id_apply]
    · rw [hlw k]; exact hrank_le k

/-- The **repaired homogeneous orbit-hardness polynomial** (`hardness.tex:54, 91`) attached to a
list `es` of distinct undirected edges `(u, v)` (`u < v`) on `Fin n`:
`Π_{[n]}(x) * (∑_{k=0}^{m-1} x_{e_k.1}^{k+1} x_{e_k.2}^{2m-k} + ∑_{j=0}^{n-1} x_j^{2m+1})`,
which is homogeneous of degree `(n + 2) m + 2 n + 1`. -/
@[expose] noncomputable def homogOrbitPoly (es : List (Fin n × Fin n)) : MvPolynomial (Fin n) F :=
  piMonomial F es.length Finset.univ *
    ((∑ k : Fin es.length,
        (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
          (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)) +
      ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (2 * es.length + 1))

theorem homogOrbitPoly_eq_mul_sum (es : List (Fin n × Fin n)) :
    homogOrbitPoly F es =
      piMonomial F es.length Finset.univ *
        ((∑ k : Fin es.length,
            (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
              (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)) +
          ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (2 * es.length + 1)) :=
  rfl

theorem homogOrbitPoly_isHomogeneous (es : List (Fin n × Fin n)) :
    (homogOrbitPoly F es).IsHomogeneous ((n + 2) * es.length + 2 * n + 1) := by
  unfold homogOrbitPoly piMonomial
  have hpi : (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (es.length + 2)).IsHomogeneous
      (n * (es.length + 2)) := by
    have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
      (fun j => (X j : MvPolynomial (Fin n) F) ^ (es.length + 2))
      (fun _ => es.length + 2)
      (fun j _ => by simpa using (isHomogeneous_X F j).pow (es.length + 2))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hinner :
      ((∑ k : Fin es.length,
          (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
            (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)) +
        ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (2 * es.length + 1)).IsHomogeneous
      (2 * es.length + 1) := by
    refine IsHomogeneous.add ?_ ?_
    · refine IsHomogeneous.sum _ _ _ fun k _ => ?_
      have hdeg : (k.val + 1) + (2 * es.length - k.val) = 2 * es.length + 1 := by
        have := k.isLt; omega
      rw [← hdeg]
      simpa only [one_mul] using ((isHomogeneous_X F _).pow _).mul ((isHomogeneous_X F _).pow _)
    · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
      simpa using (isHomogeneous_X F j).pow (2 * es.length + 1)
  have htot : n * (es.length + 2) + (2 * es.length + 1) = (n + 2) * es.length + 2 * n + 1 := by
    ring
  rw [← htot]
  exact hpi.mul hinner

private theorem homogOrbitPoly_inner_ne_zero (hn : 0 < n) (es : List (Fin n × Fin n))
    (hlt : ∀ e ∈ es, e.1 < e.2) :
    ((∑ k : Fin es.length,
        (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
          (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)) +
      ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (2 * es.length + 1)) ≠ 0 := by
  intro h0
  let i0 : Fin n := ⟨0, hn⟩
  have hc := congrArg (fun p : MvPolynomial (Fin n) F =>
    p.coeff (Finsupp.single i0 (2 * es.length + 1))) h0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hc
  have h1 : (∑ k : Fin es.length,
      ((X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
        (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)).coeff
        (Finsupp.single i0 (2 * es.length + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hlt_k := hlt (es[k.val]) (List.getElem_mem k.isLt)
    have hne12 : (es[k.val]).1 ≠ (es[k.val]).2 := ne_of_lt hlt_k
    have h1' := congrFun (congrArg DFunLike.coe heq) (es[k.val]).1
    have h2' := congrFun (congrArg DFunLike.coe heq) (es[k.val]).2
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne12, hne12.symm,
      add_zero, zero_add] at h1' h2'
    by_cases he1 : i0 = (es[k.val]).1
    · rw [he1, ite_eq_left rfl] at h1'
      have := k.isLt; omega
    · rw [ite_eq_right he1] at h1'; omega
  have h2 : (∑ j : Fin n,
      ((X j : MvPolynomial (Fin n) F) ^ (2 * es.length + 1)).coeff
        (Finsupp.single i0 (2 * es.length + 1))) = 1 := by
    rw [Finset.sum_eq_single i0]
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro j _ hji
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      have := congrFun (congrArg DFunLike.coe h) j
      simp [hji.symm] at this
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [h1, h2, zero_add] at hc
  exact one_ne_zero hc

theorem homogOrbitPoly_ne_zero (hn : 0 < n) (es : List (Fin n × Fin n))
    (hlt : ∀ e ∈ es, e.1 < e.2) : homogOrbitPoly F es ≠ 0 := by
  unfold homogOrbitPoly piMonomial
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_ne_zero j))
    (homogOrbitPoly_inner_ne_zero F hn es hlt)

/-- **Lemma 4.4 (`\label{lem:width}`, `hardness.tex:74-79`)**: over a field of characteristic `0`,
if `A ∈ GL_n(F)` is NOT a monomial matrix, then for EVERY `b : Fin n → F` and EVERY variable order
`σ ∈ S_n`, `roWidthInOrder σ (affineSubst A b (homogOrbitPoly F es)) ≥ es.length + 3`. -/
theorem roWidthInOrder_affineSubst_homogOrbitPoly_ge [CharZero F] (hn : 0 < n)
    (es : List (Fin n × Fin n)) (hlt : ∀ e ∈ es, e.1 < e.2)
    (A : Matrix.GeneralLinearGroup (Fin n) F)
    (hnot : ¬ IsMonomialMatrix (A : Matrix (Fin n) (Fin n) F))
    (b : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    es.length + 3 ≤ roWidthInOrder σ (affineSubst (A : Matrix (Fin n) (Fin n) F) b
      (homogOrbitPoly F es)) := by
  obtain ⟨j, i₁, i₂, hne, ha₁, ha₂⟩ := exists_row_two_ne_zero_of_not_isMonomialMatrix A hnot
  -- Factor `X j ^ (es.length + 2)` out of `homogOrbitPoly F es`.
  let rest : MvPolynomial (Fin n) F :=
    (∏ t ∈ Finset.univ.erase j, (X t : MvPolynomial (Fin n) F) ^ (es.length + 2)) *
      ((∑ k : Fin es.length,
          (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
            (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * es.length - k.val)) +
        ∑ t : Fin n, (X t : MvPolynomial (Fin n) F) ^ (2 * es.length + 1))
  have hfac : homogOrbitPoly F es = (X j : MvPolynomial (Fin n) F) ^ (es.length + 2) * rest := by
    unfold homogOrbitPoly piMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_assoc]
  have hrest_ne : rest ≠ 0 := by
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (X_ne_zero t))
      (homogOrbitPoly_inner_ne_zero F hn es hlt)
  rw [hfac, map_mul, map_pow, affineSubst_X]
  let ℓ' : MvPolynomial (Fin n) F :=
    (∑ t ∈ (Finset.univ.erase i₁).erase i₂, C (A.val j t) * X t) + C (b j)
  have hlin_eq : (∑ t : Fin n, C (A.val j t) * X t) + C (b j) =
      C (A.val j i₁) * X i₁ + C (A.val j i₂) * X i₂ + ℓ' := by
    dsimp only [ℓ']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    ring
  have hℓ' : ∀ m ∈ ℓ'.support, m i₁ = 0 ∧ m i₂ = 0 := by
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hsum | hc
    · obtain ⟨t, ht, hmt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsum)
      rw [MvPolynomial.C_mul_X_eq_monomial] at hmt
      have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmt)
      subst hmeq
      have ht2 := Finset.mem_erase.mp ht
      have ht1 := Finset.mem_erase.mp ht2.2
      simp [ht1.1.symm, ht2.1.symm]
    · have hmeq : m = 0 := by
        by_contra hne0
        exact mem_support_iff.mp hc (by rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne0)])
      subst hmeq; simp
  rw [hlin_eq]
  exact roWidthInOrder_pow_affine_mul_ge hne ha₁ ha₂ hℓ' (affineSubst_ne_zero A b hrest_ne)
    (es.length + 2) σ

private def cutEdgeIdxs (es : List (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin es.length) :=
  Finset.univ.filter fun k =>
    ((es[k.val]).1 ∈ S ∧ (es[k.val]).2 ∉ S) ∨ ((es[k.val]).1 ∉ S ∧ (es[k.val]).2 ∈ S)

private theorem card_cutEdgeIdxs {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e.1 < e.2 ∧ G.Adj e.1 e.2) (S : Finset (Fin n)) :
    (cutEdgeIdxs es S).card = cutSize G S := by
  classical
  rw [cutSize_eq_card_interedges]
  unfold cutEdgeIdxs
  refine Finset.card_bij
    (fun k _ => (if (es[k.val]).1 ∈ S then (es[k.val]).1 else (es[k.val]).2,
                 if (es[k.val]).1 ∈ S then (es[k.val]).2 else (es[k.val]).1))
    ?_ ?_ ?_
  · intro k hk
    have hc := (Finset.mem_filter.mp hk).2
    have hadj := ((hes (es[k.val])).mp (List.getElem_mem k.isLt)).2
    rw [SimpleGraph.mem_interedges_iff]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, hadj]
    · simp [h1, h2, hadj.symm]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hlt1 := ((hes (es[k₁.val])).mp (List.getElem_mem k₁.isLt)).1
    have hlt2 := ((hes (es[k₂.val])).mp (List.getElem_mem k₂.isLt)).1
    have ha := congrArg Prod.fst heq
    have hb := congrArg Prod.snd heq
    have he_eq : es[k₁.val] = es[k₂.val] := by
      by_cases hs1 : (es[k₁.val]).1 ∈ S <;> by_cases hs2 : (es[k₂.val]).1 ∈ S
      · simp only [hs1, hs2, ↓reduceIte] at ha hb; exact Prod.ext ha hb
      · simp only [hs1, hs2, ↓reduceIte] at ha hb
        have : (es[k₁.val]).2 < (es[k₁.val]).1 := by rw [hb, ha]; exact hlt2
        exact absurd (lt_trans hlt1 this) (lt_irrefl _)
      · simp only [hs1, hs2, ↓reduceIte] at ha hb
        have : (es[k₁.val]).2 < (es[k₁.val]).1 := by rw [ha, hb]; exact hlt2
        exact absurd (lt_trans hlt1 this) (lt_irrefl _)
      · simp only [hs1, hs2, ↓reduceIte] at ha hb; exact Prod.ext hb ha
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he_eq)
  · rintro ⟨u, v⟩ huv
    rw [SimpleGraph.mem_interedges_iff] at huv
    rcases lt_or_gt_of_ne huv.2.2.ne with hlt | hgt
    · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ((hes (u, v)).mpr ⟨hlt, huv.2.2⟩)
      refine ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · left; simp [heq, huv.1, Finset.mem_compl.mp huv.2.1]
      · simp [heq, huv.1]
    · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ((hes (v, u)).mpr ⟨hgt, huv.2.2.symm⟩)
      refine ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · right; simp [heq, huv.1, Finset.mem_compl.mp huv.2.1]
      · simp [heq, Finset.mem_compl.mp huv.2.1]

private theorem nisanRank_homogOrbitPoly_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e.1 < e.2 ∧ G.Adj e.1 e.2) (S : Finset (Fin n)) :
    nisanRank (homogOrbitPoly F es) S ≤ cutSize G S + 2 := by
  classical
  let m := es.length
  let piS : MvPolynomial (Fin n) F := piMonomial F m S
  let piSc : MvPolynomial (Fin n) F := piMonomial F m Sᶜ
  have hpi_split : piMonomial F m Finset.univ = piS * piSc := by
    dsimp only [piS, piSc, piMonomial]
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hpiS_supp : piS ∈ supported F (S : Set (Fin n)) :=
    Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hj) _
  have hpiSc_supp : piSc ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n)) :=
    Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hj) _
  let cutKs : Finset (Fin m) := cutEdgeIdxs es S
  have hcut_card : cutKs.card = cutSize G S := card_cutEdgeIdxs es hnd hes S
  let eTerm (k : Fin m) : MvPolynomial (Fin n) F :=
    (X (es[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
      (X (es[k.val]).2 : MvPolynomial (Fin n) F) ^ (2 * m - k.val)
  let inS := Finset.univ.filter fun k : Fin m => (es[k.val]).1 ∈ S ∧ (es[k.val]).2 ∈ S
  let inSc := Finset.univ.filter fun k : Fin m => (es[k.val]).1 ∉ S ∧ (es[k.val]).2 ∉ S
  let f₁ := (piS * ((∑ k ∈ inS, eTerm k) + ∑ j ∈ S, (X j : MvPolynomial (Fin n) F) ^ (2 * m +
    1))) * piSc
  let f₂ := piS * (piSc * ((∑ k ∈ inSc, eTerm k) +
    ∑ j ∈ Sᶜ, (X j : MvPolynomial (Fin n) F) ^ (2 * m + 1)))
  let f₃ := ∑ k ∈ cutKs, piMonomial F m Finset.univ * eTerm k
  have hdecomp : homogOrbitPoly F es = f₁ + f₂ + f₃ := by
    have hsum_k : (∑ k : Fin m, eTerm k) =
        (∑ k ∈ inS, eTerm k) + (∑ k ∈ inSc, eTerm k) + ∑ k ∈ cutKs, eTerm k := by
      have hpart : (Finset.univ : Finset (Fin m)) = inS ∪ (inSc ∪ cutKs) := by
        ext k; simp only [inS, inSc, cutKs, cutEdgeIdxs, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases h1 : (es[k.val]).1 ∈ S <;> by_cases h2 : (es[k.val]).2 ∈ S <;> tauto
      have hd12 : Disjoint inS inSc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
      have hd13 : Disjoint inS cutKs := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by
        rcases h3 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h h1.2
        · exact h h1.1
      have hd23 : Disjoint inSc cutKs := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by
        rcases h3 with ⟨h, _⟩ | ⟨_, h⟩
        · exact h2.1 h
        · exact h2.2 h
      rw [hpart, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        Finset.sum_union hd23, add_assoc]
    have hsum_j : (∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (2 * m + 1)) =
        (∑ j ∈ S, (X j : MvPolynomial (Fin n) F) ^ (2 * m + 1)) +
        (∑ j ∈ Sᶜ, (X j : MvPolynomial (Fin n) F) ^ (2 * m + 1)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    unfold homogOrbitPoly
    dsimp only [f₁, f₂, f₃]
    change piMonomial F m Finset.univ * ((∑ k : Fin m, eTerm k) +
        ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (2 * m + 1)) = _
    rw [hsum_k, hsum_j, hpi_split]
    simp only [mul_add, ← Finset.mul_sum]
    ring
  have hr1 : nisanRank f₁ S ≤ 1 := by
    refine nisanRank_mul_disjoint_le_one
      (Subalgebra.mul_mem _ hpiS_supp (Subalgebra.add_mem _ ?_ ?_)) hpiSc_supp
    · refine Subalgebra.sum_mem _ fun k hk => Subalgebra.mul_mem _ ?_ ?_
      · exact Subalgebra.pow_mem _
          (MvPolynomial.X_mem_supported.mpr (Finset.mem_filter.mp hk).2.1) _
      · exact Subalgebra.pow_mem _
          (MvPolynomial.X_mem_supported.mpr (Finset.mem_filter.mp hk).2.2) _
    · exact Subalgebra.sum_mem _ fun j hj =>
        Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hj) _
  have hr2 : nisanRank f₂ S ≤ 1 := by
    refine nisanRank_mul_disjoint_le_one hpiS_supp (Subalgebra.mul_mem _ hpiSc_supp
      (Subalgebra.add_mem _ ?_ ?_))
    · refine Subalgebra.sum_mem _ fun k hk => Subalgebra.mul_mem _ ?_ ?_
      · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr
          (Finset.mem_compl.mpr (Finset.mem_filter.mp hk).2.1)) _
      · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr
          (Finset.mem_compl.mpr (Finset.mem_filter.mp hk).2.2)) _
    · exact Subalgebra.sum_mem _ fun j hj =>
        Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hj) _
  have hr3 : nisanRank f₃ S ≤ cutSize G S := by
    rw [← hcut_card]
    refine (nisanRank_sum_le cutKs _ S).trans ?_
    calc (∑ k ∈ cutKs, nisanRank (piMonomial F m Finset.univ * eTerm k) S)
        ≤ ∑ _ ∈ cutKs, 1 := Finset.sum_le_sum fun k _ => by
          have hmon : ∃ μ : Fin n →₀ ℕ, piMonomial F m Finset.univ * eTerm k = monomial μ 1 := by
            refine ⟨(∑ j : Fin n, Finsupp.single j (m + 2)) +
              Finsupp.single (es[k.val]).1 (k.val + 1) +
              Finsupp.single (es[k.val]).2 (2 * m - k.val), ?_⟩
            dsimp only [piMonomial, eTerm]
            have hprod : (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (m + 2)) =
                monomial (∑ j : Fin n, Finsupp.single j (m + 2)) (1 : F) := by
              have h1 : ∀ s : Finset (Fin n),
                  (∏ j ∈ s, (X j : MvPolynomial (Fin n) F) ^ (m + 2)) =
                  monomial (∑ j ∈ s, Finsupp.single j (m + 2)) (1 : F) := by
                intro s; induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              exact h1 Finset.univ
            rw [hprod, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              one_mul, one_mul, add_assoc]
          obtain ⟨μ, hμ⟩ := hmon
          rw [hμ]; exact nisanRank_monomial_le_one μ 1 S
      _ = cutKs.card := by simp
  rw [hdecomp]
  exact (nisanRank_add_le _ _ S).trans (Nat.add_le_add ((nisanRank_add_le _ _ S).trans
    (Nat.add_le_add hr1 hr2)) hr3) |> fun h => by omega

private noncomputable def piVec (m : ℕ) (T : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ j ∈ T, Finsupp.single j (m + 2)

private theorem piVec_apply (m : ℕ) (T : Finset (Fin n)) (j : Fin n) :
    piVec m T j = if j ∈ T then m + 2 else 0 := by
  classical
  unfold piVec
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj, Finset.sum_eq_single j (fun x _ hx => by simp [hx.symm])
      (fun h => absurd hj h), Finsupp.single_eq_same]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun x hx => by
      have : x ≠ j := fun h => hj (h ▸ hx)
      simp [this]

private theorem piVec_split (m : ℕ) (S : Finset (Fin n)) :
    piVec m S + piVec m Sᶜ = piVec m Finset.univ := by
  classical
  ext j; by_cases hj : j ∈ S <;> simp [piVec_apply, hj]

private theorem homogOrbitPoly_coeff_add_pi (es : List (Fin n × Fin n)) (δ : Fin n →₀ ℕ) :
    (homogOrbitPoly F es).coeff (piVec es.length Finset.univ + δ) =
      (∑ k : Fin es.length, if Finsupp.single (es[k.val]).1 (k.val + 1) +
          Finsupp.single (es[k.val]).2 (2 * es.length - k.val) = δ then (1 : F) else 0) +
      (∑ j : Fin n, if Finsupp.single j (2 * es.length + 1) = δ then (1 : F) else 0) := by
  classical
  have hpi_mon : piMonomial F es.length (Finset.univ : Finset (Fin n)) =
      monomial (piVec es.length (Finset.univ : Finset (Fin n))) (1 : F) := by
    unfold piMonomial piVec
    have h1 : ∀ s : Finset (Fin n),
        (∏ j ∈ s, (X j : MvPolynomial (Fin n) F) ^ (es.length + 2)) =
        monomial (∑ j ∈ s, Finsupp.single j (es.length + 2)) (1 : F) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact h1 Finset.univ
  unfold homogOrbitPoly
  rw [hpi_mon, mul_add, Finset.mul_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_sum, coeff_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, one_mul, MvPolynomial.coeff_monomial]
    by_cases h : Finsupp.single (es[k.val]).1 (k.val + 1) +
        Finsupp.single (es[k.val]).2 (2 * es.length - k.val) = δ
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (add_left_cancel h')), ite_eq_right h]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial]
    by_cases h : Finsupp.single j (2 * es.length + 1) = δ
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (add_left_cancel h')), ite_eq_right h]

private noncomputable def homogCutRow (es : List (Fin n × Fin n)) (S : Finset (Fin n)) (u₀ : Fin n)
    (eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S)
    (idx : Fin ((cutEdgeIdxs es S).card + 2)) : Fin n →₀ ℕ :=
  if h0 : idx.val = 0 then 0
  else if h1 : idx.val = 1 then Finsupp.single u₀ (2 * es.length + 1)
  else if (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).1 ∈ S then
    Finsupp.single (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).1
      ((eCut ⟨idx.val - 2, by omega⟩).1.val + 1)
  else
    Finsupp.single (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).2
      (2 * es.length - (eCut ⟨idx.val - 2, by omega⟩).1.val)

private noncomputable def homogCutCol (es : List (Fin n × Fin n)) (S : Finset (Fin n)) (v₀ : Fin n)
    (eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S)
    (idx : Fin ((cutEdgeIdxs es S).card + 2)) : Fin n →₀ ℕ :=
  if h0 : idx.val = 0 then Finsupp.single v₀ (2 * es.length + 1)
  else if h1 : idx.val = 1 then 0
  else if (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).1 ∈ S then
    Finsupp.single (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).2
      (2 * es.length - (eCut ⟨idx.val - 2, by omega⟩).1.val)
  else
    Finsupp.single (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).1
      ((eCut ⟨idx.val - 2, by omega⟩).1.val + 1)

private theorem homogCutRow_supp (es : List (Fin n × Fin n)) (S : Finset (Fin n))
    {u₀ : Fin n} (hu₀ : u₀ ∈ S) (eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S)
    (idx : Fin ((cutEdgeIdxs es S).card + 2)) {x : Fin n} (hx : x ∉ S) :
    homogCutRow es S u₀ eCut idx x = 0 := by
  unfold homogCutRow
  split_ifs with h0 h1 hs
  · rfl
  · exact Finsupp.single_eq_of_ne (fun h => hx (h ▸ hu₀))
  · exact Finsupp.single_eq_of_ne (fun h => hx (h ▸ hs))
  · have hc := (Finset.mem_filter.mp (eCut ⟨idx.val - 2, by omega⟩).2).2
    have h2S : (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).2 ∈ S := by
      rcases hc with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact absurd h1' hs
      · exact h2'
    exact Finsupp.single_eq_of_ne (fun h => hx (h ▸ h2S))

private theorem homogCutCol_supp (es : List (Fin n × Fin n)) (S : Finset (Fin n))
    {v₀ : Fin n} (hv₀ : v₀ ∈ Sᶜ) (eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S)
    (idx : Fin ((cutEdgeIdxs es S).card + 2)) {x : Fin n} (hx : x ∈ S) :
    homogCutCol es S v₀ eCut idx x = 0 := by
  unfold homogCutCol
  split_ifs with h0 h1 hs
  · exact Finsupp.single_eq_of_ne (fun h => (Finset.mem_compl.mp hv₀) (h.symm ▸ hx))
  · rfl
  · have hc := (Finset.mem_filter.mp (eCut ⟨idx.val - 2, by omega⟩).2).2
    have h2Sc : (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).2 ∉ S := by
      rcases hc with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact h2'
      · exact absurd hs h1'
    exact Finsupp.single_eq_of_ne (fun h => h2Sc (h.symm ▸ hx))
  · exact Finsupp.single_eq_of_ne (fun h => hs (h.symm ▸ hx))

private theorem homogOrbitPoly_ge_off (es : List (Fin n × Fin n)) (S : Finset (Fin n))
    {u₀ v₀ : Fin n} (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ Sᶜ)
    (eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S)
    {a b : Fin ((cutEdgeIdxs es S).card + 2)} (hab : a ≠ b) :
    (homogOrbitPoly F es).coeff
      ((piVec es.length S + homogCutRow es S u₀ eCut a) +
        (piVec es.length Sᶜ + homogCutCol es S v₀ eCut b)) = 0 := by
  classical
  let degS (μ : Fin n →₀ ℕ) : ℕ := ∑ x ∈ S, μ x
  let degSc (μ : Fin n →₀ ℕ) : ℕ := ∑ x ∈ Sᶜ, μ x
  have hdegS_add : ∀ μ ν, degS (μ + ν) = degS μ + degS ν := fun μ ν => by
    simp only [degS, Finsupp.add_apply, Finset.sum_add_distrib]
  have hdegSc_add : ∀ μ ν, degSc (μ + ν) = degSc μ + degSc ν := fun μ ν => by
    simp only [degSc, Finsupp.add_apply, Finset.sum_add_distrib]
  have hdegS_sing : ∀ {x : Fin n} (e : ℕ), x ∈ S → degS (Finsupp.single x e) = e :=
    fun {x} e hx => by
      dsimp only [degS]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (fun h => absurd hx h),
        Finsupp.single_eq_same]
  have hdegS_sing0 : ∀ {x : Fin n} (e : ℕ), x ∉ S → degS (Finsupp.single x e) = 0 :=
    fun {_} e hx =>
      Finset.sum_eq_zero fun y hy => Finsupp.single_eq_of_ne (fun h => hx (h ▸ hy))
  have hdegSc_sing : ∀ {x : Fin n} (e : ℕ), x ∉ S → degSc (Finsupp.single x e) = e :=
    fun {x} e hx => by
      dsimp only [degSc]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm])
        (fun h => absurd (Finset.mem_compl.mpr hx) h), Finsupp.single_eq_same]
  have hdegSc_sing0 : ∀ {x : Fin n} (e : ℕ), x ∈ S → degSc (Finsupp.single x e) = 0 :=
    fun {_} e hx =>
      Finset.sum_eq_zero fun y hy =>
        Finsupp.single_eq_of_ne (fun h => (Finset.mem_compl.mp hy) (h ▸ hx))
  have hdegS_row : ∀ idx : Fin ((cutEdgeIdxs es S).card + 2),
      degS (homogCutRow es S u₀ eCut idx) =
        if h0 : idx.val = 0 then 0
        else if h1 : idx.val = 1 then 2 * es.length + 1
        else if (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).1 ∈ S then
          (eCut ⟨idx.val - 2, by omega⟩).1.val + 1
        else 2 * es.length - (eCut ⟨idx.val - 2, by omega⟩).1.val := by
    intro idx; unfold homogCutRow
    split_ifs with h0 h1 hs
    · simp [degS]
    · exact hdegS_sing _ hu₀
    · exact hdegS_sing _ hs
    · have hc := (Finset.mem_filter.mp (eCut ⟨idx.val - 2, by omega⟩).2).2
      have h2S : (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).2 ∈ S := by
        rcases hc with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact absurd h1' hs
        · exact h2'
      exact hdegS_sing _ h2S
  have hdegSc_col : ∀ idx : Fin ((cutEdgeIdxs es S).card + 2),
      degSc (homogCutCol es S v₀ eCut idx) =
        if h0 : idx.val = 0 then 2 * es.length + 1
        else if h1 : idx.val = 1 then 0
        else if (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).1 ∈ S then
          2 * es.length - (eCut ⟨idx.val - 2, by omega⟩).1.val
        else (eCut ⟨idx.val - 2, by omega⟩).1.val + 1 := by
    intro idx; unfold homogCutCol
    split_ifs with h0 h1 hs
    · exact hdegSc_sing _ (Finset.mem_compl.mp hv₀)
    · simp [degSc]
    · have hc := (Finset.mem_filter.mp (eCut ⟨idx.val - 2, by omega⟩).2).2
      have h2Sc : (es[(eCut ⟨idx.val - 2, by omega⟩).1.val]).2 ∉ S := by
        rcases hc with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact h2'
        · exact absurd hs h1'
      exact hdegSc_sing _ h2Sc
    · exact hdegSc_sing _ hs
  have hda : degS (homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut b) =
      degS (homogCutRow es S u₀ eCut a) := by
    rw [hdegS_add]
    have h0 : degS (homogCutCol es S v₀ eCut b) = 0 :=
      Finset.sum_eq_zero fun x hx => homogCutCol_supp es S hv₀ eCut b hx
    rw [h0, add_zero]
  have hdb : degSc (homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut b) =
      degSc (homogCutCol es S v₀ eCut b) := by
    rw [hdegSc_add]
    have h0 : degSc (homogCutRow es S u₀ eCut a) = 0 :=
      Finset.sum_eq_zero fun x hx => homogCutRow_supp es S hu₀ eCut a (Finset.mem_compl.mp hx)
    rw [h0, zero_add]
  have hrc : (piVec es.length S + homogCutRow es S u₀ eCut a) +
      (piVec es.length Sᶜ + homogCutCol es S v₀ eCut b) =
      piVec es.length Finset.univ + (homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut b) := by
    rw [← piVec_split es.length S]; abel
  rw [hrc, homogOrbitPoly_coeff_add_pi]
  have htot_a := hdegS_row a
  have htot_b := hdegSc_col b
  have hsum1 : (∑ k : Fin es.length, if Finsupp.single (es[k.val]).1 (k.val + 1) +
      Finsupp.single (es[k.val]).2 (2 * es.length - k.val) =
      homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut b then (1 : F) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]; intro heq
    have hS_eq := congrArg degS heq
    have hSc_eq := congrArg degSc heq
    rw [hda, hdegS_add] at hS_eq; rw [hdb, hdegSc_add] at hSc_eq
    have hlt_k := k.isLt
    by_cases h1S : (es[k.val]).1 ∈ S <;> by_cases h2S : (es[k.val]).2 ∈ S
    · rw [hdegS_sing _ h1S, hdegS_sing _ h2S] at hS_eq
      rw [hdegSc_sing0 _ h1S, hdegSc_sing0 _ h2S, add_zero] at hSc_eq
      have ha1 : a.val = 1 := by
        rw [htot_a] at hS_eq; split_ifs at hS_eq <;> omega
      have hb1 : b.val = 1 := by
        rw [htot_b] at hSc_eq; split_ifs at hSc_eq <;> omega
      exact hab (Fin.ext (ha1.trans hb1.symm))
    · rw [hdegS_sing _ h1S, hdegS_sing0 _ h2S, add_zero] at hS_eq
      rw [hdegSc_sing0 _ h1S, hdegSc_sing _ h2S, zero_add] at hSc_eq
      have ha2 : ¬ a.val = 0 ∧ ¬ a.val = 1 := by
        rw [htot_a] at hS_eq; split_ifs at hS_eq <;> omega
      have hb2 : ¬ b.val = 0 ∧ ¬ b.val = 1 := by
        rw [htot_b] at hSc_eq; split_ifs at hSc_eq <;> omega
      rw [htot_a, dite_eq_right ha2.1, dite_eq_right ha2.2] at hS_eq
      rw [htot_b, dite_eq_right hb2.1, dite_eq_right hb2.2] at hSc_eq
      have hka : (eCut ⟨a.val - 2, by omega⟩).1 = k := by
        split_ifs at hS_eq
        · exact Fin.ext (by omega)
        · have := (eCut ⟨a.val - 2, by omega⟩).1.isLt; omega
      have hkb : (eCut ⟨b.val - 2, by omega⟩).1 = k := by
        split_ifs at hSc_eq
        · exact Fin.ext (by omega)
        · have := (eCut ⟨b.val - 2, by omega⟩).1.isLt; omega
      have heq_sub : (⟨a.val - 2, by omega⟩ : Fin (cutEdgeIdxs es S).card) =
          ⟨b.val - 2, by omega⟩ := eCut.injective (Subtype.ext (hka.trans hkb.symm))
      exact hab (Fin.ext (by have := congrArg Fin.val heq_sub; dsimp only at this; omega))
    · rw [hdegS_sing0 _ h1S, hdegS_sing _ h2S, zero_add] at hS_eq
      rw [hdegSc_sing _ h1S, hdegSc_sing0 _ h2S, add_zero] at hSc_eq
      have ha2 : ¬ a.val = 0 ∧ ¬ a.val = 1 := by
        rw [htot_a] at hS_eq; split_ifs at hS_eq <;> omega
      have hb2 : ¬ b.val = 0 ∧ ¬ b.val = 1 := by
        rw [htot_b] at hSc_eq; split_ifs at hSc_eq <;> omega
      rw [htot_a, dite_eq_right ha2.1, dite_eq_right ha2.2] at hS_eq
      rw [htot_b, dite_eq_right hb2.1, dite_eq_right hb2.2] at hSc_eq
      have hka : (eCut ⟨a.val - 2, by omega⟩).1 = k := by
        split_ifs at hS_eq
        · have := (eCut ⟨a.val - 2, by omega⟩).1.isLt; omega
        · exact Fin.ext (by omega)
      have hkb : (eCut ⟨b.val - 2, by omega⟩).1 = k := by
        split_ifs at hSc_eq
        · have := (eCut ⟨b.val - 2, by omega⟩).1.isLt; omega
        · exact Fin.ext (by omega)
      have heq_sub : (⟨a.val - 2, by omega⟩ : Fin (cutEdgeIdxs es S).card) =
          ⟨b.val - 2, by omega⟩ := eCut.injective (Subtype.ext (hka.trans hkb.symm))
      exact hab (Fin.ext (by have := congrArg Fin.val heq_sub; dsimp only at this; omega))
    · rw [hdegS_sing0 _ h1S, hdegS_sing0 _ h2S, add_zero] at hS_eq
      rw [hdegSc_sing _ h1S, hdegSc_sing _ h2S] at hSc_eq
      have ha0 : a.val = 0 := by
        rw [htot_a] at hS_eq; split_ifs at hS_eq <;> omega
      have hb0 : b.val = 0 := by
        rw [htot_b] at hSc_eq; split_ifs at hSc_eq <;> omega
      exact hab (Fin.ext (ha0.trans hb0.symm))
  have hsum2 : (∑ j : Fin n, if Finsupp.single j (2 * es.length + 1) =
      homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut b then (1 : F) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]; intro heq
    have hS_eq := congrArg degS heq
    have hSc_eq := congrArg degSc heq
    rw [hda] at hS_eq; rw [hdb] at hSc_eq
    by_cases hjS : j ∈ S
    · rw [hdegS_sing _ hjS] at hS_eq
      rw [hdegSc_sing0 _ hjS] at hSc_eq
      have ha1 : a.val = 1 := by
        rw [htot_a] at hS_eq; split_ifs at hS_eq <;> omega
      have hb1 : b.val = 1 := by
        rw [htot_b] at hSc_eq; split_ifs at hSc_eq <;> omega
      exact hab (Fin.ext (ha1.trans hb1.symm))
    · rw [hdegSc_sing _ hjS] at hSc_eq
      rw [hdegS_sing0 _ hjS] at hS_eq
      have ha0 : a.val = 0 := by
        rw [htot_a] at hS_eq; split_ifs at hS_eq <;> omega
      have hb0 : b.val = 0 := by
        rw [htot_b] at hSc_eq; split_ifs at hSc_eq <;> omega
      exact hab (Fin.ext (ha0.trans hb0.symm))
  rw [hsum1, hsum2, add_zero]

private theorem homogOrbitPoly_ge_on (es : List (Fin n × Fin n)) (hlt : ∀ e ∈ es, e.1 < e.2)
    (S : Finset (Fin n)) (u₀ v₀ : Fin n)
    (eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S)
    (a : Fin ((cutEdgeIdxs es S).card + 2)) :
    (homogOrbitPoly F es).coeff
      ((piVec es.length S + homogCutRow es S u₀ eCut a) +
        (piVec es.length Sᶜ + homogCutCol es S v₀ eCut a)) ≠ 0 := by
  classical
  have hrc : (piVec es.length S + homogCutRow es S u₀ eCut a) +
      (piVec es.length Sᶜ + homogCutCol es S v₀ eCut a) =
      piVec es.length Finset.univ + (homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut a) := by
    rw [← piVec_split es.length S]; abel
  rw [hrc, homogOrbitPoly_coeff_add_pi]
  have hedge_ne_diag : ∀ (w : Fin n) (k : Fin es.length),
      Finsupp.single (es[k.val]).1 (k.val + 1) +
        Finsupp.single (es[k.val]).2 (2 * es.length - k.val) ≠
      Finsupp.single w (2 * es.length + 1) := by
    intro w k heq
    have hne12 : (es[k.val]).1 ≠ (es[k.val]).2 := ne_of_lt (hlt _ (List.getElem_mem k.isLt))
    have h1 := congrFun (congrArg DFunLike.coe heq) (es[k.val]).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne12.symm, add_zero] at h1
    by_cases hw1 : w = (es[k.val]).1
    · rw [hw1, ite_eq_left rfl] at h1; have := k.isLt; omega
    · rw [ite_eq_right hw1] at h1; omega
  by_cases ha0 : a.val = 0
  · have hda : homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut a =
        Finsupp.single v₀ (2 * es.length + 1) := by
      unfold homogCutRow homogCutCol; rw [dite_eq_left ha0, dite_eq_left ha0, zero_add]
    rw [hda]
    have hs1 : (∑ k : Fin es.length, if Finsupp.single (es[k.val]).1 (k.val + 1) +
        Finsupp.single (es[k.val]).2 (2 * es.length - k.val) =
        Finsupp.single v₀ (2 * es.length + 1) then (1 : F) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => ite_eq_right (hedge_ne_diag v₀ k)
    have hs2 : (∑ j : Fin n, if Finsupp.single j (2 * es.length + 1) =
        Finsupp.single v₀ (2 * es.length + 1) then (1 : F) else 0) = 1 := by
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro j _ hjv; rw [ite_eq_right]; intro h
        have := congrFun (congrArg DFunLike.coe h) j; simp [hjv.symm] at this
      · intro h; exact absurd (Finset.mem_univ v₀) h
    rw [hs1, hs2, zero_add]; exact one_ne_zero
  · by_cases ha1 : a.val = 1
    · have hda : homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut a =
          Finsupp.single u₀ (2 * es.length + 1) := by
        unfold homogCutRow homogCutCol
        rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_right ha0, dite_eq_left ha1, add_zero]
      rw [hda]
      have hs1 : (∑ k : Fin es.length, if Finsupp.single (es[k.val]).1 (k.val + 1) +
          Finsupp.single (es[k.val]).2 (2 * es.length - k.val) =
          Finsupp.single u₀ (2 * es.length + 1) then (1 : F) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right (hedge_ne_diag u₀ k)
      have hs2 : (∑ j : Fin n, if Finsupp.single j (2 * es.length + 1) =
          Finsupp.single u₀ (2 * es.length + 1) then (1 : F) else 0) = 1 := by
        rw [Finset.sum_eq_single u₀]
        · simp
        · intro j _ hju; rw [ite_eq_right]; intro h
          have := congrFun (congrArg DFunLike.coe h) j; simp [hju.symm] at this
        · intro h; exact absurd (Finset.mem_univ u₀) h
      rw [hs1, hs2, zero_add]; exact one_ne_zero
    · let k₀ := (eCut ⟨a.val - 2, by omega⟩).1
      have hda : homogCutRow es S u₀ eCut a + homogCutCol es S v₀ eCut a =
          Finsupp.single (es[k₀.val]).1 (k₀.val + 1) +
          Finsupp.single (es[k₀.val]).2 (2 * es.length - k₀.val) := by
        unfold homogCutRow homogCutCol
        rw [dite_eq_right ha0, dite_eq_right ha1, dite_eq_right ha0, dite_eq_right ha1]
        dsimp only [k₀]
        split_ifs
        · rfl
        · exact add_comm _ _
      rw [hda]
      have hne0 : (es[k₀.val]).1 ≠ (es[k₀.val]).2 := ne_of_lt (hlt _ (List.getElem_mem k₀.isLt))
      have hs1 : (∑ k : Fin es.length, if Finsupp.single (es[k.val]).1 (k.val + 1) +
          Finsupp.single (es[k.val]).2 (2 * es.length - k.val) =
          Finsupp.single (es[k₀.val]).1 (k₀.val + 1) +
          Finsupp.single (es[k₀.val]).2 (2 * es.length - k₀.val) then (1 : F) else 0) = 1 := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hkk0
          rw [ite_eq_right]; intro heq
          have hne12 : (es[k.val]).1 ≠ (es[k.val]).2 := ne_of_lt (hlt _ (List.getElem_mem k.isLt))
          have h1 := congrFun (congrArg DFunLike.coe heq) (es[k.val]).1
          simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hne12.symm,
            add_zero] at h1
          by_cases he1 : (es[k₀.val]).1 = (es[k.val]).1
          · by_cases he2 : (es[k₀.val]).2 = (es[k.val]).1
            · exact hne0 (he1.trans he2.symm)
            · rw [ite_eq_left he1, ite_eq_right he2, add_zero] at h1
              exact hkk0 (Fin.ext (by omega))
          · by_cases he2 : (es[k₀.val]).2 = (es[k.val]).1
            · rw [ite_eq_right he1, ite_eq_left he2, zero_add] at h1
              have := k.isLt; have := k₀.isLt; omega
            · rw [ite_eq_right he1, ite_eq_right he2] at h1; omega
        · intro h; exact absurd (Finset.mem_univ k₀) h
      have hs2 : (∑ j : Fin n, if Finsupp.single j (2 * es.length + 1) =
          Finsupp.single (es[k₀.val]).1 (k₀.val + 1) +
          Finsupp.single (es[k₀.val]).2 (2 * es.length - k₀.val) then (1 : F) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (hedge_ne_diag j k₀).symm
      rw [hs1, hs2, add_zero]; exact one_ne_zero

private theorem nisanRank_homogOrbitPoly_ge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e.1 < e.2 ∧ G.Adj e.1 e.2)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    cutSize G S + 2 ≤ nisanRank (homogOrbitPoly F es) S := by
  classical
  have hlt : ∀ e ∈ es, e.1 < e.2 := fun e he => ((hes e).mp he).1
  have hcut_card : (cutEdgeIdxs es S).card = cutSize G S := card_cutEdgeIdxs es hnd hes S
  obtain ⟨u₀, hu₀⟩ := hS
  obtain ⟨v₀, hv₀⟩ := hSc
  let eCut : Fin (cutEdgeIdxs es S).card ≃ cutEdgeIdxs es S :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (cutEdgeIdxs es S))).symm
  rw [← hcut_card]
  exact card_le_nisanRank_of_diag (homogOrbitPoly F es) S
    (fun idx => piVec es.length S + homogCutRow es S u₀ eCut idx)
    (fun idx => piVec es.length Sᶜ + homogCutCol es S v₀ eCut idx)
    (fun idx x hx => by
      rw [Finsupp.add_apply, piVec_apply, ite_eq_right hx,
        homogCutRow_supp es S hu₀ eCut idx hx, add_zero])
    (fun idx x hx => by
      rw [Finsupp.add_apply, piVec_apply, ite_eq_right (Finset.notMem_compl.mpr hx),
        homogCutCol_supp es S hv₀ eCut idx hx, add_zero])
    (fun _ _ hab => homogOrbitPoly_ge_off F es S hu₀ hv₀ eCut hab)
    (fun a => homogOrbitPoly_ge_on F es hlt S u₀ v₀ eCut a)

/-- **Exact Nisan rank of `homogOrbitPoly F es`** on any proper nonempty cut `S`
(`1 ≤ S.card ≤ n - 1`), when `es` enumerates the undirected edges of `G` without duplicates:
`nisanRank (homogOrbitPoly F es) S = cutSize G S + 2`. -/
theorem nisanRank_homogOrbitPoly {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e.1 < e.2 ∧ G.Adj e.1 e.2)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    nisanRank (homogOrbitPoly F es) S = cutSize G S + 2 :=
  le_antisymm (nisanRank_homogOrbitPoly_le F es hnd hes S)
    (nisanRank_homogOrbitPoly_ge F es hnd hes hS hSc)

/-- Exact ROABP width of `homogOrbitPoly F es` for `2 ≤ n`: `roWidth = cutwidth G + 2`. -/
theorem roWidth_homogOrbitPoly {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e.1 < e.2 ∧ G.Adj e.1 e.2) :
    roWidth (homogOrbitPoly F es) = cutwidth G + 2 := by
  have hlt : ∀ e ∈ es, e.1 < e.2 := fun e he => ((hes e).mp he).1
  have hne := homogOrbitPoly_ne_zero F (by omega) es hlt
  have hproper : ∀ (σ : Equiv.Perm (Fin n)),
      roWidthInOrder σ (homogOrbitPoly F es) =
        cutwidthOfOrder G ((finCongr (Fintype.card_fin n)).trans σ) + 2 := by
    intro σ
    rw [roWidthInOrder_eq_sup_proper hn hne σ]
    let π : Fin (Fintype.card (Fin n)) ≃ Fin n := (finCongr (Fintype.card_fin n)).trans σ
    have hsup_eq :
        ((Finset.Icc 1 (n - 1)).sup fun k => nisanRank (homogOrbitPoly F es) (prefixSet σ k)) =
        ((Finset.Icc 1 (n - 1)).sup fun k => cutSize G (layoutPrefix π k)) + 2 := by
      have hneIcc : (Finset.Icc 1 (n - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have heach : ∀ k ∈ Finset.Icc 1 (n - 1),
          nisanRank (homogOrbitPoly F es) (prefixSet σ k) = cutSize G (layoutPrefix π k) + 2 := by
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hkn := (Finset.mem_Icc.mp hk).2
        have hpref : prefixSet σ k = layoutPrefix π k := by
          ext x; simp [mem_prefixSet, mem_layoutPrefix, π]
        rw [hpref]
        have hcard : (layoutPrefix π k).card = k :=
          card_layoutPrefix π (by rw [Fintype.card_fin]; omega)
        have hS : (layoutPrefix π k).Nonempty := Finset.card_pos.mp (by omega)
        have hSc : (layoutPrefix π k)ᶜ.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
        exact nisanRank_homogOrbitPoly F es hnd hes hS hSc
      rw [Finset.sup_congr rfl heach]
      apply le_antisymm
      · refine Finset.sup_le fun k hk =>
          Nat.add_le_add_right (Finset.le_sup (f := fun k => cutSize G (layoutPrefix π k)) hk) 2
      · obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup _ hneIcc
          (fun k => cutSize G (layoutPrefix π k))
        rw [hmax]
        exact Finset.le_sup (f := fun k => cutSize G (layoutPrefix π k) + 2) hk
    rw [hsup_eq]
    congr 1
    -- `cutwidthOfOrder G π = sup_{k ∈ Icc 1 (n-1)} cutSize G (layoutPrefix π k)`.
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      exact cutSize_layoutPrefix_le_cutwidthOfOrder G π (by
        rw [Fintype.card_fin]; have := (Finset.mem_Icc.mp hk).2; omega)
    · rw [cutwidthOfOrder_le_iff]
      intro k hk
      rw [Fintype.card_fin] at hk
      by_cases h0 : k = 0
      · subst h0; simp
      · by_cases hlast : k = n
        · have hpref : layoutPrefix π k = Finset.univ := by
            rw [hlast]; simpa [Fintype.card_fin] using layoutPrefix_card π
          rw [hpref, cutSize_univ]; exact Nat.zero_le _
        · exact Finset.le_sup (f := fun j => cutSize G (layoutPrefix π j))
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := (cutwidth_le_iff G).mp le_rfl
    let σ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans π
    have h1 := roWidth_le_roWidthInOrder (by omega) hne σ
    rw [hproper σ] at h1
    have hπ_eq : (finCongr (Fintype.card_fin n)).trans σ = π := by
      ext x; simp [σ]
    rw [hπ_eq] at h1
    omega
  · obtain ⟨σ, hσ⟩ := exists_roWidthInOrder_eq_roWidth (by omega) hne
    rw [← hσ, hproper σ]
    have hcw := (cutwidth_le_iff G).mpr ⟨(finCongr (Fintype.card_fin n)).trans σ, le_rfl⟩
    omega

end HomogeneousOrbitPoly

end Papers.arxiv_2509_13238
