module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10246.WeaklyRevLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Pardue's Theorem: Moreno–Socías Implies Fröberg's Hilbert Series Conjecture

This module proves **Theorem 1 (Pardue 2010)** from Section 2.5 of Sakata–Takagi
(`arXiv:2505.10246`, `main.tex` lines 331–333) under standard Lean
axioms:

* `hilbertFunction_sup_singleton_bounds`: exact-sequence dimension bounds when adjoining a single
  homogeneous polynomial.
* `dropLastVar`, `hilbertFunction_succ_le_of_dropLastVar`: upper bound via specializing
  `x_{n+1} ↦ 0`.
* `holdsGenerically_hilbertFunction_le`: Zariski-openness of `h_{R/⟨F⟩}(t) ≤ c` via determinantal
  minors of the degree-`t` Sylvester/Macaulay matrix.
* `frobergConjecture_of_morenoSociasConjecture` (**Theorem 1**, `main.tex:331-333`): if the
  Moreno–Socías conjecture holds over an infinite field `k`, then Fröberg's Hilbert series
  conjecture holds over `k`.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

section HilbertBoundsAndOpenness

/-- Exact-sequence dimension inequality for adding one homogeneous polynomial `f` of degree `d`
to a homogeneous ideal `I`:
* for `t < d`, `h_{R/(I + ⟨f⟩)}(t) = h_{R/I}(t)`;
* for `d ≤ t`, `h_{R/I}(t) ≤ h_{R/(I + ⟨f⟩)}(t) + h_{R/I}(t - d)`. -/
theorem hilbertFunction_sup_singleton_bounds {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) (t : ℕ) :
    (t < d → hilbertFunction (I ⊔ Ideal.span {f}) t = hilbertFunction I t) ∧
    (d ≤ t →
      hilbertFunction I t ≤
        hilbertFunction (I ⊔ Ideal.span {f}) t + hilbertFunction I (t - d)) := by
  have hle : I ≤ I ⊔ Ideal.span {f} := le_sup_left
  let π : MvPolynomial σ k ⧸ I →ₐ[k] MvPolynomial σ k ⧸ (I ⊔ Ideal.span {f}) :=
    Ideal.Quotient.factorₐ k hle
  set V := (MvPolynomial.homogeneousSubmodule σ k t).map (Ideal.Quotient.mkₐ k I).toLinearMap
  set W := (MvPolynomial.homogeneousSubmodule σ k t).map
    (Ideal.Quotient.mkₐ k (I ⊔ Ideal.span {f})).toLinearMap
  have hV_fin : Module.Finite k V := by
    have := TauCeti.homogeneousSubmodule_moduleFinite (σ := σ) (R := k) t
    exact Module.Finite.map _ _
  have hmap : ∀ x ∈ V, π x ∈ W := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  let q : V →ₗ[k] W := (π.toLinearMap.comp V.subtype).codRestrict W (fun x ↦ hmap x.1 x.2)
  have hq_surj : Function.Surjective q := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨Ideal.Quotient.mk I g, ⟨g, hg, rfl⟩⟩, rfl⟩
  have hq_range : LinearMap.range q = ⊤ := LinearMap.range_eq_top.2 hq_surj
  have hrn : Module.finrank k W + Module.finrank k (LinearMap.ker q) = Module.finrank k V := by
    have h := LinearMap.finrank_range_add_finrank_ker q
    rwa [hq_range, finrank_top] at h
  constructor
  · intro htd
    have hker : LinearMap.ker q = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨x, g, hg, rfl⟩ hx
      apply Subtype.ext
      have hgJ : g ∈ I ⊔ Ideal.span {f} := by
        have h0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := congrArg Subtype.val hx
        exact Ideal.Quotient.eq_zero_iff_mem.1 h0
      rw [Submodule.mem_sup] at hgJ
      obtain ⟨a, haI, b, hb, hab⟩ := hgJ
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨c, rfl⟩ := hb
      have hcomp := congrArg (MvPolynomial.homogeneousComponent t) hab
      rw [MvPolynomial.homogeneousComponent_eq_self hg, map_add,
        show f * c = c * f from mul_comm f c,
        MvPolynomial.IsHomogeneous.homogeneousComponent_mul_right hf c t] at hcomp
      have hnot : ¬ d ≤ t := not_le.2 htd
      simp only [hnot, ↓reduceIte, add_zero] at hcomp
      have ha_mem : MvPolynomial.homogeneousComponent t a ∈ I :=
        (MvPolynomial.mem_iff_homogeneousComponent_mem hI a).1 haI t
      rw [hcomp] at ha_mem
      exact Ideal.Quotient.eq_zero_iff_mem.2 ha_mem
    have hker0 : Module.finrank k (LinearMap.ker q) = 0 := by rw [hker, finrank_bot]
    rw [hilbertFunction_eq_finrank, hilbertFunction_eq_finrank]
    change Module.finrank k W = Module.finrank k V
    omega
  · intro hdt
    set U := (MvPolynomial.homogeneousSubmodule σ k (t - d)).map
      (Ideal.Quotient.mkₐ k I).toLinearMap
    have hU_fin : Module.Finite k U := by
      have := TauCeti.homogeneousSubmodule_moduleFinite (σ := σ) (R := k) (t - d)
      exact Module.Finite.map _ _
    let mulF : MvPolynomial σ k ⧸ I →ₗ[k] MvPolynomial σ k ⧸ I :=
      LinearMap.mulLeft k (Ideal.Quotient.mk I f)
    have hmul_mem : ∀ x ∈ U, mulF x ∈ V := by
      rintro _ ⟨h, hh, rfl⟩
      refine ⟨f * h, ?_, by simp [mulF, map_mul]⟩
      have hdeg : d + (t - d) = t := Nat.add_sub_of_le hdt
      simpa [hdeg] using MvPolynomial.IsHomogeneous.mul hf hh
    let μ : U →ₗ[k] V := (mulF.comp U.subtype).codRestrict V (fun x ↦ hmul_mem x.1 x.2)
    have hker_le : LinearMap.ker q ≤ LinearMap.range μ := by
      rintro ⟨x, g, hg, rfl⟩ hx
      have hgJ : g ∈ I ⊔ Ideal.span {f} := by
        have h0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := congrArg Subtype.val hx
        exact Ideal.Quotient.eq_zero_iff_mem.1 h0
      rw [Submodule.mem_sup] at hgJ
      obtain ⟨a, haI, b, hb, hab⟩ := hgJ
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨c, rfl⟩ := hb
      have hcomp := congrArg (MvPolynomial.homogeneousComponent t) hab
      rw [MvPolynomial.homogeneousComponent_eq_self hg, map_add,
        show f * c = c * f from mul_comm f c,
        MvPolynomial.IsHomogeneous.homogeneousComponent_mul_right hf c t] at hcomp
      simp only [hdt, ↓reduceIte] at hcomp
      have ha_mem : MvPolynomial.homogeneousComponent t a ∈ I :=
        (MvPolynomial.mem_iff_homogeneousComponent_mem hI a).1 haI t
      refine ⟨⟨Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent (t - d) c),
        ⟨MvPolynomial.homogeneousComponent (t - d) c,
          MvPolynomial.homogeneousComponent_isHomogeneous (t - d) c, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk I f *
          Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent (t - d) c) =
        Ideal.Quotient.mk I g
      rw [← map_mul, mul_comm f, Ideal.Quotient.eq]
      have hsub : MvPolynomial.homogeneousComponent (t - d) c * f - g =
          -(MvPolynomial.homogeneousComponent t a) := by
        rw [← hcomp]
        ring
      rw [hsub]
      exact I.neg_mem ha_mem
    have hker_le_U : Module.finrank k (LinearMap.ker q) ≤ Module.finrank k U := by
      calc Module.finrank k (LinearMap.ker q)
          ≤ Module.finrank k (LinearMap.range μ) := Submodule.finrank_mono hker_le
        _ ≤ Module.finrank k U := LinearMap.finrank_range_le μ
    rw [hilbertFunction_eq_finrank, hilbertFunction_eq_finrank, hilbertFunction_eq_finrank]
    change Module.finrank k V ≤ Module.finrank k W + Module.finrank k U
    omega

/-- Specialization homomorphism `π_n : k[x_1, …, x_{n+1}] →ₐ[k] k[x_1, …, x_n]` setting
`x_{n+1} ↦ 0`. -/
noncomputable def dropLastVar {k : Type*} [CommSemiring k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval
    (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) k) (MvPolynomial.X : Fin n → _) 0)

/-- `dropLastVar n` preserves homogeneity of every degree `d`. -/
theorem dropLastVar_isHomogeneous {k : Type*} [CommSemiring k] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) k} (hf : f.IsHomogeneous d) :
    (dropLastVar n f).IsHomogeneous d := by
  have h1 : ∀ i : Fin (n + 1),
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) k)
        (MvPolynomial.X : Fin n → _) 0 i).IsHomogeneous 1 := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using MvPolynomial.isHomogeneous_zero (Fin n) k 1
    · simpa using MvPolynomial.isHomogeneous_X k j
  have h := MvPolynomial.IsHomogeneous.aeval hf _ h1
  simpa [dropLastVar, mul_one] using h

/-- Embedding `k[x_1, …, x_n] →ₐ[k] k[x_1, …, x_{n+1}]` along `Fin.castSucc`. -/
noncomputable def liftLastVar {k : Type*} [CommSemiring k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  MvPolynomial.rename Fin.castSucc

/-- `dropLastVar n (liftLastVar n g) = g`. -/
@[simp]
theorem dropLastVar_liftLastVar {k : Type*} [CommSemiring k] (n : ℕ)
    (g : MvPolynomial (Fin n) k) :
    dropLastVar n (liftLastVar n g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [dropLastVar, liftLastVar]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp]
    simp [dropLastVar, liftLastVar]

/-- `liftLastVar n` preserves homogeneity of every degree `d`. -/
theorem liftLastVar_isHomogeneous {k : Type*} [CommSemiring k] {n d : ℕ}
    {g : MvPolynomial (Fin n) k} (hg : g.IsHomogeneous d) :
    (liftLastVar n g).IsHomogeneous d := by
  have h1 : ∀ i : Fin n,
      ((MvPolynomial.X ∘ Fin.castSucc) i : MvPolynomial (Fin (n + 1)) k).IsHomogeneous 1 :=
    fun i ↦ MvPolynomial.isHomogeneous_X k i.castSucc
  have h := MvPolynomial.IsHomogeneous.aeval hg (MvPolynomial.X ∘ Fin.castSucc) h1
  simpa [liftLastVar, MvPolynomial.rename_eq_aeval, mul_one] using h

/-- The kernel of `dropLastVar n` is `Ideal.span {X (Fin.last n)}`. -/
theorem ker_dropLastVar {k : Type*} [CommRing k] (n : ℕ) :
    RingHom.ker (dropLastVar (k := k) n).toRingHom =
      Ideal.span {MvPolynomial.X (Fin.last n)} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hsub : ∀ p : MvPolynomial (Fin (n + 1)) k,
        p - liftLastVar n (dropLastVar n p) ∈ Ideal.span {MvPolynomial.X (Fin.last n)} := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [dropLastVar, liftLastVar]
      | add p q hp hq =>
        have heq : p + q - liftLastVar n (dropLastVar n (p + q)) =
            (p - liftLastVar n (dropLastVar n p)) + (q - liftLastVar n (dropLastVar n q)) := by
          simp only [map_add]; ring
        rw [heq]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h0 : dropLastVar n (p * MvPolynomial.X (Fin.last n)) = 0 := by
            simp [dropLastVar]
          rw [h0, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
        · have heq : p * MvPolynomial.X j.castSucc -
              liftLastVar n (dropLastVar n (p * MvPolynomial.X j.castSucc)) =
              (p - liftLastVar n (dropLastVar n p)) * MvPolynomial.X j.castSucc := by
            simp only [map_mul, dropLastVar, liftLastVar, MvPolynomial.aeval_X, Fin.snoc_castSucc,
              MvPolynomial.rename_X]
            ring
          rw [heq]
          exact Ideal.mul_mem_right _ _ hp
    have h1 := hsub f
    have hf' : dropLastVar n f = 0 := hf
    simpa [hf'] using h1
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [dropLastVar]

/-- Project a homogeneous sequence in `n + 1` variables to `n` variables by setting
`x_{n+1} = 0`. -/
noncomputable def dropLastVarSeq {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k (n + 1) d) : HomogSeq k n d :=
  fun i ↦ ⟨dropLastVar n (F i).1, dropLastVar_isHomogeneous (F i).2⟩

/-- Setting `x_{n+1} = 0` yields the same Hilbert function as quotienting by
`⟨F⟩ + ⟨x_{n+1}⟩`. -/
theorem hilbertFunction_sup_X_last_eq_dropLastVar {k : Type*} [Field k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k (n + 1) d) (t : ℕ) :
    hilbertFunction (seqIdeal F ⊔ Ideal.span {MvPolynomial.X (Fin.last n)}) t =
      hilbertFunction (seqIdeal (dropLastVarSeq F)) t := by
  let I := seqIdeal F ⊔ Ideal.span {MvPolynomial.X (Fin.last n)}
  let J := seqIdeal (dropLastVarSeq F)
  have hmapI : I.map (dropLastVar n).toRingHom = J := by
    rw [show I = seqIdeal F ⊔ Ideal.span {MvPolynomial.X (Fin.last n)} from rfl,
      Ideal.map_sup, seqIdeal_eq_span, Ideal.map_span, Ideal.map_span]
    have hzero :
        Ideal.span ((dropLastVar (k := k) n).toRingHom '' {MvPolynomial.X (Fin.last n)}) = ⊥ := by
      rw [Set.image_singleton]
      have hX0 : (dropLastVar (k := k) n).toRingHom (MvPolynomial.X (Fin.last n)) = 0 := by
        simp [dropLastVar]
      rw [hX0, Ideal.span_singleton_eq_bot]
    rw [hzero, sup_bot_eq]
    dsimp only [J]
    rw [seqIdeal_eq_span]
    congr 1
    ext x
    simp [dropLastVarSeq]
  have hker_le : RingHom.ker (dropLastVar (k := k) n).toRingHom ≤ I := by
    rw [ker_dropLastVar]
    exact le_sup_right
  have hpre : ∀ f : MvPolynomial (Fin (n + 1)) k, dropLastVar n f ∈ J ↔ f ∈ I := by
    intro f
    constructor
    · intro hf
      rw [← hmapI] at hf
      have hsurj : Function.Surjective (dropLastVar (k := k) n).toRingHom :=
        fun g ↦ ⟨liftLastVar n g, dropLastVar_liftLastVar n g⟩
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hf
      obtain ⟨g, hgI, hgf⟩ := hf
      have hdiff : f - g ∈ RingHom.ker (dropLastVar (k := k) n).toRingHom := by
        rw [RingHom.mem_ker, map_sub]
        change dropLastVar n f - (dropLastVar n).toRingHom g = 0
        rw [hgf, sub_self]
      have hfg : f = (f - g) + g := by ring
      rw [hfg]
      exact I.add_mem (hker_le hdiff) hgI
    · intro hf
      rw [← hmapI]
      exact Ideal.mem_map_of_mem _ hf
  let φ : MvPolynomial (Fin (n + 1)) k ⧸ I →ₗ[k] MvPolynomial (Fin n) k ⧸ J :=
    Submodule.liftQ (I.restrictScalars k)
      ((Ideal.Quotient.mkₐ k J).toLinearMap.comp (dropLastVar n).toLinearMap)
      (fun f hf ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (hpre f).2 hf)
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hfJ : dropLastVar n f ∈ J := by
      have h0 : Ideal.Quotient.mk J (dropLastVar n f) = 0 := hx
      exact Ideal.Quotient.eq_zero_iff_mem.1 h0
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hpre f).1 hfJ)
  set V := (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k t).map
    (Ideal.Quotient.mkₐ k I).toLinearMap
  set W := (MvPolynomial.homogeneousSubmodule (Fin n) k t).map
    (Ideal.Quotient.mkₐ k J).toLinearMap
  have hφ_maps : ∀ x ∈ V, φ x ∈ W := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨dropLastVar n f, dropLastVar_isHomogeneous hf, rfl⟩
  let e : V ≃ₗ[k] W := LinearEquiv.ofBijective
    ((φ.comp V.subtype).codRestrict W fun x ↦ hφ_maps x.1 x.2)
    ⟨fun x y hxy ↦ Subtype.ext (hφ_inj (congrArg Subtype.val hxy)), by
      rintro ⟨_, g, hg, rfl⟩
      have hlift_hom : (liftLastVar n g).IsHomogeneous t := liftLastVar_isHomogeneous hg
      refine ⟨⟨Ideal.Quotient.mk I (liftLastVar n g), ⟨liftLastVar n g, hlift_hom, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk J (dropLastVar n (liftLastVar n g)) = Ideal.Quotient.mk J g
      rw [dropLastVar_liftLastVar]⟩
  rw [hilbertFunction_eq_finrank, hilbertFunction_eq_finrank]
  exact e.finrank_eq

/-- Upper bound for the Hilbert function in `n + 1` variables from setting `x_{n+1} = 0`:
`h_{R/⟨F⟩}(t + 1) ≤ h_{R/⟨F⟩}(t) + h_{R'/⟨π(F)⟩}(t + 1)`. -/
theorem hilbertFunction_succ_le_of_dropLastVar {k : Type*} [Field k] {n m : ℕ} {d : Fin m → ℕ}
    (F : HomogSeq k (n + 1) d) (t : ℕ) :
    hilbertFunction (seqIdeal F) (t + 1) ≤
      hilbertFunction (seqIdeal F) t + hilbertFunction (seqIdeal (dropLastVarSeq F)) (t + 1) := by
  have h := (hilbertFunction_sup_singleton_bounds (isHomogeneous_seqIdeal F)
    (MvPolynomial.isHomogeneous_X k (Fin.last n)) (t + 1)).2 (Nat.succ_le_succ (Nat.zero_le t))
  rw [Nat.add_sub_cancel, hilbertFunction_sup_X_last_eq_dropLastVar] at h
  omega

/-- **Zariski-openness of `h_{R/⟨F⟩}(t) ≤ c`**: if a single homogeneous sequence `F₀` achieves
`h_{R/⟨F₀⟩}(t) ≤ c`, then `h_{R/⟨F⟩}(t) ≤ c` holds generically on `HomogSeq k n d`. -/
theorem holdsGenerically_hilbertFunction_le {k : Type*} [Field k] {n m : ℕ} {d : Fin m → ℕ}
    (t c : ℕ) (h_ex : ∃ F₀ : HomogSeq k n d, hilbertFunction (seqIdeal F₀) t ≤ c) :
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦ hilbertFunction (seqIdeal F) t ≤ c := by
  classical
  let RowIdx := {a : Fin n →₀ ℕ // a.degree = t}
  let eRow : RowIdx ≃ monomialsOfDegree (Fin n) t :=
    Equiv.subtypeEquivRight fun _ ↦ mem_monomialsOfDegree.symm
  let _ : Fintype RowIdx := Fintype.ofEquiv (monomialsOfDegree (Fin n) t) eRow.symm
  let ColIdx := Σ i : Fin m, {b : monomialsOfDegree (Fin n) (t - d i) // d i ≤ t}
  have hRowFin : Fintype.card RowIdx = (monomialsOfDegree (Fin n) t).card := by
    rw [Fintype.card_congr eRow, Fintype.card_coe]
  by_cases htriv : Fintype.card RowIdx ≤ c
  · refine holdsGenerically_of_forall fun F ↦ ?_
    have hle : hilbertFunction (seqIdeal F) t ≤
        hilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) t :=
      hilbertFunction_antitone_ideal
        (by rw [← monomialIdeal_empty k]; exact isHomogeneous_monomialIdeal _)
        (isHomogeneous_seqIdeal F) bot_le t
    rw [hilbertFunction_bot, ← card_monomialsOfDegree (Fin n) t, ← hRowFin] at hle
    exact hle.trans htriv
  -- Build the generic degree-`t` Macaulay matrix over `MvPolynomial (SeqCoordIdx n d) k`.
  let A_gen : Matrix RowIdx ColIdx (MvPolynomial (SeqCoordIdx n d) k) :=
    Matrix.of fun row col ↦
      if hle : col.2.1.1 ≤ row.1 then
        have hdeg : (row.1 - col.2.1.1).degree = d col.1 := by
          have hadd : row.1 - col.2.1.1 + col.2.1.1 = row.1 := tsub_add_cancel_of_le hle
          have h1 := congrArg Finsupp.degree hadd
          rw [map_add, row.2, mem_monomialsOfDegree.1 col.2.1.2] at h1
          have h2 := col.2.2
          omega
        MvPolynomial.X ⟨col.1, ⟨row.1 - col.2.1.1, hdeg⟩⟩
      else
        0
  have hrank_eq : ∀ F : HomogSeq k n d,
      hilbertFunction (seqIdeal F) t + (A_gen.map (MvPolynomial.eval (seqCoords F))).rank =
        Fintype.card RowIdx := by
    intro F
    let A := A_gen.map (MvPolynomial.eval (seqCoords F))
    let bR : Module.Basis RowIdx k (MvPolynomial.homogeneousSubmodule (Fin n) k t) :=
      TauCeti.homogeneousMonomialBasis t
    have hA_col : ∀ col : ColIdx,
        bR.equivFun ⟨MvPolynomial.monomial col.2.1.1 (1 : k) * (F col.1).1, by
          have h1 := MvPolynomial.isHomogeneous_monomial (1 : k)
            (d := col.2.1.1) (mem_monomialsOfDegree.1 col.2.1.2)
          have hsum : t - d col.1 + d col.1 = t := Nat.sub_add_cancel col.2.2
          simpa [hsum] using h1.mul (F col.1).2⟩ = fun row ↦ A row col := by
      intro col
      ext row
      rw [Module.Basis.equivFun_apply, TauCeti.homogeneousMonomialBasis_repr_apply]
      change (MvPolynomial.monomial col.2.1.1 (1 : k) * (F col.1).1).coeff row.1 =
        MvPolynomial.eval (seqCoords F) (A_gen row col)
      rw [MvPolynomial.coeff_monomial_mul']
      simp only [A_gen, Matrix.of_apply]
      split_ifs with hle
      · rw [one_mul, MvPolynomial.eval_X, seqCoords_apply]
      · simp
    let q : MvPolynomial.homogeneousSubmodule (Fin n) k t →ₗ[k]
        MvPolynomial (Fin n) k ⧸ seqIdeal F :=
      (Ideal.Quotient.mkₐ k (seqIdeal F)).toLinearMap.comp (Submodule.subtype _)
    have hker_eq : (LinearMap.ker q).map bR.equivFun.toLinearMap = LinearMap.range A.mulVecLin := by
      refine le_antisymm ?_ ?_
      · rintro y ⟨p, hp, rfl⟩
        have hpI : (p : MvPolynomial (Fin n) k) ∈ seqIdeal F :=
          Ideal.Quotient.eq_zero_iff_mem.1 hp
        rw [seqIdeal_eq_span, Ideal.mem_span_range_iff_exists_fun] at hpI
        obtain ⟨g, hg⟩ := hpI
        let v : ColIdx → k := fun col ↦ (g col.1).coeff col.2.1.1
        refine ⟨v, ?_⟩
        ext row
        have hcomp := congrArg (MvPolynomial.homogeneousComponent t) hg
        rw [MvPolynomial.homogeneousComponent_eq_self p.2, map_sum] at hcomp
        have hcoeff := congrArg (fun f : MvPolynomial (Fin n) k ↦ f.coeff row.1) hcomp.symm
        symm
        change (bR.equivFun p) row = _
        rw [Module.Basis.equivFun_apply, TauCeti.homogeneousMonomialBasis_repr_apply, hcoeff,
          MvPolynomial.coeff_sum]
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.IsHomogeneous.homogeneousComponent_mul_right (F i).2 (g i) t]
        split_ifs with hdi
        · have hhom_eq : MvPolynomial.homogeneousComponent (t - d i) (g i) =
              ∑ b : {b : monomialsOfDegree (Fin n) (t - d i) // d i ≤ t},
                (g i).coeff b.1.1 • MvPolynomial.monomial b.1.1 (1 : k) := by
            ext a
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
            simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite,
              mul_one, mul_zero]
            by_cases ha : a.degree = t - d i
            · simp only [ha, ↓reduceIte]
              let b₀ : {b : monomialsOfDegree (Fin n) (t - d i) // d i ≤ t} :=
                ⟨⟨a, mem_monomialsOfDegree.2 ha⟩, hdi⟩
              rw [Finset.sum_eq_single b₀]
              · simp [b₀]
              · intro b _ hne
                have hval : b.1.1 ≠ a := fun h ↦ hne (Subtype.ext (Subtype.ext h))
                simp [hval]
              · intro h; exact absurd (Finset.mem_univ b₀) h
            · simp only [ha, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              have hne : b.1.1 ≠ a := by
                intro h; subst h; exact ha (mem_monomialsOfDegree.1 b.1.2)
              simp [hne]
          rw [hhom_eq, Finset.sum_mul, MvPolynomial.coeff_sum]
          symm
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
          have hc := congrFun (hA_col ⟨i, b⟩) row
          rw [Module.Basis.equivFun_apply, TauCeti.homogeneousMonomialBasis_repr_apply] at hc
          rw [hc]
        · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ absurd b.2 hdi
      · rintro y ⟨v, rfl⟩
        let p_poly : MvPolynomial (Fin n) k :=
          ∑ col : ColIdx, v col • (MvPolynomial.monomial col.2.1.1 (1 : k) * (F col.1).1)
        have hp_hom : p_poly ∈ MvPolynomial.homogeneousSubmodule (Fin n) k t := by
          refine Submodule.sum_mem _ fun col _ ↦ Submodule.smul_mem _ _ ?_
          have h1 := MvPolynomial.isHomogeneous_monomial (1 : k)
            (d := col.2.1.1) (mem_monomialsOfDegree.1 col.2.1.2)
          have hsum : t - d col.1 + d col.1 = t := Nat.sub_add_cancel col.2.2
          simpa [hsum] using h1.mul (F col.1).2
        refine ⟨⟨p_poly, hp_hom⟩, ?_, ?_⟩
        · change Ideal.Quotient.mk (seqIdeal F) p_poly = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          refine Submodule.sum_mem _ fun col _ ↦ ?_
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (mem_seqIdeal F col.1))
        · ext row
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          change bR.equivFun ⟨p_poly, hp_hom⟩ row = _
          rw [Module.Basis.equivFun_apply, TauCeti.homogeneousMonomialBasis_repr_apply]
          simp only [p_poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun col _ ↦ ?_
          have hc := congrFun (hA_col col) row
          rw [Module.Basis.equivFun_apply, TauCeti.homogeneousMonomialBasis_repr_apply] at hc
          rw [hc, mul_comm]
    have hfin : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin n) k t) :=
      TauCeti.homogeneousSubmodule_moduleFinite t
    have hrn := LinearMap.finrank_range_add_finrank_ker q
    have hrange : LinearMap.range q =
        (MvPolynomial.homogeneousSubmodule (Fin n) k t).map
          (Ideal.Quotient.mkₐ k (seqIdeal F)).toLinearMap := by
      ext x
      simp [q]
    have hker_rank : Module.finrank k (LinearMap.ker q) = A.rank := by
      have h1 : Module.finrank k ((LinearMap.ker q).map bR.equivFun.toLinearMap) =
          Module.finrank k (LinearMap.ker q) :=
        (bR.equivFun.submoduleMap (LinearMap.ker q)).finrank_eq.symm
      rw [← h1, hker_eq, Matrix.rank]
    have hdom : Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin n) k t) =
        Fintype.card RowIdx := by
      rw [Module.finrank_eq_card_basis bR]
    rw [hilbertFunction_eq_finrank, ← hrange, ← hker_rank, ← hdom]
    exact hrn
  obtain ⟨F₀, hF₀⟩ := h_ex
  let p := Fintype.card RowIdx - c
  have hp_le : p ≤ (A_gen.map (MvPolynomial.eval (seqCoords F₀))).rank := by
    have h := hrank_eq F₀
    omega
  obtain ⟨r, col, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hp_le
  let Q : MvPolynomial (SeqCoordIdx n d) k := (A_gen.submatrix r col).det
  have hQ_eval : ∀ F : HomogSeq k n d,
      MvPolynomial.eval (seqCoords F) Q =
        ((A_gen.map (MvPolynomial.eval (seqCoords F))).submatrix r col).det := by
    intro F
    exact RingHom.map_det_submatrix (MvPolynomial.eval (seqCoords F)) A_gen r col
  rw [holdsGenerically_iff]
  refine ⟨Q, ?_, fun F hQF ↦ ?_⟩
  · intro hQ0
    have := hQ_eval F₀
    rw [hQ0, map_zero] at this
    exact hdet this.symm
  · rw [hQ_eval F] at hQF
    have hrk : p ≤ (A_gen.map (MvPolynomial.eval (seqCoords F))).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨r, col, hQF⟩
    have h := hrank_eq F
    omega

end HilbertBoundsAndOpenness

section PardueTheorem

/-- Pullback of `HoldsGenerically` along dropping the last polynomial `F ↦ (f_1, …, f_m)`. -/
theorem holdsGenerically_castSucc {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin (m + 1) → ℕ}
    {P : HomogSeq k n (fun i : Fin m ↦ d i.castSucc) → Prop} (hP : HoldsGenerically P) :
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦ P (fun i ↦ F i.castSucc) := by
  obtain ⟨Q, hQ0, hQP⟩ := holdsGenerically_iff.1 hP
  let incl : SeqCoordIdx n (fun i : Fin m ↦ d i.castSucc) → SeqCoordIdx n d :=
    fun ⟨i, a⟩ ↦ ⟨i.castSucc, a⟩
  have hinj : Function.Injective incl := by
    rintro ⟨i₁, ⟨a₁, ha₁⟩⟩ ⟨i₂, ⟨a₂, ha₂⟩⟩ h
    have hi : i₁ = i₂ := Fin.castSucc_injective m (by simpa [incl] using congrArg Sigma.fst h)
    subst hi
    have ha : a₁ = a₂ := by
      have h2 := congrArg (fun s : SeqCoordIdx n d ↦ s.2.1) h
      simpa [incl] using h2
    subst ha
    rfl
  rw [holdsGenerically_iff]
  refine ⟨MvPolynomial.rename incl Q, ?_, fun F hF ↦ ?_⟩
  · intro h0
    exact hQ0 (MvPolynomial.rename_injective incl hinj (by simpa using h0))
  · rw [MvPolynomial.eval_rename] at hF
    refine hQP (fun i ↦ F i.castSucc) ?_
    have hcoords : seqCoords F ∘ incl = seqCoords (fun i ↦ F i.castSucc) := by
      funext ⟨i, a⟩
      simp [incl, seqCoords_apply]
    rwa [hcoords] at hF

/-- Coefficient identity for `dropLastVar`:
`(dropLastVar n f).coeff a = f.coeff (mapDomain Fin.castSucc a)`. -/
theorem coeff_dropLastVar {k : Type*} [CommSemiring k] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) (a : Fin n →₀ ℕ) :
    (dropLastVar n f).coeff a = f.coeff (a.mapDomain Fin.castSucc) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [dropLastVar, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    let gVar : Fin (n + 1) → MvPolynomial (Fin n) k :=
      Fin.snoc (α := fun _ ↦ MvPolynomial (Fin n) k) (MvPolynomial.X : Fin n → _) 0
    by_cases hlast : b (Fin.last n) = 0
    · let b' : Fin n →₀ ℕ := b.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
      have hb_eq : b'.mapDomain Fin.castSucc = b := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [hlast, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩
          exact Fin.castSucc_ne_last i hi
        · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n) b' i]
          simp [b']
      have hprod : (b.prod fun i e ↦ gVar i ^ e) = MvPolynomial.monomial b' (1 : k) := by
        rw [← hb_eq, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp only [gVar, Fin.snoc_castSucc, MvPolynomial.monomial_eq, map_one, one_mul]
      change (MvPolynomial.C c * (b.prod fun i e ↦ gVar i ^ e)).coeff a = _
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      have hiff : b' = a ↔ b = a.mapDomain Fin.castSucc := by
        constructor
        · rintro rfl; exact hb_eq.symm
        · intro h
          exact Finsupp.mapDomain_injective (Fin.castSucc_injective n) (hb_eq.trans h)
      simp [hiff]
    · have hprod0 : (b.prod fun i e ↦ gVar i ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (i := Fin.last n) (Finsupp.mem_support_iff.2 hlast) ?_
        simp [gVar, zero_pow hlast]
      change (MvPolynomial.C c * (b.prod fun i e ↦ gVar i ^ e)).coeff a = _
      rw [hprod0, mul_zero, MvPolynomial.coeff_monomial]
      have hne : b ≠ a.mapDomain Fin.castSucc := by
        intro h
        have hval := congrArg (fun x : Fin (n + 1) →₀ ℕ ↦ x (Fin.last n)) h
        rw [Finsupp.mapDomain_of_notMem_range] at hval
        · exact hlast hval
        · rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
      simp [hne]
  | add p q hp hq => simp [map_add, hp, hq]

/-- Pullback of `HoldsGenerically` along `dropLastVarSeq` (`x_{n+1} ↦ 0`). -/
theorem holdsGenerically_dropLastVar {k : Type*} [CommSemiring k] {n m : ℕ} {d : Fin m → ℕ}
    {P : HomogSeq k n d → Prop} (hP : HoldsGenerically P) :
    HoldsGenerically (k := k) (n := n + 1) (d := d) fun F ↦ P (dropLastVarSeq F) := by
  obtain ⟨Q, hQ0, hQP⟩ := holdsGenerically_iff.1 hP
  let incl : SeqCoordIdx n d → SeqCoordIdx (n + 1) d :=
    fun ⟨i, ⟨a, ha⟩⟩ ↦ ⟨i, ⟨a.mapDomain Fin.castSucc, by
      change (a.mapDomain Fin.castSucc).sum (fun _ x ↦ x) = d i
      rw [Finsupp.sum_mapDomain_index_inj (Fin.castSucc_injective n)]
      exact ha⟩⟩
  have hinj : Function.Injective incl := by
    rintro ⟨i₁, ⟨a₁, ha₁⟩⟩ ⟨i₂, ⟨a₂, ha₂⟩⟩ h
    have hi : i₁ = i₂ := by simpa [incl] using congrArg Sigma.fst h
    subst hi
    have ha : a₁.mapDomain Fin.castSucc = a₂.mapDomain Fin.castSucc := by
      have h2 := congrArg (fun s : SeqCoordIdx (n + 1) d ↦ s.2.1) h
      simpa [incl] using h2
    have ha' := Finsupp.mapDomain_injective (Fin.castSucc_injective n) ha
    subst ha'
    rfl
  rw [holdsGenerically_iff]
  refine ⟨MvPolynomial.rename incl Q, ?_, fun F hF ↦ ?_⟩
  · intro h0
    exact hQ0 (MvPolynomial.rename_injective incl hinj (by simpa using h0))
  · rw [MvPolynomial.eval_rename] at hF
    refine hQP (dropLastVarSeq F) ?_
    have hcoords : seqCoords F ∘ incl = seqCoords (dropLastVarSeq F) := by
      funext ⟨i, ⟨a, ha⟩⟩
      simp [seqCoords_apply, dropLastVarSeq, incl, coeff_dropLastVar]
    rwa [hcoords] at hF

/-- **Theorem 1 (Pardue 2010)** (`main.tex:331-333`): if the Moreno–Socías conjecture holds over
an infinite field `k`, then Fröberg's Hilbert series formula holds for generic sequences of every
length `m`, variable count `n`, and positive degree tuple `d`. -/
theorem frobergConjecture_of_morenoSociasConjecture {k : Type*} [Field k] [Infinite k]
    (hMS : MorenoSociasConjecture k) : FrobergConjecture k := by
  rw [frobergConjecture_iff]
  rw [morenoSociasConjecture_iff] at hMS
  intro n m
  induction m generalizing n with
  | zero =>
    intro d _
    refine holdsGenerically_of_forall fun F ↦ ?_
    have hbot : seqIdeal F = ⊥ := by
      rw [seqIdeal_eq_span, Set.range_eq_empty, Ideal.span_empty]
    rw [hbot, hilbertSeries_bot, Fintype.card_fin, frobergSeries_zero_m]
  | succ m ihm =>
    induction n with
    | zero =>
      intro d hd
      refine holdsGenerically_of_forall fun F ↦ ?_
      have hbot : seqIdeal F = ⊥ := by
        rw [seqIdeal_eq_span, Ideal.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        have hhom : (F i).1.IsHomogeneous (d i) := (F i).2
        have h0 : (F i).1.IsHomogeneous 0 := MvPolynomial.isHomogeneous_of_isEmpty (Fin 0) k (F i).1
        ext a
        by_contra hne
        have hsupp : a ∈ (F i).1.support := MvPolynomial.mem_support_iff.2 (by simpa using hne)
        have h1 := hhom (MvPolynomial.mem_support_iff.1 hsupp)
        have h2 := h0 (MvPolynomial.mem_support_iff.1 hsupp)
        have := hd i
        omega
      rw [hbot, hilbertSeries_bot, Fintype.card_fin, pow_zero, frobergSeries_zero_n d hd]
    | succ n ihn =>
      intro d hd
      set d' : Fin m → ℕ := fun i ↦ d i.castSucc
      have hd' : ∀ i, 0 < d' i := fun i ↦ hd i.castSucc
      have hdm : 0 < d (Fin.last m) := hd (Fin.last m)
      have hprev : HoldsGenerically (k := k) (n := n + 1) (d := d') fun F' ↦
          hilbertSeries (seqIdeal F') = frobergSeries (n + 1) d' :=
        ihm (n + 1) d' hd'
      by_cases hnm : n + 1 ≤ m + 1
      · -- Case `n + 1 ≤ m + 1`: `frobergSeries (n + 1) d` has finite cutoff `k'`.
        have hMS_prev := hMS (n + 1) m d' hd'
        obtain ⟨F₀', hF₀'_hilb, hF₀'_wrl⟩ := (hprev.and hMS_prev).exists
        let fLast : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k (d (Fin.last m)) :=
          ⟨MvPolynomial.X (Fin.last n) ^ d (Fin.last m), by
            rw [MvPolynomial.X_pow_eq_monomial]
            exact MvPolynomial.isHomogeneous_monomial (1 : k) (by simp)⟩
        let F₀ : HomogSeq k (n + 1) d := Fin.snoc F₀' fLast
        have hF₀_ideal : seqIdeal F₀ =
            seqIdeal F₀' ⊔ Ideal.span {MvPolynomial.X (Fin.last n) ^ d (Fin.last m)} := by
          rw [seqIdeal_eq_span, seqIdeal_eq_span, ← Ideal.span_union]
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · right; simp [F₀, fLast]
            · left; exact ⟨j, by simp [F₀]⟩
          · rintro (⟨j, rfl⟩ | rfl)
            · exact ⟨j.castSucc, by simp [F₀]⟩
            · exact ⟨Fin.last m, by simp [F₀, fLast]⟩
        set J₀ := Ideal.span ((degRevLex (σ := Fin (n + 1))).leadingTerm ''
          (seqIdeal F₀' : Set (MvPolynomial (Fin (n + 1)) k)))
        have hJ₀_le : J₀ ⊔ Ideal.span {MvPolynomial.X (Fin.last n) ^ d (Fin.last m)} ≤
            Ideal.span ((degRevLex (σ := Fin (n + 1))).leadingTerm ''
              (seqIdeal F₀ : Set (MvPolynomial (Fin (n + 1)) k))) := by
          refine sup_le ?_ ?_
          · exact Ideal.span_mono
              (Set.image_mono (SetLike.coe_subset_coe.2 (hF₀_ideal ▸ le_sup_left)))
          · rw [Ideal.span_singleton_le_iff_mem]
            have hXmem : MvPolynomial.X (Fin.last n) ^ d (Fin.last m) ∈ seqIdeal F₀ :=
              hF₀_ideal ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)
            have hLT : (degRevLex (σ := Fin (n + 1))).leadingTerm
                (MvPolynomial.X (Fin.last n) ^ d (Fin.last m) : MvPolynomial (Fin (n + 1)) k) =
                MvPolynomial.X (Fin.last n) ^ d (Fin.last m) := by
              rw [MvPolynomial.X_pow_eq_monomial, MonomialOrder.leadingTerm_monomial]
            rw [← hLT]
            exact Ideal.subset_span ⟨_, hXmem, rfl⟩
        have hF₀_le : ∀ t, hilbertFunction (seqIdeal F₀) t ≤
            if d (Fin.last m) ≤ t then
              hilbertFunction (seqIdeal F₀') t - hilbertFunction (seqIdeal F₀') (t - d (Fin.last m))
            else hilbertFunction (seqIdeal F₀') t := by
          intro t
          have h1 : hilbertFunction (seqIdeal F₀) t ≤
              hilbertFunction
                (J₀ ⊔ Ideal.span {MvPolynomial.X (Fin.last n) ^ d (Fin.last m)}) t := by
            rw [← hilbertFunction_span_leadingTerm (degRevLex (σ := Fin (n + 1)))
              (isHomogeneous_seqIdeal F₀) t]
            have hhom_lhs :
                (J₀ ⊔ Ideal.span {MvPolynomial.X (Fin.last n) ^ d (Fin.last m)}).IsHomogeneous
                  (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
              Ideal.IsHomogeneous.sup (isWeaklyRevLex_iff.1 hF₀'_wrl).1.isHomogeneous
                (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨d (Fin.last m), fLast.2⟩))
            have hhom_rhs : (Ideal.span ((degRevLex (σ := Fin (n + 1))).leadingTerm ''
                (seqIdeal F₀ : Set (MvPolynomial (Fin (n + 1)) k)))).IsHomogeneous
                (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
              (isMonomialIdeal_span_leadingTerm _ _).isHomogeneous
            exact hilbertFunction_antitone_ideal hhom_lhs hhom_rhs hJ₀_le t
          have h2 := hilbertFunction_sup_X_last_pow_of_isWeaklyRevLex (d := d (Fin.last m))
            hF₀'_wrl t
          have hJ₀_h : ∀ s, hilbertFunction J₀ s = hilbertFunction (seqIdeal F₀') s := fun s ↦
            hilbertFunction_span_leadingTerm (degRevLex (σ := Fin (n + 1)))
              (isHomogeneous_seqIdeal F₀') s
          rw [h2, hJ₀_h t, hJ₀_h (t - d (Fin.last m))] at h1
          exact h1
        obtain ⟨k_raw, hk_raw⟩ := exists_coeff_frobergRawSeries_le_zero_of_le hnm d
        have hk_exists : ∃ k, PowerSeries.coeff k
            ((1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries (n + 1) d') ≤ 0 := by
          by_contra hall
          push Not at hall
          have hpos : ∀ t, 0 < PowerSeries.coeff t (frobergSeries (n + 1) d) := by
            intro t
            rw [frobergSeries_succ_m (n + 1) m d hdm,
              coeff_posPart_of_forall_pos (fun j _ ↦ hall j)]
            exact hall t
          have hk0 := hpos k_raw
          rw [coeff_frobergSeries_eq_zero_of_raw_le_zero le_rfl hk_raw] at hk0
          exact lt_irrefl 0 hk0
        classical
        let k' := Nat.find hk_exists
        have hk'_le : PowerSeries.coeff k'
            ((1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries (n + 1) d') ≤ 0 :=
          Nat.find_spec hk_exists
        have hk'_pos : ∀ t < k', 0 < PowerSeries.coeff t
            ((1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries (n + 1) d') := fun t ht ↦
          not_le.1 (Nat.find_min hk_exists ht)
        have hopen : HoldsGenerically (k := k) (n := n + 1) (d := d) fun F ↦
            ∀ t ∈ Finset.range (k' + 1),
              hilbertFunction (seqIdeal F) t ≤
                (PowerSeries.coeff t (frobergSeries (n + 1) d)).toNat := by
          refine holdsGenerically_finset_all (Finset.range (k' + 1)) fun t ht ↦ ?_
          refine holdsGenerically_hilbertFunction_le t _ ⟨F₀, ?_⟩
          have htle : t ≤ k' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
          have ha_eq : ∀ s, (hilbertFunction (seqIdeal F₀') s : ℤ) =
              PowerSeries.coeff s (frobergSeries (n + 1) d') := fun s ↦ by
            rw [← coeff_hilbertSeries, hF₀'_hilb]
          have hle_t := hF₀_le t
          rcases htle.lt_or_eq with hlt | rfl
          · have hc_eq : PowerSeries.coeff t (frobergSeries (n + 1) d) =
                PowerSeries.coeff t
                  ((1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries (n + 1) d') := by
              rw [frobergSeries_succ_m (n + 1) m d hdm,
                coeff_posPart_of_forall_pos (fun j hj ↦ hk'_pos j (hj.trans_lt hlt))]
            rw [hc_eq, coeff_one_sub_X_pow_mul, ← ha_eq t]
            split_ifs at hle_t ⊢ with hdt
            · rw [← ha_eq (t - d (Fin.last m))]
              omega
            · omega
          · have hc_zero : PowerSeries.coeff k' (frobergSeries (n + 1) d) = 0 := by
              rw [frobergSeries_succ_m (n + 1) m d hdm,
                coeff_posPart_of_exists_le_zero le_rfl hk'_le]
            rw [hc_zero, Int.toNat_zero]
            rw [coeff_one_sub_X_pow_mul, ← ha_eq k'] at hk'_le
            split_ifs at hle_t hk'_le with hdk
            · rw [← ha_eq (k' - d (Fin.last m))] at hk'_le
              omega
            · omega
        refine ((holdsGenerically_castSucc hprev).and hopen).mono fun F ⟨hF_prev, hF_le⟩ ↦ ?_
        have hF_ideal : seqIdeal F =
            seqIdeal (fun i : Fin m ↦ F i.castSucc) ⊔ Ideal.span {(F (Fin.last m)).1} := by
          rw [seqIdeal_eq_span, seqIdeal_eq_span, ← Ideal.span_union]
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨j, rfl⟩) i
          · rintro (⟨j, rfl⟩ | rfl)
            · exact ⟨j.castSucc, rfl⟩
            · exact ⟨Fin.last m, rfl⟩
        have ha_eq : ∀ s, (hilbertFunction (seqIdeal (fun i : Fin m ↦ F i.castSucc)) s : ℤ) =
            PowerSeries.coeff s (frobergSeries (n + 1) d') := fun s ↦ by
          rw [← coeff_hilbertSeries, hF_prev]
        ext t
        rw [coeff_hilbertSeries]
        by_cases htk : t < k'
        · have hup := hF_le t (Finset.mem_range.2 (Nat.lt_succ_of_lt htk))
          have hlo := hilbertFunction_sup_singleton_bounds
            (isHomogeneous_seqIdeal (fun i : Fin m ↦ F i.castSucc)) (F (Fin.last m)).2 t
          rw [← hF_ideal] at hlo
          have hc_eq : PowerSeries.coeff t (frobergSeries (n + 1) d) =
              PowerSeries.coeff t
                ((1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries (n + 1) d') := by
            rw [frobergSeries_succ_m (n + 1) m d hdm,
              coeff_posPart_of_forall_pos (fun j hj ↦ hk'_pos j (hj.trans_lt htk))]
          have hc_pos := hk'_pos t htk
          rw [hc_eq, coeff_one_sub_X_pow_mul, ← ha_eq t] at hup ⊢
          rw [coeff_one_sub_X_pow_mul, ← ha_eq t] at hc_pos
          by_cases hdt : d (Fin.last m) ≤ t
          · simp only [hdt, ↓reduceIte] at hup hc_pos ⊢
            rw [← ha_eq (t - d (Fin.last m))] at hup hc_pos ⊢
            have hlo' := hlo.2 hdt
            omega
          · simp only [hdt, ↓reduceIte] at hup hc_pos ⊢
            have hlo' := hlo.1 (not_le.1 hdt)
            omega
        · have hk'_le_t : k' ≤ t := not_lt.1 htk
          have hup_k := hF_le k' (Finset.mem_range.2 (Nat.lt_succ_self k'))
          have hc_k : PowerSeries.coeff k' (frobergSeries (n + 1) d) = 0 := by
            rw [frobergSeries_succ_m (n + 1) m d hdm,
              coeff_posPart_of_exists_le_zero le_rfl hk'_le]
          have hk_zero : hilbertFunction (seqIdeal F) k' = 0 := by
            rw [hc_k, Int.toNat_zero] at hup_k
            exact Nat.le_zero.1 hup_k
          have ht_zero : hilbertFunction (seqIdeal F) t = 0 :=
            hilbertFunction_eq_zero_of_le (isHomogeneous_seqIdeal F) hk_zero hk'_le_t
          have hc_t : PowerSeries.coeff t (frobergSeries (n + 1) d) = 0 := by
            rw [frobergSeries_succ_m (n + 1) m d hdm,
              coeff_posPart_of_exists_le_zero hk'_le_t hk'_le]
          rw [ht_zero, hc_t, Nat.cast_zero]
      · -- Case `m + 1 < n + 1`: squeeze between lower bound (from `m`) and upper bound (from `n`).
        have hlt : m + 1 < n + 1 := not_le.1 hnm
        have hdrop : HoldsGenerically (k := k) (n := n) (d := d) fun Fbar ↦
            hilbertSeries (seqIdeal Fbar) = frobergSeries n d :=
          ihn d hd
        refine ((holdsGenerically_castSucc hprev).and (holdsGenerically_dropLastVar hdrop)).mono
          fun F ⟨hF_prev, hF_drop⟩ ↦ ?_
        have hF_ideal : seqIdeal F =
            seqIdeal (fun i : Fin m ↦ F i.castSucc) ⊔ Ideal.span {(F (Fin.last m)).1} := by
          rw [seqIdeal_eq_span, seqIdeal_eq_span, ← Ideal.span_union]
          congr 1
          ext x
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨j, rfl⟩) i
          · rintro (⟨j, rfl⟩ | rfl)
            · exact ⟨j.castSucc, rfl⟩
            · exact ⟨Fin.last m, rfl⟩
        have hdiff_n : ∀ t, PowerSeries.coeff (t + 1) (frobergSeries (n + 1) d) -
            PowerSeries.coeff t (frobergSeries (n + 1) d) =
            PowerSeries.coeff (t + 1) (frobergSeries n d) := by
          intro t
          have hmul := one_sub_X_mul_frobergSeries_of_lt hlt d hd
          have hc := congrArg (PowerSeries.coeff (t + 1)) hmul
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at hc
          simpa using hc
        have hupper : ∀ t, (hilbertFunction (seqIdeal F) t : ℤ) ≤
            PowerSeries.coeff t (frobergSeries (n + 1) d) := by
          intro t
          induction t with
          | zero =>
            have h0 : hilbertFunction (seqIdeal F) 0 ≤ 1 := by
              have hle := hilbertFunction_antitone_ideal
                (by rw [← monomialIdeal_empty k]; exact isHomogeneous_monomialIdeal _)
                (isHomogeneous_seqIdeal F) bot_le 0
              simpa [hilbertFunction_bot] using hle
            have hc0 : PowerSeries.coeff 0 (frobergSeries (n + 1) d) = 1 :=
              coeff_zero_frobergSeries (n + 1) d hd
            omega
          | succ t iht =>
            have hstep := hilbertFunction_succ_le_of_dropLastVar F t
            have hdrop_t : (hilbertFunction (seqIdeal (dropLastVarSeq F)) (t + 1) : ℤ) =
                PowerSeries.coeff (t + 1) (frobergSeries n d) := by
              rw [← coeff_hilbertSeries, hF_drop]
            have hdn := hdiff_n t
            omega
        have hlower : ∀ t, PowerSeries.coeff t (frobergSeries (n + 1) d) ≤
            (hilbertFunction (seqIdeal F) t : ℤ) := by
          intro t
          have hlo := hilbertFunction_sup_singleton_bounds
            (isHomogeneous_seqIdeal (fun i : Fin m ↦ F i.castSucc)) (F (Fin.last m)).2 t
          rw [← hF_ideal] at hlo
          have hraw_eq : frobergSeries (n + 1) d =
              (1 - PowerSeries.X ^ d (Fin.last m)) * frobergSeries (n + 1) d' :=
            frobergSeries_succ_m_of_le hlt.le d hd
          have ha_eq : ∀ s, (hilbertFunction (seqIdeal (fun i : Fin m ↦ F i.castSucc)) s : ℤ) =
              PowerSeries.coeff s (frobergSeries (n + 1) d') := fun s ↦ by
            rw [← coeff_hilbertSeries, hF_prev]
          rw [hraw_eq, coeff_one_sub_X_pow_mul, ← ha_eq t]
          split_ifs with hdt
          · rw [← ha_eq (t - d (Fin.last m))]
            have := hlo.2 hdt
            omega
          · have := hlo.1 (not_le.1 hdt)
            omega
        ext t
        rw [coeff_hilbertSeries]
        exact le_antisymm (hupper t) (hlower t)

end PardueTheorem

end Papers.arxiv_2505_10246
