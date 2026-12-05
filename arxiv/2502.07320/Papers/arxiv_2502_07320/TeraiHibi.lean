/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07320.LinearStrand
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Fragment
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic

/-!
# Terai–Hibi Criterion and Graded Betti Characterizations of Vertex Connectivity

This module formalizes Terai–Hibi's linear-strand Betti criterion (`[TH, Lem 2.1]`) and its
consequences for vertex connectivity of finite simple graphs used in Hà–Hibi, "Vertex connectivity
of chordal graphs" (`arXiv:2502.07320`), proved under standard Lean axioms:

1. **Terai–Hibi linear-strand criterion**: `terai_hibi_polyBetti_linearStrand_eq_zero_iff`,
   showing for `i ≥ 1` that $\beta_{i, i+1}(S / I(G^c)) = 0$ if and only if every
   `(i + 1)`-element vertex subset induces a preconnected subgraph of `G`.
2. **`r`-vertex-connectivity Betti characterization**:
   `isVertexConnected_iff_polyBetti_linearStrand_eq_zero`, showing for `1 ≤ |V|` and
   `r ≤ |V| - 1` that `G.IsVertexConnected r` iff $\beta_{|V|-r, |V|-r+1}(S / I(G^c)) = 0$.
3. **Vertex connectivity at non-complete graphs**: `vertexConnectivity_le_card_sub_two_of_ne_top`
   and `polyBetti_linearStrand_at_vertexConnectivity`, proving $\kappa(G) \le |V| - 2$ and
   identifying $\kappa(G)$ as the largest `r` with $\beta_{|V|-r, |V|-r+1}(S / I(G^c)) = 0$.

## Main declarations

* `Papers.arxiv_2502_07320.terai_hibi_polyBetti_linearStrand_eq_zero_iff`
* `Papers.arxiv_2502_07320.isVertexConnected_iff_polyBetti_linearStrand_eq_zero`
* `Papers.arxiv_2502_07320.vertexConnectivity_le_card_sub_two_of_ne_top`
* `Papers.arxiv_2502_07320.polyBetti_linearStrand_at_vertexConnectivity`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`), Section 1
(`main.tex:294-297`), proving the `[TH, Lem 2.1]` identification of $\kappa(G)$ with the
vanishing threshold on the linear strand of $S / I(G^c)$.
-/

public section

namespace Papers.arxiv_2502_07320

open scoped BigOperators

universe u

/-! ### 1. Coefficient functionals on `S / I(Gᶜ)` -/

section MonomialHelper

private theorem exists_single_of_degree_eq_one {V : Type u} {μ : V →₀ ℕ} (hμ : μ.degree = 1) :
    ∃ v : V, μ = Finsupp.single v 1 := by
  classical
  have hne : μ ≠ 0 := fun h ↦ by simp [h] at hμ
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hv1 : 1 ≤ μ v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  have hle : μ v ≤ μ.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
  have hvv : μ v = 1 := by omega
  refine ⟨v, Finsupp.ext fun x ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv; simp [hvv]
  · rw [Finsupp.single_eq_of_ne hxv]
    by_contra hx0
    have hx : x ∈ μ.support := Finsupp.mem_support_iff.mpr hx0
    have hx1 : 1 ≤ μ x := Nat.one_le_iff_ne_zero.mpr hx0
    have hsum : μ v + μ x ≤ μ.degree := by
      calc μ v + μ x = ∑ y ∈ ({v, x} : Finset V), μ y := (Finset.sum_pair (Ne.symm hxv)).symm
        _ ≤ ∑ y ∈ μ.support, μ y := Finset.sum_le_sum_of_subset fun y hy ↦ by
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hv
            · exact Finset.mem_singleton.mp hy' ▸ hx
        _ = μ.degree := rfl
    omega

end MonomialHelper

section EdgeQuotCoeffs

variable {V : Type u} (k : Type u) [Field k] (G : SimpleGraph V)

private noncomputable abbrev edgeQuotObj :=
  TauCeti.quotientIdealObj V k (Gᶜ.edgeIdeal k) (isHomogeneous_edgeIdeal k Gᶜ)

private theorem mem_piece_of_eq {d₁ d₂ : ℤ} {x : edgeQuotObj k G} (h : d₁ = d₂)
    (hx : x ∈ (edgeQuotObj k G).grading.piece d₁) : x ∈ (edgeQuotObj k G).grading.piece d₂ :=
  h ▸ hx

private noncomputable def edgeQuotCoeff (μ : V →₀ ℕ)
    (hμ : Gᶜ.IsIndepSet (μ.support : Set V)) : edgeQuotObj k G →ₗ[k] k where
  toFun := Quotient.lift (MvPolynomial.lcoeff k μ) fun a b hab ↦ by
    have hdiff : a - b ∈ Gᶜ.edgeIdeal k :=
      (Submodule.quotientRel_def (Gᶜ.edgeIdeal k)).mp hab
    have h0 : MvPolynomial.lcoeff k μ (a - b) = 0 := by
      by_contra hne
      have hsupp : μ ∈ (a - b).support := MvPolynomial.mem_support_iff.mpr hne
      exact SimpleGraph.mem_edgeIdeal_iff.mp hdiff μ hsupp hμ
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  map_add' x y := Quotient.inductionOn₂ x y fun a b ↦ by
    change MvPolynomial.lcoeff k μ (a + b) = _
    rw [map_add]; rfl
  map_smul' c x := Quotient.inductionOn x fun a ↦ by
    have hsm : c • Ideal.Quotient.mk (Gᶜ.edgeIdeal k) a =
        Ideal.Quotient.mk (Gᶜ.edgeIdeal k) (c • a) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
    change (Quotient.lift (MvPolynomial.lcoeff k μ) _) (c • Ideal.Quotient.mk _ a) = _
    rw [hsm]
    exact map_smul (MvPolynomial.lcoeff k μ) c a

private noncomputable def coeff0 : edgeQuotObj k G →ₗ[k] k :=
  edgeQuotCoeff k G 0 (fun _ hu ↦ by simp at hu)

private theorem coeff0_mk (f : MvPolynomial V k) :
    coeff0 k G (Ideal.Quotient.mk (Gᶜ.edgeIdeal k) f) = f.coeff 0 :=
  rfl

private theorem coeff0_mk_one :
    coeff0 k G (Ideal.Quotient.mk (Gᶜ.edgeIdeal k) 1) = 1 := by
  classical
  rw [coeff0_mk, MvPolynomial.coeff_one, ite_eq_left rfl]

private noncomputable def coeff1 (v : V) : edgeQuotObj k G →ₗ[k] k :=
  edgeQuotCoeff k G (Finsupp.single v 1) fun x hx y hy hxy ↦ by
    have hsupp : (Finsupp.single v 1).support = {v} := Finsupp.support_single v Nat.one_ne_zero
    have hx' : x = v := Finset.mem_singleton.mp (hsupp ▸ hx)
    have hy' : y = v := Finset.mem_singleton.mp (hsupp ▸ hy)
    exact absurd (hx'.trans hy'.symm) hxy

private theorem coeff1_mk (v : V) (f : MvPolynomial V k) :
    coeff1 k G v (Ideal.Quotient.mk (Gᶜ.edgeIdeal k) f) = f.coeff (Finsupp.single v 1) :=
  rfl

private theorem coeff1_mk_X [DecidableEq V] (v w : V) :
    coeff1 k G v (Ideal.Quotient.mk (Gᶜ.edgeIdeal k) (MvPolynomial.X w)) =
      if w = v then 1 else 0 := by
  rw [coeff1_mk, MvPolynomial.coeff_X]
  congr 1
  exact propext (Finsupp.single_left_inj one_ne_zero)

private noncomputable def coeff2Sq (u : V) : edgeQuotObj k G →ₗ[k] k :=
  edgeQuotCoeff k G (Finsupp.single u 2) fun x hx y hy hxy ↦ by
    have hsupp : (Finsupp.single u 2).support = {u} :=
      Finsupp.support_single u (by decide : (2 : ℕ) ≠ 0)
    have hx' : x = u := Finset.mem_singleton.mp (hsupp ▸ hx)
    have hy' : y = u := Finset.mem_singleton.mp (hsupp ▸ hy)
    exact absurd (hx'.trans hy'.symm) hxy

private theorem coeff2Sq_mk (u : V) (f : MvPolynomial V k) :
    coeff2Sq k G u (Ideal.Quotient.mk (Gᶜ.edgeIdeal k) f) = f.coeff (Finsupp.single u 2) :=
  rfl

private noncomputable def coeff2Edge {u v : V} (hadj : G.Adj u v) : edgeQuotObj k G →ₗ[k] k :=
  edgeQuotCoeff k G (Finsupp.single u 1 + Finsupp.single v 1) fun x hx y hy hxy ↦ by
    classical
    have hmem : ∀ z, z ∈ (Finsupp.single u 1 + Finsupp.single v 1).support → z = u ∨ z = v := by
      intro z hz
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hz
      by_contra hnot
      push Not at hnot
      simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hz
    intro hcadj
    rcases hmem x hx with rfl | rfl <;> rcases hmem y hy with rfl | rfl
    · exact hxy rfl
    · exact hcadj.2 hadj
    · exact hcadj.2 hadj.symm
    · exact hxy rfl

private theorem coeff2Edge_mk {u v : V} (hadj : G.Adj u v) (f : MvPolynomial V k) :
    coeff2Edge k G hadj (Ideal.Quotient.mk (Gᶜ.edgeIdeal k) f) =
      f.coeff (Finsupp.single u 1 + Finsupp.single v 1) :=
  rfl

private theorem X_smul_mk (x : V) (f : MvPolynomial V k) :
    (MvPolynomial.X x : MvPolynomial V k) • Ideal.Quotient.mk (Gᶜ.edgeIdeal k) f =
      Ideal.Quotient.mk (Gᶜ.edgeIdeal k) (MvPolynomial.X x * f) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

private theorem coeff1_X_smul [DecidableEq V] (v x : V) (y : edgeQuotObj k G) :
    coeff1 k G v ((MvPolynomial.X x : MvPolynomial V k) • y) =
      if x = v then coeff0 k G y else 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [X_smul_mk, coeff1_mk, MvPolynomial.coeff_X_mul', Finsupp.support_single v Nat.one_ne_zero]
  by_cases hxv : x = v
  · subst hxv
    rw [ite_eq_left (Finset.mem_singleton_self _), ite_eq_left rfl, ← Finsupp.single_tsub,
      Nat.sub_self, Finsupp.single_zero, coeff0_mk]
  · rw [ite_eq_right fun h ↦ hxv (Finset.mem_singleton.mp h), ite_eq_right hxv]

private theorem coeff2Sq_X_smul [DecidableEq V] (u x : V) (y : edgeQuotObj k G) :
    coeff2Sq k G u ((MvPolynomial.X x : MvPolynomial V k) • y) =
      if x = u then coeff1 k G u y else 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [X_smul_mk, coeff2Sq_mk, MvPolynomial.coeff_X_mul',
    Finsupp.support_single u (by decide : (2 : ℕ) ≠ 0)]
  by_cases hxu : x = u
  · subst hxu
    rw [ite_eq_left (Finset.mem_singleton_self _), ite_eq_left rfl, ← Finsupp.single_tsub,
      coeff1_mk]
  · rw [ite_eq_right fun h ↦ hxu (Finset.mem_singleton.mp h), ite_eq_right hxu]

private theorem coeff2Edge_X_smul [DecidableEq V] {u v : V} (hadj : G.Adj u v) (x : V)
    (y : edgeQuotObj k G) :
    coeff2Edge k G hadj ((MvPolynomial.X x : MvPolynomial V k) • y) =
      if x = u then coeff1 k G v y else if x = v then coeff1 k G u y else 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [X_smul_mk, coeff2Edge_mk]
  by_cases hxu : x = u
  · subst hxu
    rw [ite_eq_left rfl, MvPolynomial.coeff_X_mul, coeff1_mk]
  · by_cases hxv : x = v
    · subst hxv
      rw [ite_eq_right hxu, ite_eq_left rfl, add_comm (Finsupp.single u 1),
        MvPolynomial.coeff_X_mul, coeff1_mk]
    · rw [ite_eq_right hxu, ite_eq_right hxv, MvPolynomial.coeff_X_mul', ite_eq_right]
      rw [Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv, add_zero]
      exact not_not.mpr rfl

private theorem eq_of_mem_piece_one_of_coeff1_eq {y₁ y₂ : edgeQuotObj k G}
    (hy₁ : y₁ ∈ (edgeQuotObj k G).grading.piece 1)
    (hy₂ : y₂ ∈ (edgeQuotObj k G).grading.piece 1)
    (hcoeff : ∀ v : V, coeff1 k G v y₁ = coeff1 k G v y₂) : y₁ = y₂ := by
  rw [← sub_eq_zero]
  have hsub : y₁ - y₂ ∈ (edgeQuotObj k G).grading.piece 1 := Submodule.sub_mem _ hy₁ hy₂
  obtain ⟨a, ha, ha_eq⟩ :=
    (TauCeti.mem_quotientIdealGrading_piece_iff V k (isHomogeneous_edgeIdeal k Gᶜ)).mp hsub
  rw [← ha_eq]
  have ha0 : a = 0 := by
    refine MvPolynomial.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_)
    rw [← Nat.cast_one, TauCeti.mvPolynomialGrade_natCast,
      MvPolynomial.mem_homogeneousSubmodule] at ha
    have hμ0 : a.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    have hw := ha hμ0
    have hdeg : μ.degree = 1 := by
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simp only [smul_eq_mul, Pi.one_apply, mul_one] at hw
      exact hw
    obtain ⟨v, rfl⟩ := exists_single_of_degree_eq_one hdeg
    have hc : a.coeff (Finsupp.single v 1) = 0 := by
      rw [← coeff1_mk k G v a, ha_eq, map_sub, sub_eq_zero]
      exact hcoeff v
    exact hμ0 hc
  rw [ha0, map_zero]

end EdgeQuotCoeffs

/-! ### 2. Terai–Hibi linear-strand criterion (`[TH, Lem 2.1]`) -/

section TeraiHibiCriterion

private def koszulErase {V : Type u} [DecidableEq V] {p : ℕ} (W : koszulIdx V (p + 1))
    {v : V} (hv : v ∈ W.1) : koszulIdx V p :=
  ⟨W.1.erase v, by rw [Finset.card_erase_of_mem hv, W.2]; rfl⟩

private noncomputable def koszulOmega {V : Type u} {k : Type u} [Field k] [LinearOrder V]
    (G : SimpleGraph V) {j : ℤ} {p : ℕ} (a : koszulTerm (edgeQuotObj k G) j (p + 1))
    (W : koszulIdx V (p + 2)) {v : V} (hv : v ∈ W.1) : k :=
  ((W.1.erase v).koszulSign v : k) * coeff1 k G v (a (koszulErase W hv) : edgeQuotObj k G)

private theorem coeff1_koszulDiff_succ {V : Type u} [Fintype V] [LinearOrder V] {k : Type u}
    [Field k] (G : SimpleGraph V) (r : ℕ)
    (b : koszulTerm (edgeQuotObj k G) (((r + 1 : ℕ) : ℤ) + 1) (r + 2))
    (T : koszulIdx V (r + 1)) (v : V) :
    coeff1 k G v (koszulDiff (edgeQuotObj k G) (((r + 1 : ℕ) : ℤ) + 1) (r + 1) b T :
        edgeQuotObj k G) =
      if hv : v ∈ T.1 then 0
      else (T.1.koszulSign v : k) * coeff0 k G (b (koszulInsert T hv) : edgeQuotObj k G) := by
  rw [coe_koszulDiff_apply, map_sum]
  have hterm : ∀ x ∈ T.1ᶜ.attach,
      coeff1 k G v ((T.1.koszulSign x.1 : k) • ((MvPolynomial.X x.1 : MvPolynomial V k) •
        (b (koszulInsert T (Finset.mem_compl.mp x.2)) : edgeQuotObj k G))) =
      if x.1 = v then (T.1.koszulSign x.1 : k) *
        coeff0 k G (b (koszulInsert T (Finset.mem_compl.mp x.2)) : edgeQuotObj k G) else 0 := by
    intro x _
    rw [map_smul, smul_eq_mul, coeff1_X_smul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hv
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    exact ite_eq_right fun heq : x.1 = v ↦ False.elim (Finset.mem_compl.mp x.2 (heq ▸ hv))
  · let xv : {u // u ∈ T.1ᶜ} := ⟨v, Finset.mem_compl.mpr hv⟩
    rw [Finset.sum_eq_single xv]
    · simp [xv]
    · intro x _ hne
      exact ite_eq_right fun heq ↦ hne (Subtype.ext heq)
    · exact fun h ↦ absurd (Finset.mem_attach _ xv) h

private theorem walk_omega_eq {V : Type u} [LinearOrder V] {k : Type u} [Field k]
    (G : SimpleGraph V) {r : ℕ}
    (a : koszulTerm (edgeQuotObj k G) (((r + 1 : ℕ) : ℤ) + 1) (r + 1))
    (W : koszulIdx V (r + 2))
    (hadj_eq : ∀ {u v : V} (hu : u ∈ W.1) (hv : v ∈ W.1),
      G.Adj u v → koszulOmega G a W hu = koszulOmega G a W hv)
    {x y : (W.1 : Set V)} (p : (G.induce (W.1 : Set V)).Walk x y) :
    koszulOmega G a W x.2 = koszulOmega G a W y.2 := by
  induction p with
  | nil => rfl
  | @cons a₁ b₁ _ hab _ ih => exact (hadj_eq a₁.2 b₁.2 hab).trans ih

private theorem koszulExact_of_forall_preconnected {V : Type u} [Fintype V] [LinearOrder V]
    {k : Type u} [Field k] (G : SimpleGraph V) (r : ℕ)
    (hconn : ∀ W : Finset V, W.card = r + 2 → (G.induce (W : Set V)).Preconnected) :
    koszulExact (edgeQuotObj k G) (((r + 1 : ℕ) : ℤ) + 1) (r + 1) := by
  let j : ℤ := ((r + 1 : ℕ) : ℤ) + 1
  rw [koszulExact_succ_iff]
  intro a ha
  have ha0 : koszulDiff (edgeQuotObj k G) j r a = 0 := LinearMap.mem_ker.mp ha
  have hpiece1 : ∀ T : koszulIdx V (r + 1),
      (a T : edgeQuotObj k G) ∈ (edgeQuotObj k G).grading.piece 1 := fun T ↦
    mem_piece_of_eq k G (by dsimp [j]; omega) (a T).2
  have hcoeff_mem : ∀ (T : koszulIdx V (r + 1)) (u : V), u ∈ T.1 →
      coeff1 k G u (a T : edgeQuotObj k G) = 0 := by
    intro T u hu
    let S : koszulIdx V r := koszulErase T hu
    have huS : u ∉ S.1 := Finset.notMem_erase u T.1
    have hd0 : (koszulDiff (edgeQuotObj k G) j r a S : edgeQuotObj k G) = 0 := by
      rw [ha0]; rfl
    have h0 := congrArg (coeff2Sq k G u) hd0
    rw [map_zero, coe_koszulDiff_apply, map_sum] at h0
    have hterm : ∀ x ∈ S.1ᶜ.attach,
        coeff2Sq k G u ((S.1.koszulSign x.1 : k) • ((MvPolynomial.X x.1 : MvPolynomial V k) •
          (a (koszulInsert S (Finset.mem_compl.mp x.2)) : edgeQuotObj k G))) =
        if x.1 = u then (S.1.koszulSign x.1 : k) *
          coeff1 k G u (a (koszulInsert S (Finset.mem_compl.mp x.2)) : edgeQuotObj k G)
        else 0 := by
      intro x _
      rw [map_smul, smul_eq_mul, coeff2Sq_X_smul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm] at h0
    let xu : {z // z ∈ S.1ᶜ} := ⟨u, Finset.mem_compl.mpr huS⟩
    rw [Finset.sum_eq_single xu] at h0
    · simp only [↓reduceIte, xu] at h0
      have hmul : (S.1.koszulSign u : k) *
          ((S.1.koszulSign u : k) *
            coeff1 k G u (a (koszulInsert S huS) : edgeQuotObj k G)) = 0 := by
        rw [h0, mul_zero]
      rw [← mul_assoc, Finset.koszulSign_mul_self, one_mul] at hmul
      rwa [show koszulInsert S huS = T from Subtype.ext (Finset.insert_erase hu)] at hmul
    · intro x _ hne
      exact ite_eq_right fun heq ↦ hne (Subtype.ext heq)
    · exact fun h ↦ absurd (Finset.mem_attach _ xu) h
  have homega_adj : ∀ (W : koszulIdx V (r + 2)) {u v : V} (hu : u ∈ W.1) (hv : v ∈ W.1),
      G.Adj u v → koszulOmega G a W hu = koszulOmega G a W hv := by
    intro W u v hu hv hadj
    have huv : u ≠ v := hadj.ne
    let Rfin : Finset V := (W.1.erase u).erase v
    have hRcard : Rfin.card = r := by
      have hv' : v ∈ W.1.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, W.2]
      omega
    let R : koszulIdx V r := ⟨Rfin, hRcard⟩
    have huR : u ∉ R.1 := fun hm ↦ (Finset.notMem_erase u W.1) (Finset.erase_subset _ _ hm)
    have hvR : v ∉ R.1 := Finset.notMem_erase v _
    have hRu : insert u R.1 = W.1.erase v := by
      ext z; simp only [R, Rfin, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, fun ⟨hzv, hzW⟩ ↦ ?_⟩
      · rintro (rfl | ⟨hzv, _, hzW⟩)
        · exact ⟨huv, hu⟩
        · exact ⟨hzv, hzW⟩
      · exact if hzu : z = u then Or.inl hzu else Or.inr ⟨hzv, hzu, hzW⟩
    have hRv : insert v R.1 = W.1.erase u := by
      ext z; simp only [R, Rfin, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, fun ⟨hzu, hzW⟩ ↦ ?_⟩
      · rintro (rfl | ⟨_, hzu, hzW⟩)
        · exact ⟨huv.symm, hv⟩
        · exact ⟨hzu, hzW⟩
      · exact if hzv : z = v then Or.inl hzv else Or.inr ⟨hzv, hzu, hzW⟩
    have hd0 : (koszulDiff (edgeQuotObj k G) j r a R : edgeQuotObj k G) = 0 := by
      rw [ha0]; rfl
    have h0 := congrArg (coeff2Edge k G hadj) hd0
    rw [map_zero, coe_koszulDiff_apply, map_sum] at h0
    have hterm : ∀ x ∈ R.1ᶜ.attach,
        coeff2Edge k G hadj ((R.1.koszulSign x.1 : k) • ((MvPolynomial.X x.1 : MvPolynomial V k) •
          (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G))) =
        if x.1 = u then (R.1.koszulSign u : k) *
          coeff1 k G v (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G)
        else if x.1 = v then (R.1.koszulSign v : k) *
          coeff1 k G u (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G)
        else 0 := by
      intro x _
      rw [map_smul, smul_eq_mul, coeff2Edge_X_smul]
      split_ifs with h1 h2
      · exact congrArg (· * _) (congrArg (fun z ↦ (R.1.koszulSign z : k)) h1)
      · exact congrArg (· * _) (congrArg (fun z ↦ (R.1.koszulSign z : k)) h2)
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm] at h0
    let xu : {z // z ∈ R.1ᶜ} := ⟨u, Finset.mem_compl.mpr huR⟩
    let xv : {z // z ∈ R.1ᶜ} := ⟨v, Finset.mem_compl.mpr hvR⟩
    have hxuv : xu ≠ xv := fun h ↦ huv (congrArg Subtype.val h)
    have hsplit : ∑ x ∈ R.1ᶜ.attach,
        (if x.1 = u then (R.1.koszulSign u : k) *
          coeff1 k G v (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G)
        else if x.1 = v then (R.1.koszulSign v : k) *
          coeff1 k G u (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G)
        else 0) =
        (R.1.koszulSign u : k) * coeff1 k G v (a (koszulErase W hv) : edgeQuotObj k G) +
        (R.1.koszulSign v : k) * coeff1 k G u (a (koszulErase W hu) : edgeQuotObj k G) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ xu), Finset.sum_eq_single xv]
      · have h1 : koszulInsert R huR = koszulErase W hv := Subtype.ext hRu
        have h2 : koszulInsert R hvR = koszulErase W hu := Subtype.ext hRv
        simp [xu, xv, huv.symm, h1, h2]
      · intro x hx hne
        have hxu' : x.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        have hxv' : x.1 ≠ v := fun h ↦ hne (Subtype.ext h)
        simp [hxu', hxv']
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hxuv.symm, Finset.mem_attach _ xv⟩) hnot
    rw [hsplit] at h0
    have hsum' : (R.1.koszulSign v : k) *
        coeff1 k G v (a (koszulErase W hv) : edgeQuotObj k G) +
        (R.1.koszulSign u : k) * coeff1 k G u (a (koszulErase W hu) : edgeQuotObj k G) = 0 := by
      calc (R.1.koszulSign v : k) * coeff1 k G v (a (koszulErase W hv) : edgeQuotObj k G) +
            (R.1.koszulSign u : k) * coeff1 k G u (a (koszulErase W hu) : edgeQuotObj k G)
          = ((R.1.koszulSign u : k) * (R.1.koszulSign u : k)) *
              ((R.1.koszulSign v : k) *
                coeff1 k G v (a (koszulErase W hv) : edgeQuotObj k G)) +
            ((R.1.koszulSign v : k) * (R.1.koszulSign v : k)) *
              ((R.1.koszulSign u : k) *
                coeff1 k G u (a (koszulErase W hu) : edgeQuotObj k G)) := by
              rw [Finset.koszulSign_mul_self, Finset.koszulSign_mul_self, one_mul, one_mul]
        _ = ((R.1.koszulSign u : k) * (R.1.koszulSign v : k)) *
              ((R.1.koszulSign u : k) * coeff1 k G v (a (koszulErase W hv) : edgeQuotObj k G) +
               (R.1.koszulSign v : k) *
                 coeff1 k G u (a (koszulErase W hu) : edgeQuotObj k G)) := by
              ring
        _ = 0 := by rw [h0, mul_zero]
    dsimp only [koszulOmega]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [← hRu, ← hRv, Finset.koszulSign_insert_of_lt R.1 huR hlt,
        Finset.koszulSign_insert_of_gt R.1 hlt]
      linear_combination hsum'
    · rw [← hRu, ← hRv, Finset.koszulSign_insert_of_gt R.1 hgt,
        Finset.koszulSign_insert_of_lt R.1 hvR hgt]
      linear_combination -hsum'
  have homega_eq : ∀ (W : koszulIdx V (r + 2)) {u v : V} (hu : u ∈ W.1) (hv : v ∈ W.1),
      koszulOmega G a W hu = koszulOmega G a W hv := by
    intro W u v hu hv
    obtain ⟨p⟩ := hconn W.1 W.2 ⟨u, hu⟩ ⟨v, hv⟩
    exact walk_omega_eq G a W (homega_adj W) p
  let b : koszulTerm (edgeQuotObj k G) j (r + 2) := fun W ↦
    let hW : W.1.Nonempty := Finset.card_pos.mp (by rw [W.2]; omega)
    ⟨koszulOmega G a W (Finset.min'_mem W.1 hW) • Ideal.Quotient.mk (Gᶜ.edgeIdeal k) 1, by
      rw [show j - ((r + 2 : ℕ) : ℤ) = 0 by dsimp [j]; omega]
      refine (TauCeti.mem_quotientIdealGrading_piece_iff V k (isHomogeneous_edgeIdeal k Gᶜ)).mpr
        ⟨MvPolynomial.C (koszulOmega G a W (Finset.min'_mem W.1 hW)), ?_, ?_⟩
      · rw [← Nat.cast_zero, TauCeti.mvPolynomialGrade_natCast]
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_C V _
      · rw [MvPolynomial.C_eq_smul_one, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul,
          Ideal.Quotient.mkₐ_eq_mk]⟩
  refine ⟨b, ?_⟩
  ext T : 2
  have hdiff1 : (koszulDiff (edgeQuotObj k G) j (r + 1) b T : edgeQuotObj k G) ∈
      (edgeQuotObj k G).grading.piece 1 :=
    mem_piece_of_eq k G (by dsimp [j]; omega)
      (koszulDiff (edgeQuotObj k G) j (r + 1) b T).2
  refine eq_of_mem_piece_one_of_coeff1_eq k G hdiff1 (hpiece1 T) fun v ↦ ?_
  rw [coeff1_koszulDiff_succ]
  split_ifs with hv
  · exact (hcoeff_mem T v hv).symm
  · let W := koszulInsert T hv
    have hW : W.1.Nonempty := Finset.card_pos.mp (by rw [W.2]; omega)
    have hbval : coeff0 k G (b W : edgeQuotObj k G) =
        koszulOmega G a W (Finset.min'_mem W.1 hW) := by
      change coeff0 k G (koszulOmega G a W (Finset.min'_mem W.1 hW) •
        Ideal.Quotient.mk (Gᶜ.edgeIdeal k) 1) = _
      rw [map_smul, coeff0_mk_one, smul_eq_mul, mul_one]
    have hvW : v ∈ W.1 := Finset.mem_insert_self v T.1
    rw [hbval, homega_eq W (Finset.min'_mem W.1 hW) hvW]
    dsimp only [koszulOmega]
    have herase : W.1.erase v = T.1 := Finset.erase_insert hv
    have hidx : koszulErase W hvW = T := Subtype.ext herase
    rw [hidx, herase, ← mul_assoc, Finset.koszulSign_mul_self, one_mul]

private theorem not_koszulExact_of_exists_not_preconnected {V : Type u} [Fintype V]
    [LinearOrder V] {k : Type u} [Field k] (G : SimpleGraph V) (r : ℕ) {W : Finset V}
    (hWcard : W.card = r + 2) (hnp : ¬ (G.induce (W : Set V)).Preconnected) :
    ¬ koszulExact (edgeQuotObj k G) (((r + 1 : ℕ) : ℤ) + 1) (r + 1) := by
  classical
  let j : ℤ := ((r + 1 : ℕ) : ℤ) + 1
  rw [koszulExact_succ_iff]
  intro hex
  dsimp only [SimpleGraph.Preconnected] at hnp
  push Not at hnp
  obtain ⟨u₀, v₀, hnot_reach⟩ := hnp
  let C : Set V := {w : V | ∃ hw : w ∈ W, (G.induce (W : Set V)).Reachable u₀ ⟨w, hw⟩}
  have hu₀C : u₀.1 ∈ C := ⟨u₀.2, SimpleGraph.Reachable.refl u₀⟩
  have hv₀C : v₀.1 ∉ C := fun ⟨_, hr⟩ ↦ hnot_reach hr
  have hC_not_adj : ∀ {x y : V}, x ∈ C → y ∈ W → y ∉ C → ¬ G.Adj x y := by
    rintro x y ⟨hxW, hxreach⟩ hyW hyC hadj
    exact hyC ⟨hyW, hxreach.trans (SimpleGraph.Adj.reachable hadj)⟩
  let a : koszulTerm (edgeQuotObj k G) j (r + 1) := fun S ↦
    if hsub : S.1 ⊆ W then
      let hD : (W \ S.1).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hsub, hWcard, S.2]; omega)
      let w := (W \ S.1).min' hD
      if w ∈ C then
        ⟨(S.1.koszulSign w : k) • Ideal.Quotient.mk (Gᶜ.edgeIdeal k) (MvPolynomial.X w), by
          rw [show j - ((r + 1 : ℕ) : ℤ) = 1 by dsimp [j]; omega]
          refine (TauCeti.mem_quotientIdealGrading_piece_iff V k
            (isHomogeneous_edgeIdeal k Gᶜ)).mpr
            ⟨(S.1.koszulSign w : k) • MvPolynomial.X w, Submodule.smul_mem _ _
              (TauCeti.X_mem_mvPolynomialGrade_one V k w), ?_⟩
          rw [← Ideal.Quotient.mkₐ_eq_mk k, map_smul, Ideal.Quotient.mkₐ_eq_mk]⟩
      else 0
    else 0
  have ha_erase : ∀ (w : V) (hw : w ∈ W),
      (a (koszulErase ⟨W, hWcard⟩ hw) : edgeQuotObj k G) =
      if w ∈ C then ((W.erase w).koszulSign w : k) •
        Ideal.Quotient.mk (Gᶜ.edgeIdeal k) (MvPolynomial.X w) else 0 := by
    intro w hw
    let S := koszulErase ⟨W, hWcard⟩ hw
    have hsub : S.1 ⊆ W := Finset.erase_subset w W
    have hsdiff : W \ S.1 = {w} := by
      ext z; simp only [S, koszulErase, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      by_cases hzw : z = w <;> simp [hzw, hw]
    have hD : (W \ S.1).Nonempty := ⟨w, hsdiff ▸ Finset.mem_singleton_self w⟩
    have hmin : (W \ S.1).min' hD = w := by simp [hsdiff]
    dsimp only [a]
    rw [dite_eq_left hsub, hmin]
    split_ifs <;> rfl
  have ha_ker : a ∈ LinearMap.ker (koszulDiff (edgeQuotObj k G) j r) := by
    rw [LinearMap.mem_ker]
    ext R : 2
    rw [Pi.zero_apply, Submodule.coe_zero, coe_koszulDiff_apply]
    by_cases hRW : R.1 ⊆ W
    · have hcard2 : (W \ R.1).card = 2 := by
        rw [Finset.card_sdiff_of_subset hRW, hWcard, R.2]; omega
      obtain ⟨x₀, y₀, hxy, hsdiff⟩ := Finset.card_eq_two.mp hcard2
      have hx₀d : x₀ ∈ W \ R.1 := hsdiff ▸ Finset.mem_insert_self _ _
      have hy₀d : y₀ ∈ W \ R.1 :=
        hsdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hx₀W : x₀ ∈ W := (Finset.mem_sdiff.mp hx₀d).1
      have hy₀W : y₀ ∈ W := (Finset.mem_sdiff.mp hy₀d).1
      have hx₀R : x₀ ∉ R.1 := (Finset.mem_sdiff.mp hx₀d).2
      have hy₀R : y₀ ∉ R.1 := (Finset.mem_sdiff.mp hy₀d).2
      have hRx₀ : insert x₀ R.1 = W.erase y₀ := by
        ext z; simp only [Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, fun ⟨hzy, hzW⟩ ↦ ?_⟩
        · rintro (rfl | hzR)
          · exact ⟨hxy, hx₀W⟩
          · exact ⟨fun h ↦ hy₀R (h ▸ hzR), hRW hzR⟩
        · by_cases hzR : z ∈ R.1
          · exact Or.inr hzR
          · have hz : z ∈ ({x₀, y₀} : Finset V) := hsdiff ▸ Finset.mem_sdiff.mpr ⟨hzW, hzR⟩
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Or.inl rfl
            · exact absurd (Finset.mem_singleton.mp hz') hzy
      have hRy₀ : insert y₀ R.1 = W.erase x₀ := by
        ext z; simp only [Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, fun ⟨hzx, hzW⟩ ↦ ?_⟩
        · rintro (rfl | hzR)
          · exact ⟨hxy.symm, hy₀W⟩
          · exact ⟨fun h ↦ hx₀R (h ▸ hzR), hRW hzR⟩
        · by_cases hzR : z ∈ R.1
          · exact Or.inr hzR
          · have hz : z ∈ ({x₀, y₀} : Finset V) := hsdiff ▸ Finset.mem_sdiff.mpr ⟨hzW, hzR⟩
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact absurd rfl hzx
            · exact Or.inl (Finset.mem_singleton.mp hz')
      have hterm0 : ∀ z : {u // u ∈ R.1ᶜ}, z.1 ≠ x₀ → z.1 ≠ y₀ →
          (R.1.koszulSign z.1 : k) • ((MvPolynomial.X z.1 : MvPolynomial V k) •
            (a (koszulInsert R (Finset.mem_compl.mp z.2)) : edgeQuotObj k G)) = 0 := by
        intro z hzx hzy
        have hnsub : ¬ (koszulInsert R (Finset.mem_compl.mp z.2)).1 ⊆ W := by
          intro hsub
          have hzdiff : z.1 ∈ W \ R.1 :=
            Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self _ _), Finset.mem_compl.mp z.2⟩
          rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hzdiff
          tauto
        have ha0 : (a (koszulInsert R (Finset.mem_compl.mp z.2)) : edgeQuotObj k G) = 0 := by
          dsimp only [a]; rw [dite_eq_right hnsub]; rfl
        rw [ha0, smul_zero, smul_zero]
      let zx : {u // u ∈ R.1ᶜ} := ⟨x₀, Finset.mem_compl.mpr hx₀R⟩
      let zy : {u // u ∈ R.1ᶜ} := ⟨y₀, Finset.mem_compl.mpr hy₀R⟩
      have hzxy : zx ≠ zy := fun h ↦ hxy (congrArg Subtype.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ zx),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzxy.symm, Finset.mem_attach _ zy⟩)]
      have hrest : ∑ x ∈ (R.1ᶜ.attach.erase zx).erase zy,
          (R.1.koszulSign x.1 : k) • ((MvPolynomial.X x.1 : MvPolynomial V k) •
            (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ hterm0 x
          (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Subtype.ext h))
          (fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h))
      rw [hrest, add_zero]
      have hax : (a (koszulInsert R (Finset.mem_compl.mp zx.2)) : edgeQuotObj k G) =
          (a (koszulErase ⟨W, hWcard⟩ hy₀W) : edgeQuotObj k G) :=
        congrArg (fun S ↦ (a S : edgeQuotObj k G)) (Subtype.ext hRx₀)
      have hay : (a (koszulInsert R (Finset.mem_compl.mp zy.2)) : edgeQuotObj k G) =
          (a (koszulErase ⟨W, hWcard⟩ hx₀W) : edgeQuotObj k G) :=
        congrArg (fun S ↦ (a S : edgeQuotObj k G)) (Subtype.ext hRy₀)
      rw [hax, hay, ha_erase y₀ hy₀W, ha_erase x₀ hx₀W]
      by_cases hxC : x₀ ∈ C <;> by_cases hyC : y₀ ∈ C
      · simp only [zx, zy, hyC, hxC, ↓reduceIte, smul_comm (MvPolynomial.X _ : MvPolynomial V k),
          X_smul_mk, ← mul_smul, mul_comm (MvPolynomial.X y₀ : MvPolynomial V k), ← add_smul]
        have hsign : (R.1.koszulSign x₀ : k) * ((W.erase y₀).koszulSign y₀ : k) +
            (R.1.koszulSign y₀ : k) * ((W.erase x₀).koszulSign x₀ : k) = 0 := by
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · rw [← hRx₀, ← hRy₀, Finset.koszulSign_insert_of_lt R.1 hx₀R hlt,
              Finset.koszulSign_insert_of_gt R.1 hlt]
            ring
          · rw [← hRx₀, ← hRy₀, Finset.koszulSign_insert_of_gt R.1 hgt,
              Finset.koszulSign_insert_of_lt R.1 hy₀R hgt]
            ring
        rw [hsign, zero_smul]
      · have hnadj : ¬ G.Adj x₀ y₀ := hC_not_adj hxC hy₀W hyC
        have hmk0 : Ideal.Quotient.mk (Gᶜ.edgeIdeal k)
            (MvPolynomial.X y₀ * MvPolynomial.X x₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            ((SimpleGraph.mul_X_mem_edgeIdeal_iff k).mpr ⟨hxy.symm, fun h ↦ hnadj h.symm⟩)
        simp [zx, zy, hxC, hyC, smul_comm (MvPolynomial.X y₀ : MvPolynomial V k), X_smul_mk, hmk0]
      · have hnadj : ¬ G.Adj y₀ x₀ := hC_not_adj hyC hx₀W hxC
        have hmk0 : Ideal.Quotient.mk (Gᶜ.edgeIdeal k)
            (MvPolynomial.X x₀ * MvPolynomial.X y₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            ((SimpleGraph.mul_X_mem_edgeIdeal_iff k).mpr ⟨hxy, fun h ↦ hnadj h.symm⟩)
        simp [zx, zy, hxC, hyC, smul_comm (MvPolynomial.X x₀ : MvPolynomial V k), X_smul_mk, hmk0]
      · simp [hxC, hyC]
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnsub : ¬ (koszulInsert R (Finset.mem_compl.mp x.2)).1 ⊆ W :=
        fun hsub ↦ hRW ((Finset.subset_insert x.1 R.1).trans hsub)
      have ha0 : (a (koszulInsert R (Finset.mem_compl.mp x.2)) : edgeQuotObj k G) = 0 := by
        dsimp only [a]; rw [dite_eq_right hnsub]; rfl
      rw [ha0, smul_zero, smul_zero]
  obtain ⟨b, hb⟩ := hex ha_ker
  have homega_const : ∀ (w : V) (hw : w ∈ W),
      koszulOmega G a ⟨W, hWcard⟩ hw = coeff0 k G (b ⟨W, hWcard⟩ : edgeQuotObj k G) := by
    intro w hw
    have hval := congrArg (coeff1 k G w)
      (congrArg Subtype.val (congrFun hb (koszulErase ⟨W, hWcard⟩ hw)))
    rw [coeff1_koszulDiff_succ] at hval
    split_ifs at hval with hmem
    · exact absurd hmem (Finset.notMem_erase w W)
    · have hins : koszulInsert (koszulErase ⟨W, hWcard⟩ hw) hmem = ⟨W, hWcard⟩ :=
        Subtype.ext (Finset.insert_erase hw)
      rw [hins] at hval
      dsimp only [koszulOmega, koszulErase] at hval ⊢
      rw [← hval, ← mul_assoc, Finset.koszulSign_mul_self, one_mul]
  have hu_val : koszulOmega G a ⟨W, hWcard⟩ u₀.2 = 1 := by
    dsimp only [koszulOmega]
    rw [ha_erase u₀.1 u₀.2, ite_eq_left hu₀C, map_smul, smul_eq_mul, coeff1_mk_X,
      ite_eq_left rfl, mul_one, Finset.koszulSign_mul_self]
  have hv_val : koszulOmega G a ⟨W, hWcard⟩ v₀.2 = 0 := by
    dsimp only [koszulOmega]
    rw [ha_erase v₀.1 v₀.2, ite_eq_right hv₀C, map_zero, mul_zero]
  exact one_ne_zero (hu_val.symm.trans
    ((homega_const u₀.1 u₀.2).trans ((homega_const v₀.1 v₀.2).symm.trans hv_val)))

/-- **Terai–Hibi linear-strand criterion (`[TH, Lem 2.1]`)**: for any finite simple graph `G`,
field `k`, and `i ≥ 1`, $\beta_{i, i+1}(S / I(G^c)) = 0$ if and only if every `(i + 1)`-element
vertex subset induces a preconnected subgraph of `G`. -/
theorem terai_hibi_polyBetti_linearStrand_eq_zero_iff {V : Type u} [Finite V] (k : Type u)
    [Field k] (G : SimpleGraph V) {i : ℕ} (hi : 1 ≤ i) :
    TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) i ((i : ℤ) + 1) = 0 ↔
      ∀ W : Finset V, W.card = i + 1 → (G.induce (W : Set V)).Preconnected := by
  have := Fintype.ofFinite V
  let := Classical.decEq V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [edgeRingQuotientObj_def, polyBetti_eq_zero_iff_koszulExact]
  refine ⟨fun hex W hW ↦ ?_, koszulExact_of_forall_preconnected G r⟩
  by_contra hnp
  exact not_koszulExact_of_exists_not_preconnected G r hW hnp hex

end TeraiHibiCriterion

/-! ### 3. Vertex-connectivity Betti characterizations -/

section VertexConnectivityBetti

/-- For a finite graph `G` on `n ≥ 1` vertices and `r ≤ n - 1`, `G` is `r`-vertex-connected if
and only if $\beta_{n - r, n - r + 1}(S / I(G^c)) = 0$. -/
theorem isVertexConnected_iff_polyBetti_linearStrand_eq_zero {V : Type u} [Fintype V]
    (k : Type u) [Field k] (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V) {r : ℕ}
    (hr : r ≤ Fintype.card V - 1) :
    G.IsVertexConnected r ↔
      TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) (Fintype.card V - r)
        ((Fintype.card V - r : ℕ) + 1 : ℤ) = 0 := by
  have hi : 1 ≤ Fintype.card V - r := by omega
  have hcast :
      ((Fintype.card V - r : ℕ) + 1 : ℤ) = ((Fintype.card V - r : ℕ) : ℤ) + 1 := rfl
  rw [hcast, terai_hibi_polyBetti_linearStrand_eq_zero_iff k G hi]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hne : Nonempty V := Fintype.card_pos_iff.mp hn
    rw [Nat.cast_zero, SimpleGraph.isVertexConnected_zero]
    refine ⟨fun _ W hW ↦ ?_, fun _ ↦ hne⟩
    exact absurd (hW ▸ Finset.card_le_univ W) (by omega)
  · rw [SimpleGraph.isVertexConnected_iff]
    have hcard : (r : ℕ∞) + 1 ≤ ENat.card V := by
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast (by omega : r + 1 ≤ Fintype.card V)
    refine ⟨fun ⟨_, hpre⟩ W hW ↦ ?_, fun hW ↦ ⟨hcard, fun s hs ↦ ?_⟩⟩
    · classical
      let S : Set V := (Wᶜ : Finset V)
      have hScard : S.encard < (r : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_compl]
        exact_mod_cast (by omega : Fintype.card V - W.card < r)
      have hcompl : (W : Set V) = Sᶜ := by simp [S]
      rw [hcompl]
      exact hpre hScard
    · intro x y
      by_cases hxy : x.1 = y.1
      · exact (Subtype.ext hxy) ▸ SimpleGraph.Reachable.refl x
      · classical
        have hsfin : s.Finite := Set.toFinite s
        let S : Finset V := hsfin.toFinset
        have hScard : S.card < r := by
          have hs_eq : s.encard = (S.card : ℕ∞) := by
            rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
          rw [hs_eq] at hs
          exact_mod_cast hs
        have hxS : x.1 ∈ Sᶜ := Finset.mem_compl.mpr fun hx' ↦ x.2 (hsfin.mem_toFinset.mp hx')
        have hyS : y.1 ∈ Sᶜ := Finset.mem_compl.mpr fun hy' ↦ y.2 (hsfin.mem_toFinset.mp hy')
        let s₀ : Finset ↥(Sᶜ : Finset V) := {⟨x.1, hxS⟩, ⟨y.1, hyS⟩}
        have hs₀ne : (⟨x.1, hxS⟩ : ↥(Sᶜ : Finset V)) ≠ ⟨y.1, hyS⟩ :=
          fun h ↦ hxy (congrArg (Subtype.val : ↥(Sᶜ : Finset V) → V) h)
        have h2 : s₀.card ≤ Fintype.card V - r + 1 := by
          rw [Finset.card_pair hs₀ne]; omega
        have hle : Fintype.card V - r + 1 ≤ Fintype.card ↥(Sᶜ : Finset V) := by
          rw [Fintype.card_coe, Finset.card_compl]; omega
        obtain ⟨W', hs₀W', hW'card⟩ := Finset.exists_superset_card_eq h2 hle
        let W : Finset V := W'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hWcard : W.card = Fintype.card V - r + 1 := by rw [Finset.card_map, hW'card]
        have hWs : ∀ z : V, z ∈ W → z ∈ sᶜ := fun z hzW hzs ↦ by
          obtain ⟨z', _, rfl⟩ := Finset.mem_map.mp hzW
          exact Finset.mem_compl.mp z'.2 (hsfin.mem_toFinset.mpr hzs)
        have hxW : x.1 ∈ W := Finset.mem_map.mpr
          ⟨⟨x.1, hxS⟩, hs₀W' (Finset.mem_insert_self _ _), rfl⟩
        have hyW : y.1 ∈ W := Finset.mem_map.mpr
          ⟨⟨y.1, hyS⟩, hs₀W' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩
        obtain ⟨p⟩ := hW W hWcard ⟨x.1, hxW⟩ ⟨y.1, hyW⟩
        let ι : G.induce (W : Set V) →g G.induce sᶜ :=
          { toFun := fun z ↦ ⟨z.1, hWs z.1 z.2⟩
            map_rel' := fun h ↦ h }
        exact ⟨p.map ι⟩

/-- Any non-complete finite simple graph `G` has vertex connectivity at most `|V| - 2`. -/
theorem vertexConnectivity_le_card_sub_two_of_ne_top {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hne : G ≠ ⊤) :
    G.vertexConnectivity ≤ ((Fintype.card V - 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact hne (by ext a b; exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩)
  let S : Set V := (({u, v} : Finset V)ᶜ : Finset V)
  have hS_np : ¬ (G.induce Sᶜ).Preconnected := by
    intro hpre
    have hu : u ∈ Sᶜ := by simp [S]
    have hv : v ∈ Sᶜ := by simp [S]
    obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ b _ hab _ =>
        have hb : b.1 = u ∨ b.1 = v := by simpa [S] using b.2
        change G.Adj u b.1 at hab
        rcases hb with hbu | hbv
        · rw [hbu] at hab; exact G.loopless.irrefl u hab
        · rw [hbv] at hab; exact hnadj hab
  have hcut : G.IsVertexCut S :=
    (SimpleGraph.isVertexCut_iff_not_preconnected_or_subsingleton G S).mpr (Or.inl hS_np)
  refine hcut.vertexConnectivity_le.trans_eq ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, Finset.card_pair huv]

/-- For any nonempty non-complete finite simple graph `G` on `n` vertices, $\kappa(G)$ is finite,
at most `n - 2`, and equals the largest `r` for which $\beta_{n - r, n - r + 1}(S / I(G^c)) = 0$.
-/
theorem polyBetti_linearStrand_at_vertexConnectivity {V : Type u} [Fintype V] [Nonempty V]
    (k : Type u) [Field k] {G : SimpleGraph V} (hne : G ≠ ⊤) :
    let n := Fintype.card V
    let κ := G.vertexConnectivity.toNat
    G.vertexConnectivity = (κ : ℕ∞) ∧
      κ ≤ n - 2 ∧
      TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) (n - κ) ((n - κ : ℕ) + 1 : ℤ) = 0 ∧
      TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) (n - κ - 1)
        ((n - κ - 1 : ℕ) + 1 : ℤ) ≠ 0 := by
  intro n κ
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hne (by
      ext a b
      exact ⟨fun h ↦ absurd (Subsingleton.elim a b) h.ne,
        fun h ↦ absurd (Subsingleton.elim a b) h⟩)
  have hκ : G.vertexConnectivity = (κ : ℕ∞) :=
    (ENat.natCast_toNat G.vertexConnectivity_ne_top).symm
  have hle : κ ≤ n - 2 := by
    have h1 := vertexConnectivity_le_card_sub_two_of_ne_top hne
    rw [hκ] at h1
    exact_mod_cast h1
  have hconn : G.IsVertexConnected κ :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity κ).mpr hκ.symm.le
  have hzero :
      TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) (n - κ) ((n - κ : ℕ) + 1 : ℤ) = 0 :=
    (isVertexConnected_iff_polyBetti_linearStrand_eq_zero k G hn1 (by omega)).mp hconn
  have hnezero :
      TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) (n - κ - 1)
        ((n - κ - 1 : ℕ) + 1 : ℤ) ≠ 0 := by
    intro h0
    have hsub : n - κ - 1 = n - (κ + 1) := by omega
    rw [hsub] at h0
    have hle' : κ + 1 ≤ Fintype.card V - 1 := by
      dsimp only [n] at hn2 hle
      omega
    have hconn' : G.IsVertexConnected (κ + 1) :=
      (isVertexConnected_iff_polyBetti_linearStrand_eq_zero k G hn1 hle').mpr h0
    have hleκ : ((κ + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
      (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (κ + 1)).mp hconn'
    rw [hκ] at hleκ
    have hnat : κ + 1 ≤ κ := by exact_mod_cast hleκ
    omega
  exact ⟨hκ, hle, hzero, hnezero⟩

end VertexConnectivityBetti

end Papers.arxiv_2502_07320
