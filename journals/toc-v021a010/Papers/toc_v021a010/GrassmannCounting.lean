module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grassmann Graph Counting, Zoom-in Isomorphism, and Subspace Probabilities

This module formalizes Gaussian binomial counting (`qNum`, `qBinom`), Fact 2.1(1)–(2) (vertex count
and exact degree of the Grassmann graph `G(V, ℓ)_F`), Fact 2.2 (the zoom-in graph isomorphism
`Zoom_Q ≃g G(V ⧸ Q, ℓ - q)_F`), and Appendix C Facts C.4, C.5, and C.6 of Khot–Minzer–Safra
(Theory of Computing 2025, `toc-v021a010`).

## Main definitions

* `Papers.«toc-v021a010».qNum`: Gaussian integer `[n]_p = ∑_{i < n} p ^ i`.
* `Papers.«toc-v021a010».qBinom`: Gaussian binomial coefficient `[n choose ℓ]_p`.
* `Papers.«toc-v021a010».zoomEquiv`: graph isomorphism `Zoom_Q ≃g G(V ⧸ Q, ℓ - q)_F` (Fact 2.2).

## Main results

* `Papers.«toc-v021a010».card_grassmannVertex` (Fact 2.1(1)).
* `Papers.«toc-v021a010».degree_grassmannGraph` (Fact 2.1(2)).
* `Papers.«toc-v021a010».card_zoomSet` (Fact 2.2).
* `Papers.«toc-v021a010».prob_linearIndependent_ge` (Fact C.4),
  `Papers.«toc-v021a010».prob_disjoint_span_ge` (Fact C.5),
  `Papers.«toc-v021a010».density_disjoint_grassmann_ge`,
  `Papers.«toc-v021a010».eq_of_sup_eq_of_disjoint` (Fact C.6), and the submodule helper
  `Papers.«toc-v021a010».map_comap_subtype_eq_self`.
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

/-! ### Submodule linear-algebra helpers -/

/-- An injective linear map preserves `Module.finrank` of any submodule. -/
theorem finrank_map_of_injective {R M N : Type*} [DivisionRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) (W : Submodule R M) :
    Module.finrank R (W.map f) = Module.finrank R W :=
  (Submodule.equivMapOfInjective f hf W).finrank_eq.symm

/-- Pushing forward a submodule pulled back along `W.subtype` recovers the original submodule
whenever `Q ≤ W`. -/
theorem map_comap_subtype_eq_self {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {W Q : Submodule R M} (hQW : Q ≤ W) :
    (Q.comap W.subtype).map W.subtype = Q :=
  Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hQW)

/-! ### Gaussian integers and Gaussian binomial coefficients -/

/-- The Gaussian integer `[n]_p = ∑_{i < n} p ^ i = (p ^ n - 1) / (p - 1)`. -/
@[expose] def qNum (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, p ^ i

/-- Sum formula for `qNum`. -/
theorem qNum_eq_sum (p n : ℕ) : qNum p n = ∑ i ∈ Finset.range n, p ^ i := rfl

/-- The Gaussian binomial coefficient `[n choose ℓ]_p = ∏_{i < ℓ} (p ^ n - p ^ i) / (p ^ ℓ - p ^ i)`
(Fact 2.1(1)). -/
@[expose] noncomputable def qBinom (p n ℓ : ℕ) : ℝ :=
  ∏ i ∈ Finset.range ℓ, (((p : ℝ) ^ n - (p : ℝ) ^ i) / ((p : ℝ) ^ ℓ - (p : ℝ) ^ i))

/-- Product formula for `qBinom`. -/
theorem qBinom_eq_prod (p n ℓ : ℕ) :
    qBinom p n ℓ =
      ∏ i ∈ Finset.range ℓ, (((p : ℝ) ^ n - (p : ℝ) ^ i) / ((p : ℝ) ^ ℓ - (p : ℝ) ^ i)) :=
  rfl

@[simp]
theorem qNum_zero (p : ℕ) : qNum p 0 = 0 := by
  simp [qNum]

@[simp]
theorem qNum_one (p : ℕ) : qNum p 1 = 1 := by
  simp [qNum]

theorem qNum_succ (p n : ℕ) : qNum p (n + 1) = qNum p n + p ^ n := by
  simp [qNum, Finset.sum_range_succ]

theorem qNum_succ' (p n : ℕ) : qNum p (n + 1) = 1 + p * qNum p n := by
  induction n with
  | zero => simp [qNum]
  | succ k ih =>
    conv_lhs => rw [qNum_succ, ih]
    rw [qNum_succ, mul_add, pow_succ']
    ring

theorem mul_qNum_add_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * qNum p n + 1 = p ^ n := by
  induction n with
  | zero => simp [qNum]
  | succ k ih =>
    rw [qNum_succ, mul_add]
    have h1 : (p - 1) * p ^ k + p ^ k = p ^ (k + 1) := by
      have : (p - 1 + 1) * p ^ k = p * p ^ k := by rw [Nat.sub_add_cancel hp]
      linarith [pow_succ' p k]
    omega

theorem qNum_cast_eq {p : ℕ} (hp : 1 < p) (n : ℕ) :
    (qNum p n : ℝ) = ((p : ℝ) ^ n - 1) / ((p : ℝ) - 1) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [eq_div_iff hne]
  have hnat := mul_qNum_add_one (Nat.le_of_lt hp) n
  have hreal : ((p - 1 : ℕ) : ℝ) * (qNum p n : ℝ) + 1 = (p : ℝ) ^ n := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (Nat.le_of_lt hp), Nat.cast_one] at hreal
  linarith

theorem qNum_strictMono {p : ℕ} (hp : 1 ≤ p) : StrictMono (qNum p) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [qNum_succ]
  have : 0 < p ^ n := Nat.pow_pos (by omega)
  omega

@[simp]
theorem qBinom_zero (p n : ℕ) : qBinom p n 0 = 1 := by
  simp [qBinom]

theorem qBinom_one {p : ℕ} (hp : 1 < p) (n : ℕ) :
    qBinom p n 1 = (qNum p n : ℝ) := by
  rw [qBinom, Finset.prod_range_one, pow_zero, pow_one, qNum_cast_eq hp]

theorem qBinom_eq_zero_of_lt {p n ℓ : ℕ} (h : n < ℓ) : qBinom p n ℓ = 0 := by
  unfold qBinom
  exact Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)

theorem qBinom_self {p : ℕ} (hp : 1 < p) (n : ℕ) : qBinom p n n = 1 := by
  unfold qBinom
  refine Finset.prod_eq_one fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have hpos : (0 : ℝ) < (p : ℝ) ^ n - (p : ℝ) ^ i := by
    have : (p : ℝ) ^ i < (p : ℝ) ^ n :=
      pow_lt_pow_right₀ (by exact_mod_cast hp) hi'
    linarith
  exact div_self hpos.ne'

/-! ### Exact counting of linearly independent tuples and Grassmann vertices (Fact 2.1(1)) -/

/-- The number of linearly independent `ℓ`-tuples in a finite-dimensional vector space `V` of
dimension `n` over a finite field `F` of cardinality `p` is `∏_{i < ℓ} (p ^ n - p ^ i)`. -/
theorem card_linearIndependent_tuple {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (ℓ : ℕ)
    [DecidablePred fun v : Fin ℓ → V => LinearIndependent F v] :
    (Finset.univ.filter fun v : Fin ℓ → V => LinearIndependent F v).card =
      ∏ i ∈ Finset.range ℓ, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ i) := by
  classical
  suffices ∀ m : ℕ,
      (@Finset.filter _ (fun v : Fin m → V => LinearIndependent F v) (Classical.decPred _)
        Finset.univ).card =
      ∏ i ∈ Finset.range m, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ i) by
    convert this ℓ
  intro m
  have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
    Module.card_eq_pow_finrank (K := F) (V := V)
  induction m with
  | zero =>
    rw [Finset.prod_range_zero]
    have huniv :
        (Finset.univ.filter fun v : Fin 0 → V => LinearIndependent F v) = Finset.univ := by
      ext v
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hli (v : Fin (k + 1) → V) :
        LinearIndependent F v ↔
          LinearIndependent F (v ∘ Fin.castSucc) ∧
            v (Fin.last k) ∉ Submodule.span F (Set.range (v ∘ Fin.castSucc)) := by
      constructor
      · intro hv
        refine ⟨hv.comp Fin.castSucc (Fin.castSucc_injective k), ?_⟩
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        let coeff : Fin (k + 1) → F := Fin.snoc c (-1 : F)
        have h0 : ∑ i : Fin (k + 1), coeff i • v i = 0 := by
          have hcs : ∑ i : Fin k, c i • v i.castSucc = v (Fin.last k) := hc
          rw [Fin.sum_univ_castSucc]
          simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
          rw [hcs, add_neg_cancel]
        have hlast0 := Fintype.linearIndependent_iff.1 hv coeff h0 (Fin.last k)
        simp [coeff, Fin.snoc_last] at hlast0
      · rintro ⟨hu, hlast⟩
        rw [linearIndependent_iff']
        intro s g hg i hi
        have hglast : ∀ hmem : Fin.last k ∈ s, g (Fin.last k) = 0 := by
          intro hmem
          by_contra hgi
          have hsum : g (Fin.last k) • v (Fin.last k) +
              ∑ j ∈ s.erase (Fin.last k), g j • v j = 0 :=
            (Finset.add_sum_erase s (fun j => g j • v j) hmem).trans hg
          have hneg : v (Fin.last k) =
              ∑ j ∈ s.erase (Fin.last k), (-(g (Fin.last k))⁻¹ * g j) • v j := by
            have h1 : g (Fin.last k) • v (Fin.last k) =
                -(∑ j ∈ s.erase (Fin.last k), g j • v j) := eq_neg_of_add_eq_zero_left hsum
            have h2 := congrArg (fun x => (g (Fin.last k))⁻¹ • x) h1
            simp only [inv_smul_smul₀ hgi, Finset.smul_sum, smul_smul,
              ← Finset.sum_neg_distrib, ← neg_smul] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_neg, neg_smul, neg_mul, neg_smul]
          apply hlast
          rw [hneg]
          refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
          have hjne : j ≠ Fin.last k := (Finset.mem_erase.1 hj).1
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hjne
          exact Submodule.subset_span ⟨j', rfl⟩
        by_cases hilast : i = Fin.last k
        · subst hilast; exact hglast hi
        · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hilast
          let t : Finset (Fin k) := s.preimage Fin.castSucc
            (fun a _ b _ h => Fin.castSucc_injective k h)
          have hsum_t : ∑ j ∈ t, g (Fin.castSucc j) • (v ∘ Fin.castSucc) j = 0 := by
            have hmap : t.image Fin.castSucc = s.erase (Fin.last k) := by
              ext x
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact ⟨Fin.castSucc_ne_last j, Finset.mem_preimage.1 hj⟩
              · rintro ⟨hne, hxs⟩
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
                exact ⟨j, Finset.mem_preimage.2 hxs, rfl⟩
            have h1 : ∑ j ∈ t, g (Fin.castSucc j) • v (Fin.castSucc j) =
                ∑ x ∈ s.erase (Fin.last k), g x • v x := by
              rw [← hmap, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective k h)]
            rw [Function.comp_def, h1]
            by_cases hmem : Fin.last k ∈ s
            · have hsum : g (Fin.last k) • v (Fin.last k) +
                  ∑ x ∈ s.erase (Fin.last k), g x • v x = 0 :=
                (Finset.add_sum_erase s (fun j => g j • v j) hmem).trans hg
              rw [hglast hmem, zero_smul, zero_add] at hsum
              exact hsum
            · rw [Finset.erase_eq_of_notMem hmem]; exact hg
          exact (linearIndependent_iff'.1 hu) t (fun j => g (Fin.castSucc j)) hsum_t i'
            (Finset.mem_preimage.2 hi)
    -- Count via fiberwise bijection over `u = v ∘ Fin.castSucc`
    have hcard_eq :
        (Finset.univ.filter fun v : Fin (k + 1) → V => LinearIndependent F v).card =
          ∑ u ∈ Finset.univ.filter (fun u : Fin k → V => LinearIndependent F u),
            (Finset.univ.filter fun w : V =>
              w ∉ Submodule.span F (Set.range u)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun v : Fin (k + 1) → V => v ∘ Fin.castSucc)
        (t := Finset.univ.filter fun u : Fin k → V => LinearIndependent F u)
        (fun v hv => Finset.mem_filter.2
          ⟨Finset.mem_univ _, ((hli v).1 (Finset.mem_filter.1 hv).2).1⟩)]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hli_u : LinearIndependent F u := (Finset.mem_filter.1 hu).2
      refine Finset.card_bij (fun v _ => v (Fin.last k))
        (fun v hv => by
          obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
          have h1 := ((hli v).1 (Finset.mem_filter.1 hv1).2).2
          rw [hv2] at h1
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        (fun v₁ hv₁ v₂ hv₂ hlast_eq => by
          have hcs : v₁ ∘ Fin.castSucc = v₂ ∘ Fin.castSucc :=
            (Finset.mem_filter.1 hv₁).2.trans (Finset.mem_filter.1 hv₂).2.symm
          funext i
          refine Fin.lastCases hlast_eq (fun j => congrFun hcs j) i)
        (fun w hw => by
          have hw' : w ∉ Submodule.span F (Set.range u) := (Finset.mem_filter.1 hw).2
          let v : Fin (k + 1) → V := Fin.snoc u w
          have hv_cs : v ∘ Fin.castSucc = u := funext fun j => by simp [v, Fin.snoc_castSucc]
          have hv_last : v (Fin.last k) = w := by simp [v, Fin.snoc_last]
          refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hv_cs⟩,
            hv_last⟩
          rw [hli, hv_cs, hv_last]
          exact ⟨hli_u, hw'⟩)
    rw [hcard_eq]
    have hfiber : ∀ u ∈ Finset.univ.filter (fun u : Fin k → V => LinearIndependent F u),
        (Finset.univ.filter fun w : V => w ∉ Submodule.span F (Set.range u)).card =
          Fintype.card F ^ Module.finrank F V - Fintype.card F ^ k := by
      intro u hu
      have hli_u : LinearIndependent F u := (Finset.mem_filter.1 hu).2
      have hspan_rk : Module.finrank F (Submodule.span F (Set.range u)) = k := by
        rw [finrank_span_eq_card hli_u, Fintype.card_fin]
      have hspan_card :
          (Finset.univ.filter fun w : V => w ∈ Submodule.span F (Set.range u)).card =
            Fintype.card F ^ k := by
        rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F), hspan_rk]
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (p := fun w : V => w ∈ Submodule.span F (Set.range u))
      rw [Finset.card_univ, hcardV, hspan_card] at hcomp
      omega
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih]

/-- **Fact 2.1(1)**: the number of vertices of the Grassmann graph `G(V, ℓ)_F` over a finite field
`F` of cardinality `p` equals the Gaussian binomial coefficient `[n choose ℓ]_p`. -/
theorem card_grassmannVertex {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {ℓ : ℕ}
    [Fintype (GrassmannVertex F V ℓ)]
    (hℓ : ℓ ≤ Module.finrank F V) :
    (Fintype.card (GrassmannVertex F V ℓ) : ℝ) =
      qBinom (Fintype.card F) (Module.finrank F V) ℓ := by
  classical
  let _ := Fintype.ofFinite V
  set p := Fintype.card F
  set n := Module.finrank F V
  have hp : 1 < p := Fintype.one_lt_card
  let A := Finset.univ.filter fun v : Fin ℓ → V => LinearIndependent F v
  let spanMap : {v : Fin ℓ → V // LinearIndependent F v} → GrassmannVertex F V ℓ :=
    fun v => ⟨Submodule.span F (Set.range v.1), by rw [finrank_span_eq_card v.2, Fintype.card_fin]⟩
  have hfiber (L : GrassmannVertex F V ℓ) :
      (Finset.univ.filter fun v : {v : Fin ℓ → V // LinearIndependent F v} =>
        spanMap v = L).card =
        ∏ i ∈ Finset.range ℓ, (p ^ ℓ - p ^ i) := by
    let e : {v : Fin ℓ → L.1 // LinearIndependent F v} ≃
        {v : {v : Fin ℓ → V // LinearIndependent F v} // spanMap v = L} :=
      { toFun := fun u =>
          have hli : LinearIndependent F (fun i => (u.1 i).1) :=
            u.2.map' L.1.subtype (Submodule.ker_subtype L.1)
          ⟨⟨fun i => (u.1 i).1, hli⟩,
           Subtype.ext <| Submodule.eq_of_le_of_finrank_eq
             (Submodule.span_le.2 fun x ⟨i, hi⟩ => hi ▸ (u.1 i).2)
             (by rw [finrank_span_eq_card hli, Fintype.card_fin, L.2])⟩
        invFun := fun v =>
          ⟨fun i => ⟨v.1.1 i, by
            have := congrArg Subtype.val v.2
            rw [← this]
            exact Submodule.subset_span ⟨i, rfl⟩⟩,
           by
             have hv : LinearIndependent F (L.1.subtype ∘ fun i => (⟨v.1.1 i, by
               have := congrArg Subtype.val v.2
               rw [← this]
               exact Submodule.subset_span ⟨i, rfl⟩⟩ : L.1)) := v.1.2
             exact LinearIndependent.of_comp L.1.subtype hv⟩
        left_inv := fun u => by ext i; rfl
        right_inv := fun v => by ext i; rfl }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_subtype]
    have hcard := card_linearIndependent_tuple (F := F) (V := L.1) ℓ
    rw [L.2] at hcard
    exact hcard
  have hsum :
      Fintype.card {v : Fin ℓ → V // LinearIndependent F v} =
        Fintype.card (GrassmannVertex F V ℓ) * ∏ i ∈ Finset.range ℓ, (p ^ ℓ - p ^ i) := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := spanMap) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htot :
      Fintype.card {v : Fin ℓ → V // LinearIndependent F v} =
        ∏ i ∈ Finset.range ℓ, (p ^ n - p ^ i) := by
    rw [Fintype.card_subtype]
    exact card_linearIndependent_tuple (F := F) (V := V) ℓ
  have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range ℓ, ((p : ℝ) ^ ℓ - (p : ℝ) ^ i) := by
    refine Finset.prod_pos fun i hi => ?_
    have hi' : i < ℓ := Finset.mem_range.1 hi
    have : (p : ℝ) ^ i < (p : ℝ) ^ ℓ := pow_lt_pow_right₀ (by exact_mod_cast hp) hi'
    linarith
  have hcast_num : ((∏ i ∈ Finset.range ℓ, (p ^ n - p ^ i) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range ℓ, ((p : ℝ) ^ n - (p : ℝ) ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ≤ n := le_trans (le_of_lt (Finset.mem_range.1 hi)) hℓ
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi'), Nat.cast_pow, Nat.cast_pow]
  have hcast_den : ((∏ i ∈ Finset.range ℓ, (p ^ ℓ - p ^ i) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range ℓ, ((p : ℝ) ^ ℓ - (p : ℝ) ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ≤ ℓ := le_of_lt (Finset.mem_range.1 hi)
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi'), Nat.cast_pow, Nat.cast_pow]
  rw [htot] at hsum
  have hreal : (∏ i ∈ Finset.range ℓ, ((p : ℝ) ^ n - (p : ℝ) ^ i)) =
      (Fintype.card (GrassmannVertex F V ℓ) : ℝ) *
        ∏ i ∈ Finset.range ℓ, ((p : ℝ) ^ ℓ - (p : ℝ) ^ i) := by
    rw [← hcast_num, ← hcast_den, ← Nat.cast_mul, hsum]
  rw [qBinom, Finset.prod_div_distrib, eq_div_iff hden_pos.ne']
  exact hreal.symm

/-- For `ℓ ≤ dim V`, the Grassmann graph `G(V, ℓ)_F` has at least one vertex. -/
theorem card_grassmannVertex_pos {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Fintype V] {ℓ : ℕ}
    (hℓ : ℓ ≤ Module.finrank F V) :
    0 < Fintype.card (GrassmannVertex F V ℓ) := by
  let _ := Fintype.ofFinite F
  have hp : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hpos : (0 : ℝ) < qBinom (Fintype.card F) (Module.finrank F V) ℓ := by
    unfold qBinom
    refine Finset.prod_pos fun i hi => ?_
    have hi' : i < ℓ := Finset.mem_range.1 hi
    have h1 : (Fintype.card F : ℝ) ^ i < (Fintype.card F : ℝ) ^ Module.finrank F V :=
      pow_lt_pow_right₀ hp (lt_of_lt_of_le hi' hℓ)
    have h2 : (Fintype.card F : ℝ) ^ i < (Fintype.card F : ℝ) ^ ℓ :=
      pow_lt_pow_right₀ hp hi'
    exact div_pos (by linarith) (by linarith)
  rw [← card_grassmannVertex hℓ] at hpos
  exact_mod_cast hpos

/-- The number of `1`-dimensional subspaces of `V` is `qNum p n`. -/
theorem card_grassmannVertex_one {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card (GrassmannVertex F V 1) = qNum (Fintype.card F) (Module.finrank F V) := by
  rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
  · rw [h0, qNum_zero]
    refine Fintype.card_eq_zero_iff.2 ⟨fun L => ?_⟩
    have hle := Submodule.finrank_le L.1
    omega
  · have h := card_grassmannVertex (F := F) (V := V) (ℓ := 1) hpos
    rw [qBinom_one Fintype.one_lt_card] at h
    exact_mod_cast h

/-- Symmetry of Grassmann vertex counts: `|G(V, k)| = |G(V, n - k)|` via dual spaces
(orthogonality/annihilator), specialized cleanly to hyperplanes `|G(V, n - 1)| = qNum p n`. -/
theorem card_grassmannVertex_hyperplane {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (hpos : 1 ≤ Module.finrank F V) :
    Fintype.card (GrassmannVertex F V (Module.finrank F V - 1)) =
      qNum (Fintype.card F) (Module.finrank F V) := by
  classical
  set n := Module.finrank F V
  set p := Fintype.card F
  -- Use Gaussian binomial ratio directly: `[n choose n - 1]_p = [n choose 1]_p = qNum p n`
  have hq : qBinom p n (n - 1) = (qNum p n : ℝ) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast Fintype.one_lt_card (α := F)
    unfold qBinom
    have hnum_split :
        ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ n - (p : ℝ) ^ i) =
          (((p : ℝ) ^ n - 1) / ((p : ℝ) ^ n - (p : ℝ) ^ (n - 1))) *
            ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ n - (p : ℝ) ^ (i + 1)) := by
      have h1 : ∏ i ∈ Finset.range n, ((p : ℝ) ^ n - (p : ℝ) ^ i) =
          ((p : ℝ) ^ n - 1) * ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ n - (p : ℝ) ^ (i + 1)) := by
        cases hn : n with
        | zero => omega
        | succ m =>
          rw [Finset.prod_range_succ', pow_zero, Nat.add_sub_cancel, mul_comm]
      have h2 : ∏ i ∈ Finset.range n, ((p : ℝ) ^ n - (p : ℝ) ^ i) =
          (∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ n - (p : ℝ) ^ i)) *
            ((p : ℝ) ^ n - (p : ℝ) ^ (n - 1)) := by
        cases hn : n with
        | zero => omega
        | succ m =>
          rw [Finset.prod_range_succ, Nat.add_sub_cancel]
      have hne : (p : ℝ) ^ n - (p : ℝ) ^ (n - 1) ≠ 0 := by
        have : (p : ℝ) ^ (n - 1) < (p : ℝ) ^ n := pow_lt_pow_right₀ hp (by omega)
        linarith
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      linarith
    have hfactor :
        ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ n - (p : ℝ) ^ (i + 1)) =
          (p : ℝ) ^ (n - 1) * ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ (n - 1) - (p : ℝ) ^ i) := by
      calc ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ n - (p : ℝ) ^ (i + 1))
          = ∏ i ∈ Finset.range (n - 1), ((p : ℝ) * ((p : ℝ) ^ (n - 1) - (p : ℝ) ^ i)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              have hn1 : n = (n - 1) + 1 := by omega
              conv_lhs => rw [hn1, pow_succ', pow_succ']
              ring
        _ = (p : ℝ) ^ (n - 1) * ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ (n - 1) - (p : ℝ) ^ i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_div_distrib, hnum_split, hfactor, qNum_cast_eq Fintype.one_lt_card]
    have hden_ne : ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ (n - 1) - (p : ℝ) ^ i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      have : (p : ℝ) ^ i < (p : ℝ) ^ (n - 1) := pow_lt_pow_right₀ hp (Finset.mem_range.1 hi)
      linarith
    have hpn_ne : (p : ℝ) ^ n - (p : ℝ) ^ (n - 1) ≠ 0 := by
      have : (p : ℝ) ^ (n - 1) < (p : ℝ) ^ n := pow_lt_pow_right₀ hp (by omega)
      linarith
    have hpn_eq : (p : ℝ) ^ n - (p : ℝ) ^ (n - 1) = (p : ℝ) ^ (n - 1) * ((p : ℝ) - 1) := by
      have h1 : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [h1]; ring
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp_pow_ne : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [hpn_eq]
    change (((p : ℝ) ^ n - 1) / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1)) *
        ((p : ℝ) ^ (n - 1) * ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ (n - 1) - (p : ℝ) ^ i))) /
        ∏ i ∈ Finset.range (n - 1), ((p : ℝ) ^ (n - 1) - (p : ℝ) ^ i) =
      ((p : ℝ) ^ n - 1) / ((p : ℝ) - 1)
    field_simp [hden_ne, hp_pow_ne, hp1_ne]
  have hcard := card_grassmannVertex (F := F) (V := V) (ℓ := n - 1) (Nat.sub_le n 1)
  rw [hq] at hcard
  exact_mod_cast hcard

/-! ### Fact 2.2: Zoom-in subgraph isomorphism -/

/-- **Fact 2.2**: for any `q`-dimensional subspace `Q ≤ V` with `q ≤ ℓ`, the subgraph of the
Grassmann graph `G(V, ℓ)_F` induced on `Zoom_Q = {L | Q ≤ L}` is isomorphic to
`G(V ⧸ Q, ℓ - q)_F` via `L ↦ L / Q`. -/
noncomputable def zoomEquiv {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {ℓ q : ℕ} (Q : Submodule F V) (hq : Module.finrank F Q = q)
    (hqℓ : q ≤ ℓ) :
    ((grassmannGraph F V ℓ).induce (zoomSet Q)) ≃g grassmannGraph F (V ⧸ Q) (ℓ - q) where
  toFun L :=
    ⟨L.1.1.map Q.mkQ, by
      have hker : LinearMap.ker (Q.mkQ.domRestrict L.1.1) = Q.comap L.1.1.subtype := by
        ext x; simp [Submodule.mem_comap]
      have hrn := LinearMap.finrank_range_add_finrank_ker (Q.mkQ.domRestrict L.1.1)
      have hrange : LinearMap.range (Q.mkQ.domRestrict L.1.1) = L.1.1.map Q.mkQ := by
        ext y; simp [Submodule.mem_map]
      have hker_rk : Module.finrank F (Q.comap L.1.1.subtype) = q := by
        have heq : (Q.comap L.1.1.subtype).map L.1.1.subtype = Q :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact L.2)
        have hfr : Module.finrank F (Q.comap L.1.1.subtype) =
            Module.finrank F ((Q.comap L.1.1.subtype).map L.1.1.subtype) :=
          (Submodule.equivMapOfInjective L.1.1.subtype
            (Submodule.injective_subtype L.1.1) _).finrank_eq
        rw [hfr, heq, hq]
      rw [hrange, hker, hker_rk, L.1.2] at hrn
      omega⟩
  invFun M :=
    ⟨⟨M.1.comap Q.mkQ, by
      have hker : LinearMap.ker (Q.mkQ.domRestrict (M.1.comap Q.mkQ)) =
          Q.comap (M.1.comap Q.mkQ).subtype := by
        ext x; simp [Submodule.mem_comap]
      have hle : Q ≤ M.1.comap Q.mkQ := by
        intro x hx
        simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero Q).2 hx]
      have hrange : LinearMap.range (Q.mkQ.domRestrict (M.1.comap Q.mkQ)) = M.1 := by
        ext y
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Q y
          exact ⟨x, hy, rfl⟩
      have hker_rk : Module.finrank F (Q.comap (M.1.comap Q.mkQ).subtype) = q := by
        have heq : (Q.comap (M.1.comap Q.mkQ).subtype).map (M.1.comap Q.mkQ).subtype = Q :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)
        have hfr : Module.finrank F (Q.comap (M.1.comap Q.mkQ).subtype) =
            Module.finrank F ((Q.comap (M.1.comap Q.mkQ).subtype).map (M.1.comap Q.mkQ).subtype) :=
          (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
        rw [hfr, heq, hq]
      have hrn := LinearMap.finrank_range_add_finrank_ker (Q.mkQ.domRestrict (M.1.comap Q.mkQ))
      rw [hrange, hker, hker_rk, M.2] at hrn
      omega⟩,
      fun x hx => by simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero Q).2 hx]⟩
  left_inv L := by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hdiff : x - y ∈ Q := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Q.mkQ (x - y) = 0
        rw [map_sub, sub_eq_zero, hxy]
      have := L.1.1.add_mem (L.2 hdiff) hy
      simpa [sub_add_cancel] using this
    · intro hx; exact ⟨x, hx, rfl⟩
  right_inv M := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Q y
      exact ⟨x, hy, rfl⟩
  map_rel_iff' {L₁ L₂} := by
    simp only [SimpleGraph.induce_adj, grassmannGraph_adj]
    have hinf : (L₁.1.1 ⊓ L₂.1.1).map Q.mkQ = L₁.1.1.map Q.mkQ ⊓ L₂.1.1.map Q.mkQ := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_inf]
      constructor
      · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩; exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂eq⟩⟩
        have hdiff : x₁ - x₂ ∈ Q := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change Q.mkQ (x₁ - x₂) = 0
          rw [map_sub, sub_eq_zero, hx₂eq]
        have hx₁_in_L₂ : x₁ ∈ L₂.1.1 := by
          have := L₂.1.1.add_mem (L₂.2 hdiff) hx₂
          simpa [sub_add_cancel] using this
        exact ⟨x₁, ⟨hx₁, hx₁_in_L₂⟩, rfl⟩
    have hQle : Q ≤ L₁.1.1 ⊓ L₂.1.1 := le_inf L₁.2 L₂.2
    have hker_rk : Module.finrank F (Q.comap (L₁.1.1 ⊓ L₂.1.1).subtype) = q := by
      have heq : (Q.comap (L₁.1.1 ⊓ L₂.1.1).subtype).map (L₁.1.1 ⊓ L₂.1.1).subtype = Q :=
        Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hQle)
      have hfr : Module.finrank F (Q.comap (L₁.1.1 ⊓ L₂.1.1).subtype) =
          Module.finrank F ((Q.comap (L₁.1.1 ⊓ L₂.1.1).subtype).map (L₁.1.1 ⊓ L₂.1.1).subtype) :=
        (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
      rw [hfr, heq, hq]
    have hker : LinearMap.ker (Q.mkQ.domRestrict (L₁.1.1 ⊓ L₂.1.1)) =
        Q.comap (L₁.1.1 ⊓ L₂.1.1).subtype := by
      ext x; simp [Submodule.mem_comap]
    have hrange : LinearMap.range (Q.mkQ.domRestrict (L₁.1.1 ⊓ L₂.1.1)) =
        (L₁.1.1 ⊓ L₂.1.1).map Q.mkQ := by
      ext y; simp [Submodule.mem_map]
    have hrn := LinearMap.finrank_range_add_finrank_ker (Q.mkQ.domRestrict (L₁.1.1 ⊓ L₂.1.1))
    rw [hrange, hker, hker_rk, hinf] at hrn
    change Module.finrank F ↥(L₁.1.1.map Q.mkQ ⊓ L₂.1.1.map Q.mkQ) + 1 = ℓ - q ↔
      Module.finrank F ↥(L₁.1.1 ⊓ L₂.1.1) + 1 = ℓ
    omega

/-- The number of `ℓ`-subspaces containing a `q`-subspace `Q` equals `|G(V ⧸ Q, ℓ - q)_F|`. -/
theorem card_zoomSet {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] {ℓ q : ℕ}
    (Q : Submodule F V) (hq : Module.finrank F Q = q) (hqℓ : q ≤ ℓ)
    [Fintype (GrassmannVertex F V ℓ)]
    [DecidablePred fun L : GrassmannVertex F V ℓ => Q ≤ L.1]
    [Fintype (GrassmannVertex F (V ⧸ Q) (ℓ - q))] :
    (Finset.univ.filter fun L : GrassmannVertex F V ℓ => Q ≤ L.1).card =
      Fintype.card (GrassmannVertex F (V ⧸ Q) (ℓ - q)) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite V
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (zoomEquiv Q hq hqℓ).toEquiv

/-- The number of `ℓ`-subspaces containing a `q`-subspace `Q` in `V` of dimension `n` equals
`[n - q choose ℓ - q]_p`. -/
theorem card_zoomSet_eq_qBinom {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {ℓ q : ℕ}
    (Q : Submodule F V) (hq : Module.finrank F Q = q) (hqℓ : q ≤ ℓ)
    (hℓn : ℓ ≤ Module.finrank F V)
    [Fintype (GrassmannVertex F V ℓ)]
    [DecidablePred fun L : GrassmannVertex F V ℓ => Q ≤ L.1] :
    ((Finset.univ.filter fun L : GrassmannVertex F V ℓ => Q ≤ L.1).card : ℝ) =
      qBinom (Fintype.card F) (Module.finrank F V - q) (ℓ - q) := by
  classical
  let _ := Fintype.ofFinite V
  have hquot_rk : Module.finrank F (V ⧸ Q) = Module.finrank F V - q := by
    have := Submodule.finrank_quotient_add_finrank Q
    omega
  rw [card_zoomSet Q hq hqℓ, card_grassmannVertex (by omega), hquot_rk]

/-! ### Fact 2.1(2): Regularity and exact degree of the Grassmann graph -/

/-- **Fact 2.1(2)** (exact integer form): every vertex `L` of `G(V, ℓ)_F` (`1 ≤ ℓ ≤ dim V`) has
degree `p * [n - ℓ]_p * [ℓ]_p`. -/
theorem degree_grassmannGraph_nat {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank F V) (L : GrassmannVertex F V ℓ)
    [Fintype ((grassmannGraph F V ℓ).neighborSet L)] :
    ((grassmannGraph F V ℓ).neighborFinset L).card =
      Fintype.card F * qNum (Fintype.card F) (Module.finrank F V - ℓ) *
        qNum (Fintype.card F) ℓ := by
  classical
  let _ := Fintype.ofFinite V
  set p := Fintype.card F
  set n := Module.finrank F V
  -- Fiber neighbors `L'` over the `(ℓ - 1)`-dimensional intersection `K = L ⊓ L' ≤ L`.
  let interMap : (grassmannGraph F V ℓ).neighborFinset L → GrassmannVertex F L.1 (ℓ - 1) :=
    fun L' =>
      ⟨(L.1 ⊓ L'.1.1).comap L.1.subtype, by
        have heq : ((L.1 ⊓ L'.1.1).comap L.1.subtype).map L.1.subtype = L.1 ⊓ L'.1.1 :=
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_left)
        have hadj : Module.finrank F ↥(L.1 ⊓ L'.1.1) + 1 = ℓ :=
          (SimpleGraph.mem_neighborFinset ..).1 L'.2
        have hfr : Module.finrank F ((L.1 ⊓ L'.1.1).comap L.1.subtype) =
            Module.finrank F (((L.1 ⊓ L'.1.1).comap L.1.subtype).map L.1.subtype) :=
          (Submodule.equivMapOfInjective L.1.subtype (Submodule.injective_subtype L.1) _).finrank_eq
        rw [hfr, heq]
        omega⟩
  have hfiber (K : GrassmannVertex F L.1 (ℓ - 1)) :
      (Finset.univ.filter fun L' : (grassmannGraph F V ℓ).neighborFinset L =>
        interMap L' = K).card = p * qNum p (n - ℓ) := by
    let K_V : Submodule F V := K.1.map L.1.subtype
    have hK_rk : Module.finrank F K_V = ℓ - 1 := by
      have hfr := (Submodule.equivMapOfInjective L.1.subtype
        (Submodule.injective_subtype L.1) K.1).finrank_eq
      exact hfr.symm.trans K.2
    have hK_le_L : K_V ≤ L.1 := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    -- Neighbors `L'` with `L ⊓ L' = K_V` match `ℓ`-subspaces `L' ≥ K_V` with `L' ≠ L`.
    have heq_set :
        (Finset.univ.filter fun L' : (grassmannGraph F V ℓ).neighborFinset L =>
          interMap L' = K).card =
        (Finset.univ.filter fun L' : GrassmannVertex F V ℓ => K_V ≤ L'.1 ∧ L' ≠ L).card := by
      refine Finset.card_bij (fun L' _ => L'.1) (fun L' hL' => ?_) (fun _ _ _ _ h => Subtype.ext h)
        (fun L' hL' => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL' ⊢
        have hadj : (grassmannGraph F V ℓ).Adj L L'.1 := (SimpleGraph.mem_neighborFinset ..).1 L'.2
        have hKeq : K_V = L.1 ⊓ L'.1.1 := by
          have := congrArg (fun x : GrassmannVertex F L.1 (ℓ - 1) => x.1.map L.1.subtype) hL'
          dsimp only [interMap] at this
          rw [Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_left)]
            at this
          exact this.symm
        exact ⟨hKeq ▸ inf_le_right, hadj.ne'⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL'
        have hinf : L.1 ⊓ L'.1 = K_V := by
          have hle : K_V ≤ L.1 ⊓ L'.1 := le_inf hK_le_L hL'.1
          have hlt : L.1 ⊓ L'.1 < L.1 := by
            refine lt_of_le_of_ne inf_le_left fun heq => hL'.2 (Subtype.ext ?_)
            have hLle : L.1 ≤ L'.1 := heq ▸ inf_le_right
            exact (Submodule.eq_of_le_of_finrank_eq hLle (L.2.trans L'.2.symm)).symm
          have hrk_lt : Module.finrank F ↥(L.1 ⊓ L'.1) < ℓ := by
            have h1 := Submodule.finrank_lt_finrank_of_lt hlt
            rwa [L.2] at h1
          have hrk_ge : ℓ - 1 ≤ Module.finrank F ↥(L.1 ⊓ L'.1) :=
            hK_rk ▸ Submodule.finrank_mono hle
          exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
        have hadj : (grassmannGraph F V ℓ).Adj L L' := by
          rw [grassmannGraph_adj, hinf, hK_rk]; omega
        refine ⟨⟨L', (SimpleGraph.mem_neighborFinset ..).2 hadj⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext x
        simp only [interMap, hinf, Submodule.mem_comap, Submodule.mem_map, K_V]
        exact ⟨fun ⟨y, hy, hyx⟩ => (Submodule.injective_subtype L.1 hyx) ▸ hy,
          fun hx => ⟨x, hx, rfl⟩⟩
    rw [heq_set]
    have hL_in : L ∈ Finset.univ.filter (fun L' : GrassmannVertex F V ℓ => K_V ≤ L'.1) := by
      simp [hK_le_L]
    have hfilt :
        (Finset.univ.filter fun L' : GrassmannVertex F V ℓ => K_V ≤ L'.1 ∧ L' ≠ L) =
          (Finset.univ.filter fun L' : GrassmannVertex F V ℓ => K_V ≤ L'.1).erase L := by
      ext L'; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem hL_in, card_zoomSet K_V hK_rk (Nat.sub_le ℓ 1)]
    have hsub : ℓ - (ℓ - 1) = 1 := by omega
    rw [hsub, card_grassmannVertex_one]
    have hquot_rk : Module.finrank F (V ⧸ K_V) = (n - ℓ) + 1 := by
      have := Submodule.finrank_quotient_add_finrank K_V
      omega
    rw [hquot_rk, qNum_succ']
    change 1 + p * qNum p (n - ℓ) - 1 = p * qNum p (n - ℓ)
    omega
  rw [← Fintype.card_coe, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := interMap) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hKcard : Fintype.card (GrassmannVertex F L.1 (ℓ - 1)) = qNum p ℓ := by
    have := card_grassmannVertex_hyperplane (F := F) (V := L.1) (by rw [L.2]; exact h1)
    rwa [L.2] at this
  rw [hKcard, mul_comm]

/-- **Fact 2.1(2)** (exact real formula as stated in the paper): the degree of `G(V, ℓ)_F` equals
`((p ^ n - p ^ ℓ) / (p ^ ℓ - p ^ (ℓ - 1))) * [ℓ choose ℓ - 1]_p`. -/
theorem degree_grassmannGraph {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank F V) (L : GrassmannVertex F V ℓ)
    [Fintype ((grassmannGraph F V ℓ).neighborSet L)] :
    (((grassmannGraph F V ℓ).neighborFinset L).card : ℝ) =
      (((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ ℓ) /
        ((Fintype.card F : ℝ) ^ ℓ - (Fintype.card F : ℝ) ^ (ℓ - 1))) *
        qBinom (Fintype.card F) ℓ (ℓ - 1) := by
  classical
  let _ := Fintype.ofFinite V
  set p := Fintype.card F
  set n := Module.finrank F V
  have hp : (1 : ℝ) < p := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [degree_grassmannGraph_nat h1 hℓn L]
  have hqL : qBinom p ℓ (ℓ - 1) = (qNum p ℓ : ℝ) := by
    have hLcard := card_grassmannVertex_hyperplane (F := F) (V := L.1) (by rw [L.2]; exact h1)
    have hLcard' := card_grassmannVertex (F := F) (V := L.1) (ℓ := ℓ - 1)
      (by rw [L.2]; exact Nat.sub_le ℓ 1)
    rw [L.2] at hLcard hLcard'
    rw [← hLcard', hLcard]
  rw [hqL, Nat.cast_mul, Nat.cast_mul, qNum_cast_eq Fintype.one_lt_card]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hden_eq : (p : ℝ) ^ ℓ - (p : ℝ) ^ (ℓ - 1) = (p : ℝ) ^ (ℓ - 1) * ((p : ℝ) - 1) := by
    have h1 : (p : ℝ) ^ ℓ = (p : ℝ) ^ (ℓ - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel h1]
    rw [h1]; ring
  have hnum_eq : (p : ℝ) ^ n - (p : ℝ) ^ ℓ = (p : ℝ) ^ ℓ * ((p : ℝ) ^ (n - ℓ) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hℓn]
  have hpow_ne : (p : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  have hden_ne : (p : ℝ) ^ ℓ - (p : ℝ) ^ (ℓ - 1) ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero hpow_ne hp1_ne
  rw [hnum_eq, hden_eq]
  have hℓ1 : (p : ℝ) ^ ℓ = (p : ℝ) * (p : ℝ) ^ (ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1]
  rw [hℓ1]
  change (p : ℝ) * (((p : ℝ) ^ (n - ℓ) - 1) / ((p : ℝ) - 1)) * (qNum p ℓ : ℝ) =
    ((p : ℝ) * (p : ℝ) ^ (ℓ - 1) * ((p : ℝ) ^ (n - ℓ) - 1) /
      ((p : ℝ) ^ (ℓ - 1) * ((p : ℝ) - 1))) * (qNum p ℓ : ℝ)
  field_simp [hp1_ne, hpow_ne]


/-! ### Facts C.4, C.5, and C.6 -/

/-- **Fact C.6**: if `A ⊔ B = A' ⊔ B` and `(A ⊔ A') ⊓ B = ⊥` for subspaces over any division ring,
then `A = A'`. -/
theorem eq_of_sup_eq_of_disjoint {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {A A' B : Submodule F V} (hsup : A ⊔ B = A' ⊔ B) (hdisj : Disjoint (A ⊔ A') B) :
    A = A' := by
  have hle : ∀ {X Y : Submodule F V}, X ⊔ B = Y ⊔ B → Disjoint (X ⊔ Y) B → X ≤ Y := by
    intro X Y hs hd x hx
    have hx' : x ∈ Y ⊔ B := hs ▸ Submodule.mem_sup_left hx
    obtain ⟨y, hy, b, hb, rfl⟩ := Submodule.mem_sup.1 hx'
    have hbXY : b ∈ X ⊔ Y := by
      have : y + b - y ∈ X ⊔ Y :=
        Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
      simpa using this
    have hb0 : b = 0 := (Submodule.mem_bot F).1 (hd.le_bot ⟨hbXY, hb⟩)
    simpa [hb0] using hy
  exact le_antisymm (hle hsup hdisj) (hle hsup.symm (by rwa [sup_comm]))

/-- Auxiliary geometric sum bound: `∑_{i < ℓ} 2 ^ (r + i) ≤ 2 ^ (r + ℓ)`. -/
private theorem sum_two_pow_shift_le (r ℓ : ℕ) :
    ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ (r + i) ≤ (2 : ℝ) ^ (r + ℓ) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_succ, pow_succ]
    linarith

/-- **Fact C.5**: if `H ≤ 𝔽₂ⁿ` has dimension `r` and `x₁, ..., x_ℓ ∈ 𝔽₂ⁿ` are uniform and
independent, then `Pr[Span{x₁, ..., x_ℓ} ∩ H = {0}] ≥ 1 - 2 ^ (r + ℓ - n)`. -/
theorem prob_disjoint_span_ge {n r ℓ : ℕ} (H : Submodule (ZMod 2) (F2Vec n))
    (hr : Module.finrank (ZMod 2) H = r)
    [DecidablePred fun v : Fin ℓ → F2Vec n =>
      Disjoint (Submodule.span (ZMod 2) (Set.range v)) H] :
    1 - (2 : ℝ) ^ ((r + ℓ : ℤ) - (n : ℤ)) ≤
      ((Finset.univ.filter fun v : Fin ℓ → F2Vec n =>
          Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).card : ℝ) /
        ((2 : ℝ) ^ (n * ℓ)) := by
  classical
  have hcardV : Fintype.card (F2Vec n) = 2 ^ n := card_f2Vec n
  -- Count `v` whose span meets `H`: some `i` has `v i ∈ H ⊔ span{v 0, ..., v (i-1)}`.
  let bad (i : Fin ℓ) : Finset (Fin ℓ → F2Vec n) :=
    Finset.univ.filter fun v =>
      v i ∈ H ⊔ Submodule.span (ZMod 2) (v '' {j : Fin ℓ | j < i})
  have hcompl_sub :
      (Finset.univ.filter fun v : Fin ℓ → F2Vec n =>
        ¬Disjoint (Submodule.span (ZMod 2) (Set.range v)) H) ⊆
        Finset.univ.biUnion bad := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    -- Not disjoint ⇒ some `∑ c_j v_j ∈ H \ {0}`; take largest `i` with `c_i ≠ 0`.
    rw [Submodule.disjoint_def] at hv
    push Not at hv
    obtain ⟨w, hw_span, hwH, hw0⟩ := hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
    obtain ⟨c, rfl⟩ := hw_span
    let supp := Finset.univ.filter fun j : Fin ℓ => c j ≠ 0
    have hsupp : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw0
      refine Finset.sum_eq_zero fun j _ => ?_
      have : c j = 0 := by
        by_contra hne
        exact Finset.notMem_empty j (hempty ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
      simp [this]
    let i := supp.max' hsupp
    have hi_supp : i ∈ supp := Finset.max'_mem supp hsupp
    have hci : c i ≠ 0 := (Finset.mem_filter.1 hi_supp).2
    have hci1 : c i = 1 := by
      have : c i = 0 ∨ c i = 1 := by
        generalize c i = x; fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact this.resolve_left hci
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩⟩
    have hsum_eq : v i = (∑ j : Fin ℓ, c j • v j) -
        ∑ j ∈ Finset.univ.erase i, c j • v j := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i)
      rw [hci1, one_smul] at hadd
      exact eq_sub_of_add_eq hadd
    rw [hsum_eq]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left hwH) (Submodule.mem_sup_right ?_)
    refine Submodule.sum_mem _ fun j hj => ?_
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hj_supp : j ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩
      have hj_le : j ≤ i := Finset.le_max' supp j hj_supp
      have hj_lt : j < i := lt_of_le_of_ne hj_le (Finset.mem_erase.1 hj).1
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj_lt, rfl⟩)
  have hbad_card (i : Fin ℓ) :
      ((bad i).card : ℝ) ≤ (2 : ℝ) ^ (r + i.1) * (2 : ℝ) ^ (n * (ℓ - 1)) := by
    -- Split `v` into `(v_rest, v i)` where `v_rest` specifies all coordinates except `i`.
    let e : (Fin ℓ → F2Vec n) ≃ ({j : Fin ℓ // j ≠ i} → F2Vec n) × F2Vec n :=
      { toFun := fun v => (fun j => v j.1, v i)
        invFun := fun p j => if h : j = i then p.2 else p.1 ⟨j, h⟩
        left_inv := fun v => by funext j; by_cases h : j = i <;> simp [h]
        right_inv := fun ⟨u, w⟩ => by
          refine Prod.ext ?_ (by simp)
          funext ⟨j, hj⟩; simp [hj] }
    have hfiber : ∀ u : {j : Fin ℓ // j ≠ i} → F2Vec n,
        (Finset.univ.filter fun w : F2Vec n =>
          w ∈ H ⊔ Submodule.span (ZMod 2) (Set.range fun j : {j : Fin ℓ // j < i} =>
            u ⟨j.1, ne_of_lt j.2⟩)).card ≤ 2 ^ (r + i.1) := by
      intro u
      set W := H ⊔ Submodule.span (ZMod 2) (Set.range fun j : {j : Fin ℓ // j < i} =>
        u ⟨j.1, ne_of_lt j.2⟩)
      have hcardW : (Finset.univ.filter fun w : F2Vec n => w ∈ W).card =
          2 ^ Module.finrank (ZMod 2) W := by
        rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      rw [hcardW]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h1 : Module.finrank (ZMod 2) W ≤
          Module.finrank (ZMod 2) H + Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (Set.range fun j : {j : Fin ℓ // j < i} =>
              u ⟨j.1, ne_of_lt j.2⟩)) := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq H
          (Submodule.span (ZMod 2) (Set.range fun j : {j : Fin ℓ // j < i} =>
            u ⟨j.1, ne_of_lt j.2⟩))
        dsimp only [W]
        omega
      have h2 := finrank_span_le_card (R := ZMod 2)
        (s := Set.range fun j : {j : Fin ℓ // j < i} => u ⟨j.1, ne_of_lt j.2⟩)
      have h3 : (Set.range fun j : {j : Fin ℓ // j < i} => u ⟨j.1, ne_of_lt j.2⟩).toFinset.card ≤
          Fintype.card {j : Fin ℓ // j < i} := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
      have h4 : Fintype.card {j : Fin ℓ // j < i} = i.1 := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun j : Fin ℓ => j < i).card = i.1 := by
          refine Finset.card_bij (fun j _ => j.1)
            (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.1 hm) i.2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)
          |> fun h => h.trans (Finset.card_range i.1)
        exact this
      rw [hr] at h1
      have h5 : Fintype.card (Set.range fun j : {j : Fin ℓ // j < i} => u ⟨j.1, ne_of_lt j.2⟩) =
          (Set.range fun j : {j : Fin ℓ // j < i} => u ⟨j.1, ne_of_lt j.2⟩).toFinset.card :=
        (Set.toFinset_card _).symm
      omega
    have hcard_bad : (bad i).card ≤
        Fintype.card ({j : Fin ℓ // j ≠ i} → F2Vec n) * 2 ^ (r + i.1) := by
      rw [← Finset.card_map e.toEmbedding]
      have hsub : (bad i).map e.toEmbedding ⊆
          Finset.univ.biUnion fun u : {j : Fin ℓ // j ≠ i} → F2Vec n =>
            (Finset.univ.filter fun w : F2Vec n =>
              w ∈ H ⊔ Submodule.span (ZMod 2) (Set.range fun j : {j : Fin ℓ // j < i} =>
                u ⟨j.1, ne_of_lt j.2⟩)).map
              ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hp
        have hv' := (Finset.mem_filter.1 hv).2
        refine Finset.mem_biUnion.2 ⟨fun j => v j.1, Finset.mem_univ _, Finset.mem_map.2
          ⟨v i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
        have himg : (Set.range fun j : {j : Fin ℓ // j < i} => v j.1) =
            v '' {j : Fin ℓ | j < i} := by
          ext x; simp
        rwa [himg]
      calc ((bad i).map e.toEmbedding).card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ u : {j : Fin ℓ // j ≠ i} → F2Vec n,
              ((Finset.univ.filter fun w : F2Vec n =>
                w ∈ H ⊔ Submodule.span (ZMod 2) (Set.range fun j : {j : Fin ℓ // j < i} =>
                  u ⟨j.1, ne_of_lt j.2⟩)).map
                ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
        _ ≤ ∑ _u : {j : Fin ℓ // j ≠ i} → F2Vec n, 2 ^ (r + i.1) :=
              Finset.sum_le_sum fun u _ => by rw [Finset.card_map]; exact hfiber u
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hrest : Fintype.card ({j : Fin ℓ // j ≠ i} → F2Vec n) = 2 ^ (n * (ℓ - 1)) := by
      rw [Fintype.card_fun, hcardV, ← pow_mul]
      congr 1
      have hsub_card : Fintype.card {j : Fin ℓ // j ≠ i} = ℓ - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [hsub_card]
    rw [hrest] at hcard_bad
    have hcast : ((bad i).card : ℝ) ≤ (2 : ℝ) ^ (n * (ℓ - 1)) * (2 : ℝ) ^ (r + i.1) := by
      exact_mod_cast hcard_bad
    linarith
  -- Combine union bound
  have htot_card : Fintype.card (Fin ℓ → F2Vec n) = 2 ^ (n * ℓ) := by
    rw [Fintype.card_fun, hcardV, Fintype.card_fin, ← pow_mul]
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ℓ → F2Vec n)))
    (p := fun v => Disjoint (Submodule.span (ZMod 2) (Set.range v)) H)
  rw [Finset.card_univ, htot_card] at hcomp
  have hbad_tot :
      ((Finset.univ.filter fun v : Fin ℓ → F2Vec n =>
        ¬Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).card : ℝ) ≤
        (2 : ℝ) ^ ((r + ℓ : ℤ) - (n : ℤ)) * (2 : ℝ) ^ (n * ℓ) := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
    · have hempty :
          (Finset.univ.filter fun v : Fin 0 → F2Vec n =>
            ¬Disjoint (Submodule.span (ZMod 2) (Set.range v)) H) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _
        simp [Set.range_eq_empty]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · calc ((Finset.univ.filter fun v : Fin ℓ → F2Vec n =>
            ¬Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).card : ℝ)
          ≤ ((Finset.univ.biUnion bad).card : ℝ) := by exact_mod_cast Finset.card_le_card hcompl_sub
        _ ≤ ∑ i : Fin ℓ, ((bad i).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ i : Fin ℓ, (2 : ℝ) ^ (r + i.1) * (2 : ℝ) ^ (n * (ℓ - 1)) :=
              Finset.sum_le_sum fun i _ => hbad_card i
        _ = (∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ (r + i)) * (2 : ℝ) ^ (n * (ℓ - 1)) := by
              rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ (r + i))]
        _ ≤ (2 : ℝ) ^ (r + ℓ) * (2 : ℝ) ^ (n * (ℓ - 1)) :=
              mul_le_mul_of_nonneg_right (sum_two_pow_shift_le r ℓ) (by positivity)
        _ = (2 : ℝ) ^ ((r + ℓ : ℤ) - (n : ℤ)) * (2 : ℝ) ^ (n * ℓ) := by
              rw [← zpow_natCast (2 : ℝ) (r + ℓ), ← zpow_natCast (2 : ℝ) (n * (ℓ - 1)),
                ← zpow_natCast (2 : ℝ) (n * ℓ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1
              have hmul : n * (ℓ - 1) + n = n * ℓ := by
                have := Nat.sub_add_cancel hℓpos
                calc n * (ℓ - 1) + n = n * ((ℓ - 1) + 1) := by ring
                  _ = n * ℓ := by rw [this]
              omega
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n * ℓ) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcomp_real :
      ((Finset.univ.filter fun v : Fin ℓ → F2Vec n =>
          Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).card : ℝ) +
      ((Finset.univ.filter fun v : Fin ℓ → F2Vec n =>
          ¬Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).card : ℝ) =
        (2 : ℝ) ^ (n * ℓ) := by exact_mod_cast hcomp
  linarith

/-- **Fact C.4**: for `x₁, ..., x_ℓ ∈ 𝔽₂ⁿ` chosen uniformly and independently,
`Pr[LinearIndependent (x₁, ..., x_ℓ)] ≥ 1 - 2 ^ (ℓ - n)`. -/
theorem prob_linearIndependent_ge (n ℓ : ℕ)
    [DecidablePred fun v : Fin ℓ → F2Vec n => LinearIndependent (ZMod 2) v] :
    1 - (2 : ℝ) ^ ((ℓ : ℤ) - (n : ℤ)) ≤
      ((Finset.univ.filter fun v : Fin ℓ → F2Vec n => LinearIndependent (ZMod 2) v).card : ℝ) /
        ((2 : ℝ) ^ (n * ℓ)) := by
  classical
  have hcard := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec n) ℓ
  rw [ZMod.card, Module.finrank_fin_fun] at hcard
  rw [hcard]
  rcases le_or_gt ℓ n with hℓn | hnℓ
  · have hprod_real :
        (((∏ i ∈ Finset.range ℓ, (2 ^ n - 2 ^ i)) : ℕ) : ℝ) / (2 : ℝ) ^ (n * ℓ) =
          ∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
      rw [Nat.cast_prod]
      have hden : (2 : ℝ) ^ (n * ℓ) = ∏ _i ∈ Finset.range ℓ, (2 : ℝ) ^ n := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hden, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≤ n := le_trans (le_of_lt (Finset.mem_range.1 hi)) hℓn
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hi'), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, sub_div, div_self (by positivity),
        ← zpow_natCast (2 : ℝ) i, ← zpow_natCast (2 : ℝ) n, ← zpow_sub₀ (by norm_num)]
    rw [hprod_real]
    have hprod_ge : ∀ m : ℕ, m ≤ n →
        1 - ∑ i ∈ Finset.range m, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) ≤
          ∏ i ∈ Finset.range m, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hk0 : 0 ≤ (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by positivity
        have hk1 : (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) ≤ 1 := by
          have : (k : ℤ) - (n : ℤ) ≤ 0 := by omega
          exact zpow_le_one_of_nonpos₀ (by norm_num) this
        have hs : 0 ≤ ∑ i ∈ Finset.range k, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [ih (by omega)]
    have hsum_le :
        ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (n : ℤ)) := by
      have h1 := sum_two_pow_shift_le 0 ℓ
      simp only [Nat.zero_add] at h1
      have hdiv :
          ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) =
            (∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ i) / (2 : ℝ) ^ n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      rw [hdiv, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    linarith [hprod_ge ℓ hℓn]
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℤ) - (n : ℤ)) :=
      one_le_zpow₀ (by norm_num) (by omega)
    have hnn : (0 : ℝ) ≤ ((∏ i ∈ Finset.range ℓ, (2 ^ n - 2 ^ i) : ℕ) : ℝ) / (2 : ℝ) ^ (n * ℓ) :=
      by positivity
    linarith

/-- Grassmann-vertex form of Fact C.5: for a subspace `H ≤ 𝔽₂ⁿ` of dimension `r` and `q ≤ n`, the
fraction of `q`-subspaces `Q ≤ 𝔽₂ⁿ` with `Q ∩ H = {0}` is at least `1 - 2 ^ (r + q - n)`. -/
theorem density_disjoint_grassmann_ge {n r q : ℕ} (H : Submodule (ZMod 2) (F2Vec n))
    (hr : Module.finrank (ZMod 2) H = r) (hqn : q ≤ n)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) q)]
    [DecidablePred fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q => Disjoint Q.1 H] :
    1 - (2 : ℝ) ^ ((r + q : ℤ) - (n : ℤ)) ≤
      density (Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
        Disjoint Q.1 H) := by
  classical
  rcases le_or_gt (r + q) n with hrqn | hrqn
  · -- Compare ordered `q`-tuples disjoint from `H` to all linearly independent `q`-tuples:
    -- every `Q` with `Disjoint Q H` has the same number `∏_{i<q} (2^q - 2^i)` of ordered bases,
    -- and a `q`-tuple satisfies both conditions iff each `v_i ∉ H ⊔ span_{<i}`.
    let A := Finset.univ.filter fun v : Fin q → F2Vec n =>
      LinearIndependent (ZMod 2) v ∧ Disjoint (Submodule.span (ZMod 2) (Set.range v)) H
    -- Fiber count: `|A| = |{Q | Disjoint Q H}| * ∏_{i < q} (2^q - 2^i)`.
    -- And directly, `|A| ≥ ∏_{i < q} (2^n - 2^(r + i))` while `|LI| = ∏_{i < q} (2^n - 2^i)`.
    -- Actually `|A| = ∏_{i < q} (2^n - 2^(r + i))` by exact induction on `q`!
    have hcardA : ∀ m : ℕ,
        (Finset.univ.filter fun v : Fin m → F2Vec n =>
          LinearIndependent (ZMod 2) v ∧ Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).card =
        ∏ i ∈ Finset.range m, (2 ^ n - 2 ^ (r + i)) := by
      intro m
      induction m with
      | zero =>
        rw [Finset.prod_range_zero]
        have huniv :
            (Finset.univ.filter fun v : Fin 0 → F2Vec n =>
              LinearIndependent (ZMod 2) v ∧ Disjoint (Submodule.span (ZMod 2) (Set.range v)) H) =
            Finset.univ := by
          ext v; simp [Set.range_eq_empty]
        rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have hiff (v : Fin (k + 1) → F2Vec n) :
            (LinearIndependent (ZMod 2) v ∧ Disjoint (Submodule.span (ZMod 2) (Set.range v)) H) ↔
              (LinearIndependent (ZMod 2) (v ∘ Fin.castSucc) ∧
                Disjoint (Submodule.span (ZMod 2) (Set.range (v ∘ Fin.castSucc))) H) ∧
              v (Fin.last k) ∉ H ⊔ Submodule.span (ZMod 2) (Set.range (v ∘ Fin.castSucc)) := by
          constructor
          · rintro ⟨hli, hdisj⟩
            refine ⟨⟨hli.comp Fin.castSucc (Fin.castSucc_injective k),
              hdisj.mono_left (Submodule.span_mono (Set.range_comp_subset_range _ _))⟩, ?_⟩
            intro hmem
            obtain ⟨h, hh, s, hs, hsum⟩ := Submodule.mem_sup.1 hmem
            have hdiff : v (Fin.last k) - s ∈ Submodule.span (ZMod 2) (Set.range v) :=
              Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
                (Submodule.span_mono (Set.range_comp_subset_range _ _) hs)
            have hh_eq : h = v (Fin.last k) - s := by
              have := eq_sub_of_add_eq hsum; exact this
            have hh0 : h = 0 := (Submodule.mem_bot (ZMod 2)).1 (hdisj.le_bot ⟨hh_eq ▸ hdiff, hh⟩)
            rw [hh0, zero_add] at hsum
            rw [Submodule.mem_span_range_iff_exists_fun] at hs
            obtain ⟨c, hc⟩ := hs
            let coeff : Fin (k + 1) → ZMod 2 := Fin.snoc c (1 : ZMod 2)
            have h0 : ∑ i : Fin (k + 1), coeff i • v i = 0 := by
              rw [Fin.sum_univ_castSucc]
              simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, one_smul]
              have hcs : ∑ i : Fin k, c i • v i.castSucc = s := hc
              rw [hcs, hsum]
              funext idx; exact CharTwo.add_self_eq_zero _
            have hlast0 := Fintype.linearIndependent_iff.1 hli coeff h0 (Fin.last k)
            simp [coeff, Fin.snoc_last] at hlast0
          · rintro ⟨⟨hli_u, hdisj_u⟩, hlast⟩
            have hli : LinearIndependent (ZMod 2) v := by
              -- `v (Fin.last k) ∉ span (v ∘ castSucc)` since `span ≤ H ⊔ span`
              have hlast' :
                  v (Fin.last k) ∉ Submodule.span (ZMod 2) (Set.range (v ∘ Fin.castSucc)) :=
                fun h => hlast (Submodule.mem_sup_right h)
              rw [linearIndependent_iff']
              intro s g hg i hi
              have hglast : ∀ hmem : Fin.last k ∈ s, g (Fin.last k) = 0 := by
                intro hmem
                by_contra hne
                have h1 : g (Fin.last k) = 1 := by
                  have : g (Fin.last k) = 0 ∨ g (Fin.last k) = 1 := by
                    generalize g (Fin.last k) = x; fin_cases x
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  exact this.resolve_left hne
                have hsum := Finset.add_sum_erase s (fun j => g j • v j) hmem
                rw [hg, h1, one_smul] at hsum
                have hv_eq : v (Fin.last k) = -(∑ j ∈ s.erase (Fin.last k), g j • v j) :=
                  eq_neg_of_add_eq_zero_left hsum
                apply hlast'
                rw [hv_eq]
                refine Submodule.neg_mem _
                  (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
                obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_erase.1 hj).1
                exact Submodule.subset_span ⟨j', rfl⟩
              by_cases hil : i = Fin.last k
              · subst hil; exact hglast hi
              · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hil
                let t := s.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective k h)
                have hsum_t : ∑ j ∈ t, g (Fin.castSucc j) • (v ∘ Fin.castSucc) j = 0 := by
                  have hmap : t.image Fin.castSucc = s.erase (Fin.last k) := by
                    ext x; simp only [Finset.mem_image, Finset.mem_erase]
                    exact ⟨fun ⟨j, hj, hx⟩ =>
                        ⟨hx ▸ Fin.castSucc_ne_last j, hx ▸ Finset.mem_preimage.1 hj⟩,
                      fun ⟨hne, hxs⟩ =>
                        let ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hne
                        ⟨j, Finset.mem_preimage.2 (hj.symm ▸ hxs), hj⟩⟩
                  have h1 : ∑ j ∈ t, g (Fin.castSucc j) • v (Fin.castSucc j) =
                      ∑ x ∈ s.erase (Fin.last k), g x • v x := by
                    rw [← hmap, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective k h)]
                  rw [Function.comp_def, h1]
                  by_cases hmem : Fin.last k ∈ s
                  · have hsum := Finset.add_sum_erase s (fun j => g j • v j) hmem
                    rw [hglast hmem, zero_smul, zero_add] at hsum; exact hsum.trans hg
                  · rw [Finset.erase_eq_of_notMem hmem]; exact hg
                exact (linearIndependent_iff'.1 hli_u) t (fun j => g (Fin.castSucc j)) hsum_t i'
                  (Finset.mem_preimage.2 hi)
            refine ⟨hli, Submodule.disjoint_def.2 fun w hw_span hwH => ?_⟩
            rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
            obtain ⟨c, rfl⟩ := hw_span
            rw [Fin.sum_univ_castSucc] at hwH ⊢
            by_cases hcl : c (Fin.last k) = 0
            · rw [hcl, zero_smul, add_zero] at hwH ⊢
              exact hdisj_u.le_bot
                ⟨Submodule.sum_mem _ fun j _ =>
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), hwH⟩
            · have hc1 : c (Fin.last k) = 1 := by
                have : c (Fin.last k) = 0 ∨ c (Fin.last k) = 1 := by
                  generalize c (Fin.last k) = x; fin_cases x
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                exact this.resolve_left hcl
              rw [hc1, one_smul] at hwH
              exfalso
              apply hlast
              have hv_eq : v (Fin.last k) =
                  (∑ j : Fin k, c j.castSucc • v j.castSucc + v (Fin.last k)) -
                  ∑ j : Fin k, c j.castSucc • v j.castSucc := by abel
              rw [hv_eq]
              exact Submodule.sub_mem _ (Submodule.mem_sup_left hwH)
                (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ =>
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
        -- Fiberwise count over `u = v ∘ castSucc`
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun v : Fin (k + 1) → F2Vec n => v ∘ Fin.castSucc)
          (t := Finset.univ.filter fun u : Fin k → F2Vec n =>
            LinearIndependent (ZMod 2) u ∧
              Disjoint (Submodule.span (ZMod 2) (Set.range u)) H)
          (fun v hv => Finset.mem_filter.2
            ⟨Finset.mem_univ _, ((hiff v).1 (Finset.mem_filter.1 hv).2).1⟩)]
        have hfib : ∀ u ∈ Finset.univ.filter (fun u : Fin k → F2Vec n =>
            LinearIndependent (ZMod 2) u ∧
              Disjoint (Submodule.span (ZMod 2) (Set.range u)) H),
            ((Finset.univ.filter fun v : Fin (k + 1) → F2Vec n =>
                LinearIndependent (ZMod 2) v ∧
                  Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).filter
                fun v => v ∘ Fin.castSucc = u).card = 2 ^ n - 2 ^ (r + k) := by
          intro u hu
          obtain ⟨hli_u, hdisj_u⟩ := (Finset.mem_filter.1 hu).2
          have hbij : ((Finset.univ.filter fun v : Fin (k + 1) → F2Vec n =>
                LinearIndependent (ZMod 2) v ∧
                  Disjoint (Submodule.span (ZMod 2) (Set.range v)) H).filter
                fun v => v ∘ Fin.castSucc = u).card =
              (Finset.univ.filter fun w : F2Vec n =>
                w ∉ H ⊔ Submodule.span (ZMod 2) (Set.range u)).card := by
            refine Finset.card_bij (fun v _ => v (Fin.last k))
              (fun v hv => by
                obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
                have h1 := ((hiff v).1 (Finset.mem_filter.1 hv1).2).2
                rw [hv2] at h1
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
              (fun v₁ hv₁ v₂ hv₂ hlast_eq => by
                have hcs : v₁ ∘ Fin.castSucc = v₂ ∘ Fin.castSucc :=
                  (Finset.mem_filter.1 hv₁).2.trans (Finset.mem_filter.1 hv₂).2.symm
                funext i
                refine Fin.lastCases hlast_eq (fun j => congrFun hcs j) i)
              (fun w hw => by
                have hw' : w ∉ H ⊔ Submodule.span (ZMod 2) (Set.range u) :=
                  (Finset.mem_filter.1 hw).2
                let v : Fin (k + 1) → F2Vec n := Fin.snoc u w
                have hv_cs : v ∘ Fin.castSucc = u := funext fun j => by simp [v, Fin.snoc_castSucc]
                have hv_last : v (Fin.last k) = w := by simp [v, Fin.snoc_last]
                refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hv_cs⟩,
                  hv_last⟩
                rw [hiff, hv_cs, hv_last]
                exact ⟨⟨hli_u, hdisj_u⟩, hw'⟩)
          rw [hbij]
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq H
            (Submodule.span (ZMod 2) (Set.range u))
          rw [hdisj_u.symm.eq_bot, finrank_bot, add_zero, hr, finrank_span_eq_card hli_u,
            Fintype.card_fin] at hmod
          have hWcard :
              (Finset.univ.filter fun w : F2Vec n =>
                w ∈ H ⊔ Submodule.span (ZMod 2) (Set.range u)).card = 2 ^ (r + k) := by
            rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hmod]
          have hcomp := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (F2Vec n)))
            (p := fun w => w ∈ H ⊔ Submodule.span (ZMod 2) (Set.range u))
          have hVcard : Fintype.card (F2Vec n) = 2 ^ n := card_f2Vec n
          rw [Finset.card_univ, hVcard, hWcard] at hcomp
          omega
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih]
    -- Now relate `density` to `|A| / |LI|` via exact fiber size `∏_{i < q} (2^q - 2^i)`.
    have hfiber_A :
        A.card = (Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
          Disjoint Q.1 H).card * ∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) := by
      let spanMap : {v : Fin q → F2Vec n // v ∈ A} →
          {Q : GrassmannVertex (ZMod 2) (F2Vec n) q // Disjoint Q.1 H} :=
        fun v => ⟨⟨Submodule.span (ZMod 2) (Set.range v.1),
          by rw [finrank_span_eq_card (Finset.mem_filter.1 v.2).2.1, Fintype.card_fin]⟩,
          (Finset.mem_filter.1 v.2).2.2⟩
      have hfib (Q : {Q : GrassmannVertex (ZMod 2) (F2Vec n) q // Disjoint Q.1 H}) :
          (Finset.univ.filter fun v : {v : Fin q → F2Vec n // v ∈ A} => spanMap v = Q).card =
            ∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) := by
        let e : {u : Fin q → Q.1.1 // LinearIndependent (ZMod 2) u} ≃
            {v : {v : Fin q → F2Vec n // v ∈ A} // spanMap v = Q} :=
          { toFun := fun u =>
              have hli : LinearIndependent (ZMod 2) (fun i => (u.1 i).1) :=
                u.2.map' Q.1.1.subtype (Submodule.ker_subtype Q.1.1)
              have hspan : Submodule.span (ZMod 2) (Set.range fun i => (u.1 i).1) = Q.1.1 :=
                Submodule.eq_of_le_of_finrank_eq
                  (Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ (u.1 i).2)
                  (by rw [finrank_span_eq_card hli, Fintype.card_fin, Q.1.2])
              ⟨⟨fun i => (u.1 i).1,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, by rw [hspan]; exact Q.2⟩⟩,
                Subtype.ext (Subtype.ext hspan)⟩
            invFun := fun v =>
              ⟨fun i => ⟨v.1.1 i, by
                have hsp : Submodule.span (ZMod 2) (Set.range v.1.1) = Q.1.1 :=
                  congrArg (fun x => x.1.1) v.2
                rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩⟩,
               LinearIndependent.of_comp Q.1.1.subtype (Finset.mem_filter.1 v.1.2).2.1⟩
            left_inv := fun _ => by ext i; rfl
            right_inv := fun _ => by ext i; rfl }
        rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_subtype]
        have hc := card_linearIndependent_tuple (F := ZMod 2) (V := Q.1.1) q
        rw [ZMod.card, Q.1.2] at hc
        exact hc
      rw [← Fintype.card_coe, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := spanMap) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype]
    have hLI_tot :
        (Finset.univ.filter fun v : Fin q → F2Vec n => LinearIndependent (ZMod 2) v).card =
          Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) q) *
            ∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) := by
      have h1 := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec n) q
      rw [ZMod.card, Module.finrank_fin_fun] at h1
      have h2 := card_grassmannVertex (F := ZMod 2) (V := F2Vec n) (ℓ := q)
        (by rw [Module.finrank_fin_fun]; exact hqn)
      rw [ZMod.card, Module.finrank_fin_fun, qBinom,
        Finset.prod_div_distrib] at h2
      have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range q, ((2 : ℝ) ^ q - (2 : ℝ) ^ i) := by
        refine Finset.prod_pos fun i hi => ?_
        have : (2 : ℝ) ^ i < (2 : ℝ) ^ q := pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.1 hi)
        linarith
      have hcast_num : ((∏ i ∈ Finset.range q, (2 ^ n - 2 ^ i) : ℕ) : ℝ) =
          ∏ i ∈ Finset.range q, ((2 : ℝ) ^ n - (2 : ℝ) ^ i) := by
        rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi => ?_
        have hi_le : i ≤ n := le_trans (le_of_lt (Finset.mem_range.1 hi)) hqn
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hi_le),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hcast_den : ((∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) : ℕ) : ℝ) =
          ∏ i ∈ Finset.range q, ((2 : ℝ) ^ q - (2 : ℝ) ^ i) := by
        rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (le_of_lt (Finset.mem_range.1 hi))),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      push_cast at h2
      rw [eq_div_iff hden_pos.ne', ← hcast_num, ← hcast_den, ← Nat.cast_mul] at h2
      rw [h1]; exact_mod_cast h2.symm
    have hden_pos : (0 : ℝ) < ((∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i hi =>
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hi))
    have hdens :
        density (Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
          Disjoint Q.1 H) =
          ∏ i ∈ Finset.range q,
            (((2 : ℝ) ^ n - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ n - (2 : ℝ) ^ i)) := by
      rw [density_eq_card_div]
      have hA_real : (A.card : ℝ) =
          ((Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
              Disjoint Q.1 H).card : ℝ) *
            ((∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) : ℕ) : ℝ) := by exact_mod_cast hfiber_A
      have hLI_real :
          ((Finset.univ.filter fun v : Fin q → F2Vec n => LinearIndependent (ZMod 2) v).card : ℝ) =
          (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) q) : ℝ) *
            ((∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) : ℕ) : ℝ) := by exact_mod_cast hLI_tot
      rw [← mul_div_mul_right _ _ hden_pos.ne', ← hA_real, ← hLI_real, hcardA q]
      have hLI := card_linearIndependent_tuple (F := ZMod 2) (V := F2Vec n) q
      rw [ZMod.card, Module.finrank_fin_fun] at hLI
      rw [hLI, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : r + i ≤ n := by have := Finset.mem_range.1 hi; omega
      have hi2 : i ≤ n := by omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hi1),
        Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hi2)]
      simp
    rw [hdens]
    -- Each factor `(2^n - 2^(r+i)) / (2^n - 2^i) ≥ (2^n - 2^(r+i)) / 2^n = 1 - 2^(r + i - n)`.
    have hfac : ∀ i ∈ Finset.range q,
        1 - (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) ≤
          ((2 : ℝ) ^ n - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ n - (2 : ℝ) ^ i) := by
      intro i hi
      have hi' : i < q := Finset.mem_range.1 hi
      have hden_p : (0 : ℝ) < (2 : ℝ) ^ n - (2 : ℝ) ^ i := by
        have : (2 : ℝ) ^ i < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      have hnum_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ (r + i) := by
        have : (2 : ℝ) ^ (r + i) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      calc 1 - (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ))
          = ((2 : ℝ) ^ n - (2 : ℝ) ^ (r + i)) / (2 : ℝ) ^ n := by
              rw [sub_div, div_self (by positivity), zpow_sub₀ (by norm_num), ← Nat.cast_add,
                zpow_natCast, zpow_natCast]
        _ ≤ ((2 : ℝ) ^ n - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ n - (2 : ℝ) ^ i) :=
              div_le_div_of_nonneg_left hnum_nn hden_p
                (by linarith [show (0 : ℝ) < (2 : ℝ) ^ i by positivity])
    have hprod_ge :
        1 - ∑ i ∈ Finset.range q, (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) ≤
          ∏ i ∈ Finset.range q, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ))) := by
      have haux : ∀ m ≤ q,
          1 - ∑ i ∈ Finset.range m, (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) ≤
            ∏ i ∈ Finset.range m, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ))) := by
        intro m hm
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ]
          have hk0 : 0 ≤ (2 : ℝ) ^ ((r + k : ℤ) - (n : ℤ)) := by positivity
          have hk1 : (2 : ℝ) ^ ((r + k : ℤ) - (n : ℤ)) ≤ 1 :=
            zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          have hs : 0 ≤ ∑ i ∈ Finset.range k, (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          nlinarith [ih (by omega)]
      exact haux q le_rfl
    have hprod_mono :
        ∏ i ∈ Finset.range q, (1 - (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ))) ≤
          ∏ i ∈ Finset.range q,
            (((2 : ℝ) ^ n - (2 : ℝ) ^ (r + i)) / ((2 : ℝ) ^ n - (2 : ℝ) ^ i)) := by
      refine Finset.prod_le_prod₀ (fun i hi => ?_) hfac
      have hi' : i < q := Finset.mem_range.1 hi
      have : (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have hsum_le :
        ∑ i ∈ Finset.range q, (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) ≤
          (2 : ℝ) ^ ((r + q : ℤ) - (n : ℤ)) := by
      have h1 := sum_two_pow_shift_le r q
      have hdiv :
          ∑ i ∈ Finset.range q, (2 : ℝ) ^ ((r + i : ℤ) - (n : ℤ)) =
            (∑ i ∈ Finset.range q, (2 : ℝ) ^ (r + i)) / (2 : ℝ) ^ n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_sub₀ (by norm_num), ← Nat.cast_add, zpow_natCast, zpow_natCast]
      rw [hdiv, zpow_sub₀ (by norm_num), ← Nat.cast_add, zpow_natCast, zpow_natCast]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((r + q : ℤ) - (n : ℤ)) :=
      one_le_zpow₀ (by norm_num) (by omega)
    linarith [density_nonneg (Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
      Disjoint Q.1 H)]


end Papers.toc_v021a010
