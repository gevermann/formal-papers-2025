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

public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Papers.arxiv_2502_07320.Defs
public import Papers.arxiv_2502_07320.Froberg
public import Papers.arxiv_2502_07320.TeraiHibi

import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.RegularLocalRing.SingularLocus
import PaperLib.RingTheory.StanleyReisner.Defs
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Linear Resolutions, Projective Dimension, and Minimal Vertex Covers

This module links graded syzygy invariants of edge ideals to vertex connectivity and minimal vertex
covers, proving the commutative-algebra core of Hà–Hibi, "Vertex connectivity of chordal graphs"
(`arXiv:2502.07320`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Clique-complex Stanley–Reisner identification**:
   `cliqueComplexStanleyReisnerRingEquivEdgeRingCompl`, identifying the Stanley–Reisner face ring
   `S / I_{Δ(G)}` of the clique complex with `S / I(Gᶜ)`.
2. **Off-linear Betti vanishing and projective dimension (`\ref{proj}`)**:
   `polyBetti_eq_zero_of_isChordal`, `polyPd_edgeRingCompl_eq_of_isChordal`, and
   `card_sub_vertexConnectivity_eq_polyPd_add_one`, establishing
   `|V| - κ(G) = projdim(S / I(Gᶜ)) + 1` for every non-complete finite chordal graph `G`.
3. **Minimal vertex cover projective-dimension lower bound (`[MAXMIN, Cor 4.2]`)**:
   `tauMax_le_polyPd`, proving `τ_max(H) ≤ projdim(S / I(H))` for every finite graph `H` via
   localization at a minimal prime dual to a largest minimal vertex cover and Auslander–Buchsbaum.

## Main declarations

* `Papers.arxiv_2502_07320.cliqueComplexStanleyReisnerRingEquivEdgeRingCompl`
* `Papers.arxiv_2502_07320.polyBetti_eq_zero_of_isChordal`
* `Papers.arxiv_2502_07320.polyPd_edgeRingCompl_eq_of_isChordal`
* `Papers.arxiv_2502_07320.card_sub_vertexConnectivity_eq_polyPd_add_one`
* `Papers.arxiv_2502_07320.tauMax_le_polyPd`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`), Section 1
(`main.tex:294-298`), establishing equation `(\ref{proj})` and the projective-dimension inequality
`τ_max(H) ≤ projdim(S / I(H))`.
-/

public section

namespace Papers.arxiv_2502_07320

open CategoryTheory

universe u

section SyzygyInvariants

/-- For any simple graph `G` and commutative ring `R`, the Stanley–Reisner ring of the clique
complex `G.cliqueComplex` is canonically `R`-algebra isomorphic to the edge ring of `Gᶜ`. -/
noncomputable def cliqueComplexStanleyReisnerRingEquivEdgeRingCompl {V : Type*} (R : Type*)
    [CommRing R] (G : SimpleGraph V) :
    G.cliqueComplex.StanleyReisnerRing R ≃ₐ[R] Gᶜ.EdgeRing R :=
  Ideal.quotientEquivAlgOfEq R
    ((G.cliqueComplex.stanleyReisnerIdeal_def R).symm.trans
      (SimpleGraph.stanleyReisnerIdeal_cliqueComplex R G))

/-- For any finite chordal graph `G`, field `k`, and `i ≥ 1`, all off-linear graded Betti numbers
`β_{i, j}(S / I(Gᶜ))` with `j ≠ i + 1` vanish (`2`-linear minimal graded resolution). -/
theorem polyBetti_eq_zero_of_isChordal {V : Type u} [Finite V] (k : Type u) [Field k]
    {G : SimpleGraph V} (hch : G.IsChordal) {i : ℕ} (hi : 1 ≤ i) {j : ℤ}
    (hj : j ≠ (i : ℤ) + 1) :
    TauCeti.polyBetti (edgeRingQuotientObj k Gᶜ) i j = 0 := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact polyBetti_edgeRingQuotientObj_eq_zero_of_le k Gᶜ hi (by omega)
  · have hreg := (TauCeti.polyReg_le_iff (edgeRingQuotientObj k Gᶜ) 1).mp
      (froberg_polyReg_le_one k hch)
    exact hreg i j (by omega)

/-- For any non-complete finite chordal graph `G` and field `k`, the graded projective dimension
of `k[V] / I(Gᶜ)` equals `|V| - κ(G) - 1`. -/
theorem polyPd_edgeRingCompl_eq_of_isChordal {V : Type u} [Fintype V] (k : Type u) [Field k]
    {G : SimpleGraph V} (hch : G.IsChordal) (hne : G ≠ ⊤) :
    TauCeti.polyPd (edgeRingQuotientObj k Gᶜ) =
      ((Fintype.card V - G.vertexConnectivity.toNat - 1 : ℕ) : WithBot ℕ) := by
  have hne_pair : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact hne (by ext a b; exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩)
  obtain ⟨u, v, huv, _⟩ := hne_pair
  have : Nonempty V := ⟨u⟩
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have hn1 : 1 ≤ Fintype.card V := by omega
  obtain ⟨hκ, hκ_le, _, hnezero⟩ := polyBetti_linearStrand_at_vertexConnectivity k hne
  set n := Fintype.card V
  set κ := G.vertexConnectivity.toNat
  refine le_antisymm ?_ (TauCeti.le_polyPd_of_polyBetti_ne_zero hnezero)
  refine (TauCeti.polyPd_le_iff (edgeRingQuotientObj k Gᶜ) (n - κ - 1)).mpr fun i hi j ↦ ?_
  by_cases hin : n < i
  · exact TauCeti.polyBetti_eq_zero_of_gt_card (edgeRingQuotientObj k Gᶜ) hin j
  · have hi_le : i ≤ n := Nat.le_of_not_lt hin
    have hi_ge : n - κ ≤ i := by omega
    have hi1 : 1 ≤ i := by omega
    by_cases hj : j = (i : ℤ) + 1
    · subst hj
      let r : ℕ := n - i
      have hrκ : r ≤ κ := by omega
      have hr_le_pred : r ≤ n - 1 := by omega
      have hconn : G.IsVertexConnected r :=
        (G.isVertexConnected_iff_le_vertexConnectivity r).mpr
          ((ENat.natCast_le_natCast.mpr hrκ).trans hκ.symm.le)
      have hbetti := (isVertexConnected_iff_polyBetti_linearStrand_eq_zero k G hn1
        hr_le_pred).mp hconn
      rwa [show n - r = i by omega] at hbetti
    · exact polyBetti_eq_zero_of_isChordal k hch hi1 hj

/-- **Main syzygy–connectivity identity (`\ref{proj}`)**: for any non-complete finite chordal graph
`G` and field `k`, `|V| - κ(G) = projdim(S / I(Gᶜ)) + 1`. -/
theorem card_sub_vertexConnectivity_eq_polyPd_add_one {V : Type u} [Fintype V] (k : Type u)
    [Field k] {G : SimpleGraph V} (hch : G.IsChordal) (hne : G ≠ ⊤) :
    ((Fintype.card V - G.vertexConnectivity.toNat : ℕ) : WithBot ℕ) =
      TauCeti.polyPd (edgeRingQuotientObj k Gᶜ) + 1 := by
  have hne_pair : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact hne (by ext a b; exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩)
  obtain ⟨u, v, huv, _⟩ := hne_pair
  have : Nonempty V := ⟨u⟩
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  obtain ⟨_, hκ_le, _, _⟩ := polyBetti_linearStrand_at_vertexConnectivity k hne
  have hnat : Fintype.card V - G.vertexConnectivity.toNat =
      Fintype.card V - G.vertexConnectivity.toNat - 1 + 1 := by omega
  conv_lhs => rw [hnat]
  rw [polyPd_edgeRingCompl_eq_of_isChordal k hch hne]
  rfl

/-- **`[MAXMIN, Cor 4.2]`**: for any finite graph `H` and field `k`, `τ_max(H) ≤ projdim(S / I(H))`.
-/
theorem tauMax_le_polyPd {V : Type u} [Finite V] (k : Type u) [Field k] (H : SimpleGraph V) :
    (tauMax H : WithBot ℕ) ≤ TauCeti.polyPd (edgeRingQuotientObj k H) := by
  classical
  have := Fintype.ofFinite V
  let R := MvPolynomial V k
  let I : Ideal R := H.edgeIdeal k
  let m : Ideal R := TauCeti.idealOfVars V k
  let Q : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
    TauCeti.quotientIdealObj V k I (isHomogeneous_edgeIdeal k H)
  have : Module.Finite R Q := inferInstanceAs (Module.Finite R (R ⧸ I))
  have : Module.Finite R (TauCeti.GradedModuleCat.toModuleCat.obj Q) :=
    inferInstanceAs (Module.Finite R Q)
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (H.edgeIdeal_ne_top k)
  rw [TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (edgeRingQuotientObj_def k H))]
  obtain ⟨C, hCmin, hCcard⟩ := exists_isMinimalVertexCover_card_eq_tauMax H
  have hfacet : H.indepLowerSet.IsFacet (C : Set V)ᶜ :=
    LowerSet.isFacet_compl_iff_isMinimalNonFace_alexanderDual.mpr
      (SimpleGraph.isMinimalNonFace_alexanderDual_indepLowerSet_iff.mpr hCmin)
  let P : Ideal R := MvPolynomial.coordVarIdeal k (C : Set V)
  have hPmem : P ∈ I.minimalPrimes := by
    have h1 : MvPolynomial.coordVarIdeal k ((C : Set V)ᶜ)ᶜ ∈
        (MvPolynomial.stanleyReisnerIdeal k H.indepLowerSet).minimalPrimes := by
      rw [PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal]
      exact ⟨(C : Set V)ᶜ, LowerSet.mem_facets_iff.mpr hfacet, rfl⟩
    rwa [_root_.compl_compl, ← H.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k] at h1
  have hPprime : P.IsPrime := MvPolynomial.isPrime_coordVarIdeal k (C : Set V)
  have hPm : P ≤ m := by
    change MvPolynomial.coordVarIdeal k (C : Set V) ≤ TauCeti.idealOfVars V k
    rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, _, rfl⟩
    exact Ideal.subset_span ⟨v, rfl⟩
  have hm_max : m.IsMaximal := TauCeti.idealOfVars_isMaximal V k
  have hm_prime : m.IsPrime := hm_max.isPrime
  have hdisj : Disjoint (m.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun _ hxm hxP ↦ hxm (hPm hxP)
  have hnoethR : IsNoetherianRing R :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  let Rm := Localization.AtPrime m
  have : IsNoetherianRing Rm := IsLocalization.isNoetherianRing m.primeCompl Rm hnoethR
  let Im : Ideal Rm := I.map (algebraMap R Rm)
  let Pm : Ideal Rm := P.map (algebraMap R Rm)
  have hPm_prime : Pm.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rm P
    hPprime hdisj
  have hPm_min : Pm ∈ Im.minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map m.primeCompl Rm I, Set.mem_preimage,
      IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rm hPprime hdisj]
    exact hPmem
  have hPm_ass : IsAssociatedPrime Pm (Rm ⧸ Im) := by
    refine Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes Rm (Rm ⧸ Im) ?_
    rwa [Ideal.annihilator_quotient]
  have hdepth_loc_le :
      (IsLocalRing.depth (ModuleCat.of Rm (Rm ⧸ Im)) : WithBot ℕ∞) ≤ ringKrullDim (Rm ⧸ Pm) :=
    IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime hPm_ass
  have : (m.map (Ideal.Quotient.mk P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPm
  have hdim_quot_le : ringKrullDim (Rm ⧸ Pm) ≤
      ((Fintype.card V - C.card : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv (Ideal.localizationQuotientAlgEquiv P m hPm).toRingEquiv]
    refine (ringKrullDim_localization_le (m.map (Ideal.Quotient.mk P)).primeCompl).trans_eq ?_
    have hPeq : P = MvPolynomial.coordVarIdeal k ((C : Set V)ᶜ)ᶜ := by simp [P]
    rw [hPeq, PaperLib.MvPolynomial.ringKrullDim_quotient_coordVarIdeal_compl k (C : Set V)ᶜ,
      ringKrullDim_eq_zero_of_field k, zero_add]
    have hcard_compl : Nat.card ↥(C : Set V)ᶜ = Fintype.card V - C.card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (p := (· ∈ (C : Set V)ᶜ)) (q := (· ∈ Cᶜ))
        fun _ ↦ by simp), Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl]
    rw [hcard_compl]
  have hdepth_le_loc :
      m.depth (TauCeti.GradedModuleCat.toModuleCat.obj Q) ≤
        IsLocalRing.depth (ModuleCat.of Rm (Rm ⧸ Im)) := by
    have hloc := (Ideal.le_depth_iff_forall_prime m
      (TauCeti.GradedModuleCat.toModuleCat.obj Q)).mp le_rfl m le_rfl
    let e2 := (IsLocalizedModule.linearEquiv m.primeCompl
      (LocalizedModule.mkLinearMap m.primeCompl (R ⧸ I))
      (I.toLocalizedQuotient' Rm m.primeCompl (Algebra.linearMap R Rm)))
      |>.extendScalarsOfIsLocalization m.primeCompl Rm
    have heq : I.localized' Rm m.primeCompl (Algebra.linearMap R Rm) = Im :=
      Ideal.localized'_eq_map Rm m.primeCompl I
    let hiso : ModuleCat.of Rm
        (LocalizedModule m.primeCompl (TauCeti.GradedModuleCat.toModuleCat.obj Q)) ≅
        ModuleCat.of Rm (Rm ⧸ Im) :=
      (e2.trans (Submodule.quotEquivOfEq _ _ heq)).toModuleIso
    exact hloc.trans_eq (IsLocalRing.depth_eq_of_iso hiso)
  have hdepth_le :
      (m.depth (TauCeti.GradedModuleCat.toModuleCat.obj Q) : WithBot ℕ∞) ≤
        ((Fintype.card V - C.card : ℕ) : WithBot ℕ∞) :=
    (WithBot.coe_le_coe.mpr hdepth_le_loc).trans (hdepth_loc_le.trans hdim_quot_le)
  have hab := TauCeti.polyPd_add_depth_eq_card Q
  have hpd_ne : TauCeti.polyPd Q ≠ ⊥ := by
    rw [ne_eq, TauCeti.polyPd_eq_bot_iff]
    exact not_subsingleton Q
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hpd_ne
  have hd_eq : TauCeti.polyPd Q = (d : WithBot ℕ) := hd.symm
  have hm_lt_top : m.depth (TauCeti.GradedModuleCat.toModuleCat.obj Q) < ⊤ :=
    WithBot.coe_lt_coe.mp (hdepth_le.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)))
  obtain ⟨δ, hδ⟩ := ENat.ne_top_iff_exists.mp hm_lt_top.ne
  have hδ_le : δ ≤ Fintype.card V - C.card := by
    rw [← hδ] at hdepth_le
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hdepth_le)
  rw [hd_eq, ← hδ] at hab
  have hsum : d + δ = Fintype.card V := by
    have h1 : (((d + δ : ℕ) : ℕ∞) : WithBot ℕ∞) = ((Fintype.card V : ℕ∞) : WithBot ℕ∞) := by
      simpa using hab
    exact ENat.natCast_inj.mp (WithBot.coe_inj.mp h1)
  have hC_le_n : C.card ≤ Fintype.card V := Finset.card_le_univ C
  rw [hd_eq]
  exact Nat.cast_le.mpr (by omega)

end SyzygyInvariants

end Papers.arxiv_2502_07320
