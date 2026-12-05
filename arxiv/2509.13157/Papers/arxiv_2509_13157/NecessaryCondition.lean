module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2509_13157.FullInfo

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Necessary Conditions and Bit-Streaming Counterexamples (`arXiv:2509.13157`)

This module formalizes Section 4.1–4.3 of Toyos-Marfurt and Kuznetsov,
*"Space-Time Trade-off in Bounded Iterated Memory"* (`arXiv:2509.13157`), proving the valid
combinatorial and single-round (`R = 1`) necessity results and providing formal refutations of the
multi-round claims in Theorem 1, Corollary 1, and Lemma 5.

## Main definitions

* `Papers.arxiv_2509_13157.bitStarComplex`: the `2^m`-leaf 2-process star complex separating
  multi-round full-information simulation from single-round distinguishability.
* `Papers.arxiv_2509_13157.bitStreamProtocol`: an `m`-round, `2`-bit `ITER` protocol achieving
  `ProtocolMapIso P _ (bitStarComplex m) 1` for every `P ∈ {IC, IAS, IIS}` while making no leaf
  vertex distinguishable in any single round (`m ≥ 2`).

## Main results

* `Papers.arxiv_2509_13157.combinatorial_min_rounds` and
  `Papers.arxiv_2509_13157.combinatorial_min_rounds_ceil`: valid combinatorial lower bound of
  Lemma 5 under `D(ωs, I) = I`.
* `Papers.arxiv_2509_13157.theorem_encodings_one_round`: valid `R = 1` case of Theorem 1 for
  every non-isolated vertex.
* `Papers.arxiv_2509_13157.refute_theorem_encodings` (refutation of Theorem 1,
  `theorem:encodings`, `main.tex:607-616`).
* `Papers.arxiv_2509_13157.refute_corollary_distset` (refutation of Corollary 1,
  `corollary:distset`, `main.tex:682-687`).
* `Papers.arxiv_2509_13157.refute_lemma_min_rounds` (refutation of Lemma 5,
  `lemma:min_rounds`, `main.tex:717-732`).
-/

public section

namespace Papers.arxiv_2509_13157

open Finset

/-! ### Combinatorial Lower Bound for Distinguishable Covers (Valid Core of Lemma 5) -/

/-- Valid combinatorial core of Lemma 5 (`lemma:min_rounds`, `main.tex:717-746`): if a sequence of
`R` encoding functions `ωs` covers `I` (`D(ωs, I) = I`) using at most `2^b - 1` non-`⊥` values per
round, then every vertex `v` of finite degree satisfies `deg(I, v) ≤ R * (|Proc| * (2^b - 1))`. -/
theorem combinatorial_min_rounds {V Proc E : Type*} [Fintype Proc] {R b : ℕ}
    {I : ChromaticComplex V Proc} {ωs : Fin R → V → Option E}
    (hbit : ∀ k : Fin R, ∃ F : Finset E, F.card ≤ 2 ^ b - 1 ∧ ∀ v e, ωs k v = some e → e ∈ F)
    (hcov : distinguishableSubcomplex ωs I = I)
    {v : V} (hfin : (I.neighborSet v).Finite) :
    I.deg v ≤ R * (Fintype.card Proc * (2 ^ b - 1)) := by
  classical
  choose F hF_card hF_mem using hbit
  let N : Finset V := hfin.toFinset
  have hdeg : I.deg v = N.card := by
    rw [ChromaticComplex.deg_eq_ncard, ← Set.ncard_coe_finset, hfin.coe_toFinset]
  have hchoice : ∀ u : {u // u ∈ N},
      ∃ k : Fin R, IsVertexDistinguishable I (ωs k) u.1 := by
    intro ⟨u, hu⟩
    have hadj : I.Adj v u := ChromaticComplex.mem_neighborSet_iff.mp (hfin.mem_toFinset.mp hu)
    obtain ⟨_, σ, hσ, _, huσ⟩ := ChromaticComplex.adj_iff.mp hadj
    obtain ⟨k, hk⟩ := distinguishableSubcomplex_eq_self_iff.mp hcov σ hσ
    exact ⟨k, isFaceDistinguishable_iff.mp hk u huσ⟩
  choose roundOf hdist using hchoice
  have hsome : ∀ u : {u // u ∈ N}, ∃ e : E, ωs (roundOf u) u.1 = some e := fun u =>
    Option.isSome_iff_exists.mp (isVertexDistinguishable_iff.mp (hdist u)).1
  choose valOf hval using hsome
  let φ : {u // u ∈ N} → Σ k : Fin R, Proc × {e // e ∈ F k} := fun u =>
    ⟨roundOf u, I.color u.1, ⟨valOf u, hF_mem (roundOf u) u.1 (valOf u) (hval u)⟩⟩
  have hφ_inj : Function.Injective φ := by
    have hsigma_eq : ∀ {a b : Σ k : Fin R, Proc × {e // e ∈ F k}},
        a = b → a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 := by
      rintro a _ rfl
      exact ⟨rfl, rfl, rfl⟩
    intro u₁ u₂ heq
    obtain ⟨hk, hcol, he⟩ := hsigma_eq heq
    dsimp only [φ] at hk hcol he
    have hω : ωs (roundOf u₁) u₁.1 = ωs (roundOf u₁) u₂.1 := by
      rw [hval u₁, hk, hval u₂, he]
    by_contra hne
    have hne_val : u₂.1 ≠ u₁.1 := fun h => hne (Subtype.ext h.symm)
    have hadj₁ : I.Adj u₁.1 v :=
      I.adj_symm (ChromaticComplex.mem_neighborSet_iff.mp (hfin.mem_toFinset.mp u₁.2))
    have hadj₂ : I.Adj v u₂.1 :=
      ChromaticComplex.mem_neighborSet_iff.mp (hfin.mem_toFinset.mp u₂.2)
    exact (isVertexDistinguishableRaw_iff.mp
      (isVertexDistinguishable_iff.mp (hdist u₁)).2).2 v hadj₁
      ⟨u₂.1, hne_val, hadj₂, hω, hcol.symm⟩
  rw [hdeg]
  calc N.card = Fintype.card {u // u ∈ N} := (Fintype.card_coe N).symm
    _ ≤ Fintype.card (Σ k : Fin R, Proc × {e // e ∈ F k}) := Fintype.card_le_of_injective φ hφ_inj
    _ = ∑ k : Fin R, Fintype.card Proc * (F k).card := by
        simp [Fintype.card_sigma, Fintype.card_prod]
    _ ≤ ∑ _k : Fin R, Fintype.card Proc * (2 ^ b - 1) :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hF_card k)
    _ = R * (Fintype.card Proc * (2 ^ b - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Ceiling form of `combinatorial_min_rounds` matching the formula of Lemma 5 (`main.tex:725-729`)
under the explicit cover hypothesis `D(ωs, I) = I`. -/
theorem combinatorial_min_rounds_ceil {V Proc E : Type*} [Fintype Proc] {R b : ℕ}
    {I : ChromaticComplex V Proc} {ωs : Fin R → V → Option E}
    (hbit : ∀ k : Fin R, ∃ F : Finset E, F.card ≤ 2 ^ b - 1 ∧ ∀ v e, ωs k v = some e → e ∈ F)
    (hcov : distinguishableSubcomplex ωs I = I)
    {v : V} (hfin : (I.neighborSet v).Finite)
    (hpos : 0 < Fintype.card Proc * (2 ^ b - 1)) :
    Nat.ceil ((I.deg v : ℝ) / ((Fintype.card Proc : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ))) ≤ R := by
  have hmul := combinatorial_min_rounds hbit hcov hfin
  have hden_pos : (0 : ℝ) < (Fintype.card Proc : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) := by
    exact_mod_cast hpos
  rw [Nat.ceil_le, div_le_iff₀ hden_pos]
  exact_mod_cast hmul

/-! ### Valid Single-Round Case (`R = 1`) of Theorem 1 -/

/-- The subcomplex generated by a single face `σ`. -/
private def faceSubcomplex {V : Type*} (σ : Finset V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ.Nonempty ∧ τ ⊆ σ}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, hsub⟩
    exact ⟨hne, fun {τ'} hτ' hne' => ⟨hne', hτ'.trans hsub⟩⟩

private theorem mem_faceSubcomplex_iff {V : Type*} {σ τ : Finset V} :
    τ ∈ faceSubcomplex σ ↔ τ.Nonempty ∧ τ ⊆ σ :=
  Iff.rfl

private theorem faceSubcomplex_le_of_mem {V Proc : Type*} {I : ChromaticComplex V Proc}
    {σ : Finset V} (hσ : σ ∈ I.complex) :
    faceSubcomplex σ ≤ I.complex :=
  fun _ ⟨hne, hsub⟩ => (I.complex.isRelLowerSet_faces hσ).2 hsub hne

private theorem solo_allows {Proc : Type*} [DecidableEq Proc] (P : WriteReadPattern) (p : Proc) :
    P.Allows ({p} : Finset Proc) (fun q => if q = p then {p} else ∅) := by
  apply P.allows_of_iis
  refine ⟨fun q hq => by simp [Finset.mem_singleton.not.mp hq],
    fun q hq => by simp [Finset.mem_singleton.mp hq],
    fun q hq => by simp [Finset.mem_singleton.mp hq],
    fun q hq r hr => by
      simp [Finset.mem_singleton.mp hq, Finset.mem_singleton.mp hr],
    fun q hq r hr _ => by
      simp [Finset.mem_singleton.mp hq, Finset.mem_singleton.mp hr]⟩

private theorem pair_allows {Proc : Type*} [DecidableEq Proc] (P : WriteReadPattern)
    {p q : Proc} (hpq : p ≠ q) :
    P.Allows ({p, q} : Finset Proc)
      (fun r => if r = p then {p} else if r = q then {p, q} else ∅) := by
  apply P.allows_of_iis
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr s hs => ?_,
    fun r hr s hs hrs => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [hr.1, hr.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp
    · simp [hpq.symm]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp
    · simp [hpq.symm]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · left; exact Subset.rfl
    · left; simp [hpq.symm]
    · right; simp [hpq.symm]
    · left; exact Subset.rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact Subset.rfl
    · simp [hpq.symm]
    · simp [hpq.symm] at hrs
    · exact Subset.rfl

private theorem fiStep_singleton_eq_corner {V Proc : Type*} [DecidableEq Proc]
    {P : WriteReadPattern} {I : ChromaticComplex V Proc} {w : V} (hw : I.IsVertex w)
    {x : Proc × Finset V}
    (hx : ({x} : Finset (Proc × Finset V)) ∈
      (fiStep P (I.subcomplex (faceSubcomplex {w})
        (faceSubcomplex_le_of_mem (ChromaticComplex.isVertex_iff.mp hw)))).complex) :
    x = cornerVertex I w := by
  classical
  rw [mem_fiStep_iff] at hx
  obtain ⟨-, σ, hσ, S, hS, hview⟩ := hx
  simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color,
    mem_faceSubcomplex_iff] at hσ hS hview
  have hσ_eq : σ = {w} := by
    obtain ⟨u, hu⟩ := hσ.1
    have huw : u = w := Finset.mem_singleton.mp (hσ.2 hu)
    exact Subset.antisymm hσ.2 (Finset.singleton_subset_iff.mpr (huw ▸ hu))
  subst hσ_eq
  have hx' := hview x (Finset.mem_singleton_self x)
  rw [Finset.image_singleton, Finset.mem_singleton] at hx'
  have hself : I.color w ∈ S (I.color w) :=
    P.self_mem_of_allows hS (by rw [Finset.image_singleton]; exact Finset.mem_singleton_self _)
  rw [cornerVertex_eq]
  refine Prod.ext hx'.1 ?_
  rw [hx'.2, hx'.1]
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hself⟩⟩

private theorem protocolMapIso_one_solo_eq.{u} {V Proc : Type u} {S E : Type*} [DecidableEq V]
    [DecidableEq Proc] [DecidableEq S] {P : WriteReadPattern} {A : IterProtocol V Proc S E 1}
    {I : ChromaticComplex V Proc} (hiso : ProtocolMapIso P A I 1) {w : V} (hw : I.IsVertex w) :
    hiso.iso.toFun (I.color w, A.soloState I w 1 le_rfl) = cornerVertex I w := by
  have hw_face : ({w} : Finset V) ∈ I.complex := ChromaticComplex.isVertex_iff.mp hw
  have hsub := faceSubcomplex_le_of_mem (I := I) hw_face
  have hmem : ({(I.color w, A.soloState I w 1 le_rfl)} : Finset (Proc × S)) ∈
      (A.protocolComplexOn P I (faceSubcomplex {w})).complex := by
    rw [IterProtocol.mem_protocolComplexOn_iff]
    refine ⟨Finset.singleton_nonempty _, {w}, ⟨Finset.singleton_nonempty w, Subset.rfl⟩, hw_face,
      fun _ => fun q => if q = I.color w then {I.color w} else ∅,
      fun _ => by rw [Finset.image_singleton]; exact solo_allows P (I.color w), ?_⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    rw [IterProtocol.runFinal_eq, IterProtocol.runPrefix_succ, IterProtocol.runPrefix_zero,
      IterProtocol.runRound_some _ _ _
        (A.initStateOn_eq_some hw_face (Finset.mem_singleton_self w)),
      IterProtocol.soloState_succ, IterProtocol.soloState_zero]
    congr 1; congr 1; funext q
    by_cases hq : q = I.color w
    · subst hq
      simp [A.initStateOn_eq_some hw_face (Finset.mem_singleton_self w)]
    · simp [hq]
  have himg := hiso.map_sub (faceSubcomplex {w}) hsub _ hmem
  rw [Finset.image_singleton, iterFIStep_succ, iterFIStep_zero] at himg
  exact fiStep_singleton_eq_corner hw himg

/-- Valid single-round case (`R = 1`) of Theorem 1 (`theorem:encodings`, `main.tex:607-616`):
if a `1`-round protocol `A ∈ ITER` satisfies `ProtocolMapIso P A I 1`, then every non-isolated
vertex `v` of `I` is actively distinguishable under `A.soloEncode I 0`. -/
theorem theorem_encodings_one_round.{u} {V Proc : Type u} {S E : Type*} [DecidableEq V]
    [DecidableEq Proc] [DecidableEq S] {P : WriteReadPattern} {A : IterProtocol V Proc S E 1}
    {I : ChromaticComplex V Proc} (hiso : ProtocolMapIso P A I 1)
    {v : V} (hdeg : ∃ u, I.Adj v u) :
    IsVertexDistinguishable I (A.soloEncode I ⟨0, Nat.zero_lt_one⟩) v := by
  have hrun_pair : ∀ (u w : V), I.Adj u w →
      let su : S := A.nextState ⟨0, Nat.zero_lt_one⟩ (A.initState u)
        (fun q => if q = I.color u then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState u)
          else if q = I.color w then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState w) else none)
      ({(I.color w, A.soloState I w 1 le_rfl), (I.color u, su)} : Finset (Proc × S)) ∈
        (A.protocolComplexOn P I (faceSubcomplex {u, w})).complex := by
    intro u w hadj su
    have hpair : ({u, w} : Finset V) ∈ I.complex := (ChromaticComplex.adj_iff_pair_mem.mp hadj).2
    have hcol_ne : I.color w ≠ I.color u := (I.color_ne_of_adj hadj).symm
    let sched : Proc → Finset Proc :=
      fun r => if r = I.color w then {I.color w} else if r = I.color u then {I.color w, I.color u}
        else ∅
    have hallows : P.Allows (({u, w} : Finset V).image I.color) sched := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
      exact pair_allows P hcol_ne
    rw [IterProtocol.mem_protocolComplexOn_iff]
    refine ⟨Finset.insert_nonempty _ _, {u, w}, ⟨Finset.insert_nonempty _ _, Subset.rfl⟩, hpair,
      fun _ => sched, fun _ => hallows, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [IterProtocol.runFinal_eq, IterProtocol.runPrefix_succ, IterProtocol.runPrefix_zero,
        IterProtocol.runRound_some _ _ _ (A.initStateOn_eq_some hpair
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))),
        IterProtocol.soloState_succ, IterProtocol.soloState_zero]
      congr 1; congr 1; funext q
      by_cases hqw : q = I.color w
      · subst hqw
        simp [sched, A.initStateOn_eq_some hpair
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))]
      · simp [sched, hqw]
    · rw [IterProtocol.runFinal_eq, IterProtocol.runPrefix_succ, IterProtocol.runPrefix_zero,
        IterProtocol.runRound_some _ _ _ (A.initStateOn_eq_some hpair
          (Finset.mem_insert_self u {w}))]
      congr 1; dsimp only [su]; congr 1; funext q
      by_cases hqu : q = I.color u
      · subst hqu
        simp [sched, hcol_ne.symm, A.initStateOn_eq_some hpair (Finset.mem_insert_self u {w})]
      · by_cases hqw : q = I.color w
        · subst hqw
          simp [sched, hcol_ne.symm, hqu, A.initStateOn_eq_some hpair
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))]
        · simp [sched, hcol_ne.symm, hqu, hqw]
  obtain ⟨u₀, hu₀⟩ := hdeg
  have hv : I.IsVertex v := I.isVertex_left_of_adj hu₀
  rw [isVertexDistinguishable_iff, isVertexDistinguishableRaw_iff]
  refine ⟨?_, hv, ?_⟩
  · by_contra hnone
    have henc : A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState v) = none := by
      simpa [IterProtocol.soloEncode_eq, IterProtocol.soloState_zero,
        Option.isSome_iff_ne_none] using hnone
    have hu₀_symm : I.Adj u₀ v := I.adj_symm hu₀
    have hu₀_v : I.IsVertex u₀ := I.isVertex_right_of_adj hu₀
    have hpair_mem := hrun_pair u₀ v hu₀_symm
    have hsu_eq : A.nextState ⟨0, Nat.zero_lt_one⟩ (A.initState u₀)
        (fun q => if q = I.color u₀ then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState u₀)
          else if q = I.color v then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState v) else none) =
        A.soloState I u₀ 1 le_rfl := by
      rw [IterProtocol.soloState_succ, IterProtocol.soloState_zero]
      simp only [henc, ite_self]
    rw [hsu_eq] at hpair_mem
    have hpair_full : ({(I.color v, A.soloState I v 1 le_rfl),
        (I.color u₀, A.soloState I u₀ 1 le_rfl)} : Finset (Proc × S)) ∈
        (A.protocolComplex P I).complex := by
      rw [IterProtocol.mem_protocolComplexOn_iff] at hpair_mem
      rw [IterProtocol.mem_protocolComplex_iff]
      obtain ⟨hne, σ, _, hσ, scheds, hall, hτ⟩ := hpair_mem
      exact ⟨hne, σ, hσ, scheds, hall, hτ⟩
    have himg := hiso.iso.map_mem _ hpair_full
    rw [Finset.image_insert, Finset.image_singleton, protocolMapIso_one_solo_eq hiso hv,
      protocolMapIso_one_solo_eq hiso hu₀_v, iterFIStep_succ, iterFIStep_zero] at himg
    exact lemma_FIP_prop_mesh P I (ChromaticComplex.adj_iff.mp hu₀).1 himg
  · intro u hadj_vu
    rintro ⟨x, hxv, hadj_ux, hω, hcol_xv⟩
    have hadj_uv : I.Adj u v := I.adj_symm hadj_vu
    have hu_v : I.IsVertex u := I.isVertex_right_of_adj hadj_vu
    have hpair_uv : ({u, v} : Finset V) ∈ I.complex :=
      (ChromaticComplex.adj_iff_pair_mem.mp hadj_uv).2
    have hpair_ux : ({u, x} : Finset V) ∈ I.complex :=
      (ChromaticComplex.adj_iff_pair_mem.mp hadj_ux).2
    let su : S := A.nextState ⟨0, Nat.zero_lt_one⟩ (A.initState u)
      (fun q => if q = I.color u then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState u)
        else if q = I.color v then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState v) else none)
    have hmem_uv := hrun_pair u v hadj_uv
    have hmem_ux := hrun_pair u x hadj_ux
    have hsu_same : A.nextState ⟨0, Nat.zero_lt_one⟩ (A.initState u)
        (fun q => if q = I.color u then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState u)
          else if q = I.color x then A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState x) else none) =
        su := by
      dsimp only [su]
      congr 1; funext q
      have hω' : A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState v) =
          A.encode ⟨0, Nat.zero_lt_one⟩ (A.initState x) := by
        simpa only [IterProtocol.soloEncode_eq, IterProtocol.soloState_zero] using hω
      rw [hcol_xv, hω']
    rw [hsu_same] at hmem_ux
    have hsing_uv : ({(I.color u, su)} : Finset (Proc × S)) ∈
        (A.protocolComplexOn P I (faceSubcomplex {u, v})).complex :=
      ((A.protocolComplexOn P I (faceSubcomplex {u, v})).complex.isRelLowerSet_faces hmem_uv).2
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (Finset.singleton_nonempty _)
    have hsing_ux : ({(I.color u, su)} : Finset (Proc × S)) ∈
        (A.protocolComplexOn P I (faceSubcomplex {u, x})).complex :=
      ((A.protocolComplexOn P I (faceSubcomplex {u, x})).complex.isRelLowerSet_faces hmem_ux).2
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (Finset.singleton_nonempty _)
    have himg_uv := hiso.map_sub (faceSubcomplex {u, v}) (faceSubcomplex_le_of_mem hpair_uv)
      _ hsing_uv
    have himg_ux := hiso.map_sub (faceSubcomplex {u, x}) (faceSubcomplex_le_of_mem hpair_ux)
      _ hsing_ux
    rw [Finset.image_singleton, iterFIStep_succ, iterFIStep_zero] at himg_uv himg_ux
    have hinter := lemma_FIP_prop_cap P I (faceSubcomplex {u, v}) (faceSubcomplex {u, x})
      (faceSubcomplex_le_of_mem hpair_uv) (faceSubcomplex_le_of_mem hpair_ux)
    have hmem_inter : ({hiso.iso.toFun (I.color u, su)} : Finset (Proc × Finset V)) ∈
        (fiStep P (I.subcomplex (faceSubcomplex {u, v} ⊓ faceSubcomplex {u, x})
          (inf_le_left.trans (faceSubcomplex_le_of_mem hpair_uv)))).complex := by
      rw [hinter]
      exact ⟨himg_uv, himg_ux⟩
    have hinf_eq : faceSubcomplex ({u, v} : Finset V) ⊓ faceSubcomplex ({u, x} : Finset V) =
        faceSubcomplex ({u} : Finset V) := by
      ext τ
      change τ ∈ faceSubcomplex {u, v} ∧ τ ∈ faceSubcomplex {u, x} ↔ τ ∈ faceSubcomplex {u}
      simp only [mem_faceSubcomplex_iff]
      constructor
      · rintro ⟨⟨hne, h1⟩, ⟨_, h2⟩⟩
        refine ⟨hne, fun z hz => Finset.mem_singleton.mpr ?_⟩
        have hz1 := h1 hz
        have hz2 := h2 hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl
        · rfl
        · rcases hz2 with rfl | hzx
          · rfl
          · exact absurd hzx.symm hxv
      · rintro ⟨hne, h1⟩
        refine ⟨⟨hne, h1.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v}))⟩,
          ⟨hne, h1.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {x}))⟩⟩
    have hu_face : ({u} : Finset V) ∈ I.complex := ChromaticComplex.isVertex_iff.mp hu_v
    have hmem_u : ({hiso.iso.toFun (I.color u, su)} : Finset (Proc × Finset V)) ∈
        (fiStep P (I.subcomplex (faceSubcomplex {u})
          (faceSubcomplex_le_of_mem hu_face))).complex := by
      have hle : (fiStep P (I.subcomplex (faceSubcomplex {u, v} ⊓ faceSubcomplex {u, x})
          (inf_le_left.trans (faceSubcomplex_le_of_mem hpair_uv)))).complex ≤
          (fiStep P (I.subcomplex (faceSubcomplex {u})
            (faceSubcomplex_le_of_mem hu_face))).complex :=
        fiStep_mono_complex P (by simp [hinf_eq]) (by simp)
      exact hle hmem_inter
    have hsu_corner : hiso.iso.toFun (I.color u, su) = cornerVertex I u :=
      fiStep_singleton_eq_corner hu_v hmem_u
    have hpair_full : ({(I.color v, A.soloState I v 1 le_rfl), (I.color u, su)} :
        Finset (Proc × S)) ∈ (A.protocolComplex P I).complex := by
      rw [IterProtocol.mem_protocolComplexOn_iff] at hmem_uv
      rw [IterProtocol.mem_protocolComplex_iff]
      obtain ⟨hne, σ, _, hσ, scheds, hall, hτ⟩ := hmem_uv
      exact ⟨hne, σ, hσ, scheds, hall, hτ⟩
    have himg := hiso.iso.map_mem _ hpair_full
    rw [Finset.image_insert, Finset.image_singleton, protocolMapIso_one_solo_eq hiso hv,
      hsu_corner, iterFIStep_succ, iterFIStep_zero] at himg
    exact lemma_FIP_prop_mesh P I (ChromaticComplex.adj_iff.mp hadj_vu).1 himg

/-! ### Bit-Streaming Counterexample (`bitStarComplex` & `bitStreamProtocol`) -/

/-- Vertex type of the `2^m`-leaf 2-process star complex: `none` is the hub of color `1`, and
`some x` (`x : Fin m → Bool`) are the `2^m` leaves of color `0`. -/
abbrev BitStarVertex (m : ℕ) : Type := Option (Fin m → Bool)

/-- The `2^m`-leaf chromatic star complex on 2 processes (`Fin 2`). -/
def bitStarComplex (m : ℕ) : ChromaticComplex (BitStarVertex m) (Fin 2) where
  complex :=
    { faces := {τ | τ.Nonempty ∧ ∃ x : Fin m → Bool, τ ⊆ {none, some x}}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, x, hsub⟩
        exact ⟨hne, fun {τ'} hτ' hne' => ⟨hne', x, hτ'.trans hsub⟩⟩ }
  color
    | none => 1
    | some _ => 0
  chromatic := by
    rintro τ ⟨_, x, hsub⟩ v hv w hw hcol
    have hv' := hsub hv
    have hw' := hsub hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv' hw'
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · rfl
    · simp at hcol
    · simp at hcol
    · rfl

theorem mem_bitStarComplex_iff {m : ℕ} {τ : Finset (BitStarVertex m)} :
    τ ∈ (bitStarComplex m).complex ↔ τ.Nonempty ∧ ∃ x : Fin m → Bool, τ ⊆ {none, some x} :=
  Iff.rfl

theorem color_bitStarComplex_none (m : ℕ) : (bitStarComplex m).color none = 1 := by
  rw [bitStarComplex]

theorem color_bitStarComplex_some (m : ℕ) (x : Fin m → Bool) :
    (bitStarComplex m).color (some x) = 0 := by
  rw [bitStarComplex]

theorem adj_bitStarComplex_hub_some (m : ℕ) (x : Fin m → Bool) :
    (bitStarComplex m).Adj none (some x) := by
  rw [ChromaticComplex.adj_iff_pair_mem, mem_bitStarComplex_iff]
  exact ⟨by simp, Finset.insert_nonempty _ _, x, Subset.rfl⟩

theorem deg_bitStarComplex_hub (m : ℕ) : (bitStarComplex m).deg none = 2 ^ m := by
  have hN : (bitStarComplex m).neighborSet none =
      ((Finset.univ.image (some : (Fin m → Bool) → BitStarVertex m)) :
        Set (BitStarVertex m)) := by
    ext v
    rw [ChromaticComplex.mem_neighborSet_iff, ChromaticComplex.adj_iff_pair_mem,
      mem_bitStarComplex_iff, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hne, _, x, hsub⟩
      have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact ⟨x, Finset.mem_univ x, (hv.resolve_left hne.symm).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨by simp, Finset.insert_nonempty _ _, x, Subset.rfl⟩
  rw [ChromaticComplex.deg_eq_ncard, hN, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Local state of `bitStreamProtocol m`:
- process `0` stores its `m`-bit input `x` and a flag `sawOther` recording whether it ever saw
  process `1`;
- process `1` stores `allSeen` (whether it saw process `0` in every round so far) and the
  accumulated bit vector `bits` (reset to all `false` once any round misses process `0`). -/
inductive BitStreamState (m : ℕ) : Type
  | p0 (x : Fin m → Bool) (sawOther : Bool)
  | p1 (allSeen : Bool) (bits : Fin m → Bool)
  deriving DecidableEq

/-- An `m`-round, `2`-bit `ITER` protocol on `bitStarComplex m`: in round `k`, process `0`
writes bit `x k ∈ {false, true}` (never writing `⊥`), and process `1` writes `false`. -/
def bitStreamProtocol (m : ℕ) :
    IterProtocol (BitStarVertex m) (Fin 2) (BitStreamState m) Bool m where
  initState
    | none => .p1 true (fun _ => false)
    | some x => .p0 x false
  encode k
    | .p0 x _ => some (x k)
    | .p1 _ _ => some false
  nextState k st view :=
    match st with
    | .p0 x saw => .p0 x (saw || (view 1).isSome)
    | .p1 allSeen bits =>
      if allSeen then
        match view 0 with
        | some b => .p1 true (Function.update bits k b)
        | none => .p1 false (fun _ => false)
      else .p1 false (fun _ => false)

theorem bitStreamProtocol_usesAtMostBits (m : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    (bitStreamProtocol m).UsesAtMostBits b := by
  rw [IterProtocol.usesAtMostBits_iff]
  intro k
  refine ⟨Finset.univ, ?_, fun _ _ _ => Finset.mem_univ _⟩
  rw [Finset.card_univ, Fintype.card_bool]
  have h4 : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  omega

theorem bitStreamProtocol_encode_isSome (m : ℕ) (k : Fin m) (s : BitStreamState m) :
    ((bitStreamProtocol m).encode k s).isSome := by
  cases s <;> rfl

private theorem allows_fin2_iff (P : WriteReadPattern) (S : Fin 2 → Finset (Fin 2)) :
    P.Allows ({0, 1} : Finset (Fin 2)) S ↔
      (0 : Fin 2) ∈ S 0 ∧ (1 : Fin 2) ∈ S 1 ∧ ((1 : Fin 2) ∈ S 0 ∨ (0 : Fin 2) ∈ S 1) := by
  constructor
  · intro hS
    have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := Finset.mem_insert_self _ _
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨P.self_mem_of_allows hS h0, P.self_mem_of_allows hS h1,
      P.no_mutual_miss hS h0 h1 |>.symm⟩
  · rintro ⟨h00, h11, hno⟩
    apply P.allows_of_iis
    have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    refine ⟨fun p hp => by rw [huniv] at hp; exact absurd (Finset.mem_univ p) hp,
      fun p _ => by rw [huniv]; exact Finset.subset_univ _,
      fun p _ => by fin_cases p <;> assumption,
      fun p _ q _ => ?_,
      fun p _ q _ hpq => ?_⟩
    · fin_cases p <;> fin_cases q
      · exact Or.inl Subset.rfl
      · rcases hno with h10 | h01
        · right; intro x _; fin_cases x <;> assumption
        · left; intro x _; fin_cases x <;> assumption
      · rcases hno with h10 | h01
        · left; intro x _; fin_cases x <;> assumption
        · right; intro x _; fin_cases x <;> assumption
      · exact Or.inl Subset.rfl
    · fin_cases p <;> fin_cases q
      · exact Subset.rfl
      · intro x _
        fin_cases x
        · exact hpq
        · exact h11
      · intro x _
        fin_cases x
        · exact h00
        · exact hpq
      · exact Subset.rfl

private theorem bitStream_runPrefix_p0_only (m : ℕ) (x : Fin m → Bool)
    (scheds : Fin m → (Fin 2 → Finset (Fin 2))) :
    ∀ (t : ℕ) (ht : t ≤ m),
      (bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {some x}) t ht 0 =
        some (.p0 x false) ∧
      (bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {some x}) t ht 1 = none
  | 0, _ => by
    have hface : ({some x} : Finset (BitStarVertex m)) ∈ (bitStarComplex m).complex :=
      ⟨Finset.singleton_nonempty _, x,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [IterProtocol.runPrefix_zero]
    refine ⟨?_, ?_⟩
    · simpa [bitStreamProtocol, color_bitStarComplex_some] using
        (bitStreamProtocol m).initStateOn_eq_some hface (Finset.mem_singleton_self (some x))
    · exact (bitStreamProtocol m).initStateOn_eq_none (by simp [color_bitStarComplex_some])
  | t + 1, ht => by
    have ih := bitStream_runPrefix_p0_only m x scheds t (Nat.le_of_succ_le ht)
    rw [IterProtocol.runPrefix_succ]
    refine ⟨?_, ?_⟩
    · rw [IterProtocol.runRound_some _ _ _ ih.1]
      change some (BitStreamState.p0 x (false ||
        (if (1 : Fin 2) ∈ scheds ⟨t, ht⟩ 0 then
          ((bitStreamProtocol m).runPrefix scheds
            ((bitStreamProtocol m).initStateOn (bitStarComplex m) {some x}) t
            (Nat.le_of_succ_le ht) 1).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)
         else none).isSome)) = _
      rw [ih.2]
      simp
    · exact IterProtocol.runRound_none _ _ _ ih.2

private theorem bitStream_runPrefix_p1_only (m : ℕ)
    (scheds : Fin m → (Fin 2 → Finset (Fin 2))) :
    ∀ (t : ℕ) (ht : t ≤ m),
      (bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none}) t ht 0 = none ∧
      (bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none}) t ht 1 =
        some (.p1 (decide (t = 0)) (fun _ => false))
  | 0, _ => by
    have hface : ({none} : Finset (BitStarVertex m)) ∈ (bitStarComplex m).complex :=
      ⟨Finset.singleton_nonempty _, fun _ => false,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    rw [IterProtocol.runPrefix_zero]
    refine ⟨?_, ?_⟩
    · exact (bitStreamProtocol m).initStateOn_eq_none (by simp [color_bitStarComplex_none])
    · simpa [bitStreamProtocol, color_bitStarComplex_none] using
        (bitStreamProtocol m).initStateOn_eq_some hface (Finset.mem_singleton_self none)
  | t + 1, ht => by
    have ih := bitStream_runPrefix_p1_only m scheds t (Nat.le_of_succ_le ht)
    rw [IterProtocol.runPrefix_succ]
    refine ⟨IterProtocol.runRound_none _ _ _ ih.1, ?_⟩
    rw [IterProtocol.runRound_some _ _ _ ih.2]
    have hview0 : (if (0 : Fin 2) ∈ scheds ⟨t, ht⟩ 1 then
        ((bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none}) t
          (Nat.le_of_succ_le ht) 0).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)
        else none) = none := by
      rw [ih.1]; simp
    change some (if decide (t = 0) then
      match (if (0 : Fin 2) ∈ scheds ⟨t, ht⟩ 1 then
        ((bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none}) t
          (Nat.le_of_succ_le ht) 0).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)
        else none) with
      | some b => BitStreamState.p1 true (Function.update (fun _ => false) ⟨t, ht⟩ b)
      | none => BitStreamState.p1 false (fun _ => false)
      else BitStreamState.p1 false (fun _ => false)) = _
    rw [hview0]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
    split <;> rfl

private theorem bitStream_runPrefix_both (m : ℕ) (x : Fin m → Bool)
    (scheds : Fin m → (Fin 2 → Finset (Fin 2))) :
    ∀ (t : ℕ) (ht : t ≤ m),
      (bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none, some x}) t ht 0 =
        some (.p0 x (decide (∃ j : Fin m, j.val < t ∧ (1 : Fin 2) ∈ scheds j 0))) ∧
      (bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none, some x}) t ht 1 =
        if ∀ j : Fin m, j.val < t → (0 : Fin 2) ∈ scheds j 1 then
          some (.p1 true (fun j => if j.val < t then x j else false))
        else
          some (.p1 false (fun _ => false))
  | 0, _ => by
    have hface : ({none, some x} : Finset (BitStarVertex m)) ∈ (bitStarComplex m).complex :=
      ⟨Finset.insert_nonempty _ _, x, Subset.rfl⟩
    have h0 := (bitStreamProtocol m).initStateOn_eq_some hface
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (some x)))
    have h1 := (bitStreamProtocol m).initStateOn_eq_some hface (Finset.mem_insert_self none _)
    rw [color_bitStarComplex_some] at h0
    rw [color_bitStarComplex_none] at h1
    rw [IterProtocol.runPrefix_zero, h0, h1]
    simp [bitStreamProtocol]
  | t + 1, ht => by
    have ih := bitStream_runPrefix_both m x scheds t (Nat.le_of_succ_le ht)
    rw [IterProtocol.runPrefix_succ]
    constructor
    · rw [IterProtocol.runRound_some _ _ _ ih.1]
      have h1_isSome : (((bitStreamProtocol m).runPrefix scheds
          ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none, some x}) t
          (Nat.le_of_succ_le ht) 1).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)) = some false := by
        rw [ih.2]
        split <;> rfl
      change some (BitStreamState.p0 x
        ((decide (∃ j : Fin m, j.val < t ∧ (1 : Fin 2) ∈ scheds j 0)) ||
        (if (1 : Fin 2) ∈ scheds ⟨t, ht⟩ 0 then
          ((bitStreamProtocol m).runPrefix scheds
            ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none, some x}) t
            (Nat.le_of_succ_le ht) 1).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)
         else none).isSome)) = _
      rw [h1_isSome]
      congr 2
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, hmem⟩ | hcur)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
        · have hmem : (1 : Fin 2) ∈ scheds ⟨t, ht⟩ 0 := by
            by_contra hnot; simp [hnot] at hcur
          exact ⟨⟨t, ht⟩, Nat.lt_succ_self t, hmem⟩
      · rintro ⟨j, hj, hmem⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl ⟨j, hlt, hmem⟩
        · right
          have hjeq : j = ⟨t, ht⟩ := Fin.ext heq
          subst hjeq
          simp [hmem]
    · by_cases hall_t : ∀ j : Fin m, j.val < t → (0 : Fin 2) ∈ scheds j 1
      · have ih2 := ih.2
        rw [ite_eq_left_of_eq_true _ _ (eq_true hall_t)] at ih2
        rw [IterProtocol.runRound_some _ _ _ ih2]
        have h0_bind : (((bitStreamProtocol m).runPrefix scheds
            ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none, some x}) t
            (Nat.le_of_succ_le ht) 0).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)) =
            some (x ⟨t, ht⟩) := by
          rw [ih.1]; rfl
        change some (match (if (0 : Fin 2) ∈ scheds ⟨t, ht⟩ 1 then
            ((bitStreamProtocol m).runPrefix scheds
              ((bitStreamProtocol m).initStateOn (bitStarComplex m) {none, some x}) t
              (Nat.le_of_succ_le ht) 0).bind ((bitStreamProtocol m).encode ⟨t, ht⟩)
            else none) with
          | some b => BitStreamState.p1 true
              (Function.update (fun j => if j.val < t then x j else false) ⟨t, ht⟩ b)
          | none => BitStreamState.p1 false (fun _ => false)) = _
        rw [h0_bind]
        by_cases hcur : (0 : Fin 2) ∈ scheds ⟨t, ht⟩ 1
        · have hall_succ : ∀ j : Fin m, j.val < t + 1 → (0 : Fin 2) ∈ scheds j 1 := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact hall_t j hlt
            · exact (Fin.ext heq : j = ⟨t, ht⟩) ▸ hcur
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcur),
            ite_eq_left_of_eq_true _ _ (eq_true hall_succ)]
          dsimp only
          congr 2
          funext j
          by_cases hjt : j = ⟨t, ht⟩
          · subst hjt; simp
          · have hjne : j.val ≠ t := fun h => hjt (Fin.ext h)
            have hiff : j.val < t + 1 ↔ j.val < t := by omega
            simp [Function.update, hjt, hiff]
        · have hnot_succ : ¬ ∀ j : Fin m, j.val < t + 1 → (0 : Fin 2) ∈ scheds j 1 :=
            fun h => hcur (h ⟨t, ht⟩ (Nat.lt_succ_self t))
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcur),
            ite_eq_right_of_eq_false _ _ (eq_false hnot_succ)]
      · have ih2 := ih.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hall_t)] at ih2
        rw [IterProtocol.runRound_some _ _ _ ih2]
        have hnot_succ : ¬ ∀ j : Fin m, j.val < t + 1 → (0 : Fin 2) ∈ scheds j 1 :=
          fun h => hall_t fun j hj => h j (Nat.lt_succ_of_lt hj)
        change some (BitStreamState.p1 false (fun _ => false)) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_succ)]

/-- Forward bijection from `bitStreamProtocol m` vertices to `fiStep P (bitStarComplex m)`
vertices. -/
private def bitStreamToFI {m : ℕ} :
    Fin 2 × BitStreamState m → Fin 2 × Finset (BitStarVertex m)
  | (0, .p0 x false) => (0, {some x})
  | (0, .p0 x true) => (0, {none, some x})
  | (1, .p1 false _) => (1, {none})
  | (1, .p1 true x) => (1, {none, some x})
  | (p, _) => (p, ∅)

/-- Inverse bijection from `fiStep P (bitStarComplex m)` vertices to `bitStreamProtocol m`
vertices. -/
private noncomputable def bitStreamFromFI {m : ℕ} :
    Fin 2 × Finset (BitStarVertex m) → Fin 2 × BitStreamState m
  | (0, s) => by
    classical
    exact if h : ∃ x : Fin m → Bool, some x ∈ s then
      (0, .p0 h.choose (decide (none ∈ s)))
    else (0, .p0 (fun _ => false) false)
  | (1, s) => by
    classical
    exact if h : ∃ x : Fin m → Bool, some x ∈ s then
      (1, .p1 true h.choose)
    else (1, .p1 false (fun _ => false))

private theorem bitStreamFromFI_toFI {m : ℕ} (v : Fin 2 × BitStreamState m)
    (hv : (∃ x, v = (0, .p0 x false) ∨ v = (0, .p0 x true) ∨ v = (1, .p1 true x)) ∨
      v = (1, .p1 false (fun _ => false))) :
    bitStreamFromFI (bitStreamToFI v) = v := by
  rcases hv with ⟨x, rfl | rfl | rfl⟩ | rfl
  · rw [bitStreamToFI, bitStreamFromFI]
    split_ifs with h
    · have hch : h.choose = x := Option.some.inj (Finset.mem_singleton.mp h.choose_spec)
      rw [hch]; simp
    · exact absurd ⟨x, Finset.mem_singleton_self _⟩ h
  · rw [bitStreamToFI, bitStreamFromFI]
    split_ifs with h
    · have hm := h.choose_spec
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      have hch : h.choose = x := Option.some.inj (hm.resolve_left (by simp))
      rw [hch]; simp
    · exact absurd ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ h
  · rw [bitStreamToFI, bitStreamFromFI]
    split_ifs with h
    · have hm := h.choose_spec
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      have hch : h.choose = x := Option.some.inj (hm.resolve_left (by simp))
      rw [hch]
    · exact absurd ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ h
  · rw [bitStreamToFI, bitStreamFromFI]
    split_ifs with h
    · rcases h with ⟨y, hy⟩; simp at hy
    · rfl

private theorem bitStreamToFI_fromFI {m : ℕ} (w : Fin 2 × Finset (BitStarVertex m))
    (hw : (∃ x, w = (0, {some x}) ∨ w = (0, {none, some x}) ∨ w = (1, {none, some x})) ∨
      w = (1, {none})) :
    bitStreamToFI (bitStreamFromFI w) = w := by
  rcases hw with ⟨x, rfl | rfl | rfl⟩ | rfl
  · rw [bitStreamFromFI]
    split_ifs with h
    · have hch : h.choose = x := Option.some.inj (Finset.mem_singleton.mp h.choose_spec)
      rw [hch]; simp [bitStreamToFI]
    · exact absurd ⟨x, Finset.mem_singleton_self _⟩ h
  · rw [bitStreamFromFI]
    split_ifs with h
    · have hm := h.choose_spec
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      have hch : h.choose = x := Option.some.inj (hm.resolve_left (by simp))
      rw [hch]; simp [bitStreamToFI]
    · exact absurd ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ h
  · rw [bitStreamFromFI]
    split_ifs with h
    · have hm := h.choose_spec
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      have hch : h.choose = x := Option.some.inj (hm.resolve_left (by simp))
      rw [hch]; rfl
    · exact absurd ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ h
  · rw [bitStreamFromFI]
    split_ifs with h
    · rcases h with ⟨y, hy⟩; simp at hy
    · rfl

private theorem bitStar_face_cases {m : ℕ} {σ : Finset (BitStarVertex m)}
    (hσ : σ ∈ (bitStarComplex m).complex) :
    σ = {none} ∨ (∃ x : Fin m → Bool, σ = {some x}) ∨
      (∃ x : Fin m → Bool, σ = {none, some x}) := by
  obtain ⟨hne, x, hsub⟩ := hσ
  by_cases h0 : none ∈ σ <;> by_cases h1 : some x ∈ σ
  · right; right; refine ⟨x, Subset.antisymm hsub ?_⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · left
    apply Subset.antisymm _ (Finset.singleton_subset_iff.mpr h0)
    intro z hz
    have hz' := hsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact Finset.mem_singleton_self none
    · exact absurd hz h1
  · right; left; refine ⟨x, Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h1)⟩
    intro z hz
    have hz' := hsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact absurd hz h0
    · exact Finset.mem_singleton_self (some x)
  · obtain ⟨z, hz⟩ := hne
    have hz' := hsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl
    · exact absurd hz h0
    · exact absurd hz h1

private theorem fin2_eq_zero_or_one (p : Fin 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For every write-read pattern `P ∈ {IC, IAS, IIS}` and every `m ≥ 1`, `bitStreamProtocol m`
induces a carrier-preserving chromatic isomorphism `ProtocolMapIso P _ (bitStarComplex m) 1`. -/
theorem bitStreamProtocol_iso (P : WriteReadPattern) {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (ProtocolMapIso P (bitStreamProtocol m) (bitStarComplex m) 1) := by
  classical
  have hmap_sub : ∀ (sub : PreAbstractSimplicialComplex (BitStarVertex m))
      (hsub : sub ≤ (bitStarComplex m).complex)
      (τ : Finset (Fin 2 × BitStreamState m)),
      τ ∈ ((bitStreamProtocol m).protocolComplexOn P (bitStarComplex m) sub).complex →
        τ.image bitStreamToFI ∈
          (fiStep P ((bitStarComplex m).subcomplex sub hsub)).complex := by
    intro sub hsub τ hτ
    rw [IterProtocol.mem_protocolComplexOn_iff] at hτ
    obtain ⟨hne, σ, hσ_sub, hσ_I, scheds, hallows, hrun⟩ := hτ
    rw [mem_fiStep_iff]
    simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color]
    rcases bitStar_face_cases hσ_I with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨hne.image _, {none}, hσ_sub, fun q => if q = 1 then {1} else ∅, ?_, ?_⟩
      · simp only [Finset.image_singleton, color_bitStarComplex_none]
        exact solo_allows P 1
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz_run := hrun z hz
        have hrun_1 := bitStream_runPrefix_p1_only m scheds m le_rfl
        have hm0 : m ≠ 0 := by omega
        rw [IterProtocol.runFinal_eq] at hz_run
        rcases z with ⟨p, st⟩
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · dsimp only at hz_run; rw [hrun_1.1] at hz_run; cases hz_run
        · dsimp only at hz_run; rw [hrun_1.2] at hz_run
          simp only [hm0, decide_false, Option.some.injEq] at hz_run
          subst hz_run
          refine ⟨by simp [bitStreamToFI, color_bitStarComplex_none], ?_⟩
          ext v; rcases v with _ | y <;> simp [bitStreamToFI, color_bitStarComplex_none]
    · refine ⟨hne.image _, {some x}, hσ_sub, fun q => if q = 0 then {0} else ∅, ?_, ?_⟩
      · simp only [Finset.image_singleton, color_bitStarComplex_some]
        exact solo_allows P 0
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz_run := hrun z hz
        have hrun_0 := bitStream_runPrefix_p0_only m x scheds m le_rfl
        rw [IterProtocol.runFinal_eq] at hz_run
        rcases z with ⟨p, st⟩
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · dsimp only at hz_run; rw [hrun_0.1] at hz_run
          cases hz_run
          refine ⟨by simp [bitStreamToFI, color_bitStarComplex_some], ?_⟩
          ext v; rcases v with _ | y <;> simp [bitStreamToFI, color_bitStarComplex_some]
        · dsimp only at hz_run; rw [hrun_0.2] at hz_run; cases hz_run
    · have himg_col : ({none, some x} : Finset (BitStarVertex m)).image
          (bitStarComplex m).color = {0, 1} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        rcases fin2_eq_zero_or_one c with rfl | rfl
        · simp [color_bitStarComplex_some]
        · simp [color_bitStarComplex_none]
      have hrun_b := bitStream_runPrefix_both m x scheds m le_rfl
      let saw0 : Bool := decide (∃ j : Fin m, j.val < m ∧ (1 : Fin 2) ∈ scheds j 0)
      let all1 : Bool := decide (∀ j : Fin m, j.val < m → (0 : Fin 2) ∈ scheds j 1)
      let Sfin : Fin 2 → Finset (Fin 2) := fun p =>
        match p with
        | 0 => if saw0 then {0, 1} else {0}
        | 1 => if all1 then {0, 1} else {1}
      have hSfin : P.Allows ({0, 1} : Finset (Fin 2)) Sfin := by
        rw [allows_fin2_iff]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [Sfin]; split <;> simp
        · dsimp only [Sfin]; split <;> simp
        · by_cases hall : all1 = true
          · right; simp [Sfin, hall]
          · left
            have hnot : ¬ ∀ j : Fin m, j.val < m → (0 : Fin 2) ∈ scheds j 1 := by
              simpa [all1] using hall
            push Not at hnot
            obtain ⟨j, hj, h01⟩ := hnot
            have hallow_j := hallows j
            rw [himg_col, allows_fin2_iff] at hallow_j
            have h10 : (1 : Fin 2) ∈ scheds j 0 := hallow_j.2.2.resolve_right h01
            have hsaw : saw0 = true := decide_eq_true ⟨j, hj, h10⟩
            simp [Sfin, hsaw]
      refine ⟨hne.image _, {none, some x}, hσ_sub, Sfin, ?_, ?_⟩
      · simpa only [himg_col] using hSfin
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz_run := hrun z hz
        rw [IterProtocol.runFinal_eq] at hz_run
        rcases z with ⟨p, st⟩
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · dsimp only at hz_run; rw [hrun_b.1] at hz_run
          cases hz_run
          simp only [himg_col]
          change (bitStreamToFI (0, .p0 x saw0)).1 ∈ ({0, 1} : Finset (Fin 2)) ∧
            (bitStreamToFI (0, .p0 x saw0)).2 =
              ({none, some x} : Finset (BitStarVertex m)).filter
                (fun v => (bitStarComplex m).color v ∈ Sfin (bitStreamToFI (0, .p0 x saw0)).1)
          cases hsaw : saw0
          · refine ⟨by simp [bitStreamToFI], ?_⟩
            ext v
            simp only [bitStreamToFI, Sfin, hsaw, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            rcases v with _ | y <;> simp [color_bitStarComplex_none, color_bitStarComplex_some]
          · refine ⟨by simp [bitStreamToFI], ?_⟩
            ext v
            simp only [bitStreamToFI, Sfin, hsaw, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            rcases v with _ | y <;> simp [color_bitStarComplex_none, color_bitStarComplex_some]
        · dsimp only at hz_run; rw [hrun_b.2] at hz_run
          simp only [himg_col]
          by_cases hall : ∀ j : Fin m, j.val < m → (0 : Fin 2) ∈ scheds j 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), Option.some.injEq] at hz_run
            have hbits : (fun j : Fin m => if j.val < m then x j else false) = x := by
              funext j; simp [j.isLt]
            rw [hbits] at hz_run
            subst hz_run
            have hall1 : all1 = true := decide_eq_true hall
            refine ⟨by simp [bitStreamToFI], ?_⟩
            ext v
            simp only [bitStreamToFI, Sfin, hall1, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            rcases v with _ | y <;> simp [color_bitStarComplex_none, color_bitStarComplex_some]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), Option.some.injEq] at hz_run
            subst hz_run
            have hall1 : all1 = false := decide_eq_false hall
            refine ⟨by simp [bitStreamToFI], ?_⟩
            ext v
            simp only [bitStreamToFI, Sfin, hall1, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            rcases v with _ | y <;> simp [color_bitStarComplex_none, color_bitStarComplex_some]
  have hinv_sub : ∀ (sub : PreAbstractSimplicialComplex (BitStarVertex m))
      (hsub : sub ≤ (bitStarComplex m).complex)
      (τ : Finset (Fin 2 × Finset (BitStarVertex m))),
      τ ∈ (fiStep P ((bitStarComplex m).subcomplex sub hsub)).complex →
        τ.image bitStreamFromFI ∈
          ((bitStreamProtocol m).protocolComplexOn P (bitStarComplex m) sub).complex := by
    intro sub hsub τ hτ
    rw [mem_fiStep_iff] at hτ
    obtain ⟨hne, σ, hσ_sub, S, hS, hview⟩ := hτ
    simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color]
      at hσ_sub hS hview
    have hσ_I : σ ∈ (bitStarComplex m).complex := hsub hσ_sub
    rw [IterProtocol.mem_protocolComplexOn_iff]
    rcases bitStar_face_cases hσ_I with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨hne.image _, {none}, hσ_sub, hσ_I, fun _ => S, fun _ => hS, ?_⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hz_v := hview z hz
      rw [Finset.image_singleton, color_bitStarComplex_none, Finset.mem_singleton] at hz_v
      have hself : (1 : Fin 2) ∈ S 1 :=
        P.self_mem_of_allows hS (by simp [color_bitStarComplex_none])
      have hz_eq : z = (1, {none}) := Prod.ext hz_v.1 (by
        rw [hz_v.2, hz_v.1]; ext u; rcases u with _ | w <;> simp [color_bitStarComplex_none, hself])
      rw [hz_eq]
      have hm0 : m ≠ 0 := by omega
      have hrun_1 := (bitStream_runPrefix_p1_only m (fun _ => S) m le_rfl).2
      rw [bitStreamFromFI]
      split_ifs with h
      · rcases h with ⟨y, hy⟩; simp at hy
      · simp only [IterProtocol.runFinal_eq, hrun_1, hm0, decide_false]
    · refine ⟨hne.image _, {some x}, hσ_sub, hσ_I, fun _ => S, fun _ => hS, ?_⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hz_v := hview z hz
      rw [Finset.image_singleton, color_bitStarComplex_some, Finset.mem_singleton] at hz_v
      have hself : (0 : Fin 2) ∈ S 0 :=
        P.self_mem_of_allows hS (by simp [color_bitStarComplex_some])
      have hz_eq : z = (0, {some x}) := Prod.ext hz_v.1 (by
        rw [hz_v.2, hz_v.1]; ext u; rcases u with _ | w <;> simp [color_bitStarComplex_some, hself])
      rw [hz_eq]
      have hrun_0 := (bitStream_runPrefix_p0_only m x (fun _ => S) m le_rfl).1
      rw [bitStreamFromFI]
      split_ifs with h
      · have hch : h.choose = x := Option.some.inj (Finset.mem_singleton.mp h.choose_spec)
        rw [hch]
        simp [IterProtocol.runFinal_eq, hrun_0]
      · exact absurd ⟨x, Finset.mem_singleton_self _⟩ h
    · have himg_col : ({none, some x} : Finset (BitStarVertex m)).image
          (bitStarComplex m).color = {0, 1} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        fin_cases c
        · simp [color_bitStarComplex_some]
        · simp [color_bitStarComplex_none]
      have hS' := hS
      rw [himg_col, allows_fin2_iff] at hS'
      refine ⟨hne.image _, {none, some x}, hσ_sub, hσ_I, fun _ => S, fun _ => hS, ?_⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hz_v := hview z hz
      have hrun_b := bitStream_runPrefix_both m x (fun _ => S) m le_rfl
      rcases z with ⟨p, s⟩
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · dsimp only at hz_v
        have hs_eq : s = if (1 : Fin 2) ∈ S 0 then {none, some x} else {some x} := by
          rw [hz_v.2]
          split_ifs with h10 <;> (ext u; rcases u with _ | w <;>
            simp [h10, hS'.1, color_bitStarComplex_none, color_bitStarComplex_some])
        rw [hs_eq]
        by_cases h10 : (1 : Fin 2) ∈ S 0
        · simp only [h10, ↓reduceIte]
          rw [bitStreamFromFI]
          split_ifs with h
          · have hm' := h.choose_spec
            rw [Finset.mem_insert, Finset.mem_singleton] at hm'
            have hch : h.choose = x := Option.some.inj (hm'.resolve_left (by simp))
            have hexj : ∃ j : Fin m, j.val < m ∧ (1 : Fin 2) ∈ S 0 := ⟨⟨0, hm⟩, hm, h10⟩
            rw [hch, IterProtocol.runFinal_eq, hrun_b.1, decide_eq_true hexj]
            simp
          · exact absurd ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ h
        · simp only [h10, ↓reduceIte]
          rw [bitStreamFromFI]
          split_ifs with h
          · have hch : h.choose = x := Option.some.inj (Finset.mem_singleton.mp h.choose_spec)
            have hnexj : ¬ ∃ j : Fin m, j.val < m ∧ (1 : Fin 2) ∈ S 0 := fun ⟨_, _, h'⟩ => h10 h'
            rw [hch, IterProtocol.runFinal_eq, hrun_b.1, decide_eq_false hnexj]
            simp
          · exact absurd ⟨x, Finset.mem_singleton_self _⟩ h
      · dsimp only at hz_v
        have hs_eq : s = if (0 : Fin 2) ∈ S 1 then {none, some x} else {none} := by
          rw [hz_v.2]
          split_ifs with h01 <;> (ext u; rcases u with _ | w <;>
            simp [h01, hS'.2.1, color_bitStarComplex_none, color_bitStarComplex_some])
        rw [hs_eq]
        by_cases h01 : (0 : Fin 2) ∈ S 1
        · simp only [h01, ↓reduceIte]
          rw [bitStreamFromFI]
          split_ifs with h
          · have hm' := h.choose_spec
            rw [Finset.mem_insert, Finset.mem_singleton] at hm'
            have hch : h.choose = x := Option.some.inj (hm'.resolve_left (by simp))
            have hall : ∀ j : Fin m, j.val < m → (0 : Fin 2) ∈ S 1 := fun _ _ => h01
            have hbits : (fun j : Fin m => if j.val < m then x j else false) = x := by
              funext j; simp [j.isLt]
            rw [hch, IterProtocol.runFinal_eq, hrun_b.2,
              ite_eq_left_of_eq_true _ _ (eq_true hall), hbits]
          · exact absurd ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ h
        · simp only [h01, ↓reduceIte]
          rw [bitStreamFromFI]
          split_ifs with h
          · rcases h with ⟨y, hy⟩; simp at hy
          · have hnot : ¬ ∀ j : Fin m, j.val < m → (0 : Fin 2) ∈ S 1 :=
              fun h => h01 (h ⟨0, hm⟩ hm)
            rw [IterProtocol.runFinal_eq, hrun_b.2, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hleft_inv : ∀ v : Fin 2 × BitStreamState m,
      ((bitStreamProtocol m).protocolComplex P (bitStarComplex m)).IsVertex v →
        bitStreamFromFI (bitStreamToFI v) = v := by
    intro v hv
    rw [ChromaticComplex.isVertex_iff, IterProtocol.mem_protocolComplex_iff] at hv
    obtain ⟨-, σ, hσ, scheds, _, hrun⟩ := hv
    have hv_run := hrun v (Finset.mem_singleton_self v)
    rw [IterProtocol.runFinal_eq] at hv_run
    rcases bitStar_face_cases hσ with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have h1 := bitStream_runPrefix_p1_only m scheds m le_rfl
      have hm0 : m ≠ 0 := by omega
      rcases v with ⟨p, st⟩
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · dsimp only at hv_run; rw [h1.1] at hv_run; cases hv_run
      · dsimp only at hv_run; rw [h1.2] at hv_run
        simp only [hm0, decide_false, Option.some.injEq] at hv_run
        subst hv_run
        exact bitStreamFromFI_toFI _ (Or.inr rfl)
    · have h0 := bitStream_runPrefix_p0_only m x scheds m le_rfl
      rcases v with ⟨p, st⟩
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · dsimp only at hv_run; rw [h0.1] at hv_run; cases hv_run
        exact bitStreamFromFI_toFI _ (Or.inl ⟨x, Or.inl rfl⟩)
      · dsimp only at hv_run; rw [h0.2] at hv_run; cases hv_run
    · have hb := bitStream_runPrefix_both m x scheds m le_rfl
      rcases v with ⟨p, st⟩
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · dsimp only at hv_run; rw [hb.1] at hv_run; cases hv_run
        cases decide (∃ j : Fin m, j.val < m ∧ (1 : Fin 2) ∈ scheds j 0)
        · exact bitStreamFromFI_toFI _ (Or.inl ⟨x, Or.inl rfl⟩)
        · exact bitStreamFromFI_toFI _ (Or.inl ⟨x, Or.inr (Or.inl rfl)⟩)
      · dsimp only at hv_run; rw [hb.2] at hv_run
        by_cases hall : ∀ j : Fin m, j.val < m → (0 : Fin 2) ∈ scheds j 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), Option.some.injEq] at hv_run
          have hbits : (fun j : Fin m => if j.val < m then x j else false) = x := by
            funext j; simp [j.isLt]
          rw [hbits] at hv_run; subst hv_run
          exact bitStreamFromFI_toFI _ (Or.inl ⟨x, Or.inr (Or.inr rfl)⟩)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), Option.some.injEq] at hv_run
          subst hv_run
          exact bitStreamFromFI_toFI _ (Or.inr rfl)
  have hright_inv : ∀ w : Fin 2 × Finset (BitStarVertex m),
      (fiStep P (bitStarComplex m)).IsVertex w → bitStreamToFI (bitStreamFromFI w) = w := by
    intro w hw
    rw [ChromaticComplex.isVertex_iff, mem_fiStep_iff] at hw
    obtain ⟨-, σ, hσ, S, hS, hview⟩ := hw
    have hw_v := hview w (Finset.mem_singleton_self w)
    rcases bitStar_face_cases hσ with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [Finset.image_singleton, color_bitStarComplex_none, Finset.mem_singleton] at hw_v
      have hself : (1 : Fin 2) ∈ S 1 :=
        P.self_mem_of_allows hS (by simp [color_bitStarComplex_none])
      have hw_eq : w = (1, {none}) := Prod.ext hw_v.1 (by
        rw [hw_v.2, hw_v.1]; ext u; rcases u with _ | y <;> simp [color_bitStarComplex_none, hself])
      exact bitStreamToFI_fromFI w (Or.inr hw_eq)
    · rw [Finset.image_singleton, color_bitStarComplex_some, Finset.mem_singleton] at hw_v
      have hself : (0 : Fin 2) ∈ S 0 :=
        P.self_mem_of_allows hS (by simp [color_bitStarComplex_some])
      have hw_eq : w = (0, {some x}) := Prod.ext hw_v.1 (by
        rw [hw_v.2, hw_v.1]; ext u; rcases u with _ | y <;> simp [color_bitStarComplex_some, hself])
      exact bitStreamToFI_fromFI w (Or.inl ⟨x, Or.inl hw_eq⟩)
    · have himg_col : ({none, some x} : Finset (BitStarVertex m)).image
          (bitStarComplex m).color = {0, 1} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        rcases fin2_eq_zero_or_one c with rfl | rfl
        · simp [color_bitStarComplex_some]
        · simp [color_bitStarComplex_none]
      have hS' := hS
      rw [himg_col, allows_fin2_iff] at hS'
      rcases w with ⟨p, s⟩
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · dsimp only at hw_v
        by_cases h10 : (1 : Fin 2) ∈ S 0
        · have hs : s = {none, some x} := by
            rw [hw_v.2]; ext u; rcases u with _ | y <;>
              simp [h10, hS'.1, color_bitStarComplex_none, color_bitStarComplex_some]
          exact bitStreamToFI_fromFI (0, s) (Or.inl ⟨x, Or.inr (Or.inl (by rw [hs]))⟩)
        · have hs : s = {some x} := by
            rw [hw_v.2]; ext u; rcases u with _ | y <;>
              simp [h10, hS'.1, color_bitStarComplex_none, color_bitStarComplex_some]
          exact bitStreamToFI_fromFI (0, s) (Or.inl ⟨x, Or.inl (by rw [hs])⟩)
      · dsimp only at hw_v
        by_cases h01 : (0 : Fin 2) ∈ S 1
        · have hs : s = {none, some x} := by
            rw [hw_v.2]; ext u; rcases u with _ | y <;>
              simp [h01, hS'.2.1, color_bitStarComplex_none, color_bitStarComplex_some]
          exact bitStreamToFI_fromFI (1, s) (Or.inl ⟨x, Or.inr (Or.inr (by rw [hs]))⟩)
        · have hs : s = {none} := by
            rw [hw_v.2]; ext u; rcases u with _ | y <;>
              simp [h01, hS'.2.1, color_bitStarComplex_none, color_bitStarComplex_some]
          exact bitStreamToFI_fromFI (1, s) (Or.inr (by rw [hs]))
  have hsub_full : (bitStarComplex m).subcomplex (bitStarComplex m).complex le_rfl =
      bitStarComplex m := by
    ext τ <;> simp
  have hcol_to : ∀ v : Fin 2 × BitStreamState m,
      (bitStreamToFI v).1 = v.1 := by
    rintro ⟨p, st⟩
    fin_cases p <;> rcases st with ⟨x, b⟩ | ⟨b, x⟩ <;> cases b <;> rfl
  refine ⟨⟨⟨bitStreamToFI, bitStreamFromFI, hleft_inv, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro w hw
    rw [iterFIStep_succ, iterFIStep_zero] at hw
    exact hright_inv w hw
  · intro v _
    rw [iterFIStep_succ, fiStep_color, IterProtocol.protocolComplex_color]
    exact hcol_to v
  · intro τ hτ
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn] at hτ
    rw [iterFIStep_succ, iterFIStep_zero, ← hsub_full]
    exact hmap_sub (bitStarComplex m).complex le_rfl τ hτ
  · intro τ hτ
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn]
    rw [iterFIStep_succ, iterFIStep_zero, ← hsub_full] at hτ
    exact hinv_sub (bitStarComplex m).complex le_rfl τ hτ
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_zero]
    exact hmap_sub sub hsub τ hτ
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_zero] at hτ
    exact hinv_sub sub hsub τ hτ

private theorem bitStreamProtocol_soloState_p0 (m : ℕ) (x : Fin m → Bool) :
    ∀ (t : ℕ) (ht : t ≤ m),
      (bitStreamProtocol m).soloState (bitStarComplex m) (some x) t ht = .p0 x false
  | 0, _ => by rw [IterProtocol.soloState_zero]; rfl
  | t + 1, ht => by
    rw [IterProtocol.soloState_succ,
      bitStreamProtocol_soloState_p0 m x t (Nat.le_of_succ_le ht)]
    simp [bitStreamProtocol, color_bitStarComplex_some]

/-- For every `m ≥ 2`, no leaf `some x` of `bitStarComplex m` is distinguishable (even under raw
Definition 1) in any round `k : Fin m` of `bitStreamProtocol m`. -/
theorem bitStreamProtocol_leaf_not_distinguishable {m : ℕ} (hm : 2 ≤ m) (k : Fin m)
    (x : Fin m → Bool) :
    ¬ IsVertexDistinguishableRaw (bitStarComplex m)
      ((bitStreamProtocol m).soloEncode (bitStarComplex m) k) (some x) := by
  intro hdist
  have hex_other : ∃ k' : Fin m, k' ≠ k := by
    by_cases hk0 : k.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by
        have hval : (1 : ℕ) = k.val := congrArg Fin.val h
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by
        have hval : (0 : ℕ) = k.val := congrArg Fin.val h
        omega⟩
  obtain ⟨k', hk'⟩ := hex_other
  let x' : Fin m → Bool := Function.update x k' (!x k')
  have hx'ne : some x' ≠ some x := by
    intro h
    have hfun := Option.some.inj h
    have hval := congrFun hfun k'
    simp [x'] at hval
  have hω : (bitStreamProtocol m).soloEncode (bitStarComplex m) k (some x) =
      (bitStreamProtocol m).soloEncode (bitStarComplex m) k (some x') := by
    rw [IterProtocol.soloEncode_eq, IterProtocol.soloEncode_eq,
      bitStreamProtocol_soloState_p0, bitStreamProtocol_soloState_p0]
    simp only [bitStreamProtocol]
    have hupd : x' k = x k := Function.update_of_ne hk'.symm _ x
    rw [hupd]
  exact (isVertexDistinguishableRaw_iff.mp hdist).2 none
    ((bitStarComplex m).adj_symm (adj_bitStarComplex_hub_some m x))
    ⟨some x', hx'ne, adj_bitStarComplex_hub_some m x', hω, by
      simp [color_bitStarComplex_some]⟩

/-! ### Refutations of Theorem 1, Corollary 1, and Lemma 5 -/

/-- **Refutation of Theorem 1** (`theorem:encodings`, `main.tex:607-616`):
For every write-read pattern `P ∈ {IC, IAS, IIS}`, the `2`-round, `2`-bit protocol
`bitStreamProtocol 2` on `bitStarComplex 2` satisfies `ProtocolMapIso P A I 1` (and never writes
`⊥`), yet there is a face `σ ∈ I` that is not distinguishable in ANY round `k` — even under the
raw literal formula of Definition 1. -/
theorem refute_theorem_encodings (P : WriteReadPattern) :
    let I := bitStarComplex 2
    let A := bitStreamProtocol 2
    0 < 2 ∧ A.UsesAtMostBits 2 ∧ Nonempty (ProtocolMapIso P A I 1) ∧
    ∃ σ ∈ I.complex, ∀ k : Fin 2, ¬ IsFaceDistinguishableRaw I σ (A.soloEncode I k) ∧
      ¬ IsFaceDistinguishable I σ (A.soloEncode I k) := by
  refine ⟨by norm_num, bitStreamProtocol_usesAtMostBits 2 le_rfl,
    bitStreamProtocol_iso P (by norm_num),
    {none, some (fun _ => false)}, ⟨Finset.insert_nonempty _ _, fun _ => false, Subset.rfl⟩,
    fun k => ?_⟩
  have hraw : ¬ IsFaceDistinguishableRaw (bitStarComplex 2) {none, some (fun _ => false)}
      ((bitStreamProtocol 2).soloEncode (bitStarComplex 2) k) := fun h =>
    bitStreamProtocol_leaf_not_distinguishable le_rfl k (fun _ => false)
      (isFaceDistinguishableRaw_iff.mp h (some (fun _ => false))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact ⟨hraw, fun h => hraw (isFaceDistinguishable_imp_raw h)⟩

/-- **Refutation of Corollary 1** (`corollary:distset`, `main.tex:682-687`):
For every write-read pattern `P ∈ {IC, IAS, IIS}`, `bitStreamProtocol 2` on `bitStarComplex 2`
satisfies `ProtocolMapIso P A I 1`, yet `D(ω_A, I) ≠ I`. -/
theorem refute_corollary_distset (P : WriteReadPattern) :
    let I := bitStarComplex 2
    let A := bitStreamProtocol 2
    Nonempty (ProtocolMapIso P A I 1) ∧
    distinguishableSubcomplex (fun k => A.soloEncode I k) I ≠ I := by
  refine ⟨bitStreamProtocol_iso P (by norm_num), fun heq => ?_⟩
  obtain ⟨k, hk⟩ := distinguishableSubcomplex_eq_self_iff.mp heq {none, some (fun _ => false)}
    ⟨Finset.insert_nonempty _ _, fun _ => false, Subset.rfl⟩
  exact bitStreamProtocol_leaf_not_distinguishable le_rfl k (fun _ => false)
    (isVertexDistinguishable_iff.mp
      (isFaceDistinguishable_iff.mp hk (some (fun _ => false))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2

/-- **Refutation of Lemma 5** (`lemma:min_rounds`, `main.tex:717-732`):
For every write-read pattern `P ∈ {IC, IAS, IIS}`, the `6`-round, `2`-bit protocol
`bitStreamProtocol 6` on the `2`-process complex `bitStarComplex 6` (`deg(I, none) = 64`)
satisfies `ProtocolMapIso P A I 1`, yet `¬ (⌈64 / (2 * (2^2 - 1))⌉ ≤ 6)` (since the ceiling
equals `11 > 6`). -/
theorem refute_lemma_min_rounds (P : WriteReadPattern) :
    let I := bitStarComplex 6
    let A := bitStreamProtocol 6
    A.UsesAtMostBits 2 ∧ Nonempty (ProtocolMapIso P A I 1) ∧
    ¬ Nat.ceil ((I.deg none : ℝ) /
      ((Fintype.card (Fin 2) : ℝ) * ((2 ^ 2 - 1 : ℕ) : ℝ))) ≤ 6 := by
  refine ⟨bitStreamProtocol_usesAtMostBits 6 le_rfl,
    bitStreamProtocol_iso P (by norm_num), ?_⟩
  rw [deg_bitStarComplex_hub 6, Fintype.card_fin]
  have hlt : (6 : ℝ) < ((2 ^ 6 : ℕ) : ℝ) / ((2 : ℝ) * ((2 ^ 2 - 1 : ℕ) : ℝ)) := by norm_num
  exact not_le_of_gt (Nat.lt_ceil.mpr hlt)


end Papers.arxiv_2509_13157
