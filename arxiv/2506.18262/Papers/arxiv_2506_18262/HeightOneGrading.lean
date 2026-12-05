module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.HeightOneKeyLemma
public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.Algebra.Lie.GeneralLinear.ExteriorPower
public import TauCeti.Algebra.Lie.GeneralLinear.Uniqueness
public import TauCeti.Algebra.Lie.Schur

import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Submodule.Atom

/-!
# Exterior-Power Representations, Smoothness, and Euler Grading of `F(P_0, M)`

This module develops Parts 1–2 of the height-one tensor-module structure from Section 5 of
`arXiv:2506.18262` (`smooth-module-over-Witt-algebra-1-23.tex`)
under standard Lean axioms:

1. **Irreducibility and `\eqref{Impo-Isomorphism}` (L646–653)**: for `k ≤ n`, `⋀[K]^k (Fin n → K)`
   is an irreducible `gl_n(K)`-module isomorphic to
   `TauCeti.glIrreducible n (exteriorPower.fundamentalWeight k n)` (`V(δ_k, k)`).
2. **Smoothness, Euler grading, and unique maximal submodule of `F(P_0, M)`**: every tensor module
   `F(P_0, M)` is smooth over `W_n^+` of height `≤ 1` (for nontrivial `M`), decomposes into
   degree-`m` pieces `coPolyGrade K σ M m` that are distinct eigenspaces of `wittEuler K σ` when
   `1 : gl_σ(K)` acts by a scalar, and has a unique maximal submodule when `M` is irreducible.

## Main declarations

* `Papers.arxiv_2506_18262.isIrreducible_exteriorPower`
* `Papers.arxiv_2506_18262.exteriorPowerEquivGlIrreducible`
* `Papers.arxiv_2506_18262.instIsSmoothWittModuleWittTensorCoPoly`
* `Papers.arxiv_2506_18262.wittHeight_wittTensorCoPoly_le_one`
* `Papers.arxiv_2506_18262.coPolyGrade`, `Papers.arxiv_2506_18262.coPolyGradeProj`
* `Papers.arxiv_2506_18262.coPolyGradeProj_mem_of_mem_lieSubmodule`
* `Papers.arxiv_2506_18262.maximalSubmoduleWittTensorCoPoly`
* `Papers.arxiv_2506_18262.isCoatom_maximalSubmoduleWittTensorCoPoly`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial
open scoped exteriorPower

/-! ## Part 1: Irreducibility of exterior powers and `\eqref{Impo-Isomorphism}` (L646–653) -/

section ExteriorPowerIrreducible

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lie_single_basisWedge_swap {K : Type*} [CommRing K] {n : ℕ} {k : ℕ}
    (S : Finset (Fin n)) (hS : S.card = k) {a b : Fin n} (ha : a ∉ S) (hb : b ∈ S) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ⁅Matrix.single a b (1 : K), exteriorPower.basisWedge K S hS⁆ =
        ε • exteriorPower.basisWedge K (insert a (S.erase b))
          (by rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hb]; have := Finset.card_pos.mpr ⟨b, hb⟩; omega) := by
  classical
  let T : Finset (Fin n) := insert a (S.erase b)
  have haE : a ∉ S.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
  have hT : T.card = k := by
    rw [Finset.card_insert_of_notMem haE, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  rw [exteriorPower.basisWedge_eq_ιMulti, exteriorPower.gl_lie_def,
    exteriorPower.glLieMap_apply_ιMulti]
  simp only [Matrix.single_mulVec_eq, Pi.single_apply, one_mul, ite_smul, one_smul, zero_smul,
    eq_comm]
  obtain ⟨k₀, hk₀⟩ := (S.range_orderEmbOfFin hS).ge (Finset.mem_coe.2 hb)
  have hsum : (∑ i : Fin k, exteriorPower.ιMulti K k
      (Function.update (fun j ↦ (Pi.single (S.orderEmbOfFin hS j) (1 : K) : Fin n → K)) i
        (if b = S.orderEmbOfFin hS i then (Pi.single a (1 : K) : Fin n → K) else 0))) =
      exteriorPower.ιMulti K k
        (Function.update (fun j ↦ (Pi.single (S.orderEmbOfFin hS j) (1 : K) : Fin n → K)) k₀
          (Pi.single a (1 : K) : Fin n → K)) := by
    rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left hk₀.symm]
    · intro i _ hik
      have hne : ¬ b = S.orderEmbOfFin hS i := fun h ↦
        hik ((S.orderEmbOfFin hS).injective (hk₀.trans h)).symm
      rw [ite_eq_right hne]
      exact (exteriorPower.ιMulti K k).map_update_zero _ _
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum]
  let f : Fin k → Fin n := Function.update (fun j ↦ S.orderEmbOfFin hS j) k₀ a
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = k₀
    · by_cases hj : j = k₀
      · exact hi.trans hj.symm
      · exfalso
        have : a = S.orderEmbOfFin hS j := by
          simpa [f, hi, Function.update_self, Function.update_of_ne hj] using hij
        exact ha (this ▸ Finset.orderEmbOfFin_mem S hS j)
    · by_cases hj : j = k₀
      · exfalso
        have : S.orderEmbOfFin hS i = a := by
          simpa [f, hj, Function.update_self, Function.update_of_ne hi] using hij
        exact ha (this ▸ Finset.orderEmbOfFin_mem S hS i)
      · have : S.orderEmbOfFin hS i = S.orderEmbOfFin hS j := by
          simpa [f, Function.update_of_ne hi, Function.update_of_ne hj] using hij
        exact (S.orderEmbOfFin hS).injective this
  have hf_mem : ∀ i : Fin k, f i ∈ T := fun i ↦ by
    by_cases hi : i = k₀
    · simp [f, hi, T]
    · simp only [f, Function.update_of_ne hi, T, Finset.mem_insert, Finset.mem_erase]
      refine Or.inr ⟨fun h ↦ hi ((S.orderEmbOfFin hS).injective (h.trans hk₀.symm)),
        Finset.orderEmbOfFin_mem S hS i⟩
  let g : Fin k → Fin k := fun i ↦
    ((T.orderIsoOfFin hT).symm ⟨f i, hf_mem i⟩)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hval := congrArg (fun x ↦ ((T.orderIsoOfFin hT) x : Fin n)) hij
    simp only [g, OrderIso.apply_symm_apply] at hval
    exact hf_inj hval
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hcomp : (fun i : Fin k ↦ (Pi.single (T.orderEmbOfFin hT (σ i)) (1 : K) : Fin n → K)) =
      Function.update (fun j ↦ (Pi.single (S.orderEmbOfFin hS j) (1 : K) : Fin n → K)) k₀
        (Pi.single a (1 : K) : Fin n → K) := by
    funext i
    have hσi : T.orderEmbOfFin hT (σ i) = f i := by
      change ((T.orderIsoOfFin hT) ((T.orderIsoOfFin hT).symm ⟨f i, hf_mem i⟩) : Fin n) = f i
      simp
    rw [hσi]
    by_cases hi : i = k₀
    · simp [f, hi]
    · simp [f, Function.update_of_ne hi]
  rw [← hcomp]
  have hperm := (exteriorPower.ιMulti K k).map_perm
    (fun j : Fin k ↦ (Pi.single (T.orderEmbOfFin hT j) (1 : K) : Fin n → K)) σ
  rw [← exteriorPower.basisWedge_eq_ιMulti T hT] at hperm
  refine ⟨(Equiv.Perm.sign σ : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · simpa [Units.smul_def, Function.comp_def] using hperm.symm

/-- For every `k ≤ n` and field `K`, the `k`-th exterior power `⋀[K]^k (Fin n → K)` is an
irreducible `gl_n(K)`-module. -/
theorem isIrreducible_exteriorPower (K : Type*) [Field K] (n k : ℕ) (hk : k ≤ n) :
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (⋀[K]^k (Fin n → K)) := by
  classical
  let b := (Pi.basisFun K (Fin n)).exteriorPower k
  have hb_eq : ∀ s : Set.powersetCard (Fin n) k,
      b s = exteriorPower.basisWedge K s.1 s.2 := fun s ↦ by
    change ((Pi.basisFun K (Fin n)).exteriorPower k) s = _
    rw [exteriorPower.basis_apply]
    exact (exteriorPower.basisWedge_eq_ιMulti_family s.1 s.2).symm
  have hnt : Nontrivial (⋀[K]^k (Fin n → K)) :=
    ⟨⟨exteriorPower.firstBasisWedge (K := K) k n hk, 0,
      exteriorPower.firstBasisWedge_ne_zero k n hk⟩⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    rw [eq_top_iff]
    have hex_ne : ∃ w ∈ W, w ≠ 0 := by
      by_contra h
      push Not at h
      exact hW (le_antisymm (fun x hx ↦ by rw [LieSubmodule.mem_bot]; exact h x hx) bot_le)
    obtain ⟨w, hwW, hwne⟩ := hex_ne
    have hrepr_ne : b.repr w ≠ 0 := fun h0 ↦ hwne (b.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
    have hcoeff_ne : b.repr w s₀ ≠ 0 := Finsupp.mem_support_iff.mp hs₀
    -- Project `w` onto `basisWedge K s₀.1 s₀.2` using `E_{ii}` (`i ∈ s₀`) and `1 - E_{ii}`.
    have hproj : ∀ (U : Finset (Fin n)),
        (∑ s ∈ (b.repr w).support.filter (fun s ↦ ∀ i ∈ U, i ∈ s.1 ↔ i ∈ s₀.1),
          b.repr w s • exteriorPower.basisWedge K s.1 s.2) ∈ W := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        have hsum : (∑ s ∈ (b.repr w).support, b.repr w s • exteriorPower.basisWedge K s.1 s.2) =
            w := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum, hb_eq] using
            b.linearCombination_repr w
        simpa [hsum] using hwW
      | insert a U ha ih =>
        let F := (b.repr w).support.filter (fun s ↦ ∀ i ∈ U, i ∈ s.1 ↔ i ∈ s₀.1)
        let v := ∑ s ∈ F, b.repr w s • exteriorPower.basisWedge K s.1 s.2
        have hvW : v ∈ W := ih
        have hact : ⁅Matrix.single a a (1 : K), v⁆ =
            ∑ s ∈ F.filter (fun s ↦ a ∈ s.1),
              b.repr w s • exteriorPower.basisWedge K s.1 s.2 := by
          dsimp only [v]
          rw [lie_sum, Finset.sum_filter (s := F)]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hcard : s.1.card = k := s.2
          rw [lie_smul, exteriorPower.lie_single_self_basisWedge (K := K) s.1 hcard a]
          by_cases has : a ∈ s.1
          · rw [ite_eq_left has, ite_eq_left has, one_smul]
          · rw [ite_eq_right has, ite_eq_right has, zero_smul, smul_zero]
        have hactW : (∑ s ∈ F.filter (fun s ↦ a ∈ s.1),
            b.repr w s • exteriorPower.basisWedge K s.1 s.2) ∈ W := hact ▸ W.lie_mem hvW
        have hF_split : (b.repr w).support.filter (fun s ↦ ∀ i ∈ insert a U, i ∈ s.1 ↔ i ∈ s₀.1) =
            if a ∈ s₀.1 then F.filter (fun s ↦ a ∈ s.1) else F.filter (fun s ↦ a ∉ s.1) := by
          ext s
          by_cases ha0 : a ∈ s₀.1
          · rw [ite_eq_left ha0]
            simp only [F, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, ha0, iff_true]
            tauto
          · rw [ite_eq_right ha0]
            simp only [F, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, ha0, iff_false]
            tauto
        rw [hF_split]
        by_cases ha0 : a ∈ s₀.1
        · rw [ite_eq_left ha0]; exact hactW
        · rw [ite_eq_right ha0]
          have hsub : v - (∑ s ∈ F.filter (fun s ↦ a ∈ s.1),
              b.repr w s • exteriorPower.basisWedge K s.1 s.2) =
              ∑ s ∈ F.filter (fun s ↦ a ∉ s.1),
                b.repr w s • exteriorPower.basisWedge K s.1 s.2 := by
            rw [sub_eq_iff_eq_add, add_comm]
            exact (Finset.sum_filter_add_sum_filter_not F (fun s ↦ a ∈ s.1) _).symm
          exact hsub ▸ W.sub_mem hvW hactW
    have hs₀_mem : exteriorPower.basisWedge K s₀.1 s₀.2 ∈ W := by
      have hU := hproj Finset.univ
      have hfilt : (b.repr w).support.filter
          (fun s ↦ ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∈ s.1 ↔ i ∈ s₀.1) = {s₀} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_implies, Finset.mem_singleton]
        constructor
        · intro ⟨_, heq⟩
          exact Subtype.ext (Finset.ext heq)
        · rintro rfl; exact ⟨hs₀, fun _ ↦ Iff.rfl⟩
      rw [hfilt, Finset.sum_singleton] at hU
      have hsmul := W.smul_mem (b.repr w s₀)⁻¹ hU
      rwa [inv_smul_smul₀ hcoeff_ne] at hsmul
    -- Reach every `s : Set.powersetCard (Fin n) k` from `s₀` by induction on `(s.1 \ s₀.1).card`.
    have hall : ∀ (d : ℕ) (s : Set.powersetCard (Fin n) k),
        (s.1 \ s₀.1).card = d → exteriorPower.basisWedge K s.1 s.2 ∈ W := by
      intro d
      induction d with
      | zero =>
        intro s hd
        have hsub : s.1 ⊆ s₀.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
        have heq : s.1 = s₀.1 := Finset.eq_of_subset_of_card_le hsub (by rw [s.2, s₀.2])
        have hse : s = s₀ := Subtype.ext heq
        subst hse; exact hs₀_mem
      | succ d ih =>
        intro s hd
        have hdiff_ne : (s.1 \ s₀.1).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hdiff_ne
        rw [Finset.mem_sdiff] at ha
        have hdiff2_ne : (s₀.1 \ s.1).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          have heq : s₀.1 = s.1 := Finset.eq_of_subset_of_card_le h (by rw [s.2, s₀.2])
          exact ha.2 (heq ▸ ha.1)
        obtain ⟨b', hb'⟩ := hdiff2_ne
        rw [Finset.mem_sdiff] at hb'
        let tFin : Finset (Fin n) := insert b' (s.1.erase a)
        have hb'E : b' ∉ s.1.erase a := fun h ↦ hb'.2 (Finset.mem_of_mem_erase h)
        have ht_card : tFin.card = k := by
          rw [Finset.card_insert_of_notMem hb'E, Finset.card_erase_of_mem ha.1, s.2]
          have hpos : 0 < k := s.2 ▸ Finset.card_pos.mpr ⟨a, ha.1⟩
          omega
        let t : Set.powersetCard (Fin n) k := ⟨tFin, ht_card⟩
        have htd : (t.1 \ s₀.1).card = d := by
          have hsdiff : t.1 \ s₀.1 = (s.1 \ s₀.1).erase a := by
            ext x
            simp only [t, tFin, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxa, hxs⟩, hx0⟩
              · exact absurd hb'.1 hx0
              · exact ⟨hxa, hxs, hx0⟩
            · rintro ⟨hxa, hxs, hx0⟩
              exact ⟨Or.inr ⟨hxa, hxs⟩, hx0⟩
          rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), hd]
          omega
        have htW : exteriorPower.basisWedge K t.1 t.2 ∈ W := ih t htd
        have ha_not_t : a ∉ t.1 := by
          simp only [t, tFin, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          refine ⟨fun hab ↦ ha.2 (hab ▸ hb'.1), fun h _ ↦ h rfl⟩
        have hb'_mem_t : b' ∈ t.1 := Finset.mem_insert_self b' _
        obtain ⟨ε, hε, hswap⟩ := lie_single_basisWedge_swap (K := K) t.1 t.2 ha_not_t hb'_mem_t
        have hback : insert a (t.1.erase b') = s.1 := by
          ext x
          simp only [t, tFin, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxb, rfl | ⟨_, hxs⟩⟩)
            · exact ha.1
            · exact absurd rfl hxb
            · exact hxs
          · intro hxs
            by_cases hxa : x = a
            · exact Or.inl hxa
            · refine Or.inr ⟨fun hxb ↦ hb'.2 (hxb ▸ hxs), Or.inr ⟨hxa, hxs⟩⟩
        have hbw_eq : ∀ {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.card = k) (h₂ : S₂.card = k),
            S₁ = S₂ → exteriorPower.basisWedge K S₁ h₁ = exteriorPower.basisWedge K S₂ h₂ := by
          rintro S₁ _ h₁ h₂ rfl; rfl
        have hmem_swap : ε • exteriorPower.basisWedge K s.1 s.2 ∈ W := by
          have hlie := W.lie_mem (x := Matrix.single a b' (1 : K)) htW
          rw [hswap, hbw_eq _ s.2 hback] at hlie
          exact hlie
        rcases hε with rfl | rfl
        · simpa using hmem_swap
        · simpa using W.neg_mem hmem_swap
    intro x _
    have hx_eq : x = ∑ s ∈ (b.repr x).support,
        b.repr x s • exteriorPower.basisWedge K s.1 s.2 := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, hb_eq] using
        (b.linearCombination_repr x).symm
    rw [hx_eq]
    exact W.sum_mem fun s _ ↦ W.smul_mem (b.repr x s) (hall (s.1 \ s₀.1).card s rfl)

/-- **Equation `\eqref{Impo-Isomorphism}` (L651–653)**: over any characteristic-zero field `K` and
`k ≤ n`, the `k`-th exterior power `⋀[K]^k (Fin n → K)` is isomorphic as a `gl_n(K)`-module to
`TauCeti.glIrreducible n (exteriorPower.fundamentalWeight k n)` (`V(δ_k, k)`). -/
def exteriorPowerEquivGlIrreducible (K : Type*) [Field K] [CharZero K] (n k : ℕ) (hk : k ≤ n) :
    (⋀[K]^k (Fin n → K)) ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
      TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) k n) :=
  let _ := isIrreducible_exteriorPower K n k hk
  let _ := TauCeti.isIrreducible_glIrreducible
    (exteriorPower.isGlDominantIntegral_fundamentalWeight (K := K) k n)
  let hhw : TauCeti.IsGlHighestWeightVector (exteriorPower.fundamentalWeight (K := K) k n)
      (exteriorPower.firstBasisWedge (K := K) k n hk) :=
    exteriorPower.isGlHighestWeightVector_firstBasisWedge (K := K) k n hk
  TauCeti.lieModuleEquivOfIsGlHighestWeightVector hhw
    (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator
      (exteriorPower.isGlDominantIntegral_fundamentalWeight (K := K) k n))

theorem exteriorPowerEquivGlIrreducible_firstBasisWedge (K : Type*) [Field K] [CharZero K]
    (n k : ℕ) (hk : k ≤ n) :
    exteriorPowerEquivGlIrreducible K n k hk (exteriorPower.firstBasisWedge (K := K) k n hk) =
      TauCeti.glIrreducibleGenerator n (exteriorPower.fundamentalWeight (K := K) k n) := by
  let _ := isIrreducible_exteriorPower K n k hk
  let _ := TauCeti.isIrreducible_glIrreducible
    (exteriorPower.isGlDominantIntegral_fundamentalWeight (K := K) k n)
  let hhw : TauCeti.IsGlHighestWeightVector (exteriorPower.fundamentalWeight (K := K) k n)
      (exteriorPower.firstBasisWedge (K := K) k n hk) :=
    exteriorPower.isGlHighestWeightVector_firstBasisWedge (K := K) k n hk
  exact TauCeti.lieModuleEquivOfIsGlHighestWeightVector_apply hhw
    (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator
      (exteriorPower.isGlDominantIntegral_fundamentalWeight (K := K) k n))

end ExteriorPowerIrreducible

/-! ## Part 2: Smoothness, Euler grading, and unique maximal submodule of `F(P_0, M)` -/

section SmoothAndGrading

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every `W_n^+`-tensor module `F(P_0, M)` is smooth. -/
instance instIsSmoothWittModuleWittTensorCoPoly (K σ M : Type*) [Field K] [Fintype σ]
    [DecidableEq σ] [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] :
    IsSmoothWittModule K σ (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) := by
  rw [isSmoothWittModule_iff_wittGe]
  have hmon : ∀ (β : σ →₀ ℕ) (m : M),
      ∀ D ∈ wittGe K σ ((β.degree + 1 : ℕ) : ℤ),
        ⁅D, (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) m :
          WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)⁆ = 0 := by
    intro β m D hD
    conv_lhs => rw [← (derivationBasis K σ).linearCombination_repr D]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_lie]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases p with ⟨α, j⟩
    rw [derivationBasis_apply, smul_lie]
    have hcoeff_ne : (D (X j)).coeff α ≠ 0 := by
      simpa only [Finsupp.mem_support_iff, derivationBasis_repr_apply] using hp
    have hdeg_ge : β.degree + 2 ≤ α.degree := by
      by_contra hlt
      exact hcoeff_ne (((mem_wittGe_iff K σ).mp hD) j α (by omega))
    have hdeg_add : ∀ γ₁ γ₂ : σ →₀ ℕ, (γ₁ + γ₂).degree = γ₁.degree + γ₂.degree := fun γ₁ γ₂ ↦ by
      have hsum_univ : ∀ γ : σ →₀ ℕ, γ.degree = ∑ x : σ, γ x := fun γ ↦ by
        simp only [Finsupp.degree]
        exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
          Finsupp.notMem_support_iff.mp hx
      rw [hsum_univ, hsum_univ, hsum_univ, ← Finset.sum_add_distrib]
      rfl
    have hdeg_mono : ∀ γ₁ γ₂ : σ →₀ ℕ, γ₁ ≤ γ₂ → γ₁.degree ≤ γ₂.degree := fun γ₁ γ₂ hle ↦ by
      simp only [Finsupp.degree]
      calc ∑ x ∈ γ₁.support, γ₁ x
          ≤ ∑ x ∈ γ₁.support, γ₂ x := Finset.sum_le_sum fun x _ ↦ hle x
        _ ≤ ∑ x ∈ Finset.univ, γ₂ x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = ∑ x ∈ γ₂.support, γ₂ x :=
            (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
              Finsupp.notMem_support_iff.mp hx).symm
    have h1 : (WeylAlgebra.XMonomial K α * WeylAlgebra.D K j) •
        WeylAlgebra.CoPolyModule.dMonomial K β = 0 := by
      rw [mul_smul, WeylAlgebra.CoPolyModule.D_smul_dMonomial,
        WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial, ite_eq_right_iff]
      intro hle
      have hdeg_le := hdeg_mono α (β + Finsupp.single j 1) hle
      rw [hdeg_add, Finsupp.degree_single] at hdeg_le
      omega
    have h2 : ∀ i : σ, WeylAlgebra.ofMvPolynomialX K σ (pderiv i (monomial α (1 : K))) •
        WeylAlgebra.CoPolyModule.dMonomial K β = 0 := fun i ↦ by
      by_cases hαi : α i = 0
      · simp [pderiv_monomial, hαi]
      · have hnotle : ¬ α - Finsupp.single i 1 ≤ β := by
          intro hle
          have hsub_add := Finsupp.sub_add_single_one_cancel hαi
          have hdeg_sub : (α - Finsupp.single i 1).degree + 1 = α.degree := by
            have := congrArg Finsupp.degree hsub_add
            simpa only [hdeg_add, Finsupp.degree_single] using this
          have hdeg_le := hdeg_mono (α - Finsupp.single i 1) β hle
          omega
        rw [pderiv_monomial, one_mul, WeylAlgebra.ofMvPolynomialX_monomial, smul_assoc,
          WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial, ite_eq_right hnotle, smul_zero]
    have hzero : ⁅derivationMonomial K α j,
        (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) m :
          WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)⁆ = 0 := by
      rw [WittTensorModule.lie_derivationMonomial_tmul, h1, WittTensorModule.tmul_zero_left,
        zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [h2 i, WittTensorModule.tmul_zero_left]
    rw [hzero, smul_zero]
  intro w
  let g := (coPolyFinsuppEquiv K σ M).symm w
  have hw_eq : w = ∑ β ∈ g.support,
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
    have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
    conv_lhs => rw [← (coPolyFinsuppEquiv K σ M).apply_symm_apply w]
    change coPolyFinsuppEquiv K σ M g = _
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K σ M β (g β)
  refine ⟨g.support.sup Finsupp.degree + 1, fun D hD ↦ ?_⟩
  rw [hw_eq, lie_sum]
  refine Finset.sum_eq_zero fun β hβ ↦ hmon β (g β) D ?_
  have hle : β.degree ≤ g.support.sup Finsupp.degree := Finset.le_sup hβ
  exact wittGe_antitone K σ (Int.ofNat_le.mpr (by omega)) hD

/-- Every vector `\overline{1} ⊗ m` in `F(P_0, M)` is annihilated by `wittGe K σ 1`. -/
theorem tmul_gen_mem_wittAnnSubmodule_one {K σ M : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] (m : M) :
    (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m :
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈
      wittAnnSubmodule K σ (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) 1 := by
  rw [mem_wittAnnSubmodule_iff]
  intro D hD
  conv_lhs => rw [← (derivationBasis K σ).linearCombination_repr D]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_lie]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases p with ⟨α, j⟩
  rw [derivationBasis_apply, smul_lie]
  have hcoeff_ne : (D (X j)).coeff α ≠ 0 := by
    simpa only [Finsupp.mem_support_iff, derivationBasis_repr_apply] using hp
  have hdeg2 : 2 ≤ α.degree := by
    by_contra hlt
    exact hcoeff_ne (((mem_wittGe_iff K σ).mp hD) j α (by omega))
  have hzero : ⁅derivationMonomial K α j,
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m :
        WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)⁆ = 0 := by
    rw [WittTensorModule.lie_derivationMonomial_tmul]
    have h1 : (WeylAlgebra.XMonomial K α * WeylAlgebra.D K j) •
        WeylAlgebra.CoPolyModule.gen K σ = 0 := by
      rw [mul_smul, ← WeylAlgebra.CoPolyModule.dMonomial_zero,
        WeylAlgebra.CoPolyModule.D_smul_dMonomial, zero_add,
        WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial, ite_eq_right_iff]
      intro hle
      have hdeg_le : α.degree ≤ (Finsupp.single j 1 : σ →₀ ℕ).degree := by
        simp only [Finsupp.degree]
        calc ∑ x ∈ α.support, α x
            ≤ ∑ x ∈ α.support, (Finsupp.single j 1 : σ →₀ ℕ) x :=
              Finset.sum_le_sum fun x _ ↦ hle x
          _ ≤ ∑ x ∈ Finset.univ, (Finsupp.single j 1 : σ →₀ ℕ) x :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ = ∑ x ∈ (Finsupp.single j 1 : σ →₀ ℕ).support, (Finsupp.single j 1 : σ →₀ ℕ) x :=
              (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
                Finsupp.notMem_support_iff.mp hx).symm
      rw [Finsupp.degree_single] at hdeg_le
      omega
    rw [h1, WittTensorModule.tmul_zero_left, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hαi : α i = 0
    · simp [pderiv_monomial, hαi]
    · have hnotle : ¬ α - Finsupp.single i 1 ≤ 0 := fun hle ↦ by
        have h0 : α - Finsupp.single i 1 = 0 := le_antisymm hle zero_le
        have hsum := Finsupp.sub_add_single_one_cancel hαi
        rw [h0, zero_add] at hsum
        rw [← hsum, Finsupp.degree_single] at hdeg2
        omega
      rw [pderiv_monomial, one_mul, WeylAlgebra.ofMvPolynomialX_monomial, smul_assoc,
        ← WeylAlgebra.CoPolyModule.dMonomial_zero,
        WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial, ite_eq_right hnotle, smul_zero,
        WittTensorModule.tmul_zero_left]
  rw [hzero, smul_zero]

/-- For nontrivial `M`, `F(P_0, M)` is nontrivial. -/
theorem nontrivial_wittTensorCoPoly (K σ M : Type*) [Field K] [AddCommGroup M] [Module K M]
    [Nontrivial M] :
    Nontrivial (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine ⟨⟨WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m, 0, fun h ↦ hm ?_⟩⟩
  refine tmulSlice_injective (K := K) (σ := σ) (M := M)
    (WeylAlgebra.CoPolyModule.gen_ne_zero K σ) ?_
  rw [tmulSlice_apply, map_zero]
  exact h

/-- For nontrivial `M`, `F(P_0, M)` has `wittHeight ≤ 1`. -/
theorem wittHeight_wittTensorCoPoly_le_one (K σ M : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] [Nontrivial M]
    [Nontrivial (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)] :
    wittHeight K σ (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ≤ 1 := by
  rw [wittHeight_le_iff]
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  intro hbot
  have hmem := tmul_gen_mem_wittAnnSubmodule_one (K := K) (σ := σ) m
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hm (tmulSlice_injective (K := K) (σ := σ) (M := M)
    (WeylAlgebra.CoPolyModule.gen_ne_zero K σ) (by rw [tmulSlice_apply, map_zero]; exact hmem))

/-- Helper equating `coPolyCoeff` with the coordinate of `(coPolyFinsuppEquiv K σ M).symm`. -/
theorem coPolyCoeff_eq_finsuppEquiv_symm {K σ M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] (α : σ →₀ ℕ) (w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) :
    coPolyCoeff K σ M α w = (coPolyFinsuppEquiv K σ M).symm w α := by
  rw [coPolyCoeff_def]
  rfl

/-- The degree-`m` homogeneous subspace `F_m` of `F(P_0, M)`, consisting of elements whose
`coPolyCoeff α` vanishes for all `α` with `α.degree ≠ m`. -/
def coPolyGrade (K σ M : Type*) [CommRing K] [AddCommGroup M] [Module K M] (m : ℕ) :
    Submodule K (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) where
  carrier := { w | ∀ α : σ →₀ ℕ, α.degree ≠ m → coPolyCoeff K σ M α w = 0 }
  add_mem' ha hb α hα := by rw [map_add, ha α hα, hb α hα, add_zero]
  zero_mem' α _ := map_zero _
  smul_mem' c _ hx α hα := by rw [map_smul, hx α hα, smul_zero]

@[simp, grind =]
theorem mem_coPolyGrade_iff {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {m : ℕ}
    {w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M} :
    w ∈ coPolyGrade K σ M m ↔ ∀ α : σ →₀ ℕ, α.degree ≠ m → coPolyCoeff K σ M α w = 0 := by
  rfl

theorem tmul_dMonomial_mem_coPolyGrade {K σ M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] {α : σ →₀ ℕ} {m : ℕ} (hα : α.degree = m) (v : M) :
    (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K α) v :
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ coPolyGrade K σ M m := by
  classical
  intro β hβ
  rw [coPolyCoeff_tmul_dMonomial]
  exact ite_eq_right fun h : α = β ↦ hβ (h ▸ hα)

/-- Projection onto the degree-`m` homogeneous component of `F(P_0, M)`. -/
def coPolyGradeProj (K σ M : Type*) [CommRing K] [AddCommGroup M] [Module K M] (m : ℕ) :
    Module.End K (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) :=
  let filt : ((σ →₀ ℕ) →₀ M) →ₗ[K] ((σ →₀ ℕ) →₀ M) :=
    { toFun := Finsupp.filter fun α : σ →₀ ℕ ↦ α.degree = m
      map_add' := fun f g ↦ by ext α; simp [Finsupp.filter_apply]
      map_smul' := fun r f ↦ by ext α; simp [Finsupp.filter_apply] }
  (coPolyFinsuppEquiv K σ M).toLinearMap.comp
    (filt.comp (coPolyFinsuppEquiv K σ M).symm.toLinearMap)

theorem coPolyCoeff_coPolyGradeProj {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (m : ℕ) (α : σ →₀ ℕ) (w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) :
    coPolyCoeff K σ M α (coPolyGradeProj K σ M m w) =
      if α.degree = m then coPolyCoeff K σ M α w else 0 := by
  rw [coPolyCoeff_eq_finsuppEquiv_symm, coPolyCoeff_eq_finsuppEquiv_symm]
  simp only [coPolyGradeProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]

theorem coPolyGradeProj_mem (K σ M : Type*) [CommRing K] [AddCommGroup M] [Module K M] (m : ℕ)
    (w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) :
    coPolyGradeProj K σ M m w ∈ coPolyGrade K σ M m := fun α hα ↦ by
  rw [coPolyCoeff_coPolyGradeProj, ite_eq_right hα]

theorem coPolyGradeProj_eq_self {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {m : ℕ}
    {w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M} (hw : w ∈ coPolyGrade K σ M m) :
    coPolyGradeProj K σ M m w = w := by
  apply (coPolyFinsuppEquiv K σ M).symm.injective
  ext α
  rw [← coPolyCoeff_eq_finsuppEquiv_symm, ← coPolyCoeff_eq_finsuppEquiv_symm,
    coPolyCoeff_coPolyGradeProj]
  by_cases h : α.degree = m
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hw α h]

theorem eq_sum_coPolyGradeProj {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) :
    ∃ N : ℕ, w = ∑ m ∈ Finset.range N, coPolyGradeProj K σ M m w := by
  classical
  let g := (coPolyFinsuppEquiv K σ M).symm w
  refine ⟨g.support.sup Finsupp.degree + 1, ?_⟩
  apply (coPolyFinsuppEquiv K σ M).symm.injective
  ext α
  rw [← coPolyCoeff_eq_finsuppEquiv_symm, ← coPolyCoeff_eq_finsuppEquiv_symm, map_sum]
  simp_rw [coPolyCoeff_coPolyGradeProj]
  by_cases hα : α ∈ g.support
  · have hlt : α.degree < g.support.sup Finsupp.degree + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup hα)
    rw [Finset.sum_eq_single α.degree]
    · simp
    · intro m _ hm; rw [ite_eq_right hm.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · have h0 : coPolyCoeff K σ M α w = 0 := by
      rw [coPolyCoeff_eq_finsuppEquiv_symm]
      exact Finsupp.notMem_support_iff.mp hα
    rw [h0]
    exact (Finset.sum_eq_zero fun m _ ↦ by simp).symm

/-- Action of the Euler operator `wittEuler K σ` on `tmul (dMonomial K β) m`:
`⁅ω, \overline{∂^β} ⊗ m⁆ = -(β.degree + |σ|) • (\overline{∂^β} ⊗ m) + \overline{∂^β} ⊗ ⁅1, m⁆`. -/
theorem lie_wittEuler_tmul_dMonomial {K σ M : Type*} [CommRing K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] (β : σ →₀ ℕ) (m : M) :
    ⁅wittEuler K σ, (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) m :
        WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)⁆ =
      (-((β.degree + Fintype.card σ : ℕ) : K)) •
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) m +
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) ⁅(1 : Matrix σ σ K), m⁆ := by
  rw [wittEuler_def, sum_lie]
  have hterm : ∀ i : σ,
      ⁅derivationMonomial K (Finsupp.single i 1) i,
        (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) m :
          WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)⁆ =
        (-((β i + 1 : ℕ) : K)) •
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) m +
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β)
          ⁅Matrix.single i i (1 : K), m⁆ := fun i ↦ by
    rw [WittTensorModule.lie_single_tmul, mul_smul, WeylAlgebra.CoPolyModule.D_smul_dMonomial,
      WeylAlgebra.CoPolyModule.X_smul_dMonomial, Finsupp.add_apply, Finsupp.single_eq_same,
      add_tsub_cancel_right, WittTensorModule.tmul_neg_left, WittTensorModule.tmul_smul_left,
      neg_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  · congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    have hdeg : (∑ i : σ, β i) = β.degree := by
      simp only [Finsupp.degree]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).symm
    rw [← Nat.cast_sum, Finset.sum_add_distrib, hdeg, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  · have hone : (1 : Matrix σ σ K) = ∑ i : σ, Matrix.single i i (1 : K) := by
      ext p q
      rw [Matrix.sum_apply, Matrix.one_apply]
      simp [Matrix.single_apply, ite_and]
    rw [hone, sum_lie]
    clear hone hterm
    induction (Finset.univ : Finset σ) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WittTensorModule.tmul_add_right, ih]

/-- When `1 : Matrix σ σ K` acts on `M` as scalar `c : K`, the Euler operator `wittEuler K σ` acts
on `coPolyGrade K σ M m` as scalar `c - (m + |σ|)`. -/
theorem lie_wittEuler_of_mem_coPolyGrade {K σ M : Type*} [CommRing K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M]
    {c : K} (hc : ∀ v : M, ⁅(1 : Matrix σ σ K), v⁆ = c • v) {m : ℕ}
    {w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M}
    (hw : w ∈ coPolyGrade K σ M m) :
    ⁅wittEuler K σ, w⁆ = (c - ((m + Fintype.card σ : ℕ) : K)) • w := by
  let g := (coPolyFinsuppEquiv K σ M).symm w
  have hw_eq : w = ∑ β ∈ g.support,
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
    have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
    conv_lhs => rw [← (coPolyFinsuppEquiv K σ M).apply_symm_apply w]
    change coPolyFinsuppEquiv K σ M g = _
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K σ M β (g β)
  conv_lhs => rw [hw_eq]
  conv_rhs => rw [hw_eq]
  rw [lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβdeg : β.degree = m := by
    by_contra hne
    have h0 := hw β hne
    rw [coPolyCoeff_eq_finsuppEquiv_symm] at h0
    exact Finsupp.mem_support_iff.mp hβ h0
  rw [lie_wittEuler_tmul_dMonomial, hc, WittTensorModule.tmul_smul_right, hβdeg,
    ← add_smul, sub_eq_add_neg, add_comm]

/-- **Euler grading theorem**: when `1 : Matrix σ σ K` acts by a scalar `c : K` on `M` over a
characteristic-zero field `K`, every `W_σ`-Lie submodule `W` of `F(P_0, M)` is graded:
`coPolyGradeProj K σ M m w ∈ W` for every `w ∈ W` and `m : ℕ`. -/
theorem coPolyGradeProj_mem_of_mem_lieSubmodule {K σ M : Type*} [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] {c : K} (hc : ∀ v : M, ⁅(1 : Matrix σ σ K), v⁆ = c • v)
    (W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M))
    {w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M} (hw : w ∈ W) (m : ℕ) :
    coPolyGradeProj K σ M m w ∈ W := by
  classical
  have hproj_comp_zero : ∀ {k i : ℕ} (x : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M),
      i ≠ k → coPolyGradeProj K σ M k (coPolyGradeProj K σ M i x) = 0 := by
    intro k i x hik
    apply (coPolyFinsuppEquiv K σ M).symm.injective
    ext α
    rw [← coPolyCoeff_eq_finsuppEquiv_symm, map_zero, Finsupp.zero_apply,
      coPolyCoeff_coPolyGradeProj, coPolyCoeff_coPolyGradeProj]
    by_cases hαk : α.degree = k
    · rw [ite_eq_left hαk, ite_eq_right (by omega)]
    · rw [ite_eq_right hαk]
  obtain ⟨N, hN⟩ := eq_sum_coPolyGradeProj w
  by_cases hm : m < N
  · let lam : ℕ → K := fun k ↦ c - ((k + Fintype.card σ : ℕ) : K)
    have hlam_inj : Function.Injective lam := fun a b hab ↦ by
      have : ((a + Fintype.card σ : ℕ) : K) = ((b + Fintype.card σ : ℕ) : K) := by
        linear_combination -hab
      exact Nat.add_right_cancel (Nat.cast_injective this)
    -- Apply Lagrange interpolation operators `∏_{k ∈ S} (ad ω - lam k)` to isolate `m`.
    have hind : ∀ (S : Finset ℕ),
        (∀ x ∈ W, (∑ k ∈ S, coPolyGradeProj K σ M k x) = x →
          ∀ j ∈ S, coPolyGradeProj K σ M j x ∈ W) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _ _ j hj; exact absurd hj (Finset.notMem_empty j)
      | insert a S ha ih =>
        intro x hx hsum j hj
        let y := ⁅wittEuler K σ, x⁆ - lam a • x
        have hyW : y ∈ W := W.sub_mem (W.lie_mem hx) (W.smul_mem (lam a) hx)
        have hy_sum : y = ∑ k ∈ S, (lam k - lam a) • coPolyGradeProj K σ M k x := by
          dsimp only [y]
          conv_lhs => rw [← hsum]
          rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha]
          have ha0 : ⁅wittEuler K σ, coPolyGradeProj K σ M a x⁆ -
              lam a • coPolyGradeProj K σ M a x = 0 := by
            rw [lie_wittEuler_of_mem_coPolyGrade hc (coPolyGradeProj_mem K σ M a x), sub_self]
          rw [ha0, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [lie_wittEuler_of_mem_coPolyGrade hc (coPolyGradeProj_mem K σ M k x), ← sub_smul]
        have hy_proj : ∀ k : ℕ, coPolyGradeProj K σ M k y =
            if k ∈ S then (lam k - lam a) • coPolyGradeProj K σ M k x else 0 := fun k ↦ by
          rw [hy_sum, map_sum]
          by_cases hkS : k ∈ S
          · rw [ite_eq_left hkS, Finset.sum_eq_single k]
            · rw [map_smul, coPolyGradeProj_eq_self (coPolyGradeProj_mem K σ M k x)]
            · intro i _ hik; rw [map_smul, hproj_comp_zero x hik, smul_zero]
            · intro hnot; exact absurd hkS hnot
          · rw [ite_eq_right hkS]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hik : i ≠ k := fun h ↦ hkS (h ▸ hi)
            rw [map_smul, hproj_comp_zero x hik, smul_zero]
        have hy_eq_sum : (∑ k ∈ S, coPolyGradeProj K σ M k y) = y := by
          conv_rhs => rw [hy_sum]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [hy_proj k, ite_eq_left hk]
        have hS_mem : ∀ k ∈ S, coPolyGradeProj K σ M k x ∈ W := fun k hk ↦ by
          have hkW := ih y hyW hy_eq_sum k hk
          rw [hy_proj k, ite_eq_left hk] at hkW
          have hne : lam k - lam a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (hlam_inj h ▸ hk)
          have hsmul := W.smul_mem (lam k - lam a)⁻¹ hkW
          rwa [inv_smul_smul₀ hne] at hsmul
        rcases Finset.mem_insert.mp hj with hja | hjS
        · subst hja
          have hx_eq : x = coPolyGradeProj K σ M j x +
              ∑ k ∈ S, coPolyGradeProj K σ M k x := by
            simpa [Finset.sum_insert ha] using hsum.symm
          have hsub : x - ∑ k ∈ S, coPolyGradeProj K σ M k x = coPolyGradeProj K σ M j x := by
            nth_rw 1 [hx_eq]
            exact add_sub_cancel_right _ _
          exact hsub ▸ W.sub_mem hx (W.sum_mem hS_mem)
        · exact hS_mem j hjS
    exact hind (Finset.range N) w hw hN.symm m (Finset.mem_range.mpr hm)
  · have h0 : coPolyGradeProj K σ M m w = 0 := by
      rw [hN, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦
        hproj_comp_zero w fun h ↦ hm (h ▸ Finset.mem_range.mp hk)
    rw [h0]; exact W.zero_mem

/-- The degree-zero subspace `F_0 = \overline{1} ⊗ M` generates `F(P_0, M)` as a `W_σ`-module via
repeated action of `∂_i`, and every nonzero vector `tmul gen v` generates all of `F(P_0, M)` when
`M` is irreducible over `gl_σ(K)`. -/
theorem eq_top_of_tmul_gen_mem_of_isIrreducible {K σ M : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] [LieModule.IsIrreducible K (Matrix σ σ K) M]
    (W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M))
    {v : M} (hv : v ≠ 0)
    (hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) v :
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ W) :
    W = ⊤ := by
  let U : LieSubmodule K (Matrix σ σ K) M :=
    { carrier := { m : M | (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m :
        WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ W }
      add_mem' := fun {a b} ha hb ↦ by
        change WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (a + b) ∈ W
        rw [WittTensorModule.tmul_add_right]; exact W.add_mem ha hb
      zero_mem' := by
        change WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (0 : M) ∈ W
        rw [WittTensorModule.tmul_zero_right]; exact W.zero_mem
      smul_mem' := fun c {m} hm ↦ by
        change WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (c • m) ∈ W
        rw [WittTensorModule.tmul_smul_right]; exact W.smul_mem c hm
      lie_mem := fun {A m} hm ↦ by
        change WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) ⁅A, m⁆ ∈ W
        let c : σ → σ → K := fun i j ↦ A i j
        have hA : A = ∑ i : σ, ∑ j : σ, c i j • Matrix.single i j (1 : K) := by
          ext p q; rw [Matrix.sum_apply]; simp [c, Matrix.sum_apply, Matrix.single_apply, ite_and]
        rw [hA, sum_lie]
        have hsum_tmul : ∀ (s : Finset σ) (f : σ → M),
            (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (∑ i ∈ s, f i) :
              WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) =
              ∑ i ∈ s, WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) (f i) := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, WittTensorModule.tmul_add_right, ih]
        rw [hsum_tmul]
        refine W.sum_mem fun i _ ↦ ?_
        rw [sum_lie, hsum_tmul]
        refine W.sum_mem fun j _ ↦ ?_
        rw [smul_lie, WittTensorModule.tmul_smul_right]
        refine W.smul_mem (c i j) ?_
        have hlie := W.lie_mem (x := derivationMonomial K (Finsupp.single i 1) j) hm
        rw [WittTensorModule.lie_single_tmul] at hlie
        have hXD : (WeylAlgebra.X K i * WeylAlgebra.D K j) •
            WeylAlgebra.CoPolyModule.gen K σ =
            if j = i then -WeylAlgebra.CoPolyModule.gen K σ else 0 := by
          rw [mul_smul, ← WeylAlgebra.CoPolyModule.dMonomial_zero,
            WeylAlgebra.CoPolyModule.D_smul_dMonomial, zero_add,
            WeylAlgebra.CoPolyModule.X_smul_dMonomial]
          by_cases hji : j = i
          · subst hji; simp
          · simp [Finsupp.single_eq_of_ne (Ne.symm hji), hji]
        rw [hXD] at hlie
        by_cases hji : j = i
        · rw [ite_eq_left hji, WittTensorModule.tmul_neg_left] at hlie
          have hadd := W.add_mem hm hlie
          rwa [add_neg_cancel_left] at hadd
        · rwa [ite_eq_right hji, WittTensorModule.tmul_zero_left, zero_add] at hlie }
  have hU_top : U = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left fun hbot ↦ by
      have hvU : v ∈ U := hmem
      rw [hbot, LieSubmodule.mem_bot] at hvU
      exact hv hvU
  have hall_gen : ∀ m : M, (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m :
      WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ W := fun m ↦ by
    have : m ∈ U := by rw [hU_top]; trivial
    exact this
  have hall_dMon : ∀ (α : σ →₀ ℕ) (m : M),
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K α) m :
        WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ W := by
    intro α m
    induction α using Finsupp.induction with
    | zero => rw [WeylAlgebra.CoPolyModule.dMonomial_zero]; exact hall_gen m
    | single_add i d β _ _ ih =>
      have hstep : ∀ (k : ℕ) (γ : σ →₀ ℕ),
          (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K γ) m :
            WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ W →
          (WittTensorModule.tmul
            (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i k + γ)) m :
            WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈ W := by
        intro k; induction k with
        | zero => intro γ hγ; simpa using hγ
        | succ k ihk =>
          intro γ hγ
          have hadd : Finsupp.single i (k + 1) + γ =
              (Finsupp.single i k + γ) + Finsupp.single i 1 := by
            ext j; by_cases hji : j = i
            · subst hji; simp; omega
            · simp [Finsupp.single_eq_of_ne hji]
          rw [hadd, ← WeylAlgebra.CoPolyModule.D_smul_dMonomial,
            ← WittTensorModule.lie_pderiv_tmul]
          exact W.lie_mem (ihk γ hγ)
      exact hstep d β ih
  rw [eq_top_iff]
  intro w _
  let g := (coPolyFinsuppEquiv K σ M).symm w
  have hw_eq : w = ∑ α ∈ g.support,
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K α) (g α) := by
    have hg : g = ∑ α ∈ g.support, Finsupp.single α (g α) := (Finsupp.sum_single g).symm
    conv_lhs => rw [← (coPolyFinsuppEquiv K σ M).apply_symm_apply w]
    change coPolyFinsuppEquiv K σ M g = _
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ coPolyFinsuppEquiv_single K σ M α (g α)
  rw [hw_eq]
  exact W.sum_mem fun α _ ↦ hall_dMon α (g α)

/-- Every proper `W_σ`-Lie submodule of `F(P_0, M)` is disjoint from `F_0` whenever `M` is
`gl_σ`-irreducible. -/
theorem inf_coPolyGrade_zero_eq_bot_of_ne_top {K σ M : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M]
    [LieModule.IsIrreducible K (Matrix σ σ K) M]
    {W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)}
    (hW : W ≠ ⊤) :
    W.toSubmodule ⊓ coPolyGrade K σ M 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w ⟨hwW, hw0⟩
  by_contra hwne
  have hcoeff : coPolyCoeff K σ M 0 w ≠ 0 := by
    intro h0
    apply hwne
    apply (coPolyFinsuppEquiv K σ M).symm.injective
    ext α
    rw [← coPolyCoeff_eq_finsuppEquiv_symm, map_zero, Finsupp.zero_apply]
    by_cases hα : α = 0
    · subst hα; exact h0
    · exact hw0 α (mt (Finsupp.degree_eq_zero_iff α).mp hα)
  have hw_eq : w = WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ)
      (coPolyCoeff K σ M 0 w) := by
    apply (coPolyFinsuppEquiv K σ M).symm.injective
    ext α
    rw [← coPolyCoeff_eq_finsuppEquiv_symm, ← coPolyCoeff_eq_finsuppEquiv_symm,
      ← WeylAlgebra.CoPolyModule.dMonomial_zero, coPolyCoeff_tmul_dMonomial]
    by_cases hα : α = 0
    · subst hα; simp
    · rw [ite_eq_right (Ne.symm hα), hw0 α (mt (Finsupp.degree_eq_zero_iff α).mp hα)]
  rw [hw_eq] at hwW
  exact hW (eq_top_of_tmul_gen_mem_of_isIrreducible W hcoeff hwW)

/-- The unique maximal `W_σ`-Lie submodule `J = sSup { W | W ≠ ⊤ }` of `F(P_0, M)` when `M` is
irreducible and `1 : gl_σ` acts as a scalar. -/
def maximalSubmoduleWittTensorCoPoly (K σ M : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M] :
    LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) :=
  sSup { W | W ≠ ⊤ }

theorem maximalSubmoduleWittTensorCoPoly_def (K σ M : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M] :
    maximalSubmoduleWittTensorCoPoly K σ M = sSup { W | W ≠ ⊤ } := by
  rfl

theorem coPolyCoeff_zero_eq_zero_of_ne_top {K σ M : Type*} [Field K] [CharZero K] [Fintype σ]
    [DecidableEq σ] [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] [LieModule.IsIrreducible K (Matrix σ σ K) M]
    {c : K} (hc : ∀ v : M, ⁅(1 : Matrix σ σ K), v⁆ = c • v)
    {W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M)}
    (hW : W ≠ ⊤) {w : WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M} (hw : w ∈ W) :
    coPolyCoeff K σ M 0 w = 0 := by
  have hproj0 : coPolyGradeProj K σ M 0 w ∈ W :=
    coPolyGradeProj_mem_of_mem_lieSubmodule hc W hw 0
  have hinf : coPolyGradeProj K σ M 0 w ∈ W.toSubmodule ⊓ coPolyGrade K σ M 0 :=
    ⟨hproj0, coPolyGradeProj_mem K σ M 0 w⟩
  rw [inf_coPolyGrade_zero_eq_bot_of_ne_top hW, Submodule.mem_bot] at hinf
  have h := congrArg (coPolyCoeff K σ M 0) hinf
  have hdeg0 : (0 : σ →₀ ℕ).degree = 0 := (Finsupp.degree_eq_zero_iff 0).mpr rfl
  simpa only [coPolyCoeff_coPolyGradeProj, hdeg0, ite_true, map_zero] using h

theorem isCoatom_maximalSubmoduleWittTensorCoPoly {K σ M : Type*} [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] [AddCommGroup M] [Module K M] [LieRingModule (Matrix σ σ K) M]
    [LieModule K (Matrix σ σ K) M] [LieModule.IsIrreducible K (Matrix σ σ K) M]
    {c : K} (hc : ∀ v : M, ⁅(1 : Matrix σ σ K), v⁆ = c • v) :
    IsCoatom (maximalSubmoduleWittTensorCoPoly K σ M) ∧
      ∀ W : LieSubmodule K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
        (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M),
        W ≠ ⊤ → W ≤ maximalSubmoduleWittTensorCoPoly K σ M := by
  have hle_ker : (maximalSubmoduleWittTensorCoPoly K σ M).toSubmodule ≤
      LinearMap.ker (coPolyCoeff K σ M 0) := by
    rw [maximalSubmoduleWittTensorCoPoly, LieSubmodule.sSup_toSubmodule, sSup_le_iff]
    rintro _ ⟨W, hW, rfl⟩ w hw
    exact coPolyCoeff_zero_eq_zero_of_ne_top hc hW hw
  have hne_top : maximalSubmoduleWittTensorCoPoly K σ M ≠ ⊤ := by
    intro htop
    have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (Matrix σ σ K) M
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hmem : (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m :
        WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M) ∈
        maximalSubmoduleWittTensorCoPoly K σ M := by
      rw [htop]; trivial
    have h0 : coPolyCoeff K σ M 0
        (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.gen K σ) m) = 0 := hle_ker hmem
    rw [← WeylAlgebra.CoPolyModule.dMonomial_zero, coPolyCoeff_tmul_dMonomial,
      ite_eq_left rfl] at h0
    exact hm h0
  have hmax : ∀ W, W ≠ ⊤ → W ≤ maximalSubmoduleWittTensorCoPoly K σ M := fun W hW ↦ le_sSup hW
  refine ⟨⟨hne_top, fun W hlt ↦ ?_⟩, hmax⟩
  by_contra hW
  exact not_le_of_gt hlt (hmax W hW)

theorem isIrreducible_quotient_maximalSubmoduleWittTensorCoPoly {K σ M : Type*} [Field K]
    [CharZero K] [Fintype σ] [DecidableEq σ] [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix σ σ K) M] [LieModule K (Matrix σ σ K) M]
    [LieModule.IsIrreducible K (Matrix σ σ K) M]
    {c : K} (hc : ∀ v : M, ⁅(1 : Matrix σ σ K), v⁆ = c • v) :
    LieModule.IsIrreducible K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (WittTensorModule K σ (WeylAlgebra.CoPolyModule K σ) M ⧸
        maximalSubmoduleWittTensorCoPoly K σ M) := by
  have hcoatom := (isCoatom_maximalSubmoduleWittTensorCoPoly hc).1
  exact TauCeti.isIrreducible_quotient_iff_isCoatom.mpr hcoatom

end SmoothAndGrading

end Papers.arxiv_2506_18262
