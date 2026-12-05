module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2504_03910.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The WGMV Primal-Dual Algorithm and Residual Reduction

Formalization of Section 2 (`main.tex:239-346`) of `arXiv:2504.03910`:

* Primal LP `(P)` and dual LP `(D)` for `Set Family Edge Cover` (`main.tex:245-255`), together
  with weak duality (`weak_duality_primal`, `weak_duality_cover`).
* Phase 2 reverse delete (`reverseDelete`, `main.tex:266-268`) and its suffix minimality
  property (`main.tex:321-326`).
* Unnamed Lemma (`main.tex:308-316`): `residual_isMinimalCover_and_cores`.
* Complete execution model `WGMVRun` of the WGMV primal-dual algorithm (`main.tex:257-268`),
  constructive existence (`wgmvRun_exists`), and Lemma `l:2C'` (`main.tex:338-346`):
  `WGMVRun.cost_le_mul_dual` and `WGMVRun.approx_ratio_cover`.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*}

section LinearProgram

/-- Sum of dual variables `y S` over sets `S ∈ ℱ` crossed by edge `e`. -/
noncomputable def dualEdgeSum (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (y : Finset V → ℝ) (e : E) : ℝ := by
  classical
  exact ∑ S ∈ ℱ.filter fun S : Finset V ↦ (ends e).Crosses (S : Set V), y S

/-- Rewrite `dualEdgeSum` as a filtered indicator sum over `ℱ`. -/
theorem dualEdgeSum_eq_sum_ite (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (y : Finset V → ℝ) (e : E)
    [DecidablePred fun S : Finset V ↦ (ends e).Crosses (S : Set V)] :
    dualEdgeSum ends ℱ y e =
      ∑ S ∈ ℱ, if (ends e).Crosses (S : Set V) then y S else 0 := by
  classical
  simp only [dualEdgeSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> rfl

/-- Primal LP `(P)` feasibility for `Set Family Edge Cover` (`main.tex:248-253`). -/
def IsPrimalFeasible [Fintype E] (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (x : E → ℝ) : Prop :=
  (∀ e : E, 0 ≤ x e) ∧ ∀ S ∈ ℱ, 1 ≤ ∑ e ∈ cutEdges ends Finset.univ S, x e

/-- Dual LP `(D)` feasibility for `Set Family Edge Cover` (`main.tex:249-253`). -/
def IsDualFeasible (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (c : E → ℝ) (y : Finset V → ℝ) : Prop :=
  (∀ S ∈ ℱ, 0 ≤ y S) ∧ (∀ S, S ∉ ℱ → y S = 0) ∧ ∀ e : E, dualEdgeSum ends ℱ y e ≤ c e

/-- An edge `e` is tight for a dual solution `y` if its dual constraint holds with equality
(`main.tex:257`). -/
def IsTightEdge (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (c : E → ℝ) (y : Finset V → ℝ) (e : E) : Prop :=
  dualEdgeSum ends ℱ y e = c e

/-- Semantic characterization of `IsPrimalFeasible`. -/
theorem isPrimalFeasible_iff [Fintype E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {x : E → ℝ} :
    IsPrimalFeasible ends ℱ x ↔
      (∀ e : E, 0 ≤ x e) ∧ ∀ S ∈ ℱ, 1 ≤ ∑ e ∈ cutEdges ends Finset.univ S, x e := by rfl

/-- Semantic characterization of `IsDualFeasible`. -/
theorem isDualFeasible_iff {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {c : E → ℝ}
    {y : Finset V → ℝ} :
    IsDualFeasible ends ℱ c y ↔
      (∀ S ∈ ℱ, 0 ≤ y S) ∧ (∀ S, S ∉ ℱ → y S = 0) ∧ ∀ e : E, dualEdgeSum ends ℱ y e ≤ c e := by
  rfl

/-- Order-of-summation identity for any edge set `J` and dual vector `y` (`main.tex:280-284`). -/
theorem sum_dualEdgeSum_eq_sum_cutDeg_mul (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (y : Finset V → ℝ) (J : Finset E) :
    ∑ e ∈ J, dualEdgeSum ends ℱ y e = ∑ S ∈ ℱ, (cutDeg ends J S : ℝ) * y S := by
  classical
  calc
    ∑ e ∈ J, dualEdgeSum ends ℱ y e
      = ∑ e ∈ J, ∑ S ∈ ℱ, if (ends e).Crosses (S : Set V) then y S else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ dualEdgeSum_eq_sum_ite ends ℱ y e
    _ = ∑ S ∈ ℱ, ∑ e ∈ J, if (ends e).Crosses (S : Set V) then y S else 0 :=
          Finset.sum_comm
    _ = ∑ S ∈ ℱ, (cutDeg ends J S : ℝ) * y S := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cutDeg_eq_card,
            cutEdges_eq_filter]

/-- Weak duality between primal LP `(P)` and dual LP `(D)` (`main.tex:271`). -/
theorem weak_duality_primal [Fintype E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} {x : E → ℝ} {y : Finset V → ℝ}
    (hx : IsPrimalFeasible ends ℱ x) (hy : IsDualFeasible ends ℱ c y) :
    ∑ S ∈ ℱ, y S ≤ ∑ e : E, c e * x e := by
  classical
  have h1 : ∑ S ∈ ℱ, y S ≤ ∑ S ∈ ℱ, (∑ e ∈ cutEdges ends Finset.univ S, x e) * y S := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hge := hx.2 S hS
    have hyS := hy.1 S hS
    nlinarith
  have h2 : ∑ S ∈ ℱ, (∑ e ∈ cutEdges ends Finset.univ S, x e) * y S =
      ∑ e : E, dualEdgeSum ends ℱ y e * x e := by
    calc
      ∑ S ∈ ℱ, (∑ e ∈ cutEdges ends Finset.univ S, x e) * y S
        = ∑ S ∈ ℱ, ∑ e : E, if (ends e).Crosses (S : Set V) then x e * y S else 0 := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.sum_mul, cutEdges_eq_filter, Finset.sum_filter]
      _ = ∑ e : E, ∑ S ∈ ℱ, if (ends e).Crosses (S : Set V) then x e * y S else 0 :=
            Finset.sum_comm
      _ = ∑ e : E, dualEdgeSum ends ℱ y e * x e := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [dualEdgeSum_eq_sum_ite, Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            split_ifs <;> ring
  have h3 : ∑ e : E, dualEdgeSum ends ℱ y e * x e ≤ ∑ e : E, c e * x e := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hy.2.2 e) (hx.1 e)
  linarith

/-- Weak duality for integral edge covers `J*` (`main.tex:271`). -/
theorem weak_duality_cover {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} {y : Finset V → ℝ} {J : Finset E}
    (hJ : CoversFamily ends J ℱ) (hy : IsDualFeasible ends ℱ c y) :
    ∑ S ∈ ℱ, y S ≤ ∑ e ∈ J, c e := by
  have h1 : ∑ S ∈ ℱ, y S ≤ ∑ S ∈ ℱ, (cutDeg ends J S : ℝ) * y S := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hdeg_nat : 1 ≤ cutDeg ends J S :=
      covers_iff_one_le_cutDeg.mp (coversFamily_iff.mp hJ S hS)
    have hdeg : (1 : ℝ) ≤ (cutDeg ends J S : ℝ) := by exact_mod_cast hdeg_nat
    have hyS := hy.1 S hS
    nlinarith
  have h2 : ∑ S ∈ ℱ, (cutDeg ends J S : ℝ) * y S = ∑ e ∈ J, dualEdgeSum ends ℱ y e :=
    (sum_dualEdgeSum_eq_sum_cutDeg_mul ends ℱ y J).symm
  have h3 : ∑ e ∈ J, dualEdgeSum ends ℱ y e ≤ ∑ e ∈ J, c e :=
    Finset.sum_le_sum fun e _ ↦ hy.2.2 e
  linarith

end LinearProgram

section ReverseDelete

/-- Auxiliary recursion for Phase 2 reverse delete (`main.tex:266-268`), processing a reversed
edge list `rev` while accumulating surviving suffix edges in `kept`. -/
noncomputable def reverseDeleteAux [DecidableEq E] (ends : E → Sym2 V)
    (ℱ : Finset (Finset V)) : List E → Finset E → Finset E
  | [], kept => kept
  | e :: rest, kept => by
      classical
      exact if CoversFamily ends (rest.toFinset ∪ kept) ℱ then
        reverseDeleteAux ends ℱ rest kept
      else
        reverseDeleteAux ends ℱ rest (insert e kept)

/-- Phase 2 reverse delete on an edge list `added` in Phase 1 insertion order
(`main.tex:266-268`). -/
noncomputable def reverseDelete [DecidableEq E] (ends : E → Sym2 V)
    (ℱ : Finset (Finset V)) (added : List E) : Finset E :=
  reverseDeleteAux ends ℱ added.reverse ∅

/-- `reverseDeleteAux` stays between `kept` and `rev.toFinset ∪ kept`. -/
theorem reverseDeleteAux_bounds [DecidableEq E] (ends : E → Sym2 V) (ℱ : Finset (Finset V)) :
    ∀ (rev : List E) (kept : Finset E),
      kept ⊆ reverseDeleteAux ends ℱ rev kept ∧
      reverseDeleteAux ends ℱ rev kept ⊆ rev.toFinset ∪ kept
  | [], kept => by simp [reverseDeleteAux]
  | e :: rest, kept => by
      classical
      simp only [reverseDeleteAux]
      split_ifs
      · obtain ⟨h1, h2⟩ := reverseDeleteAux_bounds ends ℱ rest kept
        refine ⟨h1, h2.trans ?_⟩
        intro x hx
        simp only [List.toFinset_cons, mem_union, mem_insert] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      · obtain ⟨h1, h2⟩ := reverseDeleteAux_bounds ends ℱ rest (insert e kept)
        refine ⟨(Finset.subset_insert e kept).trans h1, h2.trans ?_⟩
        intro x hx
        simp only [List.toFinset_cons, mem_union, mem_insert] at hx ⊢
        rcases hx with hx | rfl | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hx

/-- `reverseDeleteAux` preserves covering of `ℱ`. -/
theorem reverseDeleteAux_coversFamily [DecidableEq E] (ends : E → Sym2 V)
    (ℱ : Finset (Finset V)) :
    ∀ (rev : List E) (kept : Finset E),
      CoversFamily ends (rev.toFinset ∪ kept) ℱ →
      CoversFamily ends (reverseDeleteAux ends ℱ rev kept) ℱ
  | [], kept, hcov => by simpa [reverseDeleteAux] using hcov
  | e :: rest, kept, hcov => by
      classical
      simp only [reverseDeleteAux]
      split_ifs with h
      · exact reverseDeleteAux_coversFamily ends ℱ rest kept h
      · refine reverseDeleteAux_coversFamily ends ℱ rest (insert e kept) ?_
        have heq : rest.toFinset ∪ insert e kept = (e :: rest).toFinset ∪ kept := by
          ext x
          simp only [List.toFinset_cons, mem_union, mem_insert]
          tauto
        exact heq ▸ hcov

/-- `reverseDeleteAux` splits cleanly across list append. -/
theorem reverseDeleteAux_append [DecidableEq E] (ends : E → Sym2 V) (ℱ : Finset (Finset V)) :
    ∀ (rev₁ rev₂ : List E) (kept : Finset E),
      reverseDeleteAux ends ℱ (rev₁ ++ rev₂) kept =
        reverseDeleteAux ends ℱ rev₂
          (reverseDeleteAux ends (residual ends ℱ rev₂.toFinset) rev₁ kept)
  | [], rev₂, kept => by simp [reverseDeleteAux]
  | e :: rest, rev₂, kept => by
      classical
      have hcov_iff : CoversFamily ends ((rest ++ rev₂).toFinset ∪ kept) ℱ ↔
          CoversFamily ends (rest.toFinset ∪ kept) (residual ends ℱ rev₂.toFinset) := by
        simp only [coversFamily_iff, mem_residual, covers_iff, List.toFinset_append, mem_union]
        constructor
        · intro h S ⟨hSℱ, hSnc⟩
          rcases h S hSℱ with ⟨f, (hf | hf) | hf, hfc⟩
          · exact ⟨f, Or.inl hf, hfc⟩
          · exact False.elim (hSnc ⟨f, hf, hfc⟩)
          · exact ⟨f, Or.inr hf, hfc⟩
        · intro h S hSℱ
          by_cases hrev₂ : ∃ f ∈ rev₂.toFinset, (ends f).Crosses (S : Set V)
          · rcases hrev₂ with ⟨f, hf, hfc⟩
            exact ⟨f, Or.inl (Or.inr hf), hfc⟩
          · rcases h S ⟨hSℱ, hrev₂⟩ with ⟨f, hf | hf, hfc⟩
            · exact ⟨f, Or.inl (Or.inl hf), hfc⟩
            · exact ⟨f, Or.inr hf, hfc⟩
      simp only [List.cons_append, reverseDeleteAux, hcov_iff]
      split_ifs
      · exact reverseDeleteAux_append ends ℱ rest rev₂ kept
      · exact reverseDeleteAux_append ends ℱ rest rev₂ (insert e kept)

/-- Every edge inserted during `reverseDeleteAux` is essential in the final output. -/
theorem reverseDeleteAux_essential [DecidableEq E] (ends : E → Sym2 V) (ℱ : Finset (Finset V)) :
    ∀ (rev : List E) (kept : Finset E),
      rev.Nodup → (∀ x ∈ rev, x ∉ kept) →
      ∀ e ∈ reverseDeleteAux ends ℱ rev kept \ kept,
        ¬ CoversFamily ends ((reverseDeleteAux ends ℱ rev kept).erase e) ℱ
  | [], kept, _, _, e, he => by simp [reverseDeleteAux] at he
  | a :: rest, kept, hnd, hdisj, e, he => by
      classical
      rw [List.nodup_cons] at hnd
      have hdisj_rest : ∀ x ∈ rest, x ∉ kept := fun x hx ↦ hdisj x (List.mem_cons_of_mem a hx)
      simp only [reverseDeleteAux] at he ⊢
      split_ifs with hcov
      · simp only [hcov, ↓reduceIte] at he
        exact reverseDeleteAux_essential ends ℱ rest kept hnd.2 hdisj_rest e he
      · simp only [hcov, ↓reduceIte] at he
        have hdisj_ins : ∀ x ∈ rest, x ∉ insert a kept := by
          intro x hx hmem
          rcases mem_insert.mp hmem with rfl | hxk
          · exact hnd.1 hx
          · exact hdisj_rest x hx hxk
        by_cases hea : e = a
        · subst hea
          intro hcov_erase
          have hsub : (reverseDeleteAux ends ℱ rest (insert e kept)).erase e ⊆
              rest.toFinset ∪ kept := by
            intro x hx
            have hxne : x ≠ e := (mem_erase.mp hx).1
            have hxmem := (reverseDeleteAux_bounds ends ℱ rest (insert e kept)).2
              (mem_erase.mp hx).2
            rcases mem_union.mp hxmem with hxr | hxi
            · exact mem_union.mpr (Or.inl hxr)
            · rcases mem_insert.mp hxi with rfl | hxk
              · exact False.elim (hxne rfl)
              · exact mem_union.mpr (Or.inr hxk)
          exact hcov (hcov_erase.mono hsub)
        · have he' : e ∈ reverseDeleteAux ends ℱ rest (insert a kept) \ insert a kept := by
            rw [mem_sdiff] at he ⊢
            refine ⟨he.1, fun hmem ↦ ?_⟩
            rcases mem_insert.mp hmem with rfl | hxk
            · exact hea rfl
            · exact he.2 hxk
          exact reverseDeleteAux_essential ends ℱ rest (insert a kept) hnd.2 hdisj_ins e he'

/-- Phase 2 reverse delete outputs a subset of `added.toFinset`. -/
theorem reverseDelete_subset [DecidableEq E] (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (added : List E) :
    reverseDelete ends ℱ added ⊆ added.toFinset := by
  have h := (reverseDeleteAux_bounds ends ℱ added.reverse ∅).2
  simpa [reverseDelete] using h

/-- Phase 2 reverse delete outputs a cover of `ℱ` whenever `added.toFinset` covers `ℱ`. -/
theorem reverseDelete_coversFamily [DecidableEq E] (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (added : List E) (hcov : CoversFamily ends added.toFinset ℱ) :
    CoversFamily ends (reverseDelete ends ℱ added) ℱ := by
  refine reverseDeleteAux_coversFamily ends ℱ added.reverse ∅ ?_
  simpa using hcov

/-- Key reverse-delete minimality property (`main.tex:322-324`): for any split
`added = pref ++ suff` with `added.Nodup` and `added.toFinset` covering `ℱ`, the surviving
edges `I' = reverseDelete ends ℱ added \ pref.toFinset` form an inclusion-minimal cover of
`residual ends ℱ pref.toFinset`. -/
theorem reverseDelete_suffix_isMinimalCover [DecidableEq E] (ends : E → Sym2 V)
    (ℱ : Finset (Finset V)) (pref suff : List E)
    (hnd : (pref ++ suff).Nodup)
    (hcov : CoversFamily ends (pref ++ suff).toFinset ℱ) :
    IsMinimalCover ends (reverseDelete ends ℱ (pref ++ suff) \ pref.toFinset)
      (residual ends ℱ pref.toFinset) := by
  classical
  let J₀ : Finset E := pref.toFinset
  let ℱ₀ : Finset (Finset V) := residual ends ℱ J₀
  let K : Finset E := reverseDeleteAux ends ℱ₀ suff.reverse ∅
  have hsplit : reverseDelete ends ℱ (pref ++ suff) =
      reverseDeleteAux ends ℱ pref.reverse K := by
    rw [reverseDelete, List.reverse_append, reverseDeleteAux_append]
    have hrev : pref.reverse.toFinset = J₀ := by simp [J₀]
    rw [hrev]
  have hnd_app : pref.Nodup ∧ suff.Nodup ∧ ∀ x ∈ pref, x ∉ suff := by
    rw [List.nodup_append] at hnd
    exact ⟨hnd.1, hnd.2.1, fun x hx hxs ↦ hnd.2.2 x hx x hxs rfl⟩
  have hK_sub : K ⊆ suff.toFinset := by
    have h := (reverseDeleteAux_bounds ends ℱ₀ suff.reverse ∅).2
    simpa [K] using h
  have hK_disj : Disjoint K J₀ := by
    rw [Finset.disjoint_left]
    intro x hxK hxJ
    have hxs : x ∈ suff := List.mem_toFinset.mp (hK_sub hxK)
    have hxp : x ∈ pref := List.mem_toFinset.mp hxJ
    exact hnd_app.2.2 x hxp hxs
  have hdiff_eq : reverseDelete ends ℱ (pref ++ suff) \ J₀ = K := by
    rw [hsplit]
    obtain ⟨hK_le, hle_union⟩ := reverseDeleteAux_bounds ends ℱ pref.reverse K
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx, hxJ⟩
      rcases mem_union.mp (hle_union hx) with hxp | hxK
      · exact False.elim (hxJ (by simpa [J₀] using hxp))
      · exact hxK
    · intro hxK
      exact ⟨hK_le hxK, Finset.disjoint_left.mp hK_disj hxK⟩
  rw [hdiff_eq]
  have hK_cov : CoversFamily ends K ℱ₀ := by
    refine reverseDeleteAux_coversFamily ends ℱ₀ suff.reverse ∅ ?_
    rw [coversFamily_iff]
    intro S hS
    obtain ⟨hSℱ, hSnc⟩ := mem_residual.mp hS
    rcases covers_iff.mp (coversFamily_iff.mp hcov S hSℱ) with ⟨e, he, hce⟩
    simp only [List.toFinset_append, mem_union] at he
    rcases he with hep | hes
    · exact False.elim (hSnc (covers_iff.mpr ⟨e, hep, hce⟩))
    · exact covers_iff.mpr ⟨e, by simpa using hes, hce⟩
  rw [isMinimalCover_iff_exists_witnessSet]
  refine ⟨hK_cov, fun e heK ↦ ?_⟩
  have hnd_rev : suff.reverse.Nodup := List.nodup_reverse.mpr hnd_app.2.1
  have hess := reverseDeleteAux_essential ends ℱ₀ suff.reverse ∅ hnd_rev
    (fun _ _ ↦ Finset.notMem_empty _) e (by simpa [K] using heK)
  have hncov : ¬ CoversFamily ends (K.erase e) ℱ₀ := hess
  rw [coversFamily_iff] at hncov
  push Not at hncov
  rcases hncov with ⟨S, hSℱ₀, hSnc⟩
  refine ⟨S, isWitnessSet_iff.mpr ⟨hSℱ₀, ?_⟩⟩
  ext f
  rw [mem_cutEdges, mem_singleton]
  constructor
  · rintro ⟨hfK, hfc⟩
    by_contra hne
    exact hSnc (covers_iff.mpr ⟨f, mem_erase.mpr ⟨hne, hfK⟩, hfc⟩)
  · intro hf
    rw [hf]
    rcases covers_iff.mp (coversFamily_iff.mp hK_cov S hSℱ₀) with ⟨g, hgK, hgc⟩
    have hge : g = e := by
      by_contra hne
      exact hSnc (covers_iff.mpr ⟨g, mem_erase.mpr ⟨hne, hgK⟩, hgc⟩)
    exact hge ▸ ⟨hgK, hgc⟩

end ReverseDelete

section ResidualReduction

/-- Unnamed Lemma (`main.tex:308-316`): let $\mathcal{F}_0 = \mathcal{F}^{J_0}$,
$\mathcal{C} = \mathcal{C}(\mathcal{F}_0)$, $I'$ an inclusion-minimal cover of $\mathcal{F}_0$,
and $I = \{e \in I' : \exists C \in \mathcal{C},\ e \in \delta(C)\}$. Then for
$\mathcal{F}' = \mathcal{F}^{J_0 \cup (I' \setminus I)}$:
(i) $I$ is an inclusion-minimal cover of $\mathcal{F}'$, and
(ii) $\mathcal{C}(\mathcal{F}') = \mathcal{C}$. -/
theorem residual_isMinimalCover_and_cores [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {J₀ I' : Finset E}
    (hmin : IsMinimalCover ends I' (residual ends ℱ J₀)) :
    let 𝒞 := cores (residual ends ℱ J₀)
    let I := coreCoveringEdges ends I' 𝒞
    let ℱ' := residual ends ℱ (J₀ ∪ (I' \ I))
    IsMinimalCover ends I ℱ' ∧ cores ℱ' = 𝒞 := by
  intro 𝒞 I ℱ'
  have hℱ'_eq : ℱ' = residual ends (residual ends ℱ J₀) (I' \ I) :=
    (residual_residual ends ℱ J₀ (I' \ I)).symm
  have hI_sub : I ⊆ I' := coreCoveringEdges_subset ends I' 𝒞
  have hpart_i : IsMinimalCover ends I ℱ' := by
    rw [hℱ'_eq, isMinimalCover_iff_exists_witnessSet]
    rw [isMinimalCover_iff_exists_witnessSet] at hmin
    refine ⟨?_, ?_⟩
    · rw [coversFamily_iff]
      intro S hS
      obtain ⟨hS₀, hSnc⟩ := mem_residual.mp hS
      rcases covers_iff.mp (coversFamily_iff.mp hmin.1 S hS₀) with ⟨e, heI', hce⟩
      by_cases heI : e ∈ I
      · exact covers_iff.mpr ⟨e, heI, hce⟩
      · exact False.elim (hSnc (covers_iff.mpr ⟨e, mem_sdiff.mpr ⟨heI', heI⟩, hce⟩))
    · intro e heI
      obtain ⟨S, hSwit⟩ := hmin.2 e (hI_sub heI)
      have hS₀ : S ∈ residual ends ℱ J₀ := hSwit.mem_family
      have hcut : cutEdges ends I' S = {e} := hSwit.cutEdges_eq
      have hSnc : ¬ Covers ends (I' \ I) S := by
        intro hc
        rcases covers_iff.mp hc with ⟨f, hf, hcf⟩
        have hfcut : f ∈ cutEdges ends I' S := mem_cutEdges.mpr ⟨(mem_sdiff.mp hf).1, hcf⟩
        rw [hcut, mem_singleton] at hfcut
        exact (mem_sdiff.mp hf).2 (hfcut ▸ heI)
      refine ⟨S, isWitnessSet_iff.mpr ⟨mem_residual.mpr ⟨hS₀, hSnc⟩, ?_⟩⟩
      ext f
      rw [mem_cutEdges, mem_singleton]
      constructor
      · rintro ⟨hfI, hcf⟩
        have hfcut : f ∈ cutEdges ends I' S := mem_cutEdges.mpr ⟨hI_sub hfI, hcf⟩
        exact mem_singleton.mp (hcut ▸ hfcut)
      · intro hf
        rw [hf]
        exact ⟨heI, hSwit.crosses⟩
  have hpart_ii : cores ℱ' = 𝒞 := by
    rw [hℱ'_eq]
    have h𝒞_sub : 𝒞 ⊆ residual ends (residual ends ℱ J₀) (I' \ I) := by
      intro C hC
      refine mem_residual.mpr ⟨cores_subset _ hC, ?_⟩
      intro hc
      rcases covers_iff.mp hc with ⟨e, he, hce⟩
      have heI : e ∈ I := mem_coreCoveringEdges.mpr ⟨(mem_sdiff.mp he).1, C, hC, hce⟩
      exact (mem_sdiff.mp he).2 heI
    ext C
    constructor
    · intro hC
      obtain ⟨hCℱ', hCmin⟩ := mem_cores.mp hC
      have hC₀ : C ∈ residual ends ℱ J₀ := (mem_residual.mp hCℱ').1
      obtain ⟨C₀, hC₀core, hC₀sub⟩ := exists_core_subset hC₀
      have hC₀ℱ' : C₀ ∈ residual ends (residual ends ℱ J₀) (I' \ I) := h𝒞_sub hC₀core
      have heq : C₀ = C := hCmin C₀ hC₀ℱ' hC₀sub
      exact heq ▸ hC₀core
    · intro hC
      obtain ⟨_, hCmin⟩ := mem_cores.mp hC
      refine mem_cores.mpr ⟨h𝒞_sub hC, fun S hS hSC ↦ ?_⟩
      exact hCmin S (residual_subset ends _ _ hS) hSC
  exact ⟨hpart_i, hpart_ii⟩

/-- Observation at `main.tex:335`: for every core `C ∈ 𝒞 = cores (residual ends ℱ J₀)`,
$d_J(C) = d_I(C)$ where $I' = J \setminus J_0$ and $I$ consists of the edges in $I'$ covering
some core in $\mathcal{C}$. -/
theorem cutDeg_eq_cutDeg_coreEdges [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {J J₀ : Finset E} :
    let 𝒞 := cores (residual ends ℱ J₀)
    let I := coreCoveringEdges ends (J \ J₀) 𝒞
    ∀ C ∈ 𝒞, cutDeg ends J C = cutDeg ends I C := by
  intro 𝒞 I C hC
  have hCnc : ¬ Covers ends J₀ C := (mem_residual.mp (cores_subset _ hC)).2
  rw [cutDeg_eq_card, cutDeg_eq_card]
  congr 1
  ext e
  rw [mem_cutEdges, mem_cutEdges, mem_coreCoveringEdges, mem_sdiff]
  constructor
  · rintro ⟨heJ, hce⟩
    have heJ₀ : e ∉ J₀ := fun h ↦ hCnc (covers_iff.mpr ⟨e, h, hce⟩)
    exact ⟨⟨⟨heJ, heJ₀⟩, C, hC, hce⟩, hce⟩
  · rintro ⟨⟨⟨heJ, _⟩, _⟩, hce⟩
    exact ⟨heJ, hce⟩

end ResidualReduction

section WGMVAlgorithm

/-- Helper: the edge set formed by a list of edges (using classical decidability so structures
need not carry `[DecidableEq E]`). -/
noncomputable def edgeListFinset (L : List E) : Finset E := by
  classical
  exact L.toFinset

/-- Membership in `edgeListFinset`. -/
theorem mem_edgeListFinset {L : List E} {e : E} :
    e ∈ edgeListFinset L ↔ e ∈ L := by
  classical
  simp [edgeListFinset]

/-- `edgeListFinset` equals `List.toFinset` when `[DecidableEq E]` is available. -/
theorem edgeListFinset_eq_toFinset [DecidableEq E] (L : List E) :
    edgeListFinset L = L.toFinset := by
  ext e
  rw [mem_edgeListFinset, List.mem_toFinset]

/-- The dual vector accumulated by a sequence of Phase 1 steps `steps : List (E × ℝ)`. -/
noncomputable def phase1Dual (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (steps : List (E × ℝ)) (S : Finset V) : ℝ := by
  classical
  exact ∑ t : Fin steps.length,
    if S ∈ cores (residual ends ℱ (edgeListFinset ((steps.map Prod.fst).take t.1)))
    then (steps[t.1]).2 else 0

/-- A complete execution of Phase 1 of the WGMV primal-dual algorithm (`main.tex:257-268`) on
graph `(V, E, ends)`, set family `ℱ`, and edge costs `c`. Each entry `(e, ε)` in `steps` records
the edge `e` added in that iteration and the nonnegative dual increment `ε` applied uniformly to
the cores of the current residual family. -/
structure WGMVRun (ends : E → Sym2 V) (ℱ : Finset (Finset V)) (c : E → ℝ) where
  /-- Sequence of `(edge, dual_increment)` pairs chosen in Phase 1. -/
  steps : List (E × ℝ)
  /-- No edge is added more than once in Phase 1. -/
  nodup_edges : (steps.map Prod.fst).Nodup
  /-- Every dual increment is nonnegative. -/
  nonneg_inc : ∀ p ∈ steps, 0 ≤ p.2
  /-- At every iteration `t`, the residual core family is nonempty and the chosen edge covers
  at least one current core. -/
  step_valid : ∀ t : Fin steps.length,
    let J₀ : Finset E := edgeListFinset ((steps.map Prod.fst).take t.1)
    let 𝒞 := cores (residual ends ℱ J₀)
    𝒞.Nonempty ∧ ∃ C ∈ 𝒞, (ends (steps[t.1]).1).Crosses (C : Set V)
  /-- Upon termination of Phase 1, the selected edges cover `ℱ`. -/
  phase1_covers : CoversFamily ends (edgeListFinset (steps.map Prod.fst)) ℱ
  /-- The dual solution accumulated across all iterations is feasible for `(D)`. -/
  dual_feasible : IsDualFeasible ends ℱ c (phase1Dual ends ℱ steps)
  /-- Every edge added in Phase 1 is tight for the final dual solution. -/
  edges_tight : ∀ e ∈ steps.map Prod.fst, IsTightEdge ends ℱ c (phase1Dual ends ℱ steps) e

/-- The ordered list of edges added during Phase 1 of a `WGMVRun`. -/
def WGMVRun.edges {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {c : E → ℝ}
    (run : WGMVRun ends ℱ c) : List E :=
  run.steps.map Prod.fst

/-- The core family $\mathcal{C}_t$ at the beginning of Phase 1 iteration `t`. -/
noncomputable def WGMVRun.iterCores {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {c : E → ℝ}
    (run : WGMVRun ends ℱ c) (t : Fin run.steps.length) : Finset (Finset V) :=
  cores (residual ends ℱ (edgeListFinset (run.edges.take t.1)))

/-- The dual solution `y` produced by Phase 1 of a `WGMVRun`. -/
noncomputable def WGMVRun.dual {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {c : E → ℝ}
    (run : WGMVRun ends ℱ c) : Finset V → ℝ :=
  phase1Dual ends ℱ run.steps

/-- The dual solution `run.dual` is feasible for the dual LP `(D)`. -/
theorem WGMVRun.isDualFeasible {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {c : E → ℝ}
    (run : WGMVRun ends ℱ c) : IsDualFeasible ends ℱ c run.dual :=
  run.dual_feasible

/-- The edge set $J$ returned by the WGMV algorithm after Phase 2 reverse delete. -/
noncomputable def WGMVRun.output [DecidableEq E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} (run : WGMVRun ends ℱ c) : Finset E :=
  reverseDelete ends ℱ run.edges

/-- The returned edge set covers `ℱ`. -/
theorem WGMVRun.output_coversFamily [DecidableEq E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} (run : WGMVRun ends ℱ c) :
    CoversFamily ends run.output ℱ := by
  refine reverseDelete_coversFamily ends ℱ run.edges ?_
  rw [← edgeListFinset_eq_toFinset]
  exact run.phase1_covers

/-- Every edge in the returned solution `run.output` is tight for `run.dual`. -/
theorem WGMVRun.output_tight [DecidableEq E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} (run : WGMVRun ends ℱ c) {e : E} (he : e ∈ run.output) :
    IsTightEdge ends ℱ c run.dual e := by
  have he_edges : e ∈ run.edges :=
    List.mem_toFinset.mp (reverseDelete_subset ends ℱ run.edges he)
  exact run.edges_tight e he_edges

/-- Total dual objective $\sum_{S \in \mathcal{F}} y_S$ expressed across Phase 1 iterations. -/
theorem WGMVRun.sum_dual_eq {ends : E → Sym2 V} {ℱ : Finset (Finset V)} {c : E → ℝ}
    (run : WGMVRun ends ℱ c) :
    ∑ S ∈ ℱ, run.dual S =
      ∑ t : Fin run.steps.length, (run.steps[t.1]).2 * (#(run.iterCores t) : ℝ) := by
  classical
  calc
    ∑ S ∈ ℱ, run.dual S
      = ∑ S ∈ ℱ, ∑ t : Fin run.steps.length,
          if S ∈ run.iterCores t then (run.steps[t.1]).2 else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [WGMVRun.dual, phase1Dual, WGMVRun.iterCores, WGMVRun.edges]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases h : S ∈ cores (residual ends ℱ
              (edgeListFinset ((run.steps.map Prod.fst).take t.1))) <;> simp [h]
    _ = ∑ t : Fin run.steps.length, ∑ S ∈ ℱ,
          if S ∈ run.iterCores t then (run.steps[t.1]).2 else 0 := Finset.sum_comm
    _ = ∑ t : Fin run.steps.length, (run.steps[t.1]).2 * (#(run.iterCores t) : ℝ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hsub : run.iterCores t ⊆ ℱ :=
            (cores_subset _).trans (residual_subset ends ℱ _)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Cost of `run.output` expressed as a sum over Phase 1 iterations (`main.tex:278-290`). -/
theorem WGMVRun.output_cost_eq [DecidableEq E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} (run : WGMVRun ends ℱ c) :
    ∑ e ∈ run.output, c e =
      ∑ t : Fin run.steps.length,
        (run.steps[t.1]).2 * ∑ C ∈ run.iterCores t, (cutDeg ends run.output C : ℝ) := by
  classical
  calc
    ∑ e ∈ run.output, c e
      = ∑ e ∈ run.output, dualEdgeSum ends ℱ run.dual e := by
          refine Finset.sum_congr rfl fun e he ↦ (run.output_tight he).symm
    _ = ∑ S ∈ ℱ, (cutDeg ends run.output S : ℝ) * run.dual S :=
          sum_dualEdgeSum_eq_sum_cutDeg_mul ends ℱ run.dual run.output
    _ = ∑ S ∈ ℱ, ∑ t : Fin run.steps.length,
          if S ∈ run.iterCores t then (cutDeg ends run.output S : ℝ) * (run.steps[t.1]).2
          else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [WGMVRun.dual, phase1Dual, WGMVRun.iterCores, WGMVRun.edges, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases h : S ∈ cores (residual ends ℱ
              (edgeListFinset ((run.steps.map Prod.fst).take t.1))) <;> simp [h]
    _ = ∑ t : Fin run.steps.length, ∑ S ∈ ℱ,
          if S ∈ run.iterCores t then (cutDeg ends run.output S : ℝ) * (run.steps[t.1]).2
          else 0 := Finset.sum_comm
    _ = ∑ t : Fin run.steps.length,
          (run.steps[t.1]).2 * ∑ C ∈ run.iterCores t, (cutDeg ends run.output C : ℝ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hsub : run.iterCores t ⊆ ℱ :=
            (cores_subset _).trans (residual_subset ends ℱ _)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun C _ ↦ mul_comm _ _

/-- Lemma `l:2C'` (`main.tex:338-346`): if for every residual family `ℱ'` of `ℱ` and every
inclusion-minimal cover `I` of `ℱ'` whose edges each cover some `ℱ'`-core we have
$\sum_{C \in \mathcal{C}_{\mathcal{F}'}} d_I(C) \le \rho |\mathcal{C}_{\mathcal{F}'}|$,
then the WGMV solution cost is at most $\rho$ times the dual objective. -/
theorem WGMVRun.cost_le_mul_dual [DecidableEq E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} (run : WGMVRun ends ℱ c) {ρ : ℝ}
    (hbound : ∀ (K I : Finset E),
      let ℱ' := residual ends ℱ K
      IsMinimalCover ends I ℱ' →
      (∀ e ∈ I, ∃ C ∈ cores ℱ', (ends e).Crosses (C : Set V)) →
      (∑ C ∈ cores ℱ', (cutDeg ends I C : ℝ)) ≤ ρ * (#(cores ℱ') : ℝ)) :
    ∑ e ∈ run.output, c e ≤ ρ * ∑ S ∈ ℱ, run.dual S := by
  rw [run.output_cost_eq, run.sum_dual_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hε : 0 ≤ (run.steps[t.1]).2 := run.nonneg_inc _ (List.getElem_mem t.2)
  let pref : List E := run.edges.take t.1
  let suff : List E := run.edges.drop t.1
  have hcat : pref ++ suff = run.edges := List.take_append_drop t.1 run.edges
  have hnd : (pref ++ suff).Nodup := hcat ▸ run.nodup_edges
  have hcov : CoversFamily ends (pref ++ suff).toFinset ℱ := by
    rw [hcat, ← edgeListFinset_eq_toFinset]
    exact run.phase1_covers
  have hmin_I' : IsMinimalCover ends (run.output \ pref.toFinset)
      (residual ends ℱ pref.toFinset) := by
    have h := reverseDelete_suffix_isMinimalCover ends ℱ pref suff hnd hcov
    simpa only [WGMVRun.output, hcat] using h
  have hiter_eq : run.iterCores t = cores (residual ends ℱ pref.toFinset) := by
    simp only [WGMVRun.iterCores, pref, edgeListFinset_eq_toFinset]
  let 𝒞 := cores (residual ends ℱ pref.toFinset)
  let I' := run.output \ pref.toFinset
  let I := coreCoveringEdges ends I' 𝒞
  have hred := residual_isMinimalCover_and_cores hmin_I'
  have hI_min : IsMinimalCover ends I (residual ends ℱ (pref.toFinset ∪ (I' \ I))) := hred.1
  have hI_cores : cores (residual ends ℱ (pref.toFinset ∪ (I' \ I))) = 𝒞 := hred.2
  have hI_edges : ∀ e ∈ I, ∃ C ∈ cores (residual ends ℱ (pref.toFinset ∪ (I' \ I))),
      (ends e).Crosses (C : Set V) := by
    intro e he
    rw [hI_cores]
    exact (mem_coreCoveringEdges.mp he).2
  have hstep := hbound (pref.toFinset ∪ (I' \ I)) I hI_min hI_edges
  rw [hI_cores] at hstep
  have hdeg_eq : ∑ C ∈ 𝒞, (cutDeg ends run.output C : ℝ) = ∑ C ∈ 𝒞, (cutDeg ends I C : ℝ) := by
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have h := cutDeg_eq_cutDeg_coreEdges (ends := ends) (ℱ := ℱ)
      (J := run.output) (J₀ := pref.toFinset) C hC
    exact_mod_cast h
  rw [hiter_eq, hdeg_eq]
  calc
    (run.steps[t.1]).2 * ∑ C ∈ 𝒞, (cutDeg ends I C : ℝ)
      ≤ (run.steps[t.1]).2 * (ρ * (#𝒞 : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep hε
    _ = ρ * ((run.steps[t.1]).2 * (#𝒞 : ℝ)) := by ring

/-- Lemma `l:2C'` (`main.tex:338-346`) against any integral cover `J*` of `ℱ`. -/
theorem WGMVRun.approx_ratio_cover [DecidableEq E] {ends : E → Sym2 V} {ℱ : Finset (Finset V)}
    {c : E → ℝ} (run : WGMVRun ends ℱ c) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbound : ∀ (K I : Finset E),
      let ℱ' := residual ends ℱ K
      IsMinimalCover ends I ℱ' →
      (∀ e ∈ I, ∃ C ∈ cores ℱ', (ends e).Crosses (C : Set V)) →
      (∑ C ∈ cores ℱ', (cutDeg ends I C : ℝ)) ≤ ρ * (#(cores ℱ') : ℝ))
    {Jstar : Finset E} (hJstar : CoversFamily ends Jstar ℱ) :
    ∑ e ∈ run.output, c e ≤ ρ * ∑ e ∈ Jstar, c e :=
  (run.cost_le_mul_dual hbound).trans
    (mul_le_mul_of_nonneg_left (weak_duality_cover hJstar run.dual_feasible) hρ)

/-- Lemma `l:2C'` (`main.tex:338-346`) against any fractional primal solution `x` of `(P)`. -/
theorem WGMVRun.approx_ratio_primal [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ} (run : WGMVRun ends ℱ c) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbound : ∀ (K I : Finset E),
      let ℱ' := residual ends ℱ K
      IsMinimalCover ends I ℱ' →
      (∀ e ∈ I, ∃ C ∈ cores ℱ', (ends e).Crosses (C : Set V)) →
      (∑ C ∈ cores ℱ', (cutDeg ends I C : ℝ)) ≤ ρ * (#(cores ℱ') : ℝ))
    {x : E → ℝ} (hx : IsPrimalFeasible ends ℱ x) :
    ∑ e ∈ run.output, c e ≤ ρ * ∑ e : E, c e * x e :=
  (run.cost_le_mul_dual hbound).trans
    (mul_le_mul_of_nonneg_left (weak_duality_primal hx run.dual_feasible) hρ)

/-- Auxiliary dual vector starting from `y` and appending suffix `steps` after prefix `prev`. -/
private noncomputable def phase1DualFrom (ends : E → Sym2 V) (ℱ : Finset (Finset V))
    (prev : List E) (y : Finset V → ℝ) (steps : List (E × ℝ)) (S : Finset V) : ℝ := by
  classical
  exact y S + ∑ t : Fin steps.length,
    if S ∈ cores (residual ends ℱ (edgeListFinset (prev ++ (steps.map Prod.fst).take t.1)))
    then (steps[t.1]).2 else 0

/-- Constructive existence of a Phase 1 suffix starting from an arbitrary dual-feasible state. -/
private theorem wgmvPhase1_exists_aux [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (ℱ : Finset (Finset V)) (c : E → ℝ) :
    ∀ (n : ℕ) (prev : List E) (y : Finset V → ℝ),
      #(Finset.univ \ edgeListFinset prev) ≤ n →
      prev.Nodup →
      CoversFamily ends Finset.univ ℱ →
      IsDualFeasible ends ℱ c y →
      (∀ e ∈ prev, IsTightEdge ends ℱ c y e) →
      ∃ steps : List (E × ℝ),
        (prev ++ steps.map Prod.fst).Nodup ∧
        (∀ p ∈ steps, 0 ≤ p.2) ∧
        (∀ t : Fin steps.length,
          let J₀ := edgeListFinset (prev ++ (steps.map Prod.fst).take t.1)
          let 𝒞 := cores (residual ends ℱ J₀)
          𝒞.Nonempty ∧ ∃ C ∈ 𝒞, (ends (steps[t.1]).1).Crosses (C : Set V)) ∧
        CoversFamily ends (edgeListFinset (prev ++ steps.map Prod.fst)) ℱ ∧
        IsDualFeasible ends ℱ c (phase1DualFrom ends ℱ prev y steps) ∧
        (∀ e ∈ prev ++ steps.map Prod.fst,
          IsTightEdge ends ℱ c (phase1DualFrom ends ℱ prev y steps) e)
  | 0, prev, y, hn, hnd, hcovU, hy, htight => by
      classical
      have hemp : Finset.univ \ edgeListFinset prev = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      have huniv : edgeListFinset prev = Finset.univ := by
        ext e
        simp only [mem_univ, iff_true]
        by_contra h
        have : e ∈ Finset.univ \ edgeListFinset prev := mem_sdiff.mpr ⟨mem_univ e, h⟩
        rw [hemp] at this
        exact Finset.notMem_empty e this
      have hy_eq : phase1DualFrom ends ℱ prev y [] = y := by
        funext S
        simp [phase1DualFrom]
      refine ⟨[], by simpa using hnd, by simp, fun t ↦ Fin.elim0 t, ?_, ?_, ?_⟩
      · simpa [huniv] using hcovU
      · rwa [hy_eq]
      · simpa [hy_eq] using htight
  | n + 1, prev, y, hn, hnd, hcovU, hy, htight => by
      classical
      by_cases hcov : CoversFamily ends (edgeListFinset prev) ℱ
      · have hy_eq : phase1DualFrom ends ℱ prev y [] = y := by
          funext S
          simp [phase1DualFrom]
        refine ⟨[], by simpa using hnd, by simp, fun t ↦ Fin.elim0 t, ?_, ?_, ?_⟩
        · simpa using hcov
        · rwa [hy_eq]
        · simpa [hy_eq] using htight
      · let 𝒞 := cores (residual ends ℱ (edgeListFinset prev))
        have h𝒞ne : 𝒞.Nonempty := by
          rw [cores_nonempty_iff, Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hcov (residual_eq_empty_iff.mp hemp)
        let A : Finset E := (Finset.univ \ edgeListFinset prev).filter fun e ↦
          ∃ C ∈ 𝒞, (ends e).Crosses (C : Set V)
        have hAne : A.Nonempty := by
          obtain ⟨C, hC⟩ := h𝒞ne
          have hCℱ : C ∈ ℱ := (mem_residual.mp (cores_subset _ hC)).1
          have hCnc : ¬ Covers ends (edgeListFinset prev) C :=
            (mem_residual.mp (cores_subset _ hC)).2
          obtain ⟨e, _, hce⟩ := covers_iff.mp (coversFamily_iff.mp hcovU C hCℱ)
          have heprev : e ∉ edgeListFinset prev :=
            fun h ↦ hCnc (covers_iff.mpr ⟨e, h, hce⟩)
          exact ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ e, heprev⟩, C, hC, hce⟩⟩
        let ratio : E → ℝ := fun e ↦
          (c e - dualEdgeSum ends ℱ y e) / (edgeWeight ends 𝒞 e : ℝ)
        obtain ⟨eStar, heStarA, heStarMin⟩ := Finset.exists_min_image A ratio hAne
        have heStar_notPrev : eStar ∉ prev := by
          intro h
          exact (mem_sdiff.mp (mem_filter.mp heStarA).1).2 (mem_edgeListFinset.mpr h)
        have heStar_cov : ∃ C ∈ 𝒞, (ends eStar).Crosses (C : Set V) := (mem_filter.mp heStarA).2
        have hw_pos : ∀ e ∈ A, (0 : ℝ) < (edgeWeight ends 𝒞 e : ℝ) := by
          intro e heA
          have h1 : 1 ≤ edgeWeight ends 𝒞 e :=
            one_le_edgeWeight_iff.mpr (mem_filter.mp heA).2
          exact_mod_cast h1
        let ε : ℝ := ratio eStar
        have hε_nonneg : 0 ≤ ε := by
          refine div_nonneg ?_ (le_of_lt (hw_pos eStar heStarA))
          linarith [hy.2.2 eStar]
        let y' : Finset V → ℝ := fun S ↦ y S + if S ∈ 𝒞 then ε else 0
        have hdual_y' : ∀ e : E,
            dualEdgeSum ends ℱ y' e = dualEdgeSum ends ℱ y e + ε * (edgeWeight ends 𝒞 e : ℝ) := by
          intro e
          rw [dualEdgeSum_eq_sum_ite, dualEdgeSum_eq_sum_ite]
          have hsplit : ∀ S ∈ ℱ,
              (if (ends e).Crosses (S : Set V) then y' S else 0) =
              (if (ends e).Crosses (S : Set V) then y S else 0) +
              (if (ends e).Crosses (S : Set V) ∧ S ∈ 𝒞 then ε else 0) := by
            intro S _
            simp only [y']
            by_cases h1 : (ends e).Crosses (S : Set V) <;> by_cases h2 : S ∈ 𝒞 <;> simp [h1, h2]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          congr 1
          have h𝒞sub : 𝒞 ⊆ ℱ := (cores_subset _).trans (residual_subset ends ℱ _)
          have h2 : ∑ S ∈ ℱ, (if (ends e).Crosses (S : Set V) ∧ S ∈ 𝒞 then ε else 0) =
              ∑ S ∈ 𝒞, (if (ends e).Crosses (S : Set V) then ε else 0) := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S
            simp only [mem_filter]
            exact ⟨fun ⟨_, hc, hC⟩ ↦ ⟨hC, hc⟩, fun ⟨hC, hc⟩ ↦ ⟨h𝒞sub hC, hc, hC⟩⟩
          rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
            edgeWeight_eq_card]
        have hy'_feas : IsDualFeasible ends ℱ c y' := by
          refine ⟨?_, ?_, ?_⟩
          · intro S hS
            simp only [y']
            split_ifs
            · linarith [hy.1 S hS]
            · linarith [hy.1 S hS]
          · intro S hS
            have hS𝒞 : S ∉ 𝒞 := fun h ↦ hS ((cores_subset _).trans (residual_subset ends ℱ _) h)
            simp [y', hS𝒞, hy.2.1 S hS]
          · intro e
            rw [hdual_y' e]
            by_cases heA : e ∈ A
            · have hmin_le : ε ≤ ratio e := heStarMin e heA
              have hwp := hw_pos e heA
              have hmul : ε * (edgeWeight ends 𝒞 e : ℝ) ≤ c e - dualEdgeSum ends ℱ y e :=
                (le_div_iff₀ hwp).mp hmin_le
              linarith
            · have hw0 : edgeWeight ends 𝒞 e = 0 := by
                rw [edgeWeight_eq_zero_iff]
                intro C hC hce
                by_cases hep : e ∈ edgeListFinset prev
                · exact (mem_residual.mp (cores_subset _ hC)).2 (covers_iff.mpr ⟨e, hep, hce⟩)
                · exact heA (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ e, hep⟩, C, hC, hce⟩)
              simp only [hw0, Nat.cast_zero, mul_zero, add_zero]
              exact hy.2.2 e
        have htight_prev' : ∀ e ∈ prev ++ [eStar], IsTightEdge ends ℱ c y' e := by
          intro e he
          rw [List.mem_append, List.mem_singleton] at he
          rcases he with hep | heq
          · rw [IsTightEdge, hdual_y' e]
            have hw0 : edgeWeight ends 𝒞 e = 0 := by
              rw [edgeWeight_eq_zero_iff]
              intro C hC hce
              exact (mem_residual.mp (cores_subset _ hC)).2
                (covers_iff.mpr ⟨e, mem_edgeListFinset.mpr hep, hce⟩)
            simp only [hw0, Nat.cast_zero, mul_zero, add_zero]
            exact htight e hep
          · rw [heq, IsTightEdge, hdual_y' eStar]
            have hwp : (edgeWeight ends 𝒞 eStar : ℝ) ≠ 0 := ne_of_gt (hw_pos eStar heStarA)
            simp only [ε, ratio, div_mul_cancel₀ _ hwp]
            ring
        have hcard_lt : #(Finset.univ \ edgeListFinset (prev ++ [eStar])) ≤ n := by
          have hsub : Finset.univ \ edgeListFinset (prev ++ [eStar]) ⊂
              Finset.univ \ edgeListFinset prev := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨eStar, mem_sdiff.mpr ⟨mem_univ eStar, ?_⟩, ?_⟩
              · exact fun h ↦ heStar_notPrev (mem_edgeListFinset.mp h)
              · intro h
                exact (mem_sdiff.mp h).2 (mem_edgeListFinset.mpr (by simp))
            · intro x hx
              rw [mem_sdiff] at hx ⊢
              exact ⟨hx.1, fun h ↦ hx.2 (mem_edgeListFinset.mpr
                (List.mem_append_left [eStar] (mem_edgeListFinset.mp h)))⟩
          have hlt := Finset.card_lt_card hsub
          omega
        have hnd' : (prev ++ [eStar]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton eStar, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton] at hy
          subst hy; subst hxy
          exact heStar_notPrev hx
        obtain ⟨tail, htail_nd, htail_nn, htail_val, htail_cov, htail_feas, htail_tight⟩ :=
          wgmvPhase1_exists_aux ends ℱ c n (prev ++ [eStar]) y' hcard_lt hnd' hcovU hy'_feas
            htight_prev'
        let steps : List (E × ℝ) := (eStar, ε) :: tail
        have hmap : prev ++ steps.map Prod.fst = (prev ++ [eStar]) ++ tail.map Prod.fst := by
          simp [steps, List.append_assoc]
        have hyFinal_eq : phase1DualFrom ends ℱ prev y steps =
            phase1DualFrom ends ℱ (prev ++ [eStar]) y' tail := by
          funext S
          simp only [phase1DualFrom, steps, List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, List.map_cons, List.take_zero, List.append_nil,
            List.getElem_cons_zero, List.take_succ_cons, List.getElem_cons_succ, y']
          have htake : ∀ i : Fin tail.length,
              prev ++ eStar :: (tail.map Prod.fst).take i.1 =
              (prev ++ [eStar]) ++ (tail.map Prod.fst).take i.1 := fun i ↦ by
            simp [List.append_assoc]
          have hsum_eq :
              ∑ i : Fin tail.length,
                (if S ∈ cores (residual ends ℱ
                    (edgeListFinset (prev ++ eStar :: (tail.map Prod.fst).take i.1)))
                 then (tail[i.1]).2 else 0) =
              ∑ i : Fin tail.length,
                (if S ∈ cores (residual ends ℱ
                    (edgeListFinset ((prev ++ [eStar]) ++ (tail.map Prod.fst).take i.1)))
                 then (tail[i.1]).2 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [htake i]
          have h0 : (if S ∈ cores (residual ends ℱ (edgeListFinset prev)) then ε else 0) =
              (if S ∈ 𝒞 then ε else 0) := by
            by_cases h : S ∈ 𝒞 <;> simp [𝒞, h]
          rw [hsum_eq, h0]
          ring
        refine ⟨steps, hmap ▸ htail_nd, ?_, ?_, hmap ▸ htail_cov,
          hyFinal_eq.symm ▸ htail_feas, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact hε_nonneg
          · exact htail_nn p hpt
        · intro t
          rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
          · dsimp only [steps]
            simp only [Fin.val_zero, List.map_cons, List.take_zero, List.append_nil,
              List.getElem_cons_zero]
            exact ⟨h𝒞ne, heStar_cov⟩
          · have hj := htail_val j
            dsimp only [steps]
            simp only [Fin.val_succ, List.map_cons, List.take_succ_cons, List.getElem_cons_succ]
            have htake : prev ++ eStar :: (tail.map Prod.fst).take j.1 =
                (prev ++ [eStar]) ++ (tail.map Prod.fst).take j.1 := by
              simp [List.append_assoc]
            simpa only [htake] using hj
        · intro e he
          rw [hyFinal_eq]
          exact htail_tight e (hmap ▸ he)

/-- Whenever a feasible edge cover exists (`CoversFamily ends Finset.univ ℱ`) and edge costs are
nonnegative, there exists a valid execution `WGMVRun ends ℱ c` of the WGMV primal-dual algorithm. -/
theorem wgmvRun_exists [Fintype E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hcov : CoversFamily ends Finset.univ ℱ) (hc : ∀ e : E, 0 ≤ c e) :
    Nonempty (WGMVRun ends ℱ c) := by
  classical
  have hy0 : IsDualFeasible ends ℱ c (fun _ ↦ 0) := by
    refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun e ↦ ?_⟩
    rw [dualEdgeSum_eq_sum_ite]
    simp [hc e]
  obtain ⟨steps, hnd, hnn, hval, hcov1, hfeas, htight⟩ :=
    wgmvPhase1_exists_aux ends ℱ c (Fintype.card E) [] (fun _ ↦ 0)
      (by
        have h : edgeListFinset ([] : List E) = ∅ := by
          ext e; simp [mem_edgeListFinset]
        simp [h])
      List.nodup_nil hcov hy0 (by simp)
  have hdual_eq : phase1DualFrom ends ℱ [] (fun _ ↦ 0) steps = phase1Dual ends ℱ steps := by
    funext S
    simp only [phase1DualFrom, phase1Dual, List.nil_append, zero_add]
  simp only [List.nil_append] at hnd hval hcov1 htight
  rw [hdual_eq] at hfeas htight
  exact ⟨⟨steps, hnd, hnn, hval, hcov1, hfeas, htight⟩⟩

end WGMVAlgorithm

end Papers.arxiv_2504_03910
