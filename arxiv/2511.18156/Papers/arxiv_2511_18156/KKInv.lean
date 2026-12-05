module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18156.Tableaux
public import Papers.arxiv_2511_18156.TunnelHook

import PaperLib.Combinatorics.Enumerative.GarsiaMilne
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# NSym Inverse Kostka Matrix Identity ($\tilde{K}\tilde{K}^{-1} = I$)

Formalizes `lem:dom-lem-thc` and Section 3 (`section:k-k-inv`) of `arXiv:2511.18156v1`.

## Formalization Notes
- `alg:KKinverse-row-labeling` Steps (1)--(2): literal text sets sentinel $m = \ell(\alpha)$ when
  no row satisfies $\sigma(q_i) \neq i$ and returns $(S, T)$ when $m = \ell(\alpha)$, failing when
  $\ell(\alpha) < \ell(\beta)$ and row $\ell(\alpha)$ violates (e.g. $\alpha = [2]$,
  $\beta = [1, 1]$, $S = [[1, 1]]$, $\sigma = [2, 1]$). Repair uses sentinel $\ell(\alpha) + 1$.
-/

@[expose] public section
namespace Papers.arxiv_2511_18156
open Finset

/-! ### Dominance Lemma, Pair Set `A_{α,β}`, and Diagonal Uniqueness -/
section DominanceAndPairs

/-- **Dominance Lemma for Tunnel Hook Coverings** (`lem:dom-lem-thc`). -/
theorem dom_lem_thc {α β : List ℕ+} (hne : (thcSet α β).Nonempty) : CompLexGe α β :=
  let ⟨_, hT⟩ := hne; ((compDominates_iff α β).mpr (sum_take_le_of_thc hT)).compLexGe
/-- Antisymmetry of `CompLexGe` on strong compositions. -/
theorem compLexGe_antisymm {α β : List ℕ+} (h₁ : CompLexGe α β) (h₂ : CompLexGe β α) : α = β := by
  rw [compLexGe_iff_first_diff] at h₁ h₂; rcases h₁ with rfl | ⟨i₁, hp₁, _⟩; · rfl
  rcases h₂ with rfl | ⟨i₂, hp₂, _⟩; · rfl
  rcases lt_trichotomy i₁ i₂ with h | rfl | h <;>
    [exact absurd (hp₂ i₁ h) (by omega); omega; exact absurd (hp₁ i₂ h) (by omega)]
/-- A shape admitting a bounded immaculate tableau has length at most the alphabet bound. -/
theorem length_le_of_boundedIT {m : ℕ} {α : List ℕ+} (S : BoundedIT m α) : α.length ≤ m := by
  by_cases h0 : α.length = 0; · omega
  have hlt : α.length - 1 < α.length := Nat.pred_lt h0
  have := S.1.firstCol_ge_row hlt; have := S.2 (α.length - 1) 0 (firstCol_mem_compDiagramList hlt)
  omega
/-- Signed pair set $A_{\alpha,\beta}$ of pairs `(S, T)` with `0 ≤ Δ(T) = content(S)`. -/
noncomputable def pairSetKKInv (α β : List ℕ+) : Finset (BoundedIT β.length α × THC β) := by
  classical exact Finset.univ.filter fun p ↦ (∀ i : Fin β.length, 0 ≤ p.2.delta i) ∧
    ∀ i : Fin β.length, (p.1.1.content i.1 : ℤ) = p.2.delta i
@[simp] theorem mem_pairSetKKInv {α β : List ℕ+} {p : BoundedIT β.length α × THC β} :
    p ∈ pairSetKKInv α β ↔ (∀ i : Fin β.length, 0 ≤ p.2.delta i) ∧
      ∀ i : Fin β.length, (p.1.1.content i.1 : ℤ) = p.2.delta i := by classical simp [pairSetKKInv]
/-- Any `(S, T) ∈ pairSetKKInv α β` forces `NSym.compWeight α = NSym.compWeight β`. -/
theorem compWeight_eq_of_mem_pairSetKKInv {α β : List ℕ+} {p : BoundedIT β.length α × THC β}
    (hp : p ∈ pairSetKKInv α β) : NSym.compWeight α = NSym.compWeight β := by
  have hs := p.1.1.sum_content_eq_compWeight fun c hc ↦ p.1.2 c.1 c.2 hc
  rw [← Fin.sum_univ_eq_sum_range] at hs
  have hβ : ∑ i : Fin β.length, (β[i].val : ℤ) = (NSym.compWeight β : ℤ) := by
    rw [NSym.compWeight_def, show β.map PNat.val = List.ofFn fun i : Fin β.length ↦ β[i].val
      from List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.sum_ofFn]; push_cast; rfl
  exact_mod_cast (show (∑ i : Fin β.length, (p.1.1.content i.1 : ℤ)) = (NSym.compWeight α : ℤ)
    from by exact_mod_cast hs).symm.trans ((Finset.sum_congr rfl fun i _ ↦
      (mem_pairSetKKInv.mp hp).2 i).trans ((sum_delta_eq p.2).trans hβ))
/-- Factorization of the signed sum over $A_{\alpha,\beta}$ via `itWeakEquivItComp`. -/
theorem sum_sgn_pairSetKKInv_eq (α β : List ℕ+) :
    ∑ p ∈ pairSetKKInv α β, (p.2.sgn : ℤ) = ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α),
      (itCard α γ : ℤ) * ∑ T ∈ thcSet γ β, (T.sgn : ℤ) := by
  classical by_cases hwt : NSym.compWeight α = NSym.compWeight β
  · let thcN := Finset.univ.filter fun T : THC β ↦ ∀ i, 0 ≤ T.delta i
    let w (T : THC β) : Fin β.length → ℕ := fun i ↦ (T.delta i).toNat
    have hmap₁ : ∀ p ∈ pairSetKKInv α β, p.2 ∈ thcN :=
      fun _ hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_pairSetKKInv.mp hp).1⟩
    have hmap₂ : ∀ T ∈ thcN, T.content ∈ NSym.compsOfWeight (NSym.compWeight α) := fun T hT ↦
      NSym.mem_compsOfWeight_iff.mpr ((compWeight_eq_of_mem_thcSet
        ((mem_thcSet_iff _ β T).mpr ⟨(mem_filter.mp hT).2, rfl⟩)).trans hwt.symm)
    have h1 : ∑ p ∈ pairSetKKInv α β, (p.2.sgn : ℤ) =
        ∑ T ∈ thcN, (itCard α T.content : ℤ) * (T.sgn : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap₁]
      refine Finset.sum_congr rfl fun T hT ↦ ?_; have hpos := (mem_filter.mp hT).2
      have heq : ((pairSetKKInv α β).filter fun p ↦ p.2 = T).card =
          (itFinsetWeak β.length α (w T)).card := Finset.card_bij (fun p _ ↦ p.1)
        (fun _ hp ↦ mem_itFinsetWeak.mpr fun i ↦ Int.natCast_inj.mp (by rw [(mem_pairSetKKInv.mp
          (mem_filter.mp hp).1).2 i, (mem_filter.mp hp).2, Int.toNat_of_nonneg (hpos i)]))
        (fun _ h₁ _ h₂ h ↦ Prod.ext h ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
        (fun S hS ↦ ⟨(S, T), mem_filter.mpr ⟨mem_pairSetKKInv.mpr ⟨hpos, fun i ↦ (congrArg
          Nat.cast (mem_itFinsetWeak.mp hS i)).trans (Int.toNat_of_nonneg (hpos i))⟩, rfl⟩, rfl⟩)
      have hfl : NSym.flattenIntSeq (fun i ↦ ((w T i : ℕ) : ℤ)) = T.content := by
        rw [T.content_def]; congr 1; funext i; have := hpos i; dsimp [w]; omega
      rw [Finset.sum_congr rfl (fun _ hp ↦ by rw [(mem_filter.mp hp).2]), Finset.sum_const,
        nsmul_eq_mul, heq, ← Fintype.card_coe (itFinsetWeak β.length α (w T)),
        (Fintype.card_congr (itWeakEquivItComp α (w T))).trans (Fintype.card_coe _), hfl]; rfl
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmap₂]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [show thcN.filter (fun T ↦ T.content = γ) = thcSet γ β from by
      ext T; simp [thcN, mem_thcSet_iff], Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT ↦ by rw [((mem_thcSet_iff γ β T).mp hT).2]
  · rw [Finset.eq_empty_of_forall_notMem fun _ hp ↦ hwt (compWeight_eq_of_mem_pairSetKKInv hp),
      Finset.sum_empty]; exact (Finset.sum_eq_zero fun _ hγ ↦ by
      rw [Finset.eq_empty_of_forall_notMem fun _ hT ↦ hwt ((NSym.mem_compsOfWeight_iff.mp
        hγ).symm.trans (compWeight_eq_of_mem_thcSet hT)), Finset.sum_empty, mul_zero]).symm
/-- **Diagonal Uniqueness** (`lem:diag-pairs-k-kinv-1`): `pairSetKKInv α α` is a singleton. -/
theorem pairSetKKInv_self_eq_singleton (α : List ℕ+) :
    pairSetKKInv α α = {(highestWeightBoundedIT α, (permToTHC _ 1 : THC α))} := by
  rw [Finset.eq_singleton_iff_unique_mem]; refine ⟨mem_pairSetKKInv.mpr ⟨fun i ↦ by
    rw [(permToTHC _ 1 : THC α).delta_eq, perm_permToTHC]; simp, fun i ↦ by
    change ((ImmaculateTableau.highestWeightIT α).content i.1 : ℤ) = _
    rw [ImmaculateTableau.content_highestWeightIT, List.getD_eq_getElem _ _ (by simp),
      List.getElem_map, (permToTHC _ 1 : THC α).delta_eq, perm_permToTHC]; simp⟩, fun p hp ↦ ?_⟩
  rcases mem_pairSetKKInv.mp hp with ⟨hpos, hcnt⟩
  let w : Fin α.length → ℕ := fun i ↦ (p.2.delta i).toNat
  have hflat : NSym.flattenIntSeq (fun i ↦ ((w i : ℕ) : ℤ)) = p.2.content := by
    rw [p.2.content_def]; congr 1; funext i; have := hpos i; dsimp [w]; omega
  have heq := compLexGe_antisymm (hflat ▸ dom_lem_IT ⟨_, (itWeakEquivItComp α w ⟨p.1,
    mem_itFinsetWeak.mpr fun i ↦ by have := hcnt i; dsimp [w]; omega⟩).2⟩)
    (dom_lem_thc ⟨p.2, (mem_thcSet_iff _ α p.2).mpr ⟨hpos, rfl⟩⟩)
  have hp2 : p.2 = (permToTHC _ 1 : THC α) :=
    (thc_self_unique α ▸ mem_singleton).mp ((mem_thcSet_iff α α p.2).mpr ⟨hpos, heq.symm⟩)
  exact Prod.ext ((itFinset_self_eq_singleton α ▸ mem_singleton).mp (mem_itFinset.mpr fun k ↦
    Int.natCast_inj.mp (by have hk := hcnt k; rw [hp2, (permToTHC _ 1 : THC α).delta_eq,
      perm_permToTHC] at hk; simpa using hk))) hp2
/-- Signed sum on `pairSetKKInv α α` equals `1`. -/
theorem sum_sgn_pairSetKKInv_self (α : List ℕ+) : ∑ p ∈ pairSetKKInv α α, (p.2.sgn : ℤ) = 1 := by
  rw [pairSetKKInv_self_eq_singleton α, Finset.sum_singleton, sgn_permToTHC_one]; rfl
end DominanceAndPairs

/-! ### Row Maxima, Prefix Characterization, and Row Replacement -/
section RowMaximaAndUpdates
/-- Entries (in `Fin β.length`) in row `i` of `S : BoundedIT β.length α`. -/
def rowEntries {α β : List ℕ+} (S : BoundedIT β.length α) (i : Fin α.length) :
    Finset (Fin β.length) := Finset.univ.image fun j : Fin α[i].val ↦
  ⟨S.1 i.1 j.1, S.2 i.1 j.1 (mem_compDiagramList.mpr ⟨i.2, j.2⟩)⟩
@[simp] theorem mem_rowEntries {α β : List ℕ+} {S : BoundedIT β.length α} {i : Fin α.length}
    {k : Fin β.length} : k ∈ rowEntries S i ↔ ∃ j : Fin α[i].val, S.1 i.1 j.1 = k.1 := by
  simp [rowEntries, Fin.ext_iff]
theorem rowEntries_nonempty {α β : List ℕ+} (S : BoundedIT β.length α) (i : Fin α.length) :
    (rowEntries S i).Nonempty := ⟨⟨S.1 i.1 0, S.2 i.1 0 (firstCol_mem_compDiagramList i.2)⟩,
  mem_rowEntries.mpr ⟨⟨0, α[i].pos⟩, rfl⟩⟩
/-- Row maximum `q_i`: the entry `k ∈ rowEntries S i` maximizing `T.perm k`. -/
def rowMax {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β) (i : Fin α.length) :
    Fin β.length :=
  T.perm.symm (((rowEntries S i).image T.perm).max' ((rowEntries_nonempty S i).image T.perm))
theorem rowMax_mem {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β) (i : Fin α.length) :
    rowMax S T i ∈ rowEntries S i := by
  rcases Finset.mem_image.mp (Finset.max'_mem _ ((rowEntries_nonempty S i).image T.perm))
    with ⟨k, _, h⟩; rwa [rowMax, ← h, Equiv.symm_apply_apply]
theorem perm_le_perm_rowMax {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β)
    {i : Fin α.length} {k : Fin β.length} (hk : k ∈ rowEntries S i) :
    T.perm k ≤ T.perm (rowMax S T i) := by
  rw [rowMax, Equiv.apply_symm_apply]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hk)
theorem rowMax_eq_of_mem_rowEntries {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    {i : Fin α.length} {q : Fin β.length} (hq : q ∈ rowEntries S i)
    (hmax : ∀ k ∈ rowEntries S i, T.perm k ≤ T.perm q) : q = rowMax S T i :=
  T.perm.injective (le_antisymm (perm_le_perm_rowMax S T hq) (hmax _ (rowMax_mem S T i)))
/-- **Prefix-Matching Lemma** (`lem: qis-give-alpha-and-beta`). -/
theorem qis_prefix_eq {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β) {M : ℕ} (hM : M ≤ α.length)
    (hq : ∀ i : Fin α.length, i.1 < M → (T.perm (rowMax S T i) : ℕ) = i.1) {i : ℕ} (hi : i < M) :
    α[i]'(hi.trans_le hM) = β[i]'(hi.trans_le (hM.trans (length_le_of_boundedIT S))) ∧
      (∀ j < (α[i]'(hi.trans_le hM)).val, S.1 i j = i) ∧
      (rowMax S T ⟨i, hi.trans_le hM⟩ : ℕ) = i ∧
      (T.perm ⟨i, hi.trans_le (hM.trans (length_le_of_boundedIT S))⟩ : ℕ) = i := by
  have hβ := length_le_of_boundedIT S
  suffices hmain : ∀ r < M, ∀ (hrα : r < α.length) (hrβ : r < β.length), α[r] = β[r] ∧
      (∀ j < α[r].val, S.1 r j = r) ∧ (rowMax S T ⟨r, hrα⟩ : ℕ) = r ∧
      (T.perm ⟨r, hrβ⟩ : ℕ) = r from hmain i hi (hi.trans_le hM) (hi.trans_le (hM.trans hβ))
  intro r; induction r using Nat.strong_induction_on with | ind r ih =>
    intro hrM hrα hrβ
    have ihP (t : ℕ) (ht : t < r) (htβ : t < β.length) : (T.perm ⟨t, htβ⟩ : ℕ) = t :=
      (ih t ht (ht.trans hrM) ((ht.trans hrM).trans_le hM) htβ).2.2.2
    have hge_perm : r ≤ (T.perm ⟨r, hrβ⟩ : ℕ) := by_contra fun hlt ↦ absurd (congrArg Fin.val
      (T.perm.injective (Fin.ext (ihP _ (by omega) (T.perm ⟨r, hrβ⟩).2).symm))) (by dsimp; omega)
    have hcell_row (x y : ℕ) (hc : (x, y) ∈ compDiagramList α) (hxy : S.1 x y = r) : x = r := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | _
      · have := (ih x hlt (hlt.trans hrM) (mem_compDiagramList.mp hc).1 ((mem_compDiagramList.mp
          hc).1.trans_le hβ)).2.1 y (mem_compDiagramList.mp hc).2; omega
      · have := S.1.entry_ge_row hc; omega
    have hcnt_pos : 0 < S.1.content r := by
      have hc0 := (mem_pairSetKKInv.mp hmem).2 ⟨r, hrβ⟩; rw [T.delta_eq] at hc0
      have := β[r].pos; dsimp at hc0; omega
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (ImmaculateTableau.content_apply S.1 r ▸ hcnt_pos)
    rcases mem_filter.mp hab with ⟨hcell, hSab⟩; obtain rfl := hcell_row a b hcell hSab
    have hqm : (T.perm (rowMax S T ⟨a, hrα⟩) : ℕ) = a := hq ⟨a, hrα⟩ hrM
    have hperm_eq : (T.perm ⟨a, hrβ⟩ : ℕ) = a := le_antisymm ((Fin.le_def.mp (perm_le_perm_rowMax
      S T (mem_rowEntries.mpr ⟨⟨b, (mem_compDiagramList.mp hcell).2⟩, hSab⟩))).trans_eq hqm)
      hge_perm
    have hrow_all (j : ℕ) (hj : j < α[a].val) : S.1 a j = a := by
      have := S.1.entry_ge_row (mem_compDiagramList.mpr ⟨hrα, hj⟩)
      have hle2 : (T.perm ⟨S.1 a j, S.2 a j (mem_compDiagramList.mpr ⟨hrα, hj⟩)⟩ : ℕ) ≤ a :=
        (Fin.le_def.mp (perm_le_perm_rowMax S T (mem_rowEntries.mpr ⟨⟨j, hj⟩, rfl⟩))).trans_eq hqm
      rcases lt_or_eq_of_le hle2 with hlt | heq
      · exact absurd (congrArg Fin.val (T.perm.injective
          (Fin.ext (ihP _ hlt (T.perm _).2).symm))) (by dsimp; omega)
      · exact congrArg Fin.val (T.perm.injective (Fin.ext (heq.trans hperm_eq.symm)))
    have hcnt_r : S.1.content a = α[a].val := by
      have h1 := card_filter_fst_compDiagramList α a
      rw [List.getD_eq_getElem _ _ (by simpa using hrα), List.getElem_map] at h1
      rw [ImmaculateTableau.content_apply, ← h1]; congr 1; ext ⟨x, y⟩; simp only [mem_filter]
      exact ⟨fun ⟨hc, hxy⟩ ↦ ⟨hc, hcell_row x y hc hxy⟩,
        fun ⟨hc, hrx⟩ ↦ ⟨hc, by subst hrx; exact hrow_all y (mem_compDiagramList.mp hc).2⟩⟩
    have hc := (mem_pairSetKKInv.mp hmem).2 ⟨a, hrβ⟩; rw [hcnt_r, T.delta_eq, hperm_eq] at hc
    dsimp at hc; exact ⟨PNat.eq (by omega), hrow_all,
      congrArg Fin.val (T.perm.injective (Fin.ext (hqm.trans hperm_eq.symm))), hperm_eq⟩
/-- On `pairSetKKInv α β`, every row maximum satisfies `T.perm (q_i) = i` iff `α = β`. -/
theorem forall_rowMax_eq_iff {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β) :
    (∀ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) = i.1) ↔ α = β := by
  refine ⟨fun hq ↦ ?_, fun h ↦ by
    subst h; rcases Prod.ext_iff.mp ((pairSetKKInv_self_eq_singleton α ▸ mem_singleton).mp
      hmem) with ⟨rfl, rfl⟩; intro i
    rcases mem_rowEntries.mp (rowMax_mem (highestWeightBoundedIT α)
      (permToTHC _ 1 : THC α) i) with ⟨j, hj⟩
    change (ImmaculateTableau.highestWeightIT α) i.1 j.1 = _ at hj
    rw [ImmaculateTableau.highestWeightIT_apply, ite_eq_left (mem_compDiagramList.mpr ⟨i.2, j.2⟩)]
      at hj; rw [perm_permToTHC]; simp [hj]⟩
  have hsplit : β = α ++ β.drop α.length := List.ext_getElem
    (by simp [length_le_of_boundedIT S]) fun i _ _ ↦ if hia : i < α.length then by
      rw [List.getElem_append_left (by simpa using hia)]
      exact (qis_prefix_eq hmem le_rfl (fun j _ ↦ hq j) hia).1.symm
    else by rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hia),
      List.getElem_drop]; congr 1; omega
  have hb := congrArg NSym.compWeight hsplit
  rw [NSym.compWeight_append, ← compWeight_eq_of_mem_pairSetKKInv hmem] at hb
  rw [hsplit, NSym.compWeight_eq_zero_iff.mp (by omega : NSym.compWeight (β.drop α.length) = 0),
    List.append_nil]
/-- List of entries in row `i` of `T' : ImmaculateTableau α`. -/
def tabRowList {α : List ℕ+} (T' : ImmaculateTableau α) (i : Fin α.length) : List ℕ :=
  List.ofFn fun j : Fin α[i].val ↦ T' i.1 j.1
@[simp] theorem length_tabRowList {α : List ℕ+} (T' : ImmaculateTableau α) (i : Fin α.length) :
    (tabRowList T' i).length = α[i].val := by simp [tabRowList]
@[simp] theorem getElem_tabRowList {α : List ℕ+} (T' : ImmaculateTableau α) (i : Fin α.length)
    (j : ℕ) (hj : j < (tabRowList T' i).length) : (tabRowList T' i)[j] = T' i.1 j := by
  simp only [tabRowList, List.getElem_ofFn]
theorem mem_rowEntries_iff_mem_tabRowList {α β : List ℕ+} {S : BoundedIT β.length α}
    {i : Fin α.length} {k : Fin β.length} : k ∈ rowEntries S i ↔ k.1 ∈ tabRowList S.1 i := by
  rw [mem_rowEntries, tabRowList, List.mem_ofFn]
theorem sortedLE_tabRowList {α : List ℕ+} (T' : ImmaculateTableau α) (i : Fin α.length) :
    (tabRowList T' i).SortedLE := by
  rw [List.sortedLE_iff_pairwise, List.pairwise_iff_getElem]; intro a b _ hb hab
  simpa [getElem_tabRowList] using T'.row_weak hab
    (mem_compDiagramList.mpr ⟨i.2, by simpa using hb⟩)
theorem content_eq_sum_count_tabRowList {α : List ℕ+} (T' : ImmaculateTableau α) (k : ℕ) :
    T'.content k = ∑ i : Fin α.length, (tabRowList T' i).count k := by
  rw [ImmaculateTableau.content_apply, compDiagramList_def, Finset.filter_biUnion, card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [filter_image, card_image_of_injective _
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2), tabRowList, List.count_ofFn, Finset.card_filter,
      Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  · intro u _ v _ huv; rw [Function.onFun, disjoint_left]; rintro c hcu hcv
    rcases mem_image.mp (mem_filter.mp hcu).1 with ⟨_, _, rfl⟩
    rcases mem_image.mp (mem_filter.mp hcv).1 with ⟨_, _, h⟩
    exact huv (Fin.ext (Prod.ext_iff.mp h).1.symm)
/-- Replacement row list in Step (3b): replace one `q` with `p` and sort weakly increasing. -/
def replaceRowList {m : ℕ} {α : List ℕ+} (S : BoundedIT m α) (i : Fin α.length)
    (p q : Fin m) : List ℕ := (p.1 :: (tabRowList S.1 i).erase q.1).mergeSort (· ≤ ·)
theorem perm_replaceRowList {m : ℕ} {α : List ℕ+} (S : BoundedIT m α) (i : Fin α.length)
    (p q : Fin m) : (replaceRowList S i p q).Perm (p.1 :: (tabRowList S.1 i).erase q.1) :=
  List.mergeSort_perm _ _
theorem sortedLE_replaceRowList {m : ℕ} {α : List ℕ+} (S : BoundedIT m α) (i : Fin α.length)
    (p q : Fin m) : (replaceRowList S i p q).SortedLE := List.sortedLE_mergeSort
theorem length_replaceRowList {m : ℕ} {α : List ℕ+} {S : BoundedIT m α} {i : Fin α.length}
    {q : Fin m} (hq : q.1 ∈ tabRowList S.1 i) (p : Fin m) :
    (replaceRowList S i p q).length = α[i].val := by
  rw [(perm_replaceRowList S i p q).length_eq, List.length_cons, List.length_erase_of_mem hq,
    length_tabRowList]; have := α[i].pos; omega
private lemma head_eq_of_sortedLE {l : List ℕ} {r : ℕ} (hs : l.SortedLE) (hl : 0 < l.length)
    (hmem : r ∈ l) (hge : ∀ x ∈ l, r ≤ x) : l[0] = r := by
  obtain ⟨j, _, rfl⟩ := List.getElem_of_mem hmem
  exact le_antisymm ((List.sortedLE_iff_getElem_le_getElem_of_le.mp hs) (Nat.zero_le j))
    (hge _ (List.getElem_mem hl))
private lemma count_replaceRowList {m : ℕ} {α : List ℕ+} {S : BoundedIT m α} {i : Fin α.length}
    {p q : Fin m} (hq : q.1 ∈ tabRowList S.1 i) (hpq : p ≠ q) (k : ℕ) :
    ((replaceRowList S i p q).count k : ℤ) - ((tabRowList S.1 i).count k : ℤ) =
      if k = p.1 then 1 else if k = q.1 then -1 else 0 := by
  rw [(perm_replaceRowList S i p q).count_eq k, List.count_cons, List.count_erase]
  have hne := Fin.val_ne_of_ne hpq; have hpos := List.count_pos_iff.mpr hq
  by_cases hkp : k = p.1 <;> by_cases hkq : k = q.1
  · exact absurd (hkp.symm.trans hkq) hne
  · subst hkp; simp [beq_iff_eq, hne.symm]
  · subst hkq; simp [beq_iff_eq, hne, hne.symm]; omega
  · simp [beq_iff_eq, hkp, hkq, Ne.symm hkp, Ne.symm hkq]
/-- Replace row `m` of `S : BoundedIT k α` with a sorted list of matching length and col 0. -/
def updateRowBoundedIT {k : ℕ} {α : List ℕ+} (S : BoundedIT k α) (m : Fin α.length)
    (row : List ℕ) (hlen : row.length = α[m].val) (hsort : row.SortedLE)
    (hbd : ∀ x ∈ row, x < k) (hcol0 : row[0]'(hlen ▸ α[m].pos) = S.1 m.1 0) : BoundedIT k α :=
  ⟨{ entry := fun i j ↦ if i = m.1 then row.getD j 0 else S.1 i j
     row_weak' := fun {i j₁ j₂} hj h₂ ↦ if him : i = m.1 then by
       have hj₂ : j₂ < row.length := hlen ▸ (by simpa [him] using (mem_compDiagramList.mp h₂).2)
       simpa only [him, ↓reduceIte, List.getD_eq_getElem _ _ (hj.trans hj₂), List.getD_eq_getElem
         _ _ hj₂] using List.sortedLE_iff_getElem_le_getElem_of_le.mp hsort hj.le
     else by simp only [him, ↓reduceIte]; exact S.1.row_weak hj h₂
     firstCol_strict' := fun {i₁ i₂} hi h₂ ↦ by
       have hc (i : ℕ) : (if i = m.1 then row.getD 0 0 else S.1 i 0) = S.1 i 0 := by
         split_ifs with him <;> [rw [List.getD_eq_getElem _ _ (hlen ▸ α[m].pos), hcol0, him]; rfl]
       change (if i₁ = m.1 then row.getD 0 0 else S.1 i₁ 0) <
         if i₂ = m.1 then row.getD 0 0 else S.1 i₂ 0
       rw [hc i₁, hc i₂]; exact S.1.firstCol_strict hi h₂
     zeros' := fun {i j} hn ↦ if him : i = m.1 then by rw [ite_eq_left him, List.getD_eq_default
       _ _ (hlen ▸ Nat.le_of_not_lt fun hj ↦ hn (him ▸ mem_compDiagramList.mpr ⟨m.2, hj⟩))]
     else by rw [ite_eq_right him, S.1.zeros hn] },
   fun i j hij ↦ by
     change (if i = m.1 then row.getD j 0 else S.1 i j) < k; by_cases him : i = m.1
     · have hj : j < row.length := hlen ▸ (by simpa [him] using (mem_compDiagramList.mp hij).2)
       rw [ite_eq_left him, List.getD_eq_getElem _ _ hj]; exact hbd _ (List.getElem_mem hj)
     · rw [ite_eq_right him]; exact S.2 i j hij⟩
theorem tabRowList_updateRowBoundedIT {k : ℕ} {α : List ℕ+} (S : BoundedIT k α)
    (m i : Fin α.length) (row : List ℕ) (hlen : row.length = α[m].val) (hsort : row.SortedLE)
    (hbd : ∀ x ∈ row, x < k) (hcol0 : row[0]'(hlen ▸ α[m].pos) = S.1 m.1 0) :
    tabRowList (updateRowBoundedIT S m row hlen hsort hbd hcol0).1 i =
      if i = m then row else tabRowList S.1 i := by
  split_ifs with him <;> refine List.ext_getElem (by simp [hlen, him]) fun j hj _ ↦ ?_
  · subst him; rw [getElem_tabRowList]; change (if i.1 = i.1 then row.getD j 0 else S.1 i.1 j) =
      row[j]; rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (hlen ▸ (by simpa using hj))]
  · rw [getElem_tabRowList, getElem_tabRowList]; change (if i.1 = m.1 then row.getD j 0 else
      S.1 i.1 j) = S.1 i.1 j; rw [ite_eq_right (Fin.val_ne_of_ne him)]
end RowMaximaAndUpdates

/-! ### The Involution `phi` (`alg:KKinverse-row-labeling` & `thm:changehooklengths`) -/
section InvolutionPhi

/-- Smallest violating row `m : Fin α.length` where `T.perm (rowMax S T m) ≠ m`. -/
noncomputable def minViolatingRow {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) : Fin α.length :=
  have hN : ∃ i, ∃ hi : i < α.length, (T.perm (rowMax S T ⟨i, hi⟩) : ℕ) ≠ i :=
    let ⟨i, hi⟩ := h; ⟨i.1, i.2, hi⟩
  ⟨Nat.find hN, (Nat.find_spec hN).1⟩
theorem minViolatingRow_spec {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    (T.perm (rowMax S T (minViolatingRow S T h)) : ℕ) ≠ (minViolatingRow S T h).1 :=
  (Nat.find_spec (p := fun i ↦ ∃ hi : i < α.length, (T.perm (rowMax S T ⟨i, hi⟩) : ℕ) ≠ i) _).2
theorem minViolatingRow_min {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) {i : Fin α.length}
    (hi : i < minViolatingRow S T h) : (T.perm (rowMax S T i) : ℕ) = i.1 := by_contra fun hn ↦
  Nat.find_min (p := fun j ↦ ∃ hj : j < α.length, (T.perm (rowMax S T ⟨j, hj⟩) : ℕ) ≠ j) _ hi
    ⟨i.2, hn⟩
private lemma le_perm_of_prefix {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β) {m : Fin α.length}
    (hmin : ∀ i : Fin α.length, i < m → (T.perm (rowMax S T i) : ℕ) = i.1)
    (x : Fin β.length) (hmx : m.1 ≤ x.1) : m.1 ≤ (T.perm x : ℕ) := by_contra fun hlt ↦
  absurd (congrArg Fin.val (T.perm.injective
    (Fin.ext (qis_prefix_eq hmem m.2.le hmin (Nat.lt_of_not_le hlt)).2.2.2.symm))) (by dsimp; omega)
theorem minViolatingRow_lt_perm {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    (minViolatingRow S T h).1 < (T.perm (rowMax S T (minViolatingRow S T h)) : ℕ) := by
  rcases mem_rowEntries.mp (rowMax_mem S T (minViolatingRow S T h)) with ⟨j, hj⟩
  have hle := le_perm_of_prefix hmem (fun _ hi ↦ minViolatingRow_min S T h hi) _
    (hj ▸ S.1.entry_ge_row (mem_compDiagramList.mpr ⟨(minViolatingRow S T h).2, j.2⟩))
  have hne := minViolatingRow_spec S T h; change (minViolatingRow S T h).1 < _; omega
/-- Partner letter `p = T.perm⁻¹ (T.perm q_m - 1)` in Step (3b) of `alg:KKinverse-row-labeling`. -/
noncomputable def partnerEntry {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) : Fin β.length :=
  T.perm.symm ⟨(T.perm (rowMax S T (minViolatingRow S T h)) : ℕ) - 1,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (T.perm (rowMax S T (minViolatingRow S T h))).2⟩
theorem perm_partnerEntry {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    (T.perm (partnerEntry S T h) : ℕ) = (T.perm (rowMax S T (minViolatingRow S T h)) : ℕ) - 1 :=
  by dsimp [partnerEntry]; simp
theorem partnerEntry_ne_rowMax {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    partnerEntry S T h ≠ rowMax S T (minViolatingRow S T h) := fun heq ↦ by
  have h1 := perm_partnerEntry S T h; have := minViolatingRow_lt_perm hmem h; rw [heq] at h1; omega
private lemma minViolatingRow_le_partnerEntry {α β : List ℕ+} {S : BoundedIT β.length α}
    {T : THC β} (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    (minViolatingRow S T h).1 ≤ (partnerEntry S T h).1 := by_contra fun hlt ↦ by
  have := perm_partnerEntry S T h; have := minViolatingRow_lt_perm hmem h
  have hval := (qis_prefix_eq hmem (minViolatingRow S T h).2.le
    (fun _ hi ↦ minViolatingRow_min S T h hi) (Nat.lt_of_not_le hlt)).2.2.2
  rw [Fin.eta] at hval; omega
/-- First-column and replacement-row invariance needed for `phi` well-definedness. -/
theorem firstCol_and_mem_replaceRowList {α β : List ℕ+} {S : BoundedIT β.length α}
    {T : THC β} (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    let m := minViolatingRow S T h; let q := rowMax S T m; let p := partnerEntry S T h
    let newRow := replaceRowList S m p q
    have hq_mem : q.1 ∈ tabRowList S.1 m := mem_rowEntries_iff_mem_tabRowList.mp (rowMax_mem S T m)
    S.1 m.1 0 = m.1 ∧ m.1 ∈ newRow ∧
      newRow[0]'(length_replaceRowList hq_mem p ▸ α[m].pos) = S.1 m.1 0 := by
  intro m q p newRow hq_mem; have hmβ : m.1 < β.length := m.2.trans_le (length_le_of_boundedIT S)
  have hge_perm := le_perm_of_prefix hmem (fun _ ↦ minViolatingRow_min S T h) ⟨m.1, hmβ⟩ le_rfl
  have hc := (mem_pairSetKKInv.mp hmem).2 ⟨m.1, hmβ⟩; rw [T.delta_eq] at hc
  have := β[m.1].pos; dsimp at hc
  have hcnt_row : S.1.content m.1 = (tabRowList S.1 m).count m.1 := by
    rw [content_eq_sum_count_tabRowList, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
    intro i _ him; rw [List.count_eq_zero]; intro hm_i; dsimp [tabRowList] at hm_i
    rcases List.mem_ofFn.mp hm_i with ⟨j, hje⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne him) with hlt | _
    · have := (qis_prefix_eq hmem m.2.le (fun _ ↦ minViolatingRow_min S T h) hlt).2.1 j.1 j.2
      omega
    · have hge : i.1 ≤ S.1 i.1 j.1 := S.1.entry_ge_row (mem_compDiagramList.mpr ⟨i.2, j.2⟩); omega
  have hm_old : m.1 ∈ tabRowList S.1 m := List.count_pos_iff.mp (by omega)
  have hold_ge : ∀ x ∈ tabRowList S.1 m, m.1 ≤ x := fun x hx ↦ let ⟨j, hj⟩ := List.mem_ofFn.mp hx
    hj ▸ S.1.entry_ge_row (mem_compDiagramList.mpr ⟨m.2, j.2⟩)
  have hS0 : S.1 m.1 0 = m.1 := (getElem_tabRowList S.1 m 0 (by simp)).symm.trans
    (head_eq_of_sortedLE (sortedLE_tabRowList S.1 m) (by simp) hm_old hold_ge)
  have hm_new : m.1 ∈ newRow := (perm_replaceRowList S m p q).mem_iff.mpr <|
    List.mem_cons_of_mem _ <| if hqm : q.1 = m.1 then List.count_pos_iff.mp (by
      have hpm : m.1 < (T.perm ⟨m.1, hmβ⟩ : ℕ) :=
        (Fin.ext hqm : q = ⟨m.1, hmβ⟩) ▸ minViolatingRow_lt_perm hmem h
      rw [hqm, List.count_erase_self]; omega)
    else (List.mem_erase_of_ne (Ne.symm hqm)).mpr hm_old
  have hnew_ge : ∀ x ∈ newRow, m.1 ≤ x := fun x hx ↦ ((perm_replaceRowList S m p q).mem_iff.mp hx
    |> List.mem_cons.mp).elim (· ▸ minViolatingRow_le_partnerEntry hmem h)
    (hold_ge x ∘ List.mem_of_mem_erase)
  exact ⟨hS0, hm_new, hS0.symm ▸ head_eq_of_sortedLE (sortedLE_replaceRowList S m p q)
    (length_replaceRowList hq_mem p ▸ α[m].pos) hm_new hnew_ge⟩

/-- Sign-reversing involution $\phi_{\alpha,\beta}$ (`alg:KKinverse-row-labeling` with sharp
repaired branching on `∃ i, T.perm (rowMax S T i) ≠ i`). -/
noncomputable def phi (α β : List ℕ+) (x : BoundedIT β.length α × THC β) :
    BoundedIT β.length α × THC β := if hx : x ∈ pairSetKKInv α β then
  if h : ∃ i : Fin α.length, (x.2.perm (rowMax x.1 x.2 i) : ℕ) ≠ i.1 then
    let m := minViolatingRow x.1 x.2 h; let q := rowMax x.1 x.2 m; let p := partnerEntry x.1 x.2 h
    have hbd : ∀ y ∈ replaceRowList x.1 m p q, y < β.length := fun y hy ↦ by
      rw [(perm_replaceRowList x.1 m p q).mem_iff, List.mem_cons] at hy
      rcases hy with rfl | hy'; · exact p.2
      rcases List.mem_ofFn.mp (List.mem_of_mem_erase hy') with ⟨j, rfl⟩
      exact x.1.2 m.1 j.1 (mem_compDiagramList.mpr ⟨m.2, j.2⟩)
    (updateRowBoundedIT x.1 m (replaceRowList x.1 m p q) (length_replaceRowList
      (mem_rowEntries_iff_mem_tabRowList.mp (rowMax_mem _ _ _)) p)
      (sortedLE_replaceRowList x.1 m p q) hbd (firstCol_and_mem_replaceRowList hx h).2.2,
     permToTHC _ (Equiv.swap (x.2.perm p) (x.2.perm q) * x.2.perm))
  else x else x
theorem phi_of_not_mem {α β : List ℕ+} {x : BoundedIT β.length α × THC β}
    (hx : x ∉ pairSetKKInv α β) : phi α β x = x := dite_eq_right hx
theorem phi_of_forall_eq {α β : List ℕ+} {x : BoundedIT β.length α × THC β}
    (hq : ∀ i : Fin α.length, (x.2.perm (rowMax x.1 x.2 i) : ℕ) = i.1) : phi α β x = x :=
  if hx : x ∈ pairSetKKInv α β then (dite_eq_left hx).trans (dite_eq_right (by push Not; exact hq))
  else phi_of_not_mem hx
/-- Fixed-point property of `phi α α` (`thm:changehooklengths`). -/
theorem phi_self (α : List ℕ+) (x : BoundedIT α.length α × THC α) : phi α α x = x :=
  if hx : x ∈ pairSetKKInv α α then phi_of_forall_eq ((forall_rowMax_eq_iff hx).mpr rfl)
  else phi_of_not_mem hx
theorem phi_perm {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) : (phi α β (S, T)).2.perm =
    Equiv.swap (T.perm (partnerEntry S T h))
      (T.perm (rowMax S T (minViolatingRow S T h))) * T.perm := by
  rw [phi, dite_eq_left hmem, dite_eq_left h]; dsimp; rw [perm_permToTHC]
private lemma tabRowList_phi {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) (i : Fin α.length) :
    tabRowList (phi α β (S, T)).1.1 i = if i = minViolatingRow S T h then replaceRowList S
      (minViolatingRow S T h) (partnerEntry S T h) (rowMax S T (minViolatingRow S T h))
      else tabRowList S.1 i := by
  rw [phi, dite_eq_left hmem, dite_eq_left h]; dsimp
  exact tabRowList_updateRowBoundedIT _ _ _ _ _ _ _ _
theorem phi_firstCol_row_eq {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) :
    S.1 (minViolatingRow S T h).1 0 = (minViolatingRow S T h).1 ∧
      (phi α β (S, T)).1.1 (minViolatingRow S T h).1 0 = (minViolatingRow S T h).1 := by
  have hfc := firstCol_and_mem_replaceRowList hmem h
  have h0 := congrArg (fun l ↦ l.getD 0 0) (tabRowList_phi hmem h (minViolatingRow S T h))
  rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp), getElem_tabRowList,
    List.getD_eq_getElem _ _ (length_replaceRowList (mem_rowEntries_iff_mem_tabRowList.mp
      (rowMax_mem S T _)) _ ▸ α[minViolatingRow S T h].pos)] at h0
  exact ⟨hfc.1, h0.trans (hfc.2.2.trans hfc.1)⟩
/-- **Change of $\Delta$-lengths** (`thm:changehooklengths`): piecewise formula for `V.delta`. -/
theorem phi_delta_eq {α β : List ℕ+} {S : BoundedIT β.length α} {T : THC β}
    (hmem : (S, T) ∈ pairSetKKInv α β)
    (h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1) (r : Fin β.length) :
    (phi α β (S, T)).2.delta r = if r = partnerEntry S T h then T.delta (partnerEntry S T h) + 1
      else if r = rowMax S T (minViolatingRow S T h) then
        T.delta (rowMax S T (minViolatingRow S T h)) - 1 else T.delta r := by
  have hV := (phi α β (S, T)).2.delta_eq r; rw [phi_perm hmem h] at hV
  have := perm_partnerEntry S T h; have := minViolatingRow_lt_perm hmem h; split_ifs with hrp hrq
  · subst hrp; rw [hV, T.delta_eq _, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; omega
  · subst hrq; rw [hV, T.delta_eq _, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; omega
  · rw [hV, T.delta_eq r, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun e ↦ hrp (T.perm.injective e)) (fun e ↦ hrq (T.perm.injective e))]
/-- `phi α β` preserves membership in `pairSetKKInv α β`. -/
theorem phi_mem_pairSetKKInv {α β : List ℕ+} {x : BoundedIT β.length α × THC β}
    (hx : x ∈ pairSetKKInv α β) : phi α β x ∈ pairSetKKInv α β := by
  rcases x with ⟨S, T⟩; by_cases h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1
  swap; · rw [phi, dite_eq_left hx, dite_eq_right h]; exact hx
  let m := minViolatingRow S T h; let q := rowMax S T m; let p := partnerEntry S T h
  have hcnt_U (k : ℕ) : ((phi α β (S, T)).1.1.content k : ℤ) - (S.1.content k : ℤ) =
      if k = p.1 then 1 else if k = q.1 then -1 else 0 := by
    rw [content_eq_sum_count_tabRowList, content_eq_sum_count_tabRowList,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), ← Finset.add_sum_erase Finset.univ
        (fun i ↦ (tabRowList S.1 i).count k) (Finset.mem_univ m), Finset.sum_congr rfl fun i hi ↦
        by rw [tabRowList_phi hx h i, ite_eq_right (Finset.ne_of_mem_erase hi)],
      tabRowList_phi hx h m, ite_eq_left rfl]
    have hc := count_replaceRowList (mem_rowEntries_iff_mem_tabRowList.mp (rowMax_mem S T m))
      (partnerEntry_ne_rowMax hx h) k; dsimp only [m, p, q] at hc ⊢; push_cast; omega
  have hmatch (r : Fin β.length) :
      ((phi α β (S, T)).1.1.content r.1 : ℤ) = (phi α β (S, T)).2.delta r := by
    have hU := hcnt_U r.1; have hV := phi_delta_eq hx h r
    have hS : (S.1.content r.1 : ℤ) = T.delta r := (mem_pairSetKKInv.mp hx).2 r
    dsimp only [m, p, q] at hU; split_ifs at hV with hrp hrq
    · subst hrp; rw [ite_eq_left rfl] at hU; omega
    · subst hrq; rw [ite_eq_right (Fin.val_ne_of_ne hrp), ite_eq_left rfl] at hU; omega
    · rw [ite_eq_right (Fin.val_ne_of_ne hrp), ite_eq_right (Fin.val_ne_of_ne hrq)] at hU; omega
  exact mem_pairSetKKInv.mpr ⟨fun r ↦ hmatch r ▸ Int.natCast_nonneg _, hmatch⟩
/-- `phi α β` is sign-reversing on `pairSetKKInv α β` when `α ≠ β` (`thm:changehooklengths`). -/
theorem phi_sgn {α β : List ℕ+} {x : BoundedIT β.length α × THC β}
    (hx : x ∈ pairSetKKInv α β) (hne : α ≠ β) : (phi α β x).2.sgn = -x.2.sgn := by
  rcases x with ⟨S, T⟩; have h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1 :=
    not_forall.mp fun hn ↦ hne ((forall_rowMax_eq_iff hx).mp hn)
  rw [TunnelHookCovering.sgn_eq, phi_perm hx h, map_mul, Equiv.Perm.sign_swap
    (fun e ↦ partnerEntry_ne_rowMax hx h (T.perm.injective e)), ← TunnelHookCovering.sgn_eq]; simp
/-- `phi α β` is an involution (`thm:changehooklengths`). -/
theorem phi_involutive (α β : List ℕ+) (x : BoundedIT β.length α × THC β) :
    phi α β (phi α β x) = x := by
  rcases x with ⟨S, T⟩
  by_cases hx : (S, T) ∈ pairSetKKInv α β; swap; · rw [phi_of_not_mem hx, phi_of_not_mem hx]
  by_cases h : ∃ i : Fin α.length, (T.perm (rowMax S T i) : ℕ) ≠ i.1
  swap; · push Not at h; have hf := phi_of_forall_eq (x := (S, T)) h; rw [hf, hf]
  let m := minViolatingRow S T h; let q := rowMax S T m; let p := partnerEntry S T h
  let U := (phi α β (S, T)).1; let V := (phi α β (S, T)).2
  have hUV : (U, V) ∈ pairSetKKInv α β := phi_mem_pairSetKKInv hx
  have htab (i : Fin α.length) : tabRowList U.1 i =
      if i = m then replaceRowList S m p q else tabRowList S.1 i := tabRowList_phi hx h i
  have hV_perm : V.perm = Equiv.swap (T.perm p) (T.perm q) * T.perm := phi_perm hx h
  have hperm_p : (T.perm p : ℕ) = (T.perm q : ℕ) - 1 := perm_partnerEntry S T h
  have hVp : V.perm p = T.perm q := by rw [hV_perm, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hVq : V.perm q = T.perm p := by rw [hV_perm, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hq_mem : q.1 ∈ tabRowList S.1 m := mem_rowEntries_iff_mem_tabRowList.mp (rowMax_mem S T m)
  have hU_mem {k : Fin β.length} :
      k ∈ rowEntries U m ↔ k.1 = p.1 ∨ k.1 ∈ (tabRowList S.1 m).erase q.1 := by
    rw [mem_rowEntries_iff_mem_tabRowList, htab m, ite_eq_left rfl,
      (perm_replaceRowList S m p q).mem_iff, List.mem_cons]
  have hq'_m : rowMax U V m = p := (rowMax_eq_of_mem_rowEntries (hU_mem.mpr (Or.inl rfl))
    fun k hk ↦ by
      rw [hVp]; rcases hU_mem.mp hk with hk_p | hk_old; · rw [Fin.ext hk_p, hVp]
      have hk_le := perm_le_perm_rowMax S T
        (mem_rowEntries_iff_mem_tabRowList.mpr (List.mem_of_mem_erase hk_old))
      by_cases hkp : k = p; · rw [hkp, hVp]
      by_cases hkq : k = q; · rw [hkq, hVq]; exact Fin.le_def.mpr (by omega)
      rw [hV_perm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fun e ↦ hkp (T.perm.injective e)) (fun e ↦ hkq (T.perm.injective e))]; exact hk_le).symm
  have hm_lt : (m.1 : ℕ) < (V.perm (rowMax U V m) : ℕ) :=
    (hq'_m ▸ hVp ▸ minViolatingRow_lt_perm hx h :)
  have h' : ∃ i : Fin α.length, (V.perm (rowMax U V i) : ℕ) ≠ i.1 := ⟨m, hm_lt.ne'⟩
  have hlt_m (i : Fin α.length) (him : i < m) : (V.perm (rowMax U V i) : ℕ) = i.1 := by
    have hq_pref := qis_prefix_eq hx m.2.le (fun _ hr ↦ minViolatingRow_min S T h hr) him
    have him' : i.1 < m.1 := him; have hmp : m.1 ≤ p.1 := minViolatingRow_le_partnerEntry hx h
    have hmq : m.1 ≤ q.1 := let ⟨j, hj⟩ := mem_rowEntries.mp (rowMax_mem S T m)
      hj ▸ S.1.entry_ge_row (mem_compDiagramList.mpr ⟨m.2, j.2⟩)
    have hq_i : rowMax U V i = ⟨i.1, i.2.trans_le (length_le_of_boundedIT S)⟩ := by
      have hk := mem_rowEntries_iff_mem_tabRowList.mp (rowMax_mem U V i)
      rw [htab i, ite_eq_right him.ne] at hk; rcases List.mem_ofFn.mp hk with ⟨j, hj⟩
      exact Fin.ext (hj.symm.trans (hq_pref.2.1 j.1 j.2))
    rw [hq_i, hV_perm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun e ↦ by have h2 : i.1 = p.1 := congrArg Fin.val (T.perm.injective e); omega)
      (fun e ↦ by have h2 : i.1 = q.1 := congrArg Fin.val (T.perm.injective e); omega),
      hq_pref.2.2.2]
  have hm' : minViolatingRow U V h' = m := le_antisymm
    (by_contra fun hg ↦ absurd (minViolatingRow_min U V h' (not_le.mp hg)) hm_lt.ne')
    (by_contra fun hl ↦ minViolatingRow_spec U V h' (hlt_m _ (not_le.mp hl)))
  have hp' : partnerEntry U V h' = q := V.perm.injective (Fin.ext (by
    rw [perm_partnerEntry U V h', hm', hq'_m, hVp, hVq]; exact hperm_p.symm))
  change phi α β (U, V) = (S, T)
  refine Prod.ext ?_ ((thcEquivPerm _).injective (by rw [thcEquivPerm_apply, thcEquivPerm_apply,
    phi_perm hUV h', hm', hp', hq'_m, hVq, hVp, hV_perm, ← mul_assoc, Equiv.swap_mul_self,
    one_mul]))
  ext i j; by_cases hij : (i, j) ∈ compDiagramList α
  swap; · exact ((phi α β (U, V)).1.1.zeros hij).trans (S.1.zeros hij).symm
  rcases mem_compDiagramList.mp hij with ⟨hiα, hjα⟩; let iF : Fin α.length := ⟨i, hiα⟩
  have hrow : tabRowList (phi α β (U, V)).1.1 iF = tabRowList S.1 iF := by
    rw [tabRowList_phi hUV h']; by_cases him : iF = m
    · rw [him, ite_eq_left hm'.symm, hm', hp', hq'_m]
      have h3 : ((tabRowList U.1 m).erase p.1).Perm ((tabRowList S.1 m).erase q.1) := by
        rw [htab m, ite_eq_left rfl]
        simpa [List.erase_cons_head] using (perm_replaceRowList S m p q).erase p.1
      exact ((perm_replaceRowList U m q p).trans ((List.Perm.cons q.1 h3).trans
        (List.perm_cons_erase hq_mem).symm)).eq_of_pairwise'
        (sortedLE_replaceRowList U m q p).pairwise (sortedLE_tabRowList S.1 m).pairwise
    · rw [ite_eq_right (fun e ↦ him (e.trans hm')), htab iF, ite_eq_right him]
  have h0 := congrArg (fun l ↦ l.getD j 0) hrow
  rw [List.getD_eq_getElem _ _ (by simp [iF, hjα]),
    List.getD_eq_getElem _ _ (by simp [iF, hjα]), getElem_tabRowList, getElem_tabRowList] at h0
  exact h0
/-- **Combinatorial `Th:One` on pairs**: signed sum over `pairSetKKInv α β`. -/
theorem sum_sgn_pairSetKKInv_eq_ite (α β : List ℕ+) :
    ∑ p ∈ pairSetKKInv α β, (p.2.sgn : ℤ) = if α = β then 1 else 0 := by
  by_cases hab : α = β; · subst hab; rw [ite_eq_left rfl, sum_sgn_pairSetKKInv_self]
  · rw [ite_eq_right hab]; simpa using Combinatorics.sum_sign_eq_zero_of_involutive (R := ℤ)
      (s := pairSetKKInv α β) (sgn := fun p ↦ p.2.sgn) (phi α β)
      (fun _ ↦ phi_mem_pairSetKKInv) (fun _ _ ↦ phi_involutive α β _) (fun _ hx ↦ phi_sgn hx hab)
/-- **Combinatorial `Th:One`**: $\sum_{\gamma \vDash n} \tilde{K}_{\alpha,\gamma}
\tilde{K}^{-1}_{\gamma,\beta} = \delta_{\alpha,\beta}$. -/
theorem sum_compsOfWeight_itCard_mul_thcSignedCard {n : ℕ} {α β : List ℕ+}
    (hα : NSym.compWeight α = n) :
    ∑ γ ∈ NSym.compsOfWeight n, (itCard α γ : ℤ) * ∑ T ∈ thcSet γ β, (T.sgn : ℤ) =
      if α = β then 1 else 0 := by
  subst hα; exact (sum_sgn_pairSetKKInv_eq α β).symm.trans (sum_sgn_pairSetKKInv_eq_ite α β)
end InvolutionPhi

/-! ### Source Erratum Counterexample and Concrete Witness (`fig:KKinverse-example`) -/
section Witnesses
/-- Literal 1-based row-selection rule of `alg:KKinverse-row-labeling` Step (1). -/
noncomputable def literalStep1Row {α β : List ℕ+} (S : BoundedIT β.length α) (T : THC β) : ℕ :=
  if h : ∃ i : ℕ, ∃ hi : i < α.length, (T.perm (rowMax S T ⟨i, hi⟩) : ℕ) ≠ i then
    Nat.find h + 1 else α.length
/-- Literal algorithm of `alg:KKinverse-row-labeling` Steps (1)--(3). -/
noncomputable def phiLiteral (α β : List ℕ+) (x : BoundedIT β.length α × THC β) :
    BoundedIT β.length α × THC β :=
  if x ∈ pairSetKKInv α β then if literalStep1Row x.1 x.2 = α.length then x else phi α β x else x
/-- **Counterexample for the sentinel erratum in `alg:KKinverse-row-labeling` Steps (1)--(2)**. -/
theorem phiLiteral_erratum_example :
    let α : List ℕ+ := [(2 : ℕ+)]; let β : List ℕ+ := [(1 : ℕ+), 1]
    let S : BoundedIT β.length α := ⟨ImmaculateTableau.highestWeightIT α, fun i j h ↦ by
      rw [ImmaculateTableau.highestWeightIT_apply, ite_eq_left h]
      exact (mem_compDiagramList.mp h).1.trans (by decide)⟩
    let T : THC β := permToTHC _ (Equiv.swap (0 : Fin 2) 1)
    (S, T) ∈ pairSetKKInv α β ∧ α ≠ β ∧ literalStep1Row S T = α.length ∧
      phiLiteral α β (S, T) = (S, T) ∧ (T.sgn : ℤ) = -1 ∧ (T.sgn : ℤ) ≠ 1 ∧
      (phi α β (S, T)).2.sgn = -T.sgn := by
  intro α β S T
  have hS0 (j : Fin 2) : S.1 0 j.1 = 0 := by
    simp [S, ImmaculateTableau.highestWeightIT_apply, mem_compDiagramList, α]
  have hp (i : Fin 2) : (T.perm i : ℕ) = ![1, 0] i := by
    dsimp [T]; rw [perm_permToTHC]; fin_cases i <;> decide
  have hmem : (S, T) ∈ pairSetKKInv α β := mem_pairSetKKInv.mpr ⟨fun i ↦ by
    rw [T.delta_eq, hp i]; fin_cases i <;> decide, fun i ↦ by
    change ((ImmaculateTableau.highestWeightIT α).content i.1 : ℤ) = _
    rw [ImmaculateTableau.content_highestWeightIT, T.delta_eq, hp i]; fin_cases i <;> decide⟩
  have hq0 : rowMax S T ⟨0, by decide⟩ = 0 :=
    let ⟨j, hj⟩ := mem_rowEntries.mp (rowMax_mem S T 0); Fin.ext (hj.symm.trans (hS0 j))
  have hstep : literalStep1Row S T = α.length := by
    have hv : (T.perm (rowMax S T ⟨0, by decide⟩) : ℕ) ≠ 0 := by rw [hq0, hp 0]; decide
    rw [literalStep1Row, dite_eq_left ⟨0, by decide, hv⟩,
      Nat.le_zero.mp (Nat.find_min' _ ⟨by decide, hv⟩)]; rfl
  have hsgn : T.sgn = -1 := by
    rw [TunnelHookCovering.sgn_eq]; dsimp [T]; rw [perm_permToTHC, Equiv.Perm.sign_swap (by decide)]
  refine ⟨hmem, by decide, hstep, by rw [phiLiteral, ite_eq_left hmem, ite_eq_left hstep],
    by simp [hsgn], by simp [hsgn], phi_sgn hmem (by decide)⟩
/-- Entry function of the tableau `S` in `fig:KKinverse-example`. -/
def figKKInvEntry (i j : ℕ) : ℕ :=
  ([[0, 0, 0, 0], [1, 1, 1], [2, 2, 2, 2, 2, 3, 5], [3, 4, 4, 5, 5, 5]].getD i []).getD j 0
/-- Bounded immaculate tableau `S` of `fig:KKinverse-example`. -/
def figKKInvTab : BoundedIT [(4 : ℕ+), 3, 4, 3, 1, 5].length [(4 : ℕ+), 3, 7, 6] :=
  let α : List ℕ+ := [(4 : ℕ+), 3, 7, 6]; let hle : ∀ i : Fin 4, (α[i.1]'i.2).val ≤ 7 := by decide
  let rows : List (List ℕ) := [[0, 0, 0, 0], [1, 1, 1], [2, 2, 2, 2, 2, 3, 5], [3, 4, 4, 5, 5, 5]]
  ⟨{ entry := figKKInvEntry
     row_weak' := fun {i j₁ j₂} hj hc ↦ let ⟨hi, hj₂⟩ := mem_compDiagramList.mp hc
       (by decide : ∀ a : Fin 4, ∀ b c : Fin 7, b < c → c.1 < (α[a.1]'a.2).val →
         figKKInvEntry a.1 b.1 ≤ figKKInvEntry a.1 c.1) ⟨i, hi⟩
         ⟨j₁, hj.trans (hj₂.trans_le (hle ⟨i, hi⟩))⟩ ⟨j₂, hj₂.trans_le (hle ⟨i, hi⟩)⟩ hj hj₂
     firstCol_strict' := fun {i₁ i₂} hi hc ↦ (by decide : ∀ a b : Fin 4, a < b →
       figKKInvEntry a.1 0 < figKKInvEntry b.1 0)
         ⟨i₁, hi.trans (mem_compDiagramList.mp hc).1⟩ ⟨i₂, (mem_compDiagramList.mp hc).1⟩ hi
     zeros' := fun {i j} hn ↦ if hi : i < 4 then List.getD_eq_default _ _ (((by decide :
         ∀ x : Fin 4, (rows.getD x.1 []).length = (α[x.1]'x.2).val) ⟨i, hi⟩).symm ▸
         Nat.le_of_not_lt fun h ↦ hn (mem_compDiagramList.mpr ⟨hi, h⟩))
       else by rw [figKKInvEntry, List.getD_eq_default rows [] (Nat.le_of_not_lt hi)]; rfl },
   fun i j hc ↦ let ⟨hi, hj⟩ := mem_compDiagramList.mp hc
     (by decide : ∀ a : Fin 4, ∀ b : Fin 7, b.1 < (α[a.1]'a.2).val → figKKInvEntry a.1 b.1 < 6)
       ⟨i, hi⟩ ⟨j, hj.trans_le (hle ⟨i, hi⟩)⟩ hj⟩
/-- Concrete witness verifying `fig:KKinverse-example` of `arXiv:2511.18156v1`. -/
theorem figKKInvExample_spec :
    let α : List ℕ+ := [(4 : ℕ+), 3, 7, 6]; let β : List ℕ+ := [(4 : ℕ+), 3, 4, 3, 1, 5]
    let T : THC β := permToTHC _ (Equiv.swap (2 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5)
    let res := phi α β (figKKInvTab, T)
    (figKKInvTab, T) ∈ pairSetKKInv α β ∧ (∀ i : Fin 6, (res.2.perm i : ℕ) =
      ![0, 1, 4, 2, 5, 3] i) ∧ (∀ j : Fin 7, res.1.1 2 j.1 = ![2, 2, 2, 2, 2, 2, 3] j) ∧
      res.2.sgn = -T.sgn ∧ res.2.sgn = -1 := by
  intro α β T res
  have hTp (i : Fin 6) : (T.perm i : ℕ) = ![0, 1, 3, 2, 5, 4] i := by
    dsimp [T]; rw [perm_permToTHC]; fin_cases i <;> decide
  have hδ (i : Fin 6) : T.delta i = ![4, 3, 5, 2, 2, 4] i := by
    rw [T.delta_eq, hTp i]; fin_cases i <;> decide
  have hmem : (figKKInvTab, T) ∈ pairSetKKInv α β := mem_pairSetKKInv.mpr ⟨fun i ↦ by
    rw [hδ i]; fin_cases i <;> decide, fun i ↦ by
    rw [hδ i, content_eq_sum_count_tabRowList]
    change ((∑ x : Fin 4, (tabRowList figKKInvTab.1 ⟨x.1, x.2⟩).count i.1 : ℕ) : ℤ) = _
    rw [Fin.sum_univ_four]; fin_cases i <;> decide⟩
  have hq (r : Fin 4) (q : Fin 6) (j : Fin α[r].val) (hjq : figKKInvTab.1 r.1 j.1 = q.1)
      (hmax : ∀ k : Fin 6, k.1 ∈ tabRowList figKKInvTab.1 r →
        ![0, 1, 3, 2, 5, 4] k ≤ ![0, 1, 3, 2, 5, 4] q) : rowMax figKKInvTab T r = q :=
    (rowMax_eq_of_mem_rowEntries (mem_rowEntries.mpr ⟨j, hjq⟩) fun k hk ↦ by
      rw [mem_rowEntries_iff_mem_tabRowList] at hk
      rw [Fin.le_def, hTp q, hTp k]; exact hmax k hk).symm
  have hq0 := hq 0 0 0 (by decide) (by decide); have hq1 := hq 1 1 0 (by decide) (by decide)
  have hq2 := hq 2 5 6 (by decide) (by decide)
  have hviol : ∃ i : Fin α.length, (T.perm (rowMax figKKInvTab T i) : ℕ) ≠ i.1 :=
    ⟨2, by rw [hq2, hTp 5]; decide⟩
  have hm : minViolatingRow figKKInvTab T hviol = 2 := by
    have hs := minViolatingRow_spec figKKInvTab T hviol
    obtain ⟨m, hm_eq⟩ : ∃ m, minViolatingRow figKKInvTab T hviol = m := ⟨_, rfl⟩
    fin_cases m <;> dsimp at hm_eq
    · rw [hm_eq, hq0, hTp 0] at hs; exact absurd rfl hs
    · rw [hm_eq, hq1, hTp 1] at hs; exact absurd rfl hs
    · exact hm_eq
    · exact absurd (minViolatingRow_min _ T hviol (i := 2) (by rw [hm_eq]; decide))
        (by rw [hq2, hTp 5]; decide)
  have hp : partnerEntry figKKInvTab T hviol = 2 := T.perm.injective (Fin.ext
    (by rw [perm_partnerEntry, hm, hq2, hTp 5, hTp 2]; decide))
  have htab : tabRowList res.1.1 2 = [2, 2, 2, 2, 2, 2, 3] := by
    dsimp [res]; rw [tabRowList_phi hmem hviol, ite_eq_left hm.symm, hm, hp, hq2]
    have hpm := perm_replaceRowList figKKInvTab 2 2 5
    rw [show tabRowList figKKInvTab.1 2 = [2, 2, 2, 2, 2, 3, 5] from by decide] at hpm
    exact hpm.eq_of_pairwise' (sortedLE_replaceRowList figKKInvTab 2 2 5).pairwise (by decide)
  have hsgnT : T.sgn = 1 := by
    rw [TunnelHookCovering.sgn_eq, perm_permToTHC, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; rfl
  refine ⟨hmem, fun i ↦ by
      dsimp [res]; rw [phi_perm hmem hviol, hm, hq2, hp]; dsimp [T]
      rw [perm_permToTHC]; fin_cases i <;> decide,
    fun j ↦ ?_, phi_sgn hmem (by decide), (phi_sgn hmem (by decide)).trans (by rw [hsgnT])⟩
  have h0 := congrArg (List.getD · j.1 0) htab
  rw [List.getD_eq_getElem _ _ (by rw [length_tabRowList]; exact j.2), getElem_tabRowList] at h0
  exact h0.trans (by fin_cases j <;> decide)
end Witnesses
end Papers.arxiv_2511_18156
